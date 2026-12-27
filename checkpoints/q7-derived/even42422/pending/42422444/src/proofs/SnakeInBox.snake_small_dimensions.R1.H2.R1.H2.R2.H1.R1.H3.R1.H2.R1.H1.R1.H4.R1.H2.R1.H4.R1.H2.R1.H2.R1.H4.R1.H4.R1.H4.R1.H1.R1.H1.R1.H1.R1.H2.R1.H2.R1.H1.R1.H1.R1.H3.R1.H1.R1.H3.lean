import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 7674728317161321299980) (lf 57349)) (node (lf 26940786647049) (lf 1053965465221333003) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 1008916274136809524) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 1130494776270176282) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 106507) (lf 3539301) (lf 8560226089090658467876) (lf 106507)) (node (lf 4228243495) (lf 954875276826345496) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323589) (lf 7822284280641524072506) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1103489672254357546) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 116558702723204) (lf 94567328481320) (lf 936853188446388286) (lf 116558702723204)) (node (lf 9076653869361651826838) (lf 954865381221548072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368581) (lf 8486511192379956658252) (lf 14564368581) (lf 14564368581)) (node (lf 1693419988130267224) (lf 1103500669115629636) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14966579355) (lf 1008906378532012043) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 9150404810258172526636) (lf 141300197744817) (lf 141300197744817)) (node (lf 1576312652513787934) (lf 1130500272620437512) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162383) (lf 747672309632122888) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3227975) (lf 972878684648833046) (lf 1138823)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (node (lf 1044953874766045380) (lf 14630469684) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136355080093896) (lf 1130534358689366042) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95118293049477) (lf 3359091) (lf 972878685722574886) (lf 95118293049477)) (node (lf 35737416605737) (lf 10469310492) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989323) (lf 119859250413626) (lf 6375989323) (lf 6375989323)) (node (lf 1657384043480219696) (lf 1103489672657010736) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 50029859659795) (lf 1105960) (lf 972888582535184458) (lf 50029859659795)) (node (lf 105016045559963) (lf 1117002666804314152) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865737) (lf 1117009263874310228) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 138004682096710) (lf 2056411) (lf 2056411))) (node (node (lf 2886000675) (lf 102263910334522) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8043699245025388494892) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 1103503963624030216) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293467) (lf 7969786148149640167432) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 1044936278955327514) (lf 4630618117)) (node (lf 59926403964941) (lf 327704) (lf 59926403964941) (lf 59926403964941)) (node (lf 129206509478091) (lf 8486340043499488362550) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307900137643) (lf 1103496268921569316) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302667) (lf 3506557) (lf 8781695105466144456742) (lf 1302667)) (node (lf 3959873587) (lf 128653330300956) (lf 3959873587) (lf 3959873587)) (node (lf 6510223433) (lf 8634058116775067467840) (lf 6510223433) (lf 6510223433)) (node (lf 2007219) (lf 12349038662) (lf 2007219) (lf 2007219))) (node (node (lf 8043492070650799079562) (lf 1008900880973791243) (lf 1044942872669372484) (lf 8043492070650799079562)) (node (lf 1564735) (lf 14630469672) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 15033204832) (lf 136904298930389) (lf 136904298930389)) (node (lf 1941693) (lf 1130534362850115672) (lf 1941693) (lf 1941693))) (node (node (lf 55528357437477) (lf 109957874253835) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 8634085127377715462188) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 138001058463756) (lf 15504007363) (lf 15504007363)) (node (lf 3408169) (lf 7674728314962298044424) (lf 3408169) (lf 3408169)))) (node (node (node (lf 581639) (lf 3490139) (lf 828759099465662500) (lf 581639)) (node (lf 103915460010125) (lf 6711312408) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162635) (lf 116560447045686) (lf 59928820162635) (lf 59928820162635)) (node (lf 892973) (lf 134701315047462) (lf 892973) (lf 892973))) (node (node (lf 1204243) (lf 85765396856843) (lf 882802288686039088) (lf 1204243)) (node (lf 11437512784544503578662) (lf 105557411659816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 119860189937736) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053))) (node (node (lf 1810589) (lf 119856096297012) (lf 8191327260602071187536) (lf 1810589)) (node (lf 864796144299327646) (lf 837764092583641132) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956933029675162) (lf 16845283398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 6125012661583527231496) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 1117009264881107028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 12214255668) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 1130488178931875862) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309873) (lf 828747003226963980) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 6125057705276382412822) (lf 548869)) (node (lf 10920940892388331929636) (lf 15033171979) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333745161) (lf 954875276826345524) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 1130500273828397082) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155211) (lf 3391851) (lf 8781695104366632828964) (lf 1155211)) (node (lf 11879702695) (lf 13690830872) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 9150449853951027707962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1076488969238724782) (lf 1130514568553513002) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 109960223064104) (lf 909834889216999492) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 1116994970222805032) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967054487) (lf 1053954470105088076) (lf 14967054487) (lf 14967054487)) (node (lf 141303956185273) (lf 1103512763743715396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953313437) (lf 1035927979182309430) (lf 12953313437) (lf 12953313437)) (node (lf 12953559217) (lf 837764095402262572) (lf 12953559217) (lf 12953559217)) (node (lf 123710025195679) (lf 1103486371437723656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 8560036922513145774088) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3408201) (lf 6272631660065350516762) (lf 1204363)) (node (lf 129205167055019) (lf 1117021359777448042) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044953874766045320) (lf 15033172020) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136355080093896) (lf 1130496975964553252) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 774704907278172292) (lf 3424633) (lf 882796791127900198) (lf 774704907278172292)) (node (lf 35737416572945) (lf 100066027552796) (lf 35737416572945) (lf 35737416572945)) (node (lf 7449862223) (lf 12483067962) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1103492971191943216) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 837764092583575559) (lf 999913478834339920) (lf 85232590831888008332066826)) (node (lf 9224227824150620029098) (lf 1008918473160097832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287234073) (lf 136353669906516) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105595) (lf 1130525565817438282) (lf 2105595) (lf 2105595))) (node (node (lf 11208532131) (lf 1116994970222805003) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 17248821471) (lf 1103512759717183496) (lf 17248821471) (lf 17248821471)) (node (lf 3440925) (lf 882806691161735176) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 6272640672762163413028) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 954857684640038936) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410416439491) (lf 7527136373262611120182) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444023324234498250) (lf 1103509463061299236) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1433735) (lf 1105931) (lf 936849888971980842) (lf 1433735)) (node (lf 12282388643) (lf 837764092583575592) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 1053947873035321408) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 134704134553680) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 1053936880133685292) (lf 8191327254005001420868) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 15033172008) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 1117019159478976612) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 1130534363923857512) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274378863047984037892) (lf 13422362635) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 1053936877919043628) (lf 117111747289221) (lf 117111747289221)) (node (lf 1053968771877191842) (lf 137998105100300) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3195179) (lf 972852292208869384) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3293535) (lf 7969786163542802956324) (lf 1122313)) (node (lf 8707655931444491223180) (lf 1053942375476805656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 8486511180285328752694) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726093) (lf 1103496269055787046) (lf 15906726093) (lf 15906726093))) (node (node (lf 1466515) (lf 918820090991050763) (lf 972874282441424944) (lf 1466515)) (node (lf 101717107957911) (lf 123151745187880) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 13422592072) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 1103496270666399806) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 136348770959412) (lf 8781695132953935151192) (lf 2080595991)) (node (lf 1581121) (lf 981879282806980652) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 1103458883646619656) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298467) (lf 14227767307) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 1035930175722176564) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1103478675795738646) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 8560027917512914272268) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 6494001593950499291158) (lf 548883)) (node (lf 58827831877675) (lf 136347495727115) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 13690830900) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 1130511268944838682) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3539307) (lf 7969786164642314584102) (lf 1155085)) (node (lf 12819226795) (lf 14630469656) (lf 12819226795) (lf 12819226795)) (node (lf 8707854107422429315212) (lf 9150485882748046737466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 1103509463463952426) (lf 7449944113) (lf 7449944113))) (node (node (lf 12282159251) (lf 126452897726504) (lf 1044942878038360132) (lf 12282159251)) (node (lf 16644571321) (lf 981890277923356712) (lf 16644571321) (lf 16644571321)) (node (lf 1108007568621060246) (lf 9150621000632472748108) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9445854497302812360888) (lf 134704133701702) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12886196380) (lf 864793387331960843) (lf 12886196380) (lf 12886196380)) (node (lf 17248559281) (lf 7822284272944942678060) (lf 17248559281) (lf 17248559281)) (node (lf 14967070879) (lf 134699301781512) (lf 14967070879) (lf 14967070879)) (node (lf 3227927) (lf 7969759126551875895304) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3342667) (lf 828755800259641370) (lf 1597587)) (node (lf 8633913991695816810634) (lf 16643981323) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979623499) (lf 1117019159478976564) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 134702523777060) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253969) (lf 3539321) (lf 936839987327451174) (lf 253969)) (node (lf 105564995961004) (lf 105563585773596) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972619) (lf 128655343566906) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 1103500667773452336) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 900814492534374444) (lf 1071975470918910040) (lf 120407194837147)) (node (lf 9224227823600260169882) (lf 13690830888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210304249880) (lf 8634112174264247173210) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105589) (lf 1130525566220091472) (lf 2105589) (lf 2105589))) (node (node (lf 11476983971) (lf 12483387450) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 8634031084182186917932) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1103472078054785036) (lf 17248821457) (lf 17248821457)) (node (lf 3195173) (lf 972878683709308936) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 7674593222366639472676) (lf 13221601413)) (node (lf 97318390292621) (lf 1053936877918584856) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478226456770) (lf 109963377180726) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224444022773874507946) (lf 1130496976098770982) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695919) (lf 109960491499544) (lf 855785096081817648) (lf 1695919)) (node (lf 837769598262853778) (lf 981879282806915112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912791199944) (lf 9150639008433912496192) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859795) (lf 118759604838488) (lf 1859795) (lf 1859795))) (node (node (lf 156132597514252) (lf 100064886702132) (lf 1071967769371164742) (lf 156132597514252)) (node (lf 11732412989545260630046) (lf 819240) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765696389844703002698) (lf 16643981412) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3187075) (lf 6493884492663606050824) (lf 3187075) (lf 3187075))) (node (node (lf 11074289796) (lf 112159514984524) (lf 11074289796) (lf 11074289796)) (node (lf 954873085387358340) (lf 128654404042796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076773038304280612) (lf 1103496267310956556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 7969930263337716285448) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 936849888569327652) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 105559827677208) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531337228) (lf 1053942375477182518) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1008892084880637963) (lf 8560226095687728234544) (lf 12013756563)) (node (lf 105015642841239) (lf 837769590141796392) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 128656283091016) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1103509464806129726) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596055) (lf 837769595577647158) (lf 6375596055) (lf 6375596055)) (node (lf 21475369008) (lf 1053936877918650412) (lf 21475369008) (lf 21475369008)) (node (lf 15101305037) (lf 1103466580228128776) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 7453223270889304653832) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981061849222) (lf 1053962166686400523) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 918839882200645684) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365787996386) (lf 1130507970141470742) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3408183) (lf 8560054939110678544396) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 828759098526138390) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1138788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 1117009263874179124) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032745) (lf 1130517866014703642) (lf 8121032745) (lf 8121032745))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 882806693175001126) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 819224) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 9150503897146556252218) (lf 5436465223) (lf 5436465223)) (node (lf 7047094321) (lf 101166881923120) (lf 7047094321) (lf 7047094321))) (node (node (lf 153937533673480) (lf 128649974317067) (lf 122058139484230) (lf 153937533673480)) (node (lf 32439015923739) (lf 918844280247222312) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 136353133035596) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 134705073340486) (lf 1007723) (lf 1007723))) (node (node (lf 15033958556) (lf 981886979388424203) (lf 15033958556) (lf 15033958556)) (node (lf 5033730115) (lf 105564659515436) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 1103496267042521096) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162395) (lf 7231916385199915925512) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3457357) (lf 101165405093914) (lf 872488965)) (node (lf 26941055131685) (lf 3489988632) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 7084387493895012302902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609002) (lf 134701180829732) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 385055) (lf 3391869) (lf 8781559997477323096102) (lf 385055)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 918839883811356736) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1130534360165761072) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 954857684640038923) (lf 936853181466984510) (lf 120407194820755)) (node (lf 12953559213) (lf 119853479051304) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 128657491050586) (lf 15101272265) (lf 15101272265)) (node (lf 2007277) (lf 1103512764549021776) (lf 2007277) (lf 2007277))) (node (node (lf 15235113123) (lf 12885426187) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 8634058105779951190060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 1103475376589717516) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7231979435594699227144) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3359067) (lf 6494019616045590200356) (lf 1105927)) (node (lf 97318390243469) (lf 112155286732824) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058123378647646346) (lf 112162400469046) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742797) (lf 138001058676774) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 128652189450264) (lf 972878686393663536) (lf 5435957261)) (node (lf 1499191) (lf 1053936877918584872) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 112163608428616) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 127555697860712) (lf 991349) (lf 991349))) (node (node (lf 14832345243) (lf 109955995041803) (lf 999917870841004102) (lf 14832345243)) (node (lf 106115691372719) (lf 1117021358502264872) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 137998105485324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 6493929528659879837704) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 1008922874092453972) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 954863182198259764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 8781623031379431981064) (lf 3522861) (lf 3522861)))) (node (node (node (lf 109960357789828) (lf 3391845) (lf 7674728330355460833316) (lf 109960357789828)) (node (lf 7449485359) (lf 1008916274136809496) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 126456051843126) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833871) (lf 1130500274902138922) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10470178948) (lf 1116978477548142603) (lf 8781695110963702595632) (lf 10470178948)) (node (lf 7010591510958326464662) (lf 1053942375476805672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531287650886656068) (lf 8486457149184428113996) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 2039929) (lf 138001863196740) (lf 2039929) (lf 2039929))) (node (node (lf 1564831) (lf 954863182198259723) (lf 1564831) (lf 1564831)) (node (lf 106115691389105) (lf 7527091331768779194412) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 1103473177297993736) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241189) (lf 14630469643) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 1116998268757737524) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 1130517865746268182) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391803) (lf 909828289194442764) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 936825693676290060) (lf 90117)) (node (lf 57727649128485) (lf 1053965467436007520) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333810761) (lf 1053952271081603124) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032807) (lf 765696606900404250) (lf 8121032807) (lf 8121032807))) (node (node (lf 221195) (lf 3359079) (lf 8781587017975575740452) (lf 221195)) (node (lf 7449468967) (lf 1008918473160097816) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 8043645209526441345082) (lf 114912724033677) (lf 114912724033677)) (node (lf 1076488969238724782) (lf 1130511270018580522) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14228357252) (lf 9328558120) (lf 972881985465417790) (lf 14228357252)) (node (lf 9076653868811560468630) (lf 981886979388424232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 9150593979034708475980) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456473) (lf 1130522266879852612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 1008906381418037302) (lf 12819095703) (lf 12819095703)) (node (lf 17248559295) (lf 100067101294636) (lf 17248559295) (lf 17248559295)) (node (lf 1576312102422429726) (lf 134702523547656) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211535) (lf 7674593206973476683784) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3260743) (lf 882787995034877974) (lf 1204359)) (node (lf 129205167038635) (lf 15435874315) (lf 129205167038635) (lf 129205167038635)) (node (lf 972891882211803272) (lf 123152013983796) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16644907238) (lf 1103473179177041956) (lf 16644907238) (lf 16644907238))) (node (node (lf 112710479093893) (lf 3252619) (lf 999900283486847014) (lf 112710479093893)) (node (lf 26941055115281) (lf 9150359765465805717532) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449731147) (lf 123157785346106) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 1130511270421233712) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 327691) (lf 1044946176573243466) (lf 50031738740763)) (node (lf 105015911276699) (lf 13422362664) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 14227898452) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056379) (lf 1103496271471706186) (lf 2056379) (lf 2056379))) (node (node (lf 6644097059) (lf 1035930178205564986) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 918828888695078956) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 1130525561388253192) (lf 15101321433) (lf 15101321433)) (node (lf 3326235) (lf 8560081958509419560968) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7674755346455666966554) (lf 4630814725)) (node (lf 26941055082509) (lf 94561490010136) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 8633913996089433210934) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 1130517866685792292) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 3539325) (lf 7674638261661448142890) (lf 1433739)) (node (lf 3959840803) (lf 136349911810076) (lf 3959840803) (lf 3959840803)) (node (lf 53331750363153) (lf 9150566950839874437184) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 16845832262) (lf 2056439) (lf 2056439))) (node (node (lf 8043618172539944263818) (lf 1008900883859898412) (lf 8560199085085080240196) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 123152013983784) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026697) (lf 128657893703776) (lf 136903762026697) (lf 136903762026697)) (node (lf 1810621) (lf 1103509466953613406) (lf 1810621) (lf 1810621))) (node (node (lf 55528894308389) (lf 1035937874786959432) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747322053) (lf 9150593961442522431532) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 1130507969470382092) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 7969876220142187741192) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122439) (lf 3539291) (lf 7010555471708161441828) (lf 1122439)) (node (lf 130303739076749) (lf 128649974415384) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 9150566945342316298294) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 137999849930790) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 85771235524636) (lf 7674728336952530599984) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 112155286732840) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 9150593976835685220424) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 134702925660222) (lf 2007253) (lf 2007253))) (node (node (lf 12684861581) (lf 123154631229492) (lf 8560262142076933308496) (lf 12684861581)) (node (lf 864796144299262110) (lf 864785690750517292) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9224371956933029609626) (lf 138002266234954) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 6493947543058389352456) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952419553286) (lf 1117009263874179083) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 918836583665713204) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 1103472078725873686) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 6272631657866327261206) (lf 286731)) (node (lf 10920940892388331929608) (lf 126453166162020) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485861384) (lf 112156897542196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032805) (lf 101165405528090) (lf 8121032805) (lf 8121032805))) (node (node (lf 1269899) (lf 3441003) (lf 828755801064947750) (lf 1269899)) (node (lf 12819243183) (lf 116554944118808) (lf 12819243183) (lf 12819243183)) (node (lf 8117504253868195217548) (lf 105565599039546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 1130517867088445482) (lf 7449976913) (lf 7449976913))) (node (node (lf 10256524826167014998022) (lf 112155286634507) (lf 936856486981271620) (lf 10256524826167014998022)) (node (lf 136352328261814) (lf 12482723880) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716375) (lf 1117004865827799116) (lf 16577716375) (lf 16577716375)) (node (lf 141303956054201) (lf 1130534361507938372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15100797085) (lf 1053942377691824182) (lf 15100797085) (lf 15100797085)) (node (lf 12953526449) (lf 8633913990591875072044) (lf 12953526449) (lf 12953526449)) (node (lf 15101321423) (lf 1130507969201946632) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 8781397851398063046664) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3162443) (lf 6493992588950267789338) (lf 1335435)) (node (lf 129205167022243) (lf 15704342539) (lf 129205167022243) (lf 129205167022243)) (node (lf 8560262142083443753096) (lf 126450683117620) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16644907208) (lf 1103478676735262756) (lf 16644907208) (lf 16644907208))) (node (node (lf 918820095354028164) (lf 3449251) (lf 7674728331454972461094) (lf 918820095354028164)) (node (lf 4362477609) (lf 8043618171436002656284) (lf 4362477609) (lf 4362477609)) (node (lf 14027448523) (lf 8634112156672061128762) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 1130514568956166192) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 837764092583575563) (lf 1044949475108126800) (lf 85232590957989897477251082)) (node (lf 9224227824150620029082) (lf 112156897542184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769369) (lf 8634085152666482901082) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056429) (lf 1103509465611436106) (lf 2056429) (lf 2056429))) (node (node (lf 11476967587) (lf 1116994971498381370) (lf 11476967587) (lf 11476967587)) (node (lf 1017928978064244931) (lf 112161729380396) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101305041) (lf 1130534357481406472) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 101164197134344) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 6494001601647080685604) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 981879282806915096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129206509461699) (lf 105565330604086) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234498218) (lf 1044925281758674980) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695879) (lf 85771235328024) (lf 972878685991010346) (lf 1695879)) (node (lf 12282388627) (lf 864785690750451752) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1116998268758032448) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056419) (lf 114361558327376) (lf 2056419) (lf 2056419))) (node (node (lf 156132597514252) (lf 1116987273641295883) (lf 8560262135479863541828) (lf 156132597514252)) (node (lf 11732417495893935570990) (lf 126450683117608) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 52232909905947) (lf 15435874404) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 6051162634893771505672) (lf 17248821441) (lf 17248821441))) (node (node (lf 94569074278532) (lf 13422911560) (lf 94569074278532) (lf 94569074278532)) (node (lf 954875284611965122) (lf 1116987273641754668) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731139018789) (lf 1103492968776024076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 1044909887320539144) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 8560081973902582349860) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 12214255640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12248998395249496195084) (lf 8634085132875273601078) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726061) (lf 1130517866820010022) (lf 15906726061) (lf 15906726061))) (node (node (lf 1728659) (lf 954848888546885643) (lf 999895880608301104) (lf 1728659)) (node (lf 105015777091751) (lf 6711312424) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 9150620998433449492552) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 1130517868430622782) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 1105972) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1008900880973856812) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853197) (lf 1130480481410842632) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 6493992579054663139336) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 14228217940) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 1053944574500094004) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 1130500273559961622) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 828753600967917590) (lf 548899)) (node (lf 90067113590792198824411146) (lf 136348770959460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 1008922871206674484) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500738601) (lf 137999044624410) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 24740957921293) (lf 3285391) (lf 8560081975002093977638) (lf 24740957921293)) (node (lf 16040452267) (lf 15033171992) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898083468) (lf 109963645616186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 1130531061228175402) (lf 7449747505) (lf 7449747505))) (node (node (lf 12282224791) (lf 126450682626059) (lf 111063023042630) (lf 12282224791)) (node (lf 1531963) (lf 105559827677224) (lf 1531963) (lf 1531963)) (node (lf 135254427451542) (lf 126457528238156) (lf 135254427451542) (lf 135254427451542)) (node (lf 9445854497302812229816) (lf 138002668585030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15033680028) (lf 900822189384204346) (lf 15033680028) (lf 15033680028)) (node (lf 9445602264933595545776) (lf 8043645201829859950636) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1008928926708908190) (lf 137997836664840) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 8560054936911655288840) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3375437) (lf 7674611231267590848538) (lf 1597603)) (node (lf 8633913990596238000266) (lf 16644137080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979639883) (lf 15435874356) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801067) (lf 138001058660388) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647185) (lf 3187075) (lf 972868784883286054) (lf 647185)) (node (lf 11879694508) (lf 9150485866255372320796) (lf 11879694508) (lf 11879694508)) (node (lf 16040714443) (lf 136351925076026) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 900814492802809900) (lf 1071984267011932264) (lf 102814874558611)) (node (lf 12953559227) (lf 116554944118824) (lf 12953559227) (lf 12953559227)) (node (lf 15101272277) (lf 9150621008329054142554) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 1044949470611832912) (lf 2105581) (lf 2105581))) (node (node (lf 12013854883) (lf 105559827677195) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 9150539918246993887276) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005191888) (lf 738667312957390860) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227941) (lf 999900281473581064) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3178841) (lf 7969741127546529169444) (lf 1351813)) (node (lf 130304007577771) (lf 1116987273641295896) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043708269824413548682) (lf 918834386253217846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1103478676869480486) (lf 1941613) (lf 1941613))) (node (node (lf 927837191354269830) (lf 116557561364504) (lf 101166881488944) (lf 927837191354269830)) (node (lf 1387172460461703204) (lf 1008900880973791272) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123159329751244) (lf 128655746220096) (lf 123159329751244) (lf 123159329751244)) (node (lf 1859763) (lf 134705074077790) (lf 1859763) (lf 1859763))) (node (node (lf 19059154956) (lf 102263909990452) (lf 972891874627551302) (lf 19059154956)) (node (lf 106115691405495) (lf 1053968763756265512) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765696389844703002650) (lf 128658296356966) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 7969624018563054534664) (lf 3195139) (lf 3195139))) (node (node (lf 94569074278532) (lf 1053954470104891403) (lf 94569074278532) (lf 94569074278532)) (node (lf 954875284410613892) (lf 136350985551916) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678058756990325784612) (lf 936825696562053132) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440941) (lf 8560226073697495678984) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9195012228) (lf 3490145) (lf 972878685588357156) (lf 9195012228)) (node (lf 3288719403) (lf 12885426200) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 1116992771199893558) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960551) (lf 1103509463195516966) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 85768618082315) (lf 8191327243009885143088) (lf 14161240211)) (node (lf 100617327796375) (lf 918834384642424872) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486623812) (lf 136352864600136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023655) (lf 1130531062570352702) (lf 2023655) (lf 2023655))) (node (node (lf 6375858207) (lf 918834388602028086) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 1116987273641361452) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101304989) (lf 1130488177992351752) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7674584199774221926408) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981531652230) (lf 1117012562409111563) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 954868679756480564) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071984270166999206) (lf 137998776188950) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473719) (lf 7674638245168773726220) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674638250666331865110) (lf 1204357)) (node (lf 102816082665643) (lf 1053968765970890854) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311039013001) (lf 14227767348) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047028777) (lf 1130522264061280282) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 101166210400294) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 1117021358502264856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 112162668904506) (lf 6376005711) (lf 6376005711)) (node (lf 1657385143260479568) (lf 138001058758704) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1269787) (lf 128652189450280) (lf 127555697705030) (lf 1269787)) (node (lf 11585104751532957909034) (lf 954873077803057192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287332425) (lf 119860995244116) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007707) (lf 138003608223814) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 981886982677020730) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 7822320301741961707564) (lf 5570601027) (lf 5570601027)) (node (lf 193520556818520) (lf 1130517864806744072) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195163) (lf 792708305905909768) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 909828290133966874) (lf 2483101701)) (node (lf 26941055131661) (lf 105557411561496) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 7527109351664846848054) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288167125515646877738) (lf 137999715713060) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 3416479) (lf 7969930279830390702118) (lf 647199)) (node (lf 3691421747) (lf 1116978477548732444) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 9150503900445091135552) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 134702926594110) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 954857688331354156) (lf 936856480001867844) (lf 120409073901723)) (node (lf 12953559197) (lf 1035947767908483112) (lf 12953559197) (lf 12953559197)) (node (lf 16711950553) (lf 136354072559706) (lf 16711950553) (lf 16711950553)) (node (lf 2007261) (lf 1130534362313244752) (lf 2007261) (lf 2007261))) (node (node (lf 8338730055520019054755) (lf 12886040640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806339) (lf 1130496974353940492) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 855758700689211400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3391835) (lf 7010528450110397169700) (lf 73735)) (node (lf 130304007577765) (lf 116553870114840) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478159274122) (lf 8486457137089800208438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742765) (lf 1130507971215212582) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 1105944) (lf 1044936280431722544) (lf 3288473609)) (node (lf 34638307680295) (lf 1116987273641295912) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933395) (lf 9150539933640156676168) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 138004280049768) (lf 958565) (lf 958565))) (node (node (lf 10537361549) (lf 112155286732811) (lf 1044953867785797702) (lf 10537361549)) (node (lf 105015911309487) (lf 15704342568) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 137999045009434) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7231799291609604079624) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 116554944118795) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 981884780365135924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 1103509461450686476) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178801) (lf 8781695088973470040072) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13422895238) (lf 3424613) (lf 936838887815823396) (lf 13422895238)) (node (lf 3154468903) (lf 109957874253848) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 128655075131446) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411994831) (lf 101166479269930) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 116558702723204) (lf 10469212171) (lf 882809992917844030) (lf 116558702723204)) (node (lf 9076653869361651925158) (lf 1116992771199516712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368595) (lf 9150539935839179931724) (lf 14564368595) (lf 14564368595)) (node (lf 13872496543863466164312) (lf 1103496271069052996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1826975) (lf 954863185889493046) (lf 1826975) (lf 1826975)) (node (lf 12953575609) (lf 7822239236948668891180) (lf 12953575609) (lf 12953575609)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 6494001586253917896712) (lf 3260685) (lf 3260685))) (node (node (lf 26940786663433) (lf 14630871130) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 12885426228) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130525562327777302) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 936849886958714892) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 6272586621870053474326) (lf 155653)) (node (lf 57727112224777) (lf 1117015860944044043) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852041) (lf 1117002666804314164) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 765696607303057434) (lf 7047274569) (lf 7047274569))) (node (node (lf 352267) (lf 3457383) (lf 8560262117887677497380) (lf 352267)) (node (lf 7449600047) (lf 112156897542168) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301325) (lf 864793389747929146) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344681134) (lf 134701583482922) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1237015) (lf 102263909990440) (lf 1044939579503476798) (lf 1237015)) (node (lf 136902151184567) (lf 102261292744744) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002018649834406084) (lf 123158993305676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456441) (lf 1130525565414785092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966579351) (lf 100064618643510) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 7527109346167288709164) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321435) (lf 101164197568520) (lf 15101321435) (lf 15101321435)) (node (lf 3244303) (lf 7969741112153366380552) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3293511) (lf 7674728322658879438870) (lf 1335431)) (node (lf 102816082649251) (lf 1117021359509012586) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044949476249731208) (lf 1053965465221333044) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638249672) (lf 1130494776941264932) (lf 15638249672) (lf 15638249672))) (node (node (lf 112711552835717) (lf 3375481) (lf 1044936279760633894) (lf 112711552835717)) (node (lf 3288703017) (lf 1116978477548339228) (lf 3288703017) (lf 3288703017)) (node (lf 6375989319) (lf 1053944574500438074) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 134701986136112) (lf 974947) (lf 974947))) (node (node (lf 50031738707987) (lf 94567328546860) (lf 1071967774337515594) (lf 50031738707987)) (node (lf 105015911211163) (lf 954875276826345512) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 126458065109076) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007725) (lf 1130517869235929162) (lf 1007725) (lf 1007725))) (node (node (lf 3422904355) (lf 1053944574500093963) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 8486421102795223040044) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 1103509461182251016) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375389) (lf 8781442887394336833544) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 8560226083593100328986) (lf 9463472261)) (node (lf 59926403915789) (lf 864785690750451736) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206375243971) (lf 102266795671606) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 1103500666968145956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 3383707) (lf 8560081977201117233194) (lf 1695883)) (node (lf 3959840787) (lf 94561490010152) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 119859653066816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 94564711235595) (lf 7969930296323065118788) (lf 8043618171440365453450)) (node (lf 35738356244511) (lf 1053965465221333032) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904298930377) (lf 136354475212896) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445858999802391134396) (lf 1130534363252768862) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 55528894341157) (lf 1053952271081603083) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 123156845821996) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442819) (lf 882782501033508876) (lf 15772442819) (lf 15772442819)) (node (lf 3522857) (lf 8560172030501967134728) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1237127) (lf 3211615) (lf 7453277329477995986980) (lf 1237127)) (node (lf 6936768500368374268044) (lf 426008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 119858981978166) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1103492970520854566) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237139) (lf 819740903416971292) (lf 7969876242132420296752) (lf 1237139)) (node (lf 105015777091763) (lf 116553870114856) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 123158724870216) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 138001460543550) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 9328951348) (lf 8781623070961850581072) (lf 14832345229)) (node (lf 864796144030826654) (lf 918828887084269612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224362949183415074970) (lf 138003608412254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 828747002958528520) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 14227767303) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 981886979388424244) (lf 48933166964805) (lf 48933166964805)) (node (lf 65428391780423) (lf 1130494776001740822) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391797) (lf 7674539165976971395084) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 6493992586751244533782) (lf 548875)) (node (lf 10920940892388331913224) (lf 128649974808587) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 119311039013061) (lf 1035940071326974004) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258185) (lf 138001058578458) (lf 7047258185) (lf 7047258185))) (node (node (lf 1400971) (lf 3457387) (lf 828759099599880230) (lf 1400971)) (node (lf 16040468655) (lf 14227767320) (lf 16040468655) (lf 16040468655)) (node (lf 8707800064226900869260) (lf 8043681238323460374586) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 1130522265135022122) (lf 7449976881) (lf 7449976881))) (node (node (lf 10256632915856673923078) (lf 9060515880) (lf 972885284000301124) (lf 10256632915856673923078)) (node (lf 16644513974) (lf 918839882200645672) (lf 16644513974) (lf 16644513974)) (node (lf 135254830153938) (lf 13691027532) (lf 135254830153938) (lf 135254830153938)) (node (lf 136904835801273) (lf 134703730999366) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15101075615) (lf 1116992772475125814) (lf 15101075615) (lf 15101075615)) (node (lf 141300197695665) (lf 9150422824656682041388) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321375) (lf 1103489669972656136) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 6494019600652427411464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3195211) (lf 828752501724708890) (lf 1597579)) (node (lf 6862972516324592599178) (lf 15704612970) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 136347495727156) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 792723702625468452) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3473785) (lf 7969876236634862157862) (lf 918828891447050372)) (node (lf 91880723694654925561987088) (lf 9150422815860589019164) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966989007) (lf 126456320278586) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 1103496269726875696) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 837764098019508268) (lf 1071971072872398928) (lf 85232590957989897410068490)) (node (lf 9224227824150619963546) (lf 1035940071326973992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426767385) (lf 1117012562409193562) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056413) (lf 1103512764146368586) (lf 2056413) (lf 2056413))) (node (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 693631316683603980) (lf 15101272273) (lf 15101272273)) (node (lf 3490077) (lf 909828288926007304) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3473749) (lf 828753601907441700) (lf 1155205)) (node (lf 11068532859376786243596) (lf 1008900880973791256) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 129207314800843) (lf 8043681236124437119030) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 1103512761596231716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1433759) (lf 94567328481304) (lf 1044936280029069354) (lf 1433759)) (node (lf 12550824099) (lf 918828887084204072) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 12885721152) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 138002669437008) (lf 2056403) (lf 2056403))) (node (node (lf 19059154970) (lf 1116987274916986924) (lf 8781695121958818873412) (lf 19059154970)) (node (lf 11732417495893935505438) (lf 128649974808616) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909840411) (lf 1117021358502264932) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 6124949611188743929864) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 11544076450) (lf 981896874993221643) (lf 11544076450) (lf 11544076450)) (node (lf 7822338331541218279556) (lf 11543543852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162274341) (lf 909804098797781004) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260715) (lf 7674755336560062316552) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 8781442902787499622436) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 12482723864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 123157516910646) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 1103500667102363686) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 954848892238331932) (lf 1044931877553094704) (lf 10403111059)) (node (lf 105015777091735) (lf 136347495333928) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 126457259802696) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 1130522266477199422) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 425995) (lf 6375596059) (lf 6375596059)) (node (lf 21475369022) (lf 94564711301164) (lf 21475369022) (lf 21475369022)) (node (lf 14832853149) (lf 1103464381204840456) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 828752500516749320) (lf 3227913) (lf 3227913))) (node (node (lf 819750800901554310) (lf 1008926169741606923) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 1116994970222805044) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 101165137092630) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522869) (lf 828755799320117260) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7674593214670058078230) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1106020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 116554944118836) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139051561) (lf 909811795379175450) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 24740957888517) (lf 3408241) (lf 8781442903887011250214) (lf 24740957888517)) (node (lf 12819226791) (lf 126450683117592) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 7315726385) (lf 1130534359763107882) (lf 7315726385) (lf 7315726385))) (node (node (lf 819742003734659206) (lf 126453166161960) (lf 114361557975110) (lf 819742003734659206)) (node (lf 34638576115739) (lf 1116998268757737512) (lf 34638576115739) (lf 34638576115739)) (node (lf 135254830153878) (lf 9150639015030982262860) (lf 135254830153878) (lf 135254830153878)) (node (lf 9187586568371679461560) (lf 134704670638150) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123158188507292) (lf 918836587893719098) (lf 123158188507292) (lf 123158188507292)) (node (lf 1597507) (lf 864785693166534700) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1103492968507588616) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 828759097586614280) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7674638252865355120666) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 10469212184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979607107) (lf 15704342580) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 1130507971080994852) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 3219847) (lf 999890383050162214) (lf 647179)) (node (lf 12886352046) (lf 109961632350236) (lf 12886352046) (lf 12886352046)) (node (lf 16040845519) (lf 9150485886046581620800) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 1103509463866605616) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 918828887084204043) (lf 882809985267433534) (lf 120407060603027)) (node (lf 12685107373) (lf 1117009263874179112) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 126458467762266) (lf 14564368585) (lf 14564368585)) (node (lf 2105565) (lf 1103509466014089296) (lf 2105565) (lf 2105565))) (node (node (lf 15235080355) (lf 1053947873035026443) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 116559775957036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683)) (node (lf 3309861) (lf 1044936277747367944) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3227993) (lf 8560036937906308562980) (lf 1613957)) (node (lf 95119232770189) (lf 11543085080) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 8486421108292781178934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 893035) (lf 1130500274633703462) (lf 893035) (lf 893035))) (node (node (lf 1140957193) (lf 9328951320) (lf 909828291610361904) (lf 1140957193)) (node (lf 169332575739954) (lf 94564711235624) (lf 169332575739954) (lf 169332575739954)) (node (lf 123159329751240) (lf 136352327729216) (lf 123159329751240) (lf 123159329751240)) (node (lf 1728691) (lf 138003608961118) (lf 1728691) (lf 1728691))) (node (node (lf 1286299) (lf 105562444922932) (lf 999913472794427462) (lf 1286299)) (node (lf 106115691405487) (lf 1117019159478976552) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765696389844702937114) (lf 136354877866086) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3219847) (lf 6051207670890045292552) (lf 3219847) (lf 3219847))) (node (node (lf 11544076420) (lf 13690830859) (lf 11544076420) (lf 11544076420)) (node (lf 954875284611965060) (lf 837769590141796404) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 107598678076771388835266596) (lf 1130517865075179532) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 8781587002582412951560) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109960357789828) (lf 3514795) (lf 1044936279626416164) (lf 109960357789828)) (node (lf 3288719399) (lf 918844280247222296) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301387) (lf 12214632502) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960527) (lf 1130534359494672422) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295474323) (lf 85771235917852) (lf 8560262124484747264048) (lf 14295474323)) (node (lf 105015642742935) (lf 100062269456424) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531287650886656082) (lf 8265096220299510841420) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 16577781943) (lf 1130534361105285182) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 918834388870463542) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 11543150636) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 1103472077786349576) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 7969732104954111623176) (lf 3178765) (lf 3178765))) (node (node (lf 26940786663461) (lf 14630469639) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 105559827677236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108013067185963174) (lf 1130514567211335702) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3522871) (lf 8560081960708442816524) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 855785094336987158) (lf 1335429)) (node (lf 129204361732267) (lf 1117019160485757030) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035209) (lf 1053962166686400564) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1130525562596212762) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 909828290939273254) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 15704342552) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 116560715481146) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479536) (lf 1103486374122078256) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 50029725442067) (lf 136348502523944) (lf 130854232637510) (lf 50029725442067)) (node (lf 11585104751532957909018) (lf 109957874253864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769429) (lf 123159530176596) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007675) (lf 134705744511046) (lf 1007675) (lf 1007675))) (node (node (lf 2617548835) (lf 1008908580441292858) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 8633977040986658373676) (lf 5033746499) (lf 5033746499)) (node (lf 193520556769360) (lf 1103500665089097736) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244315) (lf 7453277314084833198088) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 936849887898239002) (lf 4630585349)) (node (lf 24741897609229) (lf 6711214104) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8043618185729653817398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245347) (lf 1103492970386636836) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647215) (lf 3441021) (lf 8560226090190170095654) (lf 647215)) (node (lf 3959857203) (lf 10469802012) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 112163071557696) (lf 5436448841) (lf 5436448841)) (node (lf 2007267) (lf 138001461477438) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 981879282806915083) (lf 972885277557702724) (lf 120409073868947)) (node (lf 12684992669) (lf 1053962166686400552) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1035951066443448416) (lf 16711885001) (lf 16711885001)) (node (lf 2007229) (lf 1103509466550960216) (lf 2007229) (lf 2007229))) (node (node (lf 1351717) (lf 954873077803057163) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 119858310889516) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 1103478675124649996) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7674701293364533772296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3440987) (lf 7674611236765148987428) (lf 188423)) (node (lf 103915728511117) (lf 119852807651352) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 8634031089679745056822) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 1103489671985922086) (lf 893029) (lf 893029))) (node (node (lf 5435957257) (lf 774704900767711243) (lf 1071957878195994672) (lf 5435957257)) (node (lf 34638307581975) (lf 11543085096) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 116561655005256) (lf 6107586579) (lf 6107586579)) (node (lf 958549) (lf 134706147819630) (lf 958549) (lf 958549))) (node (node (lf 1286285) (lf 116553870114827) (lf 1071984262045827142) (lf 1286285)) (node (lf 105015911309471) (lf 16643981352) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410684874907) (lf 137999850315814) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 675614715594063880) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 116557561495636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106405347334) (lf 1008906378532012084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 1103512759985618956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211569) (lf 6051225687487578062860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13422895236) (lf 3457381) (lf 1071946878650204196) (lf 13422895236)) (node (lf 4228243499) (lf 1053952271081603096) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 136351656640566) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994799) (lf 138001058709546) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14228357266) (lf 94567060045864) (lf 104465953243198) (lf 14228357266)) (node (lf 9076653869361651925142) (lf 12214255656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 116561923440716) (lf 14295916741) (lf 14295916741)) (node (lf 1693419988264583272) (lf 936856482887630916) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579287) (lf 981884780365135883) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 8043600165833586163756) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 1130496974085505032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293453) (lf 828753600028393480) (lf 3293453) (lf 3293453))) (node (node (lf 57727649128487) (lf 123152013983755) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745221) (lf 918844280247222324) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 1130534358420930582) (lf 7047274597) (lf 7047274597)) (node (lf 3473723) (lf 972878683977744396) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 828747003898052630) (lf 286725)) (node (lf 57727649128457) (lf 15033491552) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 13422362676) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 1130496975293464602) (lf 7047274537) (lf 7047274537))) (node (node (lf 614411) (lf 3359083) (lf 8781623046772594769956) (lf 614411)) (node (lf 11879702699) (lf 1035940071326973976) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323533) (lf 8633941019886220738618) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 138000118366250) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 30238650343447) (lf 105562176487464) (lf 107764488126532) (lf 30238650343447)) (node (lf 12886417590) (lf 1053944574500093992) (lf 12886417590) (lf 12886417590)) (node (lf 14564352151) (lf 1035940071327170636) (lf 14564352151) (lf 14564352151)) (node (lf 141303956185305) (lf 1103509465208782916) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14966841503) (lf 100064887078966) (lf 14966841503) (lf 14966841503)) (node (lf 12953559225) (lf 8043618180232095678508) (lf 12953559225) (lf 12953559225)) (node (lf 123710025195727) (lf 138001058430984) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 8191102041038283653128) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3342663) (lf 936831191234428950) (lf 1597575)) (node (lf 129204361715875) (lf 1117021358502264843) (lf 129204361715875) (lf 129204361715875)) (node (lf 1044953874296242312) (lf 1117015860944044084) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136355080093896) (lf 1103475378200330276) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552966797) (lf 3408249) (lf 1071957877524906022) (lf 112711552966797)) (node (lf 4362477613) (lf 10469408796) (lf 4362477613) (lf 4362477613)) (node (lf 7449731143) (lf 1116994970223149114) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 138000521019440) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 819749699509993516) (lf 972891881070067792) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 981896874993221672) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 128657088397396) (lf 66526963769417) (lf 66526963769417)) (node (lf 208915397509228) (lf 1130522267282505802) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6644129827) (lf 1053944576715079738) (lf 6644129827) (lf 6644129827)) (node (lf 14161633475) (lf 8633995055385167888428) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 1130531058946473992) (lf 15101321425) (lf 15101321425)) (node (lf 3391773) (lf 855785093397463048) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3375445) (lf 8781587012478017601562) (lf 1122437)) (node (lf 11068532859376786292772) (lf 900814488306286616) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 129207314784459) (lf 7379562420672666271798) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 1130525563267301412) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 100064886702087) (lf 909828291207708714) (lf 1302663)) (node (lf 12550856883) (lf 819749693805658152) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 8634085138372831739968) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 114361558278224) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 1053936877918584843) (lf 8560226106682844512324) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 1117015860944044072) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454554312) (lf 1053968763756265572) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 1103512766159634536) (lf 17249018081) (lf 17249018081))) (node (node (lf 88253503491431971867082756) (lf 13422878792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 1035922479141126188) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 134699570216972) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 936823494653034504) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3277151) (lf 7674638258362913259556) (lf 1368199)) (node (lf 8707709976289488486564) (lf 100062269456408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 1008906378800791606) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130514568285077542) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269907) (lf 900805692213133323) (lf 936845484885590064) (lf 1269907)) (node (lf 101717107957927) (lf 119852807651368) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794259) (lf 1117002666804543560) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 1130514569895690302) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 136347495333899) (lf 8781695128555888640080) (lf 1302559)) (node (lf 860289795624386718) (lf 954857684640104492) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305051) (lf 134705744666728) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360931) (lf 14228185172) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729259987013) (lf 102261292744756) (lf 57729259987013) (lf 57729259987013)) (node (lf 65428391780391) (lf 1130496975025029142) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424565) (lf 7674584201973245181964) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 7674584207470803320854) (lf 286739)) (node (lf 1400875) (lf 128652189450340) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1117004865827602484) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258153) (lf 1130507970409906202) (lf 7047258153) (lf 7047258153))) (node (node (lf 1663115) (lf 3506539) (lf 7674638259462424887334) (lf 1663115)) (node (lf 11745452199) (lf 1053962166686400536) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132620) (lf 8486403096093294919738) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 1130525563669954602) (lf 7449944145) (lf 7449944145))) (node (node (lf 10256632915856606773254) (lf 9328951336) (lf 999906881764573252) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 954868679756480552) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060287918230) (lf 8634112166567665778764) (lf 122060287918230) (lf 122060287918230)) (node (lf 9445854497302812360920) (lf 138002265882694) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15101075613) (lf 12214919222) (lf 15101075613) (lf 15101075613)) (node (lf 17248559289) (lf 102266124582956) (lf 17248559289) (lf 17248559289)) (node (lf 14967070927) (lf 1130511267736879112) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 7674611221371986198536) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3244363) (lf 828753601236353050) (lf 1335443)) (node (lf 8633859947400709554314) (lf 16644104312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50032947060803) (lf 819252) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030211084331) (lf 1130500274499485732) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 918828892453707914) (lf 3506553) (lf 909818389160575014) (lf 918828892453707914)) (node (lf 106114751783085) (lf 7822284264148849655836) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 9150639005135377612858) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 1130517867491098672) (lf 1007667) (lf 1007667))) (node (node (lf 102815008792731) (lf 864785690750451723) (lf 1044953873154637912) (lf 102815008792731)) (node (lf 9224218816401005428890) (lf 1117004865827602472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987481672) (lf 14630551642) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056381) (lf 1130534361910591562) (lf 2056381) (lf 2056381))) (node (node (lf 15235063971) (lf 12482723851) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 954857685714108460) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248821465) (lf 1130488178260787212) (lf 17248821465) (lf 17248821465)) (node (lf 3522845) (lf 936849886690279432) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 7010510435711887654948) (lf 11074117765)) (node (lf 97318390292645) (lf 94564711235608) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 8633977046484216512566) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224435015574619766954) (lf 1130534359360454692) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695903) (lf 9328558104) (lf 8560172049193664806954) (lf 1695903)) (node (lf 12550824083) (lf 954857684640038952) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 126456722931776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 134704671424600) (lf 2056371) (lf 2056371))) (node (node (lf 156132597514252) (lf 11543085067) (lf 1044946171204288582) (lf 156132597514252)) (node (lf 11732417495893667069982) (lf 136347495727144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 50033349713947) (lf 15704342628) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 6272523563778688778248) (lf 3162371) (lf 3162371))) (node (node (lf 94569074278532) (lf 112159246549068) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 9150638997438796218412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 1130514566540247052) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 8560199052099731406856) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 855785095276511268) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 918839882200645656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 1035927976699265078) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307833036972) (lf 1130522264866586662) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12013723795) (lf 981870486713761803) (lf 7969930285327948841008) (lf 12013723795)) (node (lf 101717107859607) (lf 426024) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 9150639012831959007304) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 1130525565012131902) (lf 2040055) (lf 2040055))) (node (node (lf 4228112407) (lf 1138740) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1035922479140732972) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 1130485978969063432) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 7010501413119470108680) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583015338118) (lf 119853479051275) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 12482723892) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 138001058545686) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 8781397859094644441110) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 819211) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128106595131529) (lf 1035944469373550644) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 1130514567479771162) (lf 8121032777) (lf 8121032777))) (node (node (lf 42334217805837) (lf 3441009) (lf 855785095410728998) (lf 42334217805837)) (node (lf 16040452263) (lf 136347495727128) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 918836585276473402) (lf 5436465227) (lf 5436465227)) (node (lf 7315529777) (lf 134702523875376) (lf 7315529777) (lf 7315529777))) (node (node (lf 48929945346057) (lf 128651921014824) (lf 118759604551750) (lf 48929945346057)) (node (lf 34638576050203) (lf 12885426216) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830104726) (lf 128656551526476) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056315) (lf 138003205521478) (lf 2056315) (lf 2056315))) (node (node (lf 15033958558) (lf 954865381221548043) (lf 15033958558) (lf 15033958558)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1130514566271811592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408153) (lf 7010555456314998652936) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3440973) (lf 882806692369694746) (lf 1089541)) (node (lf 1417261) (lf 94560953106456) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 16643981364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261609034) (lf 1103489671851704356) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253959) (lf 3375485) (lf 8560199068592405823526) (lf 253959)) (node (lf 12886352044) (lf 116558702215196) (lf 12886352044) (lf 12886352044)) (node (lf 1071978771065200842) (lf 109964048269376) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 111830139851395718072385586) (lf 1103512762401538096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 918828891312324652) (lf 7674728344649111994430) (lf 120409073885339)) (node (lf 12685107357) (lf 14227767336) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 9150639022727563657306) (lf 16711885013) (lf 16711885013)) (node (lf 2105533) (lf 1044949471014486096) (lf 2105533) (lf 2105533))) (node (node (lf 12013887651) (lf 12886007872) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8486484153190006341676) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 1071957875511640072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 8781397866791225835556) (lf 13221798021)) (node (lf 130303739125901) (lf 109955995041816) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058124478226456714) (lf 8633995060882726027318) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742821) (lf 134702523793446) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 128651921014808) (lf 936849889374634032) (lf 3288473613)) (node (lf 169332575739940) (lf 1035922479140667432) (lf 169332575739940) (lf 169332575739940)) (node (lf 123159329734856) (lf 9150503904843137646664) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056518695862450) (lf 134705745166440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10537361549) (lf 109960223064116) (lf 1044949469739221062) (lf 10537361549)) (node (lf 106115691405471) (lf 15435874344) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765696388194831515674) (lf 136355146301546) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 6124994647185017716744) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 981901273039798283) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 918834384642424884) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304034852) (lf 1130522263121756172) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506477) (lf 8560262102494514708488) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109960357789828) (lf 3375461) (lf 7674701308757696561188) (lf 109960357789828)) (node (lf 4228259887) (lf 954873077803057176) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323595) (lf 8634112154473037873206) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 1103478677137915946) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295474309) (lf 1053928081825431563) (lf 8781623053369664536624) (lf 14295474309)) (node (lf 135802505322647) (lf 1035927976698888232) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531287650685304900) (lf 954875277900152908) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023607) (lf 134703328313412) (lf 2023607) (lf 2023607))) (node (node (lf 1302679) (lf 954863185621057590) (lf 1302679) (lf 1302679)) (node (lf 12953575613) (lf 6863008545114027376684) (lf 12953575613) (lf 12953575613)) (node (lf 14832803997) (lf 1130493675550572552) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 8560027915313891016712) (lf 3195149) (lf 3195149))) (node (node (lf 22542605918217) (lf 14630838362) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 1053947873035026484) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365787996326) (lf 1103496267982045206) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359035) (lf 855785093665898508) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 936849887629803542) (lf 1597573)) (node (lf 102815948431523) (lf 1117019160754192486) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668906121) (lf 1117012562409111604) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 1130531060154433562) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017453136398098442) (lf 3539313) (lf 936849888703545382) (lf 81000834017453136398098442)) (node (lf 35737416622121) (lf 16643981336) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302214727) (lf 8486484160886587736122) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260282928) (lf 1130507971886301232) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 50031738724379) (lf 136348770959400) (lf 936859785516154954) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 1035937872303685672) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287332377) (lf 1035944469373681748) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056427) (lf 134706147213382) (lf 2056427) (lf 2056427))) (node (node (lf 2885984291) (lf 102261292744715) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 109962706092076) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212113) (lf 1130522262853320712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 7674638242969750470664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 972878684917268506) (lf 2483134469)) (node (lf 59926403964965) (lf 136347495235608) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410416455883) (lf 837769592960401462) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307900334251) (lf 1130514568150859812) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 8781623047872106397734) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 126454307012636) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 116561118134336) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 16443179078) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 981879286095626284) (lf 999906875724578884) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 1117012562409111592) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709622493385) (lf 1117015860944076896) (lf 123709622493385) (lf 123709622493385)) (node (lf 1941725) (lf 1103512765085892696) (lf 1941725) (lf 1941725))) (node (node (lf 29140078370853) (lf 981894675969933323) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853827) (lf 1008900881242652716) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 1130500272888872972) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 882780298453483528) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3473755) (lf 8560054952304818077732) (lf 319495)) (node (lf 130304007577741) (lf 123151745187864) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 893005) (lf 1130511269750145062) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 774704907143184412) (lf 7674701315354766327856) (lf 5436219409)) (node (lf 65425170161703) (lf 100059182432296) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745107) (lf 9150566955237920948296) (lf 1745107) (lf 1745107)) (node (lf 958517) (lf 138004682702958) (lf 958517) (lf 958517))) (node (node (lf 1548445) (lf 119852807651339) (lf 8781695125257353756746) (lf 1548445)) (node (lf 864796144299327662) (lf 819749693805723692) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956933029675210) (lf 138001460928574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7674521149379438624776) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 1053958868151468043) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 100062269456436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273252903) (lf 1130534357749841932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3506533) (lf 7969930278730879074340) (lf 1138699)) (node (lf 7449468971) (lf 13422362648) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301381) (lf 7379562422871689527354) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407344877774) (lf 1130507971483648042) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14228275332) (lf 94560953106443) (lf 909831590682116158) (lf 14228275332)) (node (lf 9076626847213796245654) (lf 918836583665713192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836821) (lf 1008918473428697164) (lf 14832836821) (lf 14832836821)) (node (lf 1693419988264583256) (lf 1130517868833275972) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12819095707) (lf 981884783653765174) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 819749696892747820) (lf 12953575601) (lf 12953575601)) (node (lf 12913153249393756454942) (lf 1103478674856214536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 7231871349203642138632) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241161) (lf 1053965467167572064) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 954873077803057204) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755045) (lf 1130493676758532122) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 1044936278015803404) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc3ae878a8eb71edc3de87510eb61da44129280a5671d64958c785017d4abe3498e8aa55b02fc3c087850ea21d643b4882125034a0403852ab817e0f643c292a991462082953c05f00c2398a952c2790d2639ac78992a1094e1ef43ad882507b94a8e9128ed4a54306840ef529f8bd24a7a918c0890e421c7c918529f873a0f7a94ed21305224a6e0178234a533017c391871f03ba48840cd8e7925230a4411a526f831e164a923c4a71d4d487e045921e929349bc92c92332522252473e51b38e4212742548e8b233a3a3a6e0c0e101c648fc7034949a5323b7c937929124b20a54391817906c60d9c16c82f5129237026f7c049236525266f7823b04fe0214033924702d2038c02e80d7047609fc042894901a6125494552758d263b324a4c71f011e252431a8ec4a48f0da40338e0d2426491c00d802f029201cc0e58e3301ae00fc93a87dd81320ab43bb88b50fb94a669488e9aa52f011c0395295811e4a4e25580d2a5230a549214109821202fa947c8a30f214a36451878482131e1c3c98108a4df498c937528b817e1e143ac8791021d4a263498d9a8fc31d6c3f052878d263862942d2831c3a05c46f0528382d205b46fd528180120f6293fc083010a381a93ec0df01b6366a937c295011249bc397872b04ce486a93dce0702d2379a90dc08902ba486a3c6c8b30f19490602e9240a4f30a5403382eb03d949de449879ea4eb3a6c1008d86a4e71c7c5ad52718e460844585526f8e461c7c0d88234a4db1c8c1bc926b85d60d7a934c2d906d2477a91cc27500be1c8c05f921d0f0a0da43ac835f0f760b640ee4edf82f23b7a916d2390f6d3b7e76f922d24cf05740c8526582ae491a931c04f24c306a40e851df855a477c0ee525f91661eda76fcedf24bb48dc92c525b916a1e6a92cc72f0e561c8c38f826b04de02341489254a4af09bc92ac1ab0469469622e872108fa11e47908f0b1e76018424c839707c649447a284b10b2616548d2525391662072928c49900c205b4927c0bf0f0a49363ac924b90420f5a924c79b116a1e0a91bc1790e460a2c1bf83629dbf48dc76f52478e461c84922c08b028548de91b92438e4605e41bd8362a483038c05f87850eb21e44085523f82fe484a91ec0e5022948de06192331d2a48dc1458eb90472393c11d8ddf009e0574054523b8f1a48e64598768a46f48e476f83791d7205e456e8723039a393c0fa8e75246e0bac1b3523982f21c8c1b1923795ba0a541458e751d7207d40e68e4ea46b231445052338e461c7c913c08d244d48c623c8456a393023c8e4522f808a01ca444c8bb111148b61bd8edea4570bb408a52298f7a02fc3ad8788a43f1c8c390921ea44f0a4411841d5a33a3d120e6c1cd003a0752912c72305da488e1bd835e816f02e405b92218342077290fc0ed028d487615680bf0fb622cc3c0521b809a02a290cc4a51e41485e0d481eca42b140407f48998d3a1d863b08898a333012c8cc48b7916e1c9a909c7230e424846045814686c314b452a435f86c203341af47f58dc60f0c2ba85048ecb1d943fa5205a40a1fda907c6e30a6e1c4a3b1c1b3036a1b5a37fc4f5109e1bfc3b188aea41b047c0a6520b914e1f9645d87e4a4130a741b552078de21b843a483050e2520268e580348fdf0db417188090fcf23143f7475f8fce0db43af880ca40b23143f1520385aa473639391cd0fcd480636c86fea3ff1ea4425c8ab109547f602981cea3f7211c42cc8c510b147e63d491f791561f9a8fac02f006217228f8c1b9052608ba8c6c6cb0d7a46323b3c33b0e890e6e39388b7117a1d9c3af8859110621ec2a885cf0ba21a9c1cd80430bd606748f851f3851e08ba8f8c4d909ba0ee400a881711661d3a8f7c6690ad6111c24451ed8b3247ae45488ab10dd47a60d681ab23b9479e19591dd011a06ac148822e80f3018c20f8078a3cb03a407c4d1181ca03e2683cd070bfa182c6884d079a16180c68351e3a3c63f441f68fc8a3c7100c7e983f11f8d478607c802f03a1477e3db88b30fb50cbe3918335065d4776391832ea3b71bbc38a51d986721d128ebc0cf0325100e20183eb1f954756031807480030024002800109320fac1eb810b23a7208c3c9c8930f25474606280cb0069473e393887b239b22ac45e51cb835a06bc36b51c98962116a8e3c6ef0e1d4716031841b00e9470e25a80d2a38315c424751bf8dda1c528dec06300e546ee031841500e946e62a4919d233d46de07280faa36b15c42494c89972e0cd464451b380c6107403b51b18b4e46be25684d4a35b1c7c3918cb0a357018c8d4c41700ed469e1c582b4a34b0f5c8d1c4c5103a22cc41f4515851a1a1a287c5150d8e143a8d0c5b10b561d128cfcd970a9a368a8cbc08f0742465a8cec17b0b4e466e2568592a333018c2088074a32f11cc2558452a32b1c9c1b588b91176202a8c9c6e90a561bfa8c8c66d0d9a1afc8c7c579067a1d128c6c33b231715e43a251898e3610c432c91878aa21c9c42c9185918a22da8c1c1b10459460636c86fd0ba245fe4538879917621e28bec24722f71c9c3ea889b117d45e638d84310aad45de26580d2a2eb03cc0a051738db21ba437f44e589c6139401a51718cc20a9c350431b8e3a0b041a1831aa2df197c234516d854e1984123516b83b6082237dc6d90df5340e25e84c11a05) (ReplayFast.packedGroup 6 0x1f32939c05303a1387e98d8e1f1c1249cc10081fb1bfe3804930c05324c1387e94e8d731c3e4c2c70f87f70d9e1b0c997838b05f94cbe70f87f70d9e1b0c99a930d87160bea70fc7f724e64cbc91b930d266a1b3c36182fb1c0207fc70f93378e1a0c4299ac7f705de3832986d23726564c32999c8452663201c3bf532fa65e1b0c39186cd05160d8c0c181870a214cbe9398e0f2656380498681f7050203946ff805301f205240e681d1046e0964127819b1b5e381c93f80d50072085404c932d8f9e1df6435877ca6570a2415a5329a46e3822993c8a910194c960d8828f04694c8e1f48e10a6430a240f653178dfa4c3e39388a7117622e2967c7e90f87226c3e147f78e421c8c3fb808b02891fde3fb9309261e49cc9118de1259e4c5c98dd29d1ae54c5e08b8e0d1c360e2c70482071c3e1c3418652cf8e3e2a72911c06501ca485e0bb81148dff1b6426c85250dfd3a6e14492169c6747ac2cd414581ce05540a247f7a4e61fdc7198e0f1d7a0c1c1c5871f0e462fac397872b1d3e4c6c0ba92651c6a09bc0df8b8a9c671c8c939835f262e05fc1b382950516488c9908e591d3607d471952238e46488a3fbc7f7259d4c86706931f82f248dc91f9265005e006c92c81caa63b00bc00d81d0a637022c39787210e561c7c391829d02ea051c932802f0046006c0e5807304d6362c11a81fb051e396a6f2cde51ca9216e45d885a8fef0b0438f8c350dbe49cc38b831d0fee23143f1871f186a0b4c0e18d4ea6330aac1b5531786f63832454c8ab11514c5690f8e0c909322ec42453138dbe0af416a530986d24c248d6530f8e3e1c8c9875311a33a4a1a987d309190d4c367008e0f0d9e1b0c38f87231bc20c0c16e930918854c2e1bc8e0ca6131c7c967834319a54c1e10c87cb11461eec982d2a12607176433f5301857a0b4a97ec08b0e3e1c8c97e52ff82fe0d9a97ec233046200bc0669212a5f305d4932521f82fa487a93ac71f05323b6e2578684816b02d456e4def9c0e18d470b40b5853a4be44a48edf016a39640fa81fb03fa38cc6c38edb1bde49d297cc0b525f22b7472c81f503f638cc6c392fb809246f28cfd19f1ae54be6391829902f20d9c17a86c30d9a4bde28b871f096a1a1297ac4af01a54bce13982751ca14bc625a85929b8301747478dc102e2043a977c39d00294bae9128366a5b3129473151b38e46060c1768366816b02d414e91b31bc94b4e14c927b8e3e1a12915c065030648aa91cc71f0d0148960678684a373125434240b5816a46ce14c9242816b4a7405a4e29803601ca05ac0b502ce1c8438f87231c522ee456c8b8b03f64b7c0918d73242600bc00d81ce9c5302d476f9233244a490c06180d11c524b5493d4e298c6a38a40fd8adc9c53059c390871f1ade365c0b4845b1ae600c490940b5853a02d2660c8b30f8d2cf671492d31b751d463498f248cf31c7c0d0923924e22d6a05acde5016a3b7a151c08d05221c8c38f8231046a08dc0cd9238816b4a7491282790e461c8438f817924860dec06180d105220d7c0c882d9029202d41519259014e499422b86790ea2036c93e8d7d1ae646e431a8cc105522cf23a8d27f25b119e693f8e171bea365c07180db251502d639080b3016a127425184a9094e46cc6c986790ea21dd43ac8f25233a3ca23acc7210e3e115c96d845d0072026a151c72306f60d7c16c924305220344061805f04f21c8438f82a308b64b84018923f24fe02fc3c287590f764bac0fd8d7d1b264bb60d085e903c94bae02f922103c617a474342a38e460dec1af82d924860a4402f82790546365c74480db03f60214972c0bf25af4a34910475591461eea151c72306f60d7c16c9243052205e4912805f04f2021c3aa926525ae18d415192d9a5ca07ec6b78d7301c64a2a151c7210e3e036c93e8d7323722cf41518bb8a5af379c6e092d725b11d56043805f04f24ba405f87830f0a1d543ac87c90f764bac6f38dc102aa4b62975c08700be09e40d092210c6a07ec10a823b1ad54ba606d80d71ad54b9693f805f017e1e143ac87bb2442379c6e092d91d114b7e0fa81fb1aed38a6121823b1c514a7603192968edb228c3b6467980be09e438f87810f6e02fc2538d9303f64a8433c8b5a9bcb48944a4929d25ca3b7c3908de525be05c4738919d0d2639aa94ec7230e3e01fc04180851c0239440bf929ca5cb036c6bd806325c94b7e4a48de525be3b7c97382790e460dec1af82d92515042e02e810aa5cf129c731528b80ba4a2a972c0db01ae35ec9178db6a5bf038407192dea5c723143fb52e181b6035c93e92311ad54b7e91f8e00a5bb033c1b352db8e421c7c04784571b9211e478952d9810e49ec94552d7a466037c06d80d71d1635f46dd817906f6018c0228075011202b42668196a5ab05fc0739212a5a708e46da52d1808e4752967c71f18f54b3639186cf0d8605e492182ff06cd4b2e73385e91e1d1dde45a8776a59339ac9188db6a58f0b6491052359c0217a470951858d6e1c9c8c288a090ef174435b923510ed4b163398d38a587013c05452c1810a017c0d092a1042a1ee495fc8b50f914a3694687baa57b017c95052bb8f0222cc3ba52b98112011405452b78e4632b295ac065008e01d2940c0390eb601c40ef876900261d4440e83d8a46312ac918478b8946129c787475d904e)) (q (ReplayFast.packedGroup 6 0xa049de8e46a487020c390871f02da153492180c301a209c4146829705320a4c92893d11cfe3b947738e9f08ae11cc22d80db072a4c0c9f653d1a4a212e49218293052e0a3413880d1018615340b6812501061c8438f93eb08ae48c4239845b072a4fa49f7805b0e3e19fc2ec93ed1cc64f4475353ed80b6129495993eca7df036c06a8dbea7db016c41087bb07b20fa472f8ea3034207ec0ef53e982da020c02d93b51cf23a1c7288e8301aa00e425281fb27d14fae1498297051a09c4068805b1d123aac73393d183f64f429eec0db094a177c9cb53d183421c7c33f85d903be1eec45187cb1006084c153834ca4a3490c14c827101a2030c2a687210e3e49447728ee71dd6116c1ca93c2a4a3490c14b828d04e20344061854d02da020c390871f24a24f4422d839507424c0c9ee53e987d24eee9dd80bea7bb05b404193dd1cd63abc7898eff03f6036c25293e787d24ab29eec16d0106016c06e849b2786398c75381a103f648a29e8c05b0e3e3c947558e6701ba126c0d081fb273f4c0c9145251a4860a4c064816d24a1490e38f86852486153436186cd09664f4428b52efa46e3aaa921c71f1db61c7c9ea924304fa4f742a6816d024a020c02d871f275a3c9407180dd093602fc3c18785116a228c3cd87c91042049c9f38f25093603140658f0f07de4dac9cf8212a48715340b680830e421c7c92192ef011e12cc013845aa7bb1c7c76d8065024a1c7c977827d27aa15340b6808300b61c7c79280dd093602fc3c288a310424f749f3c6890bb23c3c9f2c49b27c7016c9f0c3ef07b94f76041854d1e4a03740b6805b093602fc3c288a310421e0c45a87c90f3601940628f0f07de4dac109939f024e4f0600883d6a6d7016c0cd801303420f649b58e66a73f0524396872b046e4e7c05480af00a212229cfc72d0e561c8c2478dcf012e326a977c54d02da020c92193cf24a34f0474352439e4a126c9df8f0e824b048c092925124860a649778eeea4874bbc77792431da9494608f81230106016c9cf925109724f74138828d05320a4c9c78e7f27123a7c06a803904764aec04c53df895e49ea9e6c02701a549469cf80830e5a1c84395871f279a023c259845708b60e541d0849301224f741388299271e494477253dd8e3e4f549e653db847202d29e6d39f0a9a3b9c14c92431d894e7e2a687210e3e1c8c18b93cd004a008401380c9019608d49cf53d9a3663b52972cf310106125c9ec8e8f04f64b929eccf31092e020c15193d7a46e3aca977c0830e3e1c8c18b8e8f011a4c6c14993cf046a39c4794819b03560a04723803b25de3b6c79852ef80b6037424b80bf0f0622d43a992ef1e354f562598684a7a33b9c14c93d0a7a70a6434253d1a3663b129e6c54d062e4f347438f0f279f1c8c046871f052608d401987210966116a9e6c3170a9a047c09180832732016c390871f094a4f0425c84af27923a249da808f08ae035401c80d308ba026c13892baa78312942a6808327321c8438f93bf011e12cc22d839527824f0c06982931d154efe02d871f0e463a24792808d26360a4c06e93bea79709c434253c9895e4f1e38f93c585261a129e1c08324a303741f79250a78309c406953bf846a0fbc73381ab050238fc9dec0bf03ee00ec9ddc7850eda01c29dccdd924623cc29dbcddf24623cea9c7ceef1dd6370c2a6938ea76b3a3c6dd8e8b0a9a48c474453b3862e04b29d8d26d1cf94ebe18b871f0e4618d465853ad9bf615346fa53aba6de39fc13f8ef4a75314042a353a788ba115a9d2c0cd05650d260f982b105b20da41a453a39c3e37bc710443d8c6a10f29b7c27d26dd4e863c288a310420e54019805b07d24dac1ec539f88b63a229ced26d1da94e6e13e83170022004c096843504314e6636186cd02ee05ec28b5397840e0fd4956c05b25594e563ae83dca7270f5c1f48f0aa6470e541d0932307ad1e2e3c58f21093e3cba9c8c781017d4e3e9188ee6a71b4dc413b8e7ea71749fc70381a124514e262528ee4a70f4e1c14182851cb54e1e73a82811de94e163908e890a9a34d29b6c5e926d94e0e39087170e3e1c8c18b8ca106a232c42a6854b0c6618bc7338d6327030b7c16d9184a45348a40ef537f819a1a123bec0990efa1ef29bec1a1062e08dc1094105820a4dee2bd9372a6cb1c843919365068632829bcc72119891f7e3b687dea6ef176434453759d2a4d1472753738d861b3428b537184fa09cc74f536f850a3a529b6c3e907b14dae2ec81eea6d30d3c9b3c369056948662549218a51b4a340f153658e4231929b1c89310094d8606682b4a5ff1c8c14592fe8f3b4a3c3ce535f8f12084c3e7c86b0f9d495638f87231c5e39e40469254a6bb4d74710534583564d129aec3171d294d6e0d5826aa6b30a1c728535781ca48aa9aac807104d4d4e044871f0e4609441185351851a1a129a7c15d1a214aee95d80be84ab013c12a934d8356072a9a5c783017d492618b80bf2492049a9a4ce79062e3a7a935c72324d54d1e046931aa68b1c7c391808d049e08ca9a1c76d0ef14d0618b8212a67f1c8c99f4e9b80ce3a6a99fc17f267b0a2c1b1533b810a084a70fce1f028b022c39087230289050e0aa8142a6730a841b8533587164caa997c72f0e561c7c391826f04da4c961438234a6371c7c39193248ff322ec3fc47cd9126) (q (ReplayFast.packedGroup 6 0x36c0fd93e71dc118ce0f18121013e1e4409293990e464694319938704f20a0c1b18e55157f0de472c46338e421c7c0478723046a00cc22c845d08b612ac0d58231046e1b0c36585f9243205b4041805b017e1e04459877525de18cc23e8abe8f233b7c77a41e3813e0494090921902da020c02d8e951ca239fc1418791234a4acc0f1479182423a547288283013e39fc7438125011e1c8438f80d10516116c1ca83a127864fa20f1c79127321c8c1b382d91b82379c8d98e7c813f04940478121243205b4041805b0e5e1c84395871f03c60344138845708b61174019801f072a0e8404f934705123a1c7418e79278600f406d93b5017e02443c0826b11661dd404e8581839e2cf204fc125011e1c8438f81e301a2116c019827101921c8c2c082870466027c9d0c0db01ba35669f792311d5d027e11b81210d861c7c39081250d9617e4047845b074200c422b854b243205b4041939900b61b3405f87810f0e22cc4498769100a4da455f84b92462027c1a882d9022a145a04fc08300b602fc3c088b30eea1c7c047872108ae117438b811f062a027c3ac8db71ab236fc2f481fb03452afe396872b0e3e1c8c24980a7275a1c7c55f536980b639d47908eb91e1607ec01e83e900e11606092808f0e421c7c0f180d108b60e5413881211d0e3a549e1858101aa4ed20f1c125011e048490c816d0106016c390871f234a078c03393471d0e4dbc05f9369232e12ac74193a108b54fd69a3936f26cf4d9c1a65369a68e3a2c90c808302da016c9b780bf0f0e224c40287851146208474a93e30bb24da43498e78a6d3019c0f982d926d1469604793990e3e1c8c06d80d501ba4ed411a802501a612ac75793531ba9078e0908341270e1b0c38f8721024a1b2c2fc808f243205b4041805b0e4602fc3c088b30eea078c2c08231046a00cc0d5845b08b212ac8d293ad823e4c1e658867319594bbe01c809ca34b117411b805b017e1e0445987750d861b2c2fc871f013e18cc0538abf958219cc55f46339baa36dc6e48db507de17a40fb92ac8b03048490c808302da0d049c3805b017e1e1445188210f0222cc3ba86c30e3e1c8409286cb0bf2023c3918e871ca217a4656811f27c63a2c9da84ab00724e9c04d41e3811e020c9cc87210e3e1c8c74a8231046a08dc01981ab08b2393c22e91a5007602746ef41258a9a048490c816d010604940f18e890b023b9c14a828b0c664fe22c0c54d03c63a240928271024248640b680832732016c18b92ef05123aac06d80bf0f0e224c4028867069a0da40cb85950b014bbe090854d03c63a2418b930683c7049413880c9018604842a6921902da020c9cc805b05224c6c1438ee71cce3aac06d80bf0f061e1c45a88930f3620140f18351069a0b6416e8369275a064408a814901c2049a0f1c1212432020c0b6812504e2016c2a682871d56036c061931b1cce07ec79782911dce358c2a58717062a4b2c0d1c0bf0f0a228c3dd922903c6068c16f868d230918ce06d92ee824b04842a68f2f0c663a2413f921902da020c02d8125017e036c75582b527070e2c76241258242153479786331d1209fc09293990e461e1445187bb27063b9c1b3836305b2490c9fb8e66a7071e1c44988051e5e09fc0b686c30d9a0c5c1a68369032e16b428653079e5e1b2c361872327e918ce090854d1e5e48640b680832706036c06a8eab26a6373a092c1210a9a48640b6808300b63c9406e863304e202fc3c38893100a4c1c74481251dce0a5414593f99cce3aac33cc1fb0cf104962a68f251e5e04941449380824b15340928f2ea7eb17e49658caca60f3c947978287270118ce2a68f2501ba0484797854b243205b4041939900b64c1c9c18e8904fe02fc3c187850f0e22d445188930f921eec402863300ce4fd477393f7a46e25229fac723062e26c406953818d263aaa319c27f27321c8c73386331dce0d9c1b182d9248518ce73381a104fe358c0b680830e2e0c5c109821906a2196c3199380a707016c38f8723011a4c6c11a8e67033606ac1418e3f03ee4b2c9145307824212da921c05b244207ec76283791d5504960b6827f27050486041805b0e421c7c09292430242023c25993cf08b63c6c74783a11e0a00f41f493071e6248c46ec80d527d609c414682971d6639c411d81a103f6084c03893f38eda1f2a9f5c4b324f54c1e041805b01ba126493d8271051a0a5c14c8eb31ce23bbc0fd816b2775048692181250106016c38f8f29024212bc9f58271051a0a5c14c82931d6639c47778e8f01b606840fd816b27e610cc98353f3895e016c38f939ea7d74f7c090d2431e52020c02d871f1e62037424b812101a209c4146829705320a4c7598e711dde3a3c0fd81a102d64e7a090c71f02421a12972c49700b60e7497253d980b64b961f783d88243490c7948f31018a3c6c1ce83ef27d63bbc0908e8f25ca4f6494153d1a4424ef43ad52e587de490c794839d092e016c38f92e527a14fc61bc8ed4a5cb3ca424b80dd0106016c41088a30f0a02fc13993d682434e64391836705b23cc406e808300b61c7c98d82351ce2066c0d58e4703ee00ec038876911661d3c00a812125c94fae9218f1b07de0e74062849701ba020c02d871f02d64944747827d017e1e14451882127a30f649dec5d90d01494602d871f0e464c6c11a8e710356) (ReplayFast.packedGroup 6 0x20c02d8e3f1b6a0e7401c8125824a0262770c285010605ac02d80bf0f0a228c4108e891ca23a1c02d929e8d1b027c34687211e5e3b8424b8ef5a33a3cea770ce95011a4c6c1a0938702d6020c02d80bf0f0a228c4108f211d474e64390839d1d460fcc1f78f411e7612b42d085929d47016c1eb4e478f0a228c3dd8e95011a4c6c73a8341270e4e6402d871f0e464dd414381f7033a08d40ee8025005e0b6416e81151bf91a3638f84b50d1a370614b86848d1b178c6af868d1acb35947878e87092e4f247894d65893e126474493c91e49357e13b82811ca91a362f184b502d6020c02d871f017e1e1445188210f761a347438d5905264dda6acc05b0e3e1c8c7318e871d4e0234149823503f6066c0ef468d8e424e6425a859300b61c7c33c839d07be0f5c2ec83f307de1a24149868b9d16168474646799d124f249df45e3896a0c5638f93508347038c090c2dd2515027e090809f03463c6c18a867906323bbc1a892a325050d467a285e304fe129c041805b03420d442f4868b24510c6633c808302d60c5c18c467981aa03749dc43199e8a09fc38f87211e36129c047805b017e1e04459877506323acc3498f31246212ac2f08dd8863319e47a28f1b094e09fc02d80bf0f0a228c41083190f0e224c402828927e90c667a28f1b094e016c73885e907b90c56090809f1e8a068c78d84a7011e020c747931b1ce20a0c2f4868d06323bbc0b583148d1b027c74781a301b646941438eb2862b023c98d8e710cf23c6c18a92ad0d1707ec75946798e423c6c1f483ef1e0a465c79843159e36023c9cc828724a24acc1f78f308347048404f8f451e52068c06d80d51d66376491b8eef085e0c52318c5f90bcf17a4655442f850e4d4a0d1c121013e3d1479481a31dde0c647478635085e178e738939d129110be04f871f06a23acc0fd8b5a86a34e64391828b27e20d8a18cd39900b61c7c391808d26360a449198e71046a0d9c1b182370506066c0d582d906d2391c0fb81dd0f6e22cc3ed82ad27ad068e090809f1e8a068c9a38315a75e3a3a0d1c121013e3d14251808302d6016c14280bf0f0622d43e48e7103463a3c31a8317034208620d1c09f1ce204847a284a3010605ac02d8285017e1e1c44988050a9e359438b83191d6607ec34681a306a246b416f82db0c6246120d1c68d010605ac14283150346179c2f19184869b17a41ef4319811a1e0c45a87530f0222cc3ba809f0106016c38f8723050e4d4c11882351bb208dc0cd803903c74bbc04c842f024b047400a409f8242049404f81e3069a0c6406a80dd27ee4e3a18cc09f024204940f1834d0f2209fc047921902da020c02d87210e3e02fc3c088b30eea0c644a48e9f0d263bac6e0938e8bc308ec6ac431982424864041816d013e04940f1834d0f2209fc02d80bf0f0a228c410939905124acc18c86790e3e1c8c6588ef50a9719cc9f14319a7320a24959808302da09fc2a583190bc219e6775926d1d99178677a83ef0cf217942f086bb0d861c5c394871f0ce61a2c67891850db21b746af8d571a4e49b42a18712995b48dc775434d82da020c18b8cad05124e8404787210e3e32b4068845b07420e54019828904fa083c90c805b0e5e1cac39180bf23661e143c388a31126208440292c906a20d34770923104d62e3c9498ea3054e3a9a949c2d900ce17640f84ea380b60f6415383e91d4532b66568723161601ac5364cad84fa019c04792192732016c05f87850f0e228c4498821100a32b48d9834d25924a4c770c7231dc23aba964c71f0e4632c490c805b0ce61a4c9f08ea6a367486413e805b017e1e1c44988050e463ae41a68ee185562c2a6e0c23b095635669d392ee995b486402d80bf0f0e224c40293668cf3016c05f8785114620849f241e3813e049409081e3195a19e406d80d501ba4e3c1458d588cf30484092809f03c632b43c8808f0e421c7c068845b07420e54138921902da020c02d80bf0f0a228c4108dc1051619e49f685e91bc93706090879100b63b9472d936d1dc132b604787210e3e034422d83a1072a09c436186cb0bf248640b6808300b61c8c18b8dc1017e035406e92db276e32b42f492c89b831b0c36585f90e3e1c8c98387851146208490c805b27263c820f1c12503c6370406d80d501ba4e3c91b8d589b83027c09081e30f2209fc38f8721024a023c90c816d01064e6402d80bf0f0a228c3dd93b50cf24f346e091b2a79b4864041816d0f2209fc02d80bf0f0a228c41093cd0bd24f929e6ce5b1bcb379472c46799dca398c33c8ea6a76b048490c808302da027c0f1879104fe016c05f878511461eec092939925664f34041816d04fe016c05f93b527854f9e772836306f23b0a9e6d1b31e254ed69da8ef4a7874e643918abf9cb62afc1b153b58f0a228c41085e927c54eb616c8366a567023c390871f1b8146ce13f939900b61c8c7358eeb034217a41b382d903c93bd691b8ee483c70484361871f024a1b2c2fc809f02da020c3918317260e078c06a80dd276d078e73a827d0d861b2c2fc921900b602fc3c38893100a078a6e0c4ab279a116a0f1c723195a0d440ed8b0a813f4e6436187230d9a027c0f193471cfe0a54319c36705ea145a0f1c121013e1e44092808f243205b404187210e3e078c31980d104e20a44143845b1dca396c74f83a10bd2)))) (q (q (ReplayFast.packedGroup 6 0x1a2e0d38e6f2701069e13c82831ca906969578e78824b04740929347276239fa092c11d013e12d43c884b1095a1b2c36185f9024a069c0d2868b085e48dc73f468b823a48dc6e141a58e5a1cac0488463091e1c8c64d4125823a1254068808327321c8c091811f0d160694092842f1cfe0d8c1bc8e7c824b047404f84b50f2212c424a8dbb024a36da345c11d013e12d43c884b1092a3a247338125850604920d2c039073a118c04d877911462084346411d813e1c8408e80dd034a46ca1cfc2dd0c6a310a1cdc4ad1e25069604f811d01aa0374345808901b618c41cf8317273201a439086cb0d861c7c391839b0b261d6418a81a5276e17e491884571cd611f42d185e91dea108c647475980ce1d621cdc09f09620e6a345c721233a37520d2c721062a46747928f3b0c6a0692318c721233a3aba1cfc721233a37542178e8a8737047406e80d501b6027c2568f0b1e4a3abc6ea842f275e3a2a0d2c6cb0d861c7c39186311cd5047604f868b04fa0c5c0d284b1023a0e7c1cd91850f8f1c7c24e8dc11e410e6e04787210e3e027c258845b07423be46b0839508ae1174216857b01061c5c7318eff0ce20c5475391b303f6068401e805b07f601c43b4876b116622d43db87c71032077c10c8213077616f432d85fd07353bfe3908f21093a46ca1cfc11d013e0694258868b0e3e129c24c839f1b821d3e04787210e3e12c422d83a1072a00c40138315233a1d3a77ac3f307d23c0a3a7c27d01064e6402d8e6b1d5e3bfc0d081fb007a0fa4038876911661d3c3db80152442038c16c81151bf10e7e3908ef5013d0476390809f2732069425885930b2a023c38f845b07420e5422b845d0d1609f40b5808300b602fc3c087851166228c3ba883f10420e7c77c803d023a398c8c38ea7234a4b6c11d809ca34b0fec2625187811e1c8438f845b004e1d6614480d2823b069404787210e3e027c258845b07424e642c9845708ba0e54345827d010605ac02d80bf0f0222cc41f8785114620841cf8ef9007a1e0c45a87530eea16540d081a3002a37cc08e85090eb23c5c20284c4873f016c34683d707e60fa478185a11dfd069604f81a5073e3c3c04f81a5073e125c8c2c72123650e7e390849f09324a8a0d2c68b034a0e7c9d78f0e873f069404f829b1e420e7c793c71f1b810e7e04f829b0d1609f4041816b0e3e398c0d08f21073e358e33f8d5d80b6176491481fb1d4d0e7e146839e834705ac04181a2873f0a6c93d8f20853712d479041a58d1609f4041816b00b602fc3c288a310421e0c45a8317013e15ec9cc87210e2e0a6c9d78d63034a164c2f2839f07ad17961f983ef1e4e1684792439f8f92020c009839f043218bc8c341a58d1609f4041816b00b602fc3c188b50f920a6c9d781a500ce1e144518821062e027c06884ad1e4a0fbc9b58213046e4e042a7c0d10565069614d86710d1609f4041816b00b602fc3c188b5105a1f243cd83170d961b0c2fc81a5034f4b2c95b41a58ce21b0c36585f9062e09f40b580830e2e1c7c391854f273618d421c82191956085c33381a1034e06942f28d5d23090a6e04f871f0536469479784b51b814696345827d010605ac02d80bf0f0a228c4108783116a1f243cd809f27321c849cd92c901a20a5c2c983d707e60fbc8d2429ba5261a2c18b87230536399c75581fb16150a6e345827d010605ac02d80bf0f0a228c4108783116a1f243cd820f0682027c38f939b0d1a3c2c928829b26060f7a964c68b04fa020c0b5805b017e1e1445188210f0622d43e4879b013e4e6c3469250a527027c38f92931e5e12d49a852938d1609f4041816b00b602fc3c288a310421e0c45a87c90f36027c9cc872127361a3478592510b260a3479d83d70b423d061f98f40a4a34e6402d87210e3e3c2c2c983d707be0fcc2ec8689234b3cec2d08f409e1712b425a8f3a8d1b016c949468b82d6027c04187210e3e1c8c346808f0962115c22d845d00660e843458e5f26364f3c11a8233050e08dc78592511e413c2e25384991e164edc9b4803d2686027272fc7211d0e12648ce8e8a8d171c84258808f0e3e116c1d0839500660d0402d87230d164c6c9e78235270e0a1c05f87810f0a22cc451876910424da4928805b07ae0f7c1f485e91cbd1a2e39084b1011e1c7c22d839500b63a1c345882111461e1405f827127d64dba346c09f0e421a348d2849d09464a8e8ce8f24a34b1a34142816b013e020c02d80bf0f0a228c41091a5268e3a24743929fa68e016c1ce929f0d174e6402d87210b260f5c1f983ef0d154a7e2568e8b25270fbc1eb51a58d1a0a140b5809f1dc204948d2809f24a33a9c39086932367467478951a5850a020c0b5805b017e1e1445187bb104239bc73392cb1d5607ec0ef801307bd39be041805b017e1e14451882127321c841ce81e31caa0d34068859307ae0fcc1f78db59cde1684735434d811a1e04459876900b61c7c3918235003a00bc0d58e250076080403883f307d239bc90a8e5e83c70e7402d80bf0f0a228c410834c824b0234041805b017e1c7c3918287268a10bc1188235046e066c0928f0f0f0622d43a9878111661dd4041805b1c76372401d81e2824b020c02d80bf0f0622d43a9878111661dd46da803b1e0a399c6db839d02493c1602d85e903ee48a26dac783116a1d4c3c088b30eea) (q (ReplayFast.packedGroup 6 0x4ef20d1c2170346396c0f2809f1e060c543c88ee5260f1c8436586c31e2f17a42fc8d349e07027c04184b509623b943c88ee70bd20e7497292b71df3207c770c8b51059068e0d18217892a126424e83151e41068e0f28217062a4e1c0d1443b811a0a1c06941a38e424e6418a808302d6016c05f87851146208414d8783116a20b43e4879b0f0222cc41f87690b26165438f8e631e42068c6f985091e2e1014262845d08763c3c6b0c08f08ad10ee04f80831ac2118c21e8dc9085e3a1a14dc05b07de18c210bc16b03ca020c02d84b509624e1c05f87851146208414d8e63042e399a14dc08302d6016c05f8783116a20b43e4878111661dd425880d1018a027c38f87231dc20fbc14d8f0f1df210ec21b863500123c0a770c08302d6016c05f8783116a20b43e4879b0f0222cc3b484b50962027c7708f0f1df2358421b4ee1810605ac02d80bf0f0a228c4108783116a1e6c04f8ee1062e4ab69e0812c9dc3020c0b5805b017e1e1445188211c8e3b842f49345255a4b940fb8e3ea5b7126c78d52c9862e3282962c7210d961b0c38f8f210bf24b1469a52af80b602fc3c088b30ed201c4003922883cb07949578ee4a56f10f421b8e7f08c610bc6e152af83ca38ea8d9c5831ce138ee04f87210e46398c65083171d0e4d1471d81f716813c0e743842f0462372411b809c9df30a04062808308ba117c2318ef91b9210bc0288e8726fa02b26b0c16b0106016c004939b00e23a1c0fb93451c750796041805b09320fbc0f28315270e3c0c777816d1ac13c0e0f28315270e0fbc24c808300b605ac6b0c0bf0f0a228c410863187ae0f741ca839d249a4b2c79741e587de1264041805b03ca3bbc72d816d0c621e449c385e9272918c60688499013e020c02d871f09663b9c1ce8631104f4ef49724631903e208445a88a3105a1e1421b80bf08c609ec6e1842f1cfd079624c84b90106016c0b581e5270e12dc05f8785114620843c188b50f361e04459883f02d603141f78499013e020c9cc805b0e421c7c1eb839500221164094845d029213142ca819283cb12cc0b580d1018a0fbc24c808300b61c7c3918125017e09f414086791ca20e74217823107ae36dc11b882708c64cc4977412580b61e0c3c288b511461e6c41083d7023b05ac04f808300220e7409683170cf1027e04f811d024a036c06e868d246e18c2092c12503ca1c848d9809e88a34b4c3c8412583ca0474092879108a248dc781445183ca04747724125823a04940f292d31dc9079604f8125023a07942288d611e4e252434652a5817e1e043c288b311461da4410806f254700241eb4d6188a20794092811d013e020c02d87211ac21e442538db5034e20844518785017e048c8ce86c30d9617e473585e9256d1a36390868c9dff1c7c9e54d6188a2049408e809f0e4249ec14c868da33a3baa228c1e5024a04742288f271dfe1e42228c3ef09320794390809f273204942c98595023a020c02d92930f22069c3468123017e3584228468d8d861b2c2fc868ca5270fbc24c805b24f609c414c82931cfe396c74f81a103f649b41eb8395073a4934773526d8e3e209443587bd2606077a0f2c09f023a07946564dc185ea0d9a516d3470e42164c36187230d9a3a2c73f85a106ce0bd428941e583ca4e640929187023a370402d8125013e1c849cc85930b2a07941f78499073a0f5c40e88b3107e1314218871f145a1d620f2c11d013e0794656c721233a32b26dac4a70e424e642c9805b1b6a0e541ce924d259617941ee524d8e421c7c8d6c08f08b536d625387212732164c02d83d707be0fcc2f48db483cb047409283150f2207942f492371cb5079602d8125013e1c849cc85930b2a047418a879107de46b422884a70d861b2c2fc808303ca4ada228c4a70e421c7c3c087851166228c41f8821098a0f5c1ee845d072a114496551ad87de047409283150f22129c390809f2732164c2ca808300b60e741eb881d104222cc451883f0f0a131421891ad03cb048c05f827105064f0a092c11d013e12d43c8812507360794781c6931d4d07969cc80d10e4604749f38125823a027c25a8791095a1b2c36181251dd6079475789491cd617e42f481fb16ad07969cc80d10e46047404f84ad024a3bac1b183791d99049608e809f096a1e440f281251dff2524762c6931d3d049604f84b5095a079408e8791024a09fc1f784b1092a020c02d871f0e4639bc31a8d61017e048c6584e6f80b63aac73392cb03f64a926b0c7851146208410bc3ef00b62afa0f2c11d013e12c40f282171dce49b476242179ac2079408e809f096a1e44092827f07de125406880cb0106016c1ce8635042e07bc0cd8219249a1f2a10bc5d925ca207c15988b5046e1f2410b4d61813e12c408e8d611b8348dc7734d61892a020c08e809f096a1e44092827f00b6048c647c0bf0f0a228c41083ef157f0e741eb41e5823a027c09284b101a24e6439181e5157e3b9c1b183791d892afe04f84b50d861b2c2fc811d0f2203449cc871f0e4618d465585e9157d079608e809f096a1e44092827f0962125406880832732016c3918123017e1e1445188210f764f0c0d085e925ca07949d68ee6824b027c25a811d024a323c9a389491cfd323e04f84b5095a049408e87910962125436586c30bf2069434581230d1b4adc2f486931ca9) (ReplayFast.packedGroup 6 0x37049414125896a069406893990d861c8c36686330966068c041805b034e4dc405f8785114620841f7805b024a2afc77341a7896606949a383ef06a106961f784b90346027c39086cb0d861c7c41385f9034e06940b5816d0f221a4c74f8e551d6612dc2f484b11a6218d473744b781a2016c72a92551e0617a40fb875a834b068c41381a701a2020c9cc805b0e4602fc0d2878511461eec25b83671dbe0b649768de4896f068c41381a7034a0fbc10781a3034e027c25b868b145a396a345c08300b602fc3c188b50f361e044598769013e046c0fd92af00e217a4002879126ba04b225bca2d1d3d069e9c381a71dbd0696395872f03461c7c06880c50e4612e441381a5046208d40d5826f0066020c02d80bf0f021e1445988a30ed220847239187096e1a2c7518f2ea30f1c8438f845908fa1a4c9b441a5834a3a52723ce5524aa3ae40ce8f04904f03441f781a32732016c38f8723096a209c05c816d1cfa39c4759836306ce07ec1b482d9191a4f447474c8d81a2031438f8723046a08c40cd823723bd209e0d18827041e3234979827b1ca93236413939901a21c8c646836705b20d8c259808300b602fc3c288a30f76391c9218e669c8f020c02d8c8e904f1c8c0688c8d096603141f781a30106016c38f8e47046a06ac8c3925104ea399c712803b040201c43b488b3103a209a928c0d10346016c72a8eab24aa0e7401d81f7247301c43b488b3103a0f5a8c3c71f01a2031439183ef27320d8c1b48e47046208dc259805b017e1e1445188210f763c0c91c921d0bb207ec9728e669e074e64068872306ce0b640628e5524aa07dc94c4e478e3e39e4728827503f64ef49574cad862e2c0a646c4b301a203141f781a30106016c38f8723191a32b411a81ab0692396c74f8e3504ea07ec01d93ba86930fbc0d1808300b6357c1a44c8d896603440d1808300b61c7c9b88c8d017d32b625983518346020c02d8e791cfe09dc1a4c125017d068e9cc81a305120d2424a8351195a49ec90c91851e3532b61a884950512127c65692b3062a1e2a656d1871e490d4624a8499092e461c787434986920d440b59237195a39f21a8d23706a2068c9a3809f1d0e38ee7728a2d8e421c8c96449fb9e4217962578f1286a30d240d18289268e020c9cc87230bca0d041b382d905ea27ec18a8edf1c8e038c9bd8351145a09fc94549fb8bca068c9cc82890e460d9c17a8349268e027c041805b13f63b7c9bd8351095a12c47458f2504fe38ea6f8cdf1017d391e2f281a327320a24391836705ea0d249a3809f0106016c6fc8de7256609fc6fa8e3b817e10f46f8cee10f0527ee36186cd1be117961a481a305124d1c04f80832732016c3908e4724f64eac05f87830f0a22d4451882d10423c0c71d89fb0632164c8c3929f0bca0e7421e92509c77020c02d81a3268e0a24723927b275638ea723c34903464d1c041805b1c8e3d049d580bf251a3bac2568eeea51b1e0c45a882d06923d040d19347013e020c9628319095a12c4785843d1e493d0625a84af1e61391e1a481a3268e027c72393ab25193c0e73f8eeb0f224acc21e8ee69c8f1c8439184af1dd64b2474549fb8f0a228c4108783116a20b43cd81a3268e027c041939900b60c648c383d7253e00449d94319813e020c7a28e8f063210f479443498692068c1448067013e4e6439089fb01a50d2691b8348887b0e7421e435186a23a3a6f8c4b50a2d20160b58ee486930d2477281a3268e0d2404f87210e463c0a1a4ce470346027c041805b07de0d240b581691cfa1e446f884b11dce0e7495b882f114620847a0434983464d1c72393ab013e020c02d80bf251a1e0c45a882d06923bbc3c884b11dce0e7495b434983464d1c72393ab0106016c05f8787112620143c288a310421e0c45a87c90f364a341448067013e4b1418b812d0022003c9ec82130bb208dc1a452c5a68e3a3c258929f8f0a228c4109347253e3a227a0cf411d794a36041805b1c7702fc3c3889310ce38ea7a0c28900ce0bbc0f985d907b9391e0d19347013e1c8439184b51cfa391c78bcee51e074b247434e7d82d605b47774e478106016c78180bf1c8e39f413e8ebc9cfb068c9a38e471cf93c0e72384b307de049475e4e47a66a068a646d3bd0c631e1445188210f0622d43cd92e527b2047477345a1a51a02fa0d1d237034507963468eee8347079404f81a3062a3b943c893071cb5068e0d181e51dd6396c04f87210d961b0c2578ee50bf2085e69a879083cb068c04f81e5092a085c18a91850e4212549cc8593013e046c38f8723094e1e2c79d808f08ae4acc8cb85a1099a0a1c77a935d1919085e10b92191e8a129c9624217892a0c520f2c1e50346085c0b5808300b60c549c380bf0f0a228c410839b1b6a46121cdc7212732164c02d8f3b1e4216847a08630842f027c39086cb0d8612b425a8f0b07363c5c73541e5813e4e64390872303ca085c65089f713f6034c18b9358842f05ac041805b03ca0c549c38217017d38ee04f8582842f027c39086cb0d8617e49628d35042d07960f293871c7605ac041805b017e1e1c4498867013e1b2c36185f92366027c3908e471a6b17a469a4e4782d6020c02d80bf042f027c39087232592391a0f2c0d102d6068c041805b096612bc7928e6b1e260e7414080bf0f0a228c41083df0e3e))) (q (ReplayFast.packedGroup 6 0x1c8c04f872116050e6e11d8b86869b069c0928eeb1e26047424a8f27024a127c2528f250e9e3cc20ead36526f1069e08e8721034e48641a681d5094e467478d41d58e4207521a6c11d2432049479d8f310693129c8c24319a48e3ae20d3c11d02563a1c2528e5f1d1d04ae24a93c6823b068c04f84b7023a04ac4a481a70e422d0214dc05b03f63232095c71f023a0a6409293990e460d9c25b812b04e60a6c76d82d9010639ac17a8df901c605a4945429b896e04ac1399399023a1c8c14c836705b20494041805b0e3e07ec91087bd10d61e2405f816d1e821a12095c4b7024a047414c927527321c8c1b382d906c60da402d871f1d16023498d9233046a39ac11b819b03f609d48ef411d813e0c6471d83190256049414d808300b612dc0d1811d268e4e3405f8783116a20b43c088b30eea027c390871f06923bac3c8843d1dce023c91884ab0bc2370a1a4c349063304749a38e87023a4d1c0928e8b1cfe04ac14d808300b612dc0d1938d017e1e1c44988670f0622d4416809f0e4246742c183188257049414d808300b612dc0d1811d268e4e3405f8783116a1f243cd871f052e0d340958eeb095e1a242ec85ef1dca4e5c779412b852e049404f80830e421c8c18b899b025a04ac0078149042608dc11d823927be37549618e42869b0a5c9a3871f1d1612bc34485d90bde3a1c9cb8e928693027c516411d823a398c25b809f042f1c840fd8b40834b023405f878111661f6c38f87230b4248a416c819b26ca08cc11b82ac823b049414d808300b604749c380bf0f0a228c3dd84b7034a085c18b8e5b0f2207ec2f492a0842f027c390872319410696361811d0d9617e404f8721034a085c72d41a5813e049408e829b0106016c9c380bf0f0e224c43387851146208425b81a51cea39441a48db523650d26068834c834b049408e829b270e0d2436186cb0bf2027c3908d35013e068c09281a50106016c05f8785114620843c188b5105a1e044598769096e1c841cd93691e8a465c9ee8f2f1e920e74207868a8693027c092811d034a1b0c36585f90536020c02d9387017e1e0c45a882d096e1c7c39180c501a212b42558349046a18c411843499d2a0c642f49384834b1b0c36585f90e4239ac69a8f3a823b049414d81a301061c7c08e85e506924dc431981a51cb518ce041805b017e1e0c45a87c90f3604942f284b70346027c3908723062e266c096812b001e05241098237047608e4319871f1ac50d26092829b023a17949e38e86853705ac3468e7c823b047414d81a326e212dc04f808300b61c8439180bf0f0622d43cd87c90692396c18b899b025a04ac0078149042608dc11d82390c6736dc9618e2486931e1445187bb095e016c38f81fb26090a6e25b8125013e1c843918e6b05363baa08ec4b7013e020c02d87210c6612bc9e48eff1cfe05ac05f83490f060f841f488b51d061e6c4169197023a19e4345c43708ba1342319c4b7024a1c7c3918e6b1d163bac140808d052608d4118816b0c63066c11b868a896f04940d1809f1d5e12dc3188ea71292395475c872f0e421b2c361872b0e3e1c8c2f485f91a62327c59d81f70c66083c31a82111d562edc918826a8c6739e414892548c6312dc1a0812503463abc33884af08a112de0d18ea703460d4404f8631268e12da1a8c12503463abc257809f0e421c8c9e38350824b068c09284950932127479087c725a63a9c24e8499092e3c8496d809f0e421c8c7318ee51e1e07ec9e78cad1cbd0a6e0fd8cac834f07ec6f241258536069c09286328d17020c02d80bf0f0a228c3dd809f03f648740ee82d926c918ce3498f208537068c0928ea6834f04949cc8723034e0a641b3829b05d63b0a14dc1a31d4e4b4c9cc872305320d9c16c808300b612d47318f1b03f609d40b682a3017e4b5c74341a7824a027c3908723034e4d1c78b41a7824a201409281a70536068c041871f0c66396c9e38275034a39fa319c08300b604940d38277017e1e0c45a879b0536068c04f871f0cfe18cc18b812d001e35747314633824a069c14d871f0cfe1764041805b017e1e1445187bb0346356214dc1a30106016c38f80d1096a39f47318ee5050207ec05f878511461eec9de8e6300b64a846ac41a783463a9a0d2c1a11ac504960d1809f0e421b2c36181a5024a252476f85f90d2634d472a41258346069404f8125268e12dc34581a5024a4d1c04f81a3034d04960d181a5024a020c02d9387053602fc0b58ec50f210a6e3c288a310420a6a318c6c30d9617e43908e551a6a3ae20d2c1250e3e4f4c0d181251e4e06940b59292834b0fbc0d1808300b606949b880bf0f021e0c3c288b3116a228c3b4879b0f9220843188633062e396c0fd92a300e118c6041805b03464dc405f8785114620843c188b50f36083c04f9349255906960d181a50c62357c13a8e5a8c63069409283ef0106016c38f80bf06924f3c14993770c610d26041871f1ca207ec98192ae834b068c74f8e79279e0d22092c1a3013e06949a38125129212dc413868b82d61a2a413c09f034606949a381251292069e25b93ab07de020c02d80bf0f021e0c45988b50ed21e6c3e481a70c660c5c345c6930f2118ce04f808300b604b4002800f00e20a9410944b78e421c8c1a8d3491941069e73c86931d2904960d280d127321c8c25a81251cfa) (q (ReplayFast.packedGroup 6 0x4e64391829506ce0bac04f8e0c834f002c36786c3034e0b7c90f8319267e4bfc1bc82fe85bf036c005809f2651069e00581a704e20b7c90f92cc85bf1c8c005939904e20d8c04f8e0104ea4c2c70441a7828a069a16dd21f259a002a0d3c14300160d0404f8e091c2e38040d38495094611420d3c1fb013e385c043800b2732016c39180bf05461e1425b8e0711460a643dd92c706cd050e005809f27321b3c361872305160d8c1b38379262a0bfa005c09f27321c84391800b0285048625a8f268017048404f93990e42069c005934705be079416d82170962164c21e921f1c1238842d3928685b71c7c390808f013e4e6436187230d9a0b6c2a58e1285b71c7c390808f27321b0c39186cd0c620b6c04f805b0bc118c604f805b243e1786704927f1c42036c25380bf0f0a228c41085e1264649322f0c09f1c423824255928683cb12cc793400b834e048404f805b001602c405d82170962493421e83950742487c2848e111c12384c7008ef5007a07ec91c400b8e42069c047809f27321c8c0f28121034e1c7c390808f27321b0c39186cd0016152e90f82db828e00c422d84b10a2d002e6af81e3013e016c7108e091c0248d425380db03f60b6c92683a11c220fa4957875b0016077a16dc09f095612c42f08e1883c71c7c04f939900b612cc9e7924d00620e849098e111c12384c7008e07007a0fa406d81fb00e21da445987b72609069e16d81a703c64d1c0a284b689b718cc6fe44579d5639e431a8eb883c704840d39387028a1e2c04f87211c42382470b8e0103c64c4410b41e3810e027c70480db03c5069e16d8145034d10f604f93990e421b0c36682170d16164a18cd39924ca4fba0d3c1a7013e385c793839d093e048404f8e0904ee4e643908e0103f649ec1498e0703420c642c9843d0b46386a21ec05b07e60d4693683d68633027c70081fb24f60a4c70381a1093e021c13b80db00b61c7c10b939e85bf4dc49c68e78834f048425a8631013e12d410b84af06a2125402d8e091c2e38647098277010e323a090c09f27321c8439181210287383c0458142824304849cc8319034e4d1c144843d096e023c3ac41a7834e0b6e0a28678834f04849c38319013e4e6402d87210e3e1c8c0d3808f08ae116c22e803300620e541d092131c2238847009235007a0fa425383df103a207c41288b3116a21ac40b87530f7a0eec1dc9325013e387c32b85b91ab6016c38b927f1c0e068495092ed002a07fc0fb82df05b6136c43b41a786321c849cc81a70b2604849c386c30d9a152c90f868b8b46144a2a5c78b013e016c7108e011c2e12dc2f4839d268a0f7c6ff8825033a07dc43587bd03bd069e36181210d9617e49c38319013e4e6402d87210e3e085c0d3808f08b600c41ca83a124263844710923507d2129c1ec8a231042228c3c280bf01aa0d449188dae834f1b0c09083190d9a069c36186cb0bf2027c9cc8e211c0212dc2f4808d050e2884069443d8e421c8c21e44b7813e4e8a18cc319096e03440658121268e152c90f87210e4603149cc8147005e1b3c361932105fa03448d3454b813e387c9cc8e191c424acc6f744b7813e0c642a580d1018a387c9cc87210e3e1c8c25b89fb1c26051c01782351d0e18d478792b31e25152e06880c5013e387c9cc87210e3e1c8c2568f0b0962386479281470c6a00bc11a8e8a896f1b0c18c80d1013e4e64366854b256612da2a5c09f042e04849c380c527321c843918143092a0344062809f1c3e1c7c3918e211c02385c6f78087268a10bc11a8dff1b5e066c06a8f048633152c18c4679813e384a2a5c0c502424e6439087230286152a319c6351bcd18c690f93728bcb3a542f48e508a97037424a809f1c3e016c71082850bca4d1c93f8def0962085c05f8785114620842a545e5813e388414283ef01ba125470f8e010bd217946f784b10bc1179604f805b268a10bc6ff8daf03ee4a022f0c09f1c4238042f486c30d9617e414280dd092a016c10b8a23017e1e14451882127c50486090809f028a383a090c71f051a1a141a4809f0d861b3425a8319024212de0d38e188633027c06293990e421c8c0f2c1431c25048604f84b509661b0c36681211c2e069e90f8516824303149cc87210e46050c0909347013e12d410b849506920d441468e0704fa0792090c09f096a085c2598495018a0d241a8828d27321c8439181a71cce0c6470b8281010a04820d3c09f096a085c24a80c5051a4e64390871f0e46069c0a3802f046a12dc13e85a18502394225bc39d010e0fbc1a4835100b6493a0d3c09f096a085c24a834906a20a3438f8e010502069a21ec08b028e008c0694351813e4e6406a80dd1baa499470c4121a43e051c6fa80e102410d369298768869312bc18a4319813e4e64390871f0e46385c744929b028d085e0b781731bf6487c70e41e58e3e069e9de81a380b6021c3ae92e4824b396c3c887210d961b0c38f85f91dca17a4698411d913e20544098370813f027c08e8721152201ac5a0411d813e068c08e8125034e3b7c4a48319042e4b9a0d3c125023a12549694125813e1c8439181a7259204740f29219024a1e441a48eee83cb04740f282970e3e46e20f2c11d024a0d349c481e4869b0d34390919d087a1c8c390809f034e0c5c1a88e7103f62c0a21ec11d06a24b640fd81a7062e) (ReplayFast.packedGroup 6 0xb7c18a81230536078a1a4c045238a1c848ce86c30d9a14320f1c721233a002c0f18da282470c5c03d8d5f02d6020c39787210e561c7c391826b0632048c11d80d7170e24a45c5854d086639c405f81a126bd0c6600587210e46467c1cd8d6a862b0c5c390919d00161cbc39587231b023acc2a692fb04ce38bc5c3823d243636fa16fc00b253a35f205bc787017d01d603d80b700ea394418b829b1caa3944735872f0e5a1cac391826b091e36dc231823b170901d603d80b7042e0a6c25a87210b26168c2ca805f1abe1cbc396872b0e3e1c8c135848f05be0c5c03a8eaf1baa08ec5c58b8705b710c45c2407580be05ac041849700ea36fc6eb80df017e1e1445182db1b9101d624b831700be018c0b580830e46036423180bf170a1e0411d823d116638bc41f8049098a0f8403a42df9abe05ac0418e791b763a2c74680d7092e02fc3c28e8711460b6e1ce83eb2495085e10b829b808a46f210bc72f0e5a1c84395872304d6123c10b831702460a6c7578f31047615345c341238e5e1cac13587210e4636fc6ec854d02462e1a14dc7210e46118c5c28c950476153475942178e5e1cac13587211cf236ec7478e8b0a9a118c5d08123a5f62cf205bcd5f02d6020c0058d7b1b3635f46c0805f01be125c18b81a1017e1e0c45a87c9042608dc11d921b1ad501ee03d817b26e605dc03dc0b7001601ec6b940b7816e002c6c5807b80f61c8c38f808d050e085c11a40b7810605ac05b878b254e1c8c03d871f011a0a1c11a8025046208dc21793450536048c151c4ad01a50a6e05b872300f61c7c0468287046a085c36186cb0bf2002c3908d7b1b56364c8cf8d34816f1c8c03d871f011a0a1c11a800b016e085c6b940b780f61c8c38f808d050e08d400580b7042e362a05bc083016e0d2438f807b011a0a1c3918231046e08d42179345041e4a9c6b28123842e002c0918d96842f0094092c01d00e5048e0058d7b1b3635dc6b58281007e118c06c80bba576027203dc6cb0d861c7c391807b016e4e8c0b58ee71cb639fc3c886350bf23b9409285e9024632aa05bc0b71c1e178c10b40b78bc639f203dc00b00f64a746c5407b8d8602ec36585f905364e8c36780b706061c8c18b807b1cce37d479792cb05ba310203dc29b01764e8c18b86cf0d8602dc1819373054601ec25682da80f7018c39086c30d9a164c289853900f50b6e18b82a30e421c8c16f82db18790b7e36186cb0bf21c7c39182df1cea18d49848e590716321a16fc71f0e460b746f98dfd09b6179a16dc0cb0d861b2c2fc872d0e561c7c3918c43188218d42188e751e4230ec2ef848f09123d2402291a88547002c38f87231af635bc1cf8daa853702ec36786c3016e0c0c73f8e511bce0b7436586c31d0e17e42f28c78817702dc36186cd0bc6145a05bc0bb016e4e8c0a181e580ca4a5a0a1c00b0d961b0c38f87231af6362c6cb8dab062e18d42fc85e71b2502de18a806500161b3c36186cd096a02dc6b9850d02860e2c17d8e29022902de25a800b0d861b340f280b71b4614340a1838b1da9079600586c30d9a365c28693830287065c29c92b4816f4a9c24a80bb00ca02dc93f81e5116a1e0c40f8865017e4a5c2a692a7092a0d240058d9b1b260e740a1857c83cb153424a834900ca20b40f181e51dd63b941ce843708c648bc6e141e58a9a28b20f1c54d00161c8439192c91b15050e26183d68177019405b927f00161c846be8e891ca2017c05d8e950946051c05f81431c0e069e0d38e8e828f3a2474a84a31ca2017c3c288a31042051a0a1d19d02863a2a0d3c6cb0d863a1c2fc85e52709051e743839d0bca0f7a03ec04b00f902ee03283151d120d2474584971ca2017c0058d7d016e49fc25a80bb017e050e06c922f1b7502ee7448e87073a381c747854d092e002c6be927f0f0622d4416843708be3a0c0258072816f02dc13e827b1cb502de2d08e7e813f0a3415a400b801648dc05b809f03ca002a05bc00b013e4e649a380b7087a499492c80bb016a4c7c59e40bb813e002c21e8949273202dc045829500ce1c8c1b380d3096a0bd40d38deb02e23aca05bc00b013e4e64391829506ce0bd49a381a7250a048425b409f80164e64390871f0e4602dc047809f243e051c018845b01a24b3204fc0b7011e050c0d380b10172002c04f93990e421c7c3918e011c1202ec703829106c60d9c11a836905b200cc14d845a8177050c04f8e091c0207ec05b8e13034e02ec05880b90016387c02d86cb0d86078c76f85f9246a49c456b92a124b21d6c91883ef1c31078e005871f05324f5205bc00b27321c8438f8723016e022c0a3802f25221c8439180b701164e640a3801b005e050c005809f1c3e078c22b926524b2160405a41e38016487c14c92cc816f050c0d380b10172002c04f939900b61c7c3918e011c1207ec05b808d24660a4411a823706c60d9c0cd9268816f07ec04f8e17034e002c9cc871f0e4612dc703829906ce0b6405b87bd0d0a1a0443584af0bb2209470c92e51c25069e00581a70546078c21e81e583ca2522151c2df0015078e0d3808f27321c8438f872303c6051c018845b01a20b6a0f1c1a70286002c04f805b0d961b0c7008e131c1207ec13a81e31dbe17e425385e92716244c15142df85be48dc18c41a780164b540d3443da46e002a0d3c00b034e))))) (q (q (q (ReplayFast.packedGroup 6 0x226c4464799913622123c8c89b10711e2e44d887c8d6f231435b4789918a221a3c3c8c511051e1640388448f07201c40d478190d61ed23bec89310cd1d7644988568e2722d43894759916a20623abc8b50f611c9e46187268ea72304393475191721c9a3a7c8bf0e4d1c5645e87268d6f228435b40158eae0052389c75300291c4636f93008e1f1bbc907468d811a47c233cc08d23e5194637091be8c9f014c8f24453811e114a056c089015907b603381ec88ab023c22a4459811e1162325c71f0c9507c603381f083df019c0f741f380ce07ca11ac08d046908b6046822c845f02341174231811a08c2326c08d230508ce046823286571c8c19546498dc21c3a2b0c7210ac118ce38f864e8ac71c842b145658e4215922afc7210abd045603281148157022405540a9811202a2057c089015d141637185048c631c7c32645e78e3e19422f2c71f0c91178e37087108bc31b8438a45a18dc21c4a198c72306610cb6391832c86531c8c1944581811645d20a0c08b028104fe045813e8aff10b40f14121811a04822bec04b2375152e0058daa89b7002c6cf44c38016366a25bc00b1b2d128e0058d9288b7002c6c7445780163602228c00b1af910f60058d7a8867002c6bb442f801635aa1efc00b1ae50e7e0058da68737171401a43518fd20d2644d87d48633019491e431580ca485a10cc53d238d04b6041812c842f05ec2d18192825b04b410b821885b7164c2738564842f1f343cf42138e6a1d0c1c941e3a46e01ca0eac8071061069e4598798834b09d406b922104761df20a2c08101ae090c01f809880e70514039414780620f4a0a1c08b03020a8a090c71f0e464c9203dc00b1b0d01d60e1918080e701d40908e171c26018424f807b1c12383c706800b1ae64d1c703827d24fe019c97d80731bfe006c01b8045009608e40928daf1c22378406b846502de02ea090c12100ea002c0a18d8a8243048403a814380ce4a5a092c06702ee0bbc08a4121824a0c5c03d8075268e002c39787210e561c8c6c081a5028604845818c8305422e1c6c382670352051a090c00b0242467a0a1c0750e5e1ca41c98147003a050a0d2c00b1b021c846d581a50629050e9a381430112002c6c080670e5e1c843958723052e051c0d48d7704ce08e40548b870312470c8cf4147852e019c36186cd03da0bbc97b4143801636046cb872f0e5a1c84395871f0e4609ac6b58319047646745c58b87091e0b6a092c075268e019c00592971af901ee03a934700ce1cbc3958143024a01ec14482b282870a2409182b4825705dc069412580ce0124039412380160e2c6c340bf817e0d243c3407ba45e09b203ac07500f63804704800b1ae61cbc39592fb028e37fc703826703ea08e456e407580f601d47738e9f024a1e4409186930d19049672d8e9f0016362c390812302f612d434685930b463bb409292fb1c69049625a849704ea017c0ce81f51dca0e741f583508247396c777854d1d3e002c6c592fb1c6a07d40a38e9f1c6a1cbc390872b1cfe099c11c8ad080ef018c024807680eb01ec3908075024646740928eab0ea23cba092c07b00ea1c84091919d0286049409541a5a33a0692095c07b00ea048c0958721233a050c94e81a48287357c0b580831d7239d479d805f092e037c05f8783116a1f240a1800b028e36aa0a1c0831d2a4d740d08213046e08ec90d8dde824b050c0d28063245e4bec031808d0e5e1cac38f8723024906960059288824701ec00581231b2e051c00581e28247069403a807b0016069c10b812303aa368c0a3c063011a1c7c39192fb028e01ca0eac4a31abe05ac39086cf0d8615340ea89f7060605dc94b808324ce1c844fa92e9017e065c3c385950693224c433857e862b002c6be919f1459085e0a18314834f357c0b5800b0d9e1b0c6d58eb91cea3d1402f92190a9a075497d82d90606393c0bb819d03ea065c0ee85950f7a21ac434857c834b01d403d8d5f02d6020c0058369034a365c7338eab1e52018c97d805f243238fc0fa8349245e373a0d2c07b00ea002c3908123034e085c6bd8e7100c615344fa922f0349085e0d3814300be069414d800b233e1c845a0825525bd06962518143011a357c0b580830e5e1cac38f8723034a032410b92fb024b09bc09282328693090c06b921c842f002c8cf8da325d202fc3c3889310ce160a0d3c14306d2357c0b58083001636ac7a2806325f648640d3922f1bbd069e72780d704860e6a0a1c08d00161c7c3918d8125f6050c0a3c01d008a4cbc1194143801646f46c0412380f6002c18a81431af6394410b83490245050e03d8075062a0e7c251814700ea01ec0d381430692085a0a3c05f00f60c5403a8d5f02d6020c0918dbb01ae051c05f439f80161cbc390872b0e4636ac74a935d1e8a4bec2a682671c9e08e45c343158016360473c8315042d0e6e73a8e4f00be07d490e41a5811a1cbc395871f0e46495c118412b8e3e1c8c22b9349196101d6095871f00ea0a4c912412b80f61c7c03a808d05261c8c11a8025003a357c0b580830256034c25784b5254e0e6c039872305261c7c04682350356002c6bd919f24fa4b7c9de81a48737002c0398d8080eb1c7c03a82df819e4dfa03ac07b001601d40f1cd971d120c5c14d8e891d561cbc395872304d6373c11d8b8e80eb01ec3908075233a) (ReplayFast.packedGroup 6 0x1d9445851b38cca261a8d5c4d5091d46a615e9202a34b023c045919f89ce15923f7c6e905820d0c3f751878052030408a51858dde16828c1c4d91c13382438a51759c8e13ca8b7c71b0ea13d1636c86fb114e3d0643c87510d56174279dc8b10df93cc614781b103dd3cbe1448f2696372ccc59283b3163506de0db81b90dad3ca636b81b923b93c9e0d481ee9e4b0e2c1584f218bd20f7278dc20721493c5e0fb819d038d3c4e0bc80d29e1f05ec0694f0b850e0aca782c65d1cf13c0e8bf86fc9dff01942874ef58b721752779ceb301a6022c8ee4eefa61e45ca776c2a723293bae34e8761115935ae6b583d69dcf1d1c377853b1dcb0c1c2d04d7789320fbc6bb83dc9dbf00e4231809a9db7153421b4ec584763b1276ac05301fd3b1604c932d26753b0e0b480e3024d3ae63db87529d67023414880d29d5f19a43254eab85160d92753c05703a13a8e02b80349d3f170437a86d69d2b09cc0cf823904293a4e25385db07b111c604b84711d1b1eac0a84e8b8a6614e41e640ad84be02b2743d1f710193a0e0b087449cff0d4c16383289cf316dc2e84e758e921d12738c56f0a0939be073813e81fb040c00d80fc9cd71e9c4364e6789c21fd2731c29106c9397e27085049cb713042ce4e558c4a19221eac5cf0fda222a1e5c3cb003e0f52728c74f0ec21a82727c2bb0f8a0b4a723c7b10ea5390e32b8dae9c7f1acc2e74e3b909221e42e786b109e538d60408085049138be32f8da69c531bdc28b4e258dee0bf270fc74f0f3618ea70ec4471a611fee3fd91f72625386e111832e9c3315ec2b04e118ad6111c2af4e0f8ada04dc2b04e0d8106021c6cd84d910ba382642584f490df21b44378849115213d435392009bff12fc32f846c9bfb13842af4dfb826e37e627385609beb0cd43a24df38a6616ca6f7d32706d937ae0c580d284930a9c1244de586921ff26f0c83d0f7a092a6efc79b0e9d3766111864a9baf1ea43d788a91bab1c9c35192009b9322dc15e92e3063d370e98786fa9b8321646cd4dbf84460ca26dbc2bd063d36d60d5822e9b4f021c0408da69b5f021c0428d9e9b574c3c9004da7897e11b26d1c0830102053a6cfc5b90c75366e26c85568f571e443d54d978112034a6c9c56b0ac9363e02880aa9b171ddc40f4d8781ba035406d8ff29b03081c6bec39d07ea35ee1ec8d77869a01c26b9c17b054535be2df85e49ad70d340374d65808a02aa6b1c0ed0629357e2c784e70abd357633684909ab715642c04d598b7e1a1269ac04b235534c627385670b0a157a656c0e702ea055409f485784f6068442b4c9f81b20104233809c992b04fc92280f30abd310e0bd8c42991f05dc1bf819684bb30f490d815d009a097c12e819902061b8c8d04c8d82f2065a20dc41b25a1320e01d80708737171c1cd4c43851a034a620c5c90dad30f690d815d009a097c05581030aea1b8c5d04c3b8aee1d125dbc08504fa49225d0c39107121d125c3c4df0a092e1601780f8870b0e143a24b3d80720fec2338b0380de2afe9a1809a945b061408a49fb8cd218ca461c36306ca0cdc461412b80ca04aa4fac0cd032124a62d3819492270a2c1bf82b4918b15d43a248c3858e4772460c28b056922fe1ab80d29157061c45548bd8d0e1a1445dc5bf0c6522e629a84df0fe922d61cb83d6916712d444242f785ee0bc436b48ab8532470a451c5bf0be92286233809a913f14041e8448585a61f94405836a84c71c34315426184c609843a2416582ca1214055437d86fa0c4244dc37d0e89224e97188b6911b00cc1e7486b8cd221aa443c14901f1221614c8686910714041ea487d82f20dec933487b872e0f6243bc37b060d21d6335826690e7060c18c426982d2038c085426584d21d04132486b839606bc31948698cba1d42433c6690e8921968e785d490c319ac135485781324cb410a4855a7e601c2427c7270f920db2422c3a507461b5a41dc29906c920e63c6810a906b1edc2cc483184ea07d43eec0d7007e090c3ee482d8f5a1d4a415c23723f90c0637b82fa85f30be43648300904f038c08747dd81021f720d2c081034902ee04080ba8347127c0d1475b80c21d6a412c0852681208606e91a4903b1b848ed481b8bf6478a40cc05323c1205639191e690270204977480784f64b02402c00b233d100e202840280e3016c038406f80b601ba31dc7190c7518e638c86388c6f1c6431b45558e3615522a8c71b0aa1174e36d85d28bab1b6c2ea41278106049a0eec05f03b90276040809c842b021410a4129810604a21edc06107b50f6603083d88133020404c4439810e10e21ebc06107ad0f7603083dc83c3017c0f041df80be077a087c05d021d043602e810c886f021c21b409b8102026a400c4bf22dd0b5636f82d485af1b7c16b44f98dba13e227bc6dd09ed13d636e84f485a71b7c16946fd8db21bf22abc71b0aad154e38d8552863f1c7418f431d8e3a0c72380c6d90e0113ce36e84f28baf1b6c2eb45cf8db6173a2e8c6db0ba1086637082188fdb22ac43d475191761d423edc8bb10691e9e45d87a6802b228c00a47d9914621523d9c8a30f651f5645993908f9b22cc41547c9902a204a3e3c81510011f1640a87ec8f7b20543ec47bb902a1f123d7c8150f5d1ede43a88728f6b21d443047b190ea213a3d6c87510751e7e43a87ac8f37)) (q (ReplayFast.packedGroup 6 0x1a8249dc447092124b637b850c923f47dc3f68e3f05a9246e39a87330882123a400c82d1001245619e866d014e09aa0a3c01b028d22ee047808d1175243e36f9028920b3df484c83e92135233e0e588cf120a1bbc46749058e9221ac2d0853d0c49233e31188ce91cb422c84e8635214d233e46780290672072c0478089011a241447289150cd618cc487826b04da18c42da865d053a06f4338869d112e174248ac915018a030c48d86830ce644ca472c989119e00a419c81cb018a030c047808d11ca433489186fd114e21e448f8683143618d4899491f811e0224046866b0c66282c13685b50cba06f42e848e5919e030c01581ed00520ce40e580c511ea2394341891f0cba261a472c0c3005607b447a88e52265247e4728089011a19ac4c3826b04da0a740de869d1e0a225e3f6889691cb023c04686710ce623944c54905919e030c01581ed0396287c4c6891f11eb076c85248e58cd618c2467c1cb0bf6233c472886b11ea287c303891e91cb233c47288f58c32180c48a48e5919e2394377891e91cb17ec30d8607143e270c471c7490431233e46786ed11be232a467c8cf11bf182c30c890e919f072c2fd886b1197247c3078a12918f1b7c16248938dda21ae3a485e2858b1c540e7d1f705a504b63a886ad09e900a601481cf1356072c4b886e9230e0b141a092190dd21b644969049011a022c45388a50fce1d4438d86af0e3239ec6f68e0b05c209ec0d0816901c604b2162c029039625c44969187018600ac48282a503da0acc11fd019211a0b7486841cf805225c40e58749047e0b1437785e310d6268c4d0892d0186006401589050566073c15281c103b6412a435c99d125a031406180190056187c4828993056613544d081cf054a07042609066858b1d240e580928053072c162874b012600a451942c580520b1451946778382175a162c0c1058a064a21ac08f011a18c406280c3011e023445e42c586761d240e580c301820d9c1598392858714f48c24241811e022c2b68562847f030c01581ec812b3ae42cd40938a764612014c1cb230e023c46f823f119600a44728983048234c44bd91b30db21c7408f84d90e4e22dc3d788590f12366c2a9809312ea025c0a740938942047c8d988c7011201fc046808b0ae224dc4c58211086a3f7c8028893012602540b886b3058a0b0c31c87130cee4d2a120d20f12fe047c04780890032023404590311fc2084404b823d131625d4435902c8053461c0e588df047e232c01488cf0482198490789610db21c748d448d38f8a4c4a120c6d901860224046802b0116047c160871d20623f8480382410e4e1f1c18e82dd03da40ba467c8e311a61b6438e87270f8a233c47a4029847e461c4658029003203ea49bc08f011200b400c86692491232e0c788cb130523b63d884f291971ba40c7896326261f1445891de847f237c49d8951119608fa467c1c50e21232e36c871d119e232c8c988a70ea2234e33288f4919f165436c871d11a61c9c3a887c5114e464c98988ce91a715dc062808f0112194c33389530922491c247423f92a208fc2ca871d11a6147447648d391a619944ee48ed8db21c740478089126e1edc2ce84b922e6229c3a886530cce254c122c579091d08fe0e589510dd21b6438e8089011a23b428e88e32402229c3f287510e22091411f8fec927705242ca91f0926f1b6438e88af0ea645cc8d948df924e24ec49381cb230e483c49f808f0112022c466894311be047c7f0903b200e137c8f885331ce240fc296811712663d943fa8411126e118c81e49438db2063c4a19193124a229c3f293129277249446682c10db224ec29282d50fd61f143d888b109ea464c26c8f3aa493124424784cd07a1491e1e184d4a48b0b54921c7c5116248028e3c0890032023401591c6a47b022404691bb04c948e629f8504a46f174491ac78b0fd1477e90086fd0a32182c30188d5141614948ef89dca433259448251f385760b528efc4df209f1bcc28950498cca26824a8c71d0db246cc8d4895093131ba43738988a053473438841cb83960c324e8c6d913a13dbe2dc85d093b3030c060808f06ce01ca4e8d30f12cb186437e48d38db2234c4bd89d9261e464a4a9c66513a1072e8c380c3003200ac3a491bd03da47cc19d838b06f648648148953120641240e589251ede07044b24f6f811a3dba814c08f06760dec03987490dc248bc2bb920f20521d12824c019005607448ef50298ca60aec36f82d50f8a47dc91a871b0e4d402e21886369edf40a48058317209e3dbc0fd9062a017416c80582dd209148d632986df13361c7438a52318c1e1742917c029003203fa914c2d52056489628f922189b213d290cc029003225c44a886df057a0b543e280ff0e3a023c03986e10aee1d143298726a42f137c3778512a41f023c045856923c134c6698897ea3e700a400c80f8a3e303040c951e7886218ea8f2c4f523c70b54815c7c510a140a6044808d01163f74814823b205547862708564a3bf0224046838b04c9476e15a82649c071d3c3b0869a91271c74046808b063e380c44951c783a209b244cc8990e9d47163a791c38f16173a8dfc0c3056935f624f8d7ca377006401581d08d3f1d3c3b0869ea3731c743a84f3b811e24fc6988942941f197432a8a0e85c71ba417147658f8a3cea171c2e32402) (q (ReplayFast.packedGroup 6 0x452c1f0910722b644ec20382632281133e456870088ff4a2c23f83ef07d2002c1c683e1099e4a5c0638fed200241e49599155032e0e3c8c944cf87c24a0a23fc47f0af648541f783e9071a452c1f08065099e442c386928b0a8e13ec28b86f30e1a4a32945d2912295133e06584cea42b0fd41f783e9071a452c1f080cb228e133e94884ce871b452c011801724290e161c68384a513452c386928aa49f06740ee520b8da21b1428b518b866e05028b0c7c505ad456e1f0914b22b316b47f65155818e05840c9514b88fe15ec77f51498dfa0ff690582d487e30fc41fe8fbea27f0fbc89350f3880a44524f0c9e1227a10248a049e187fe10048ad45a587d20fd41f9914a8b3f0fcc1f783f522c511fe1f089e125264a2423f83ef07d20fcc2d292af2292167c8a245a593c24a4c944847f25661692875c665038a439e16b90b3a46a175a2d2c3e107d20fcc87585a52166439a875d2a11e0142ce1f983e900160f843a290b30b4e4522873c3f307ea0fa41f783e122c6493c8a2447fa5264a2423f928107c2462a85ac27b257942ce065929a88ff4a244f092930b4e11fa483c2a7120d11fe2d2800b07c2032c8ac8f1907fe101489f915508fe4acc94f45a581921d2c85990b521ce169415a90eaa1cf40c4873840521d142d63a580c907de0fcc87985a5206243ba859d0b307de0fcc2d485b122c142ce03392ad216a169485952ad83f62482944d29307c2018c956881b2512462c7e5528980c6206c1f0928923163f5a944c06310360f841f58fd323174a248c552b38046005c0af80f8a55f009c00b85030ae20f32956c9e12526169c77f52a79f960f947e252a389be39c2927d24f25134a248f88620a543009c00b86e307a111fe013801708fe140c1e6529f8e8a4a6e24084d0a5334f6c22852978046005c2bfc6e301fd12de2bf84b6a5274a444f05243a4864c4a948c53323154a361f08628a5170f8431552878aea2e1a923c6a905a927864f08a06a167019c859924721614a069408405080e456a940d1530812455a93fc6f30bf21b4428950038716065a4f0c595200613041f080cb00c6278426a8fc6a4e30f9c7e051b38b72195c2e849e1a0060f8406584d513c13e2636886c50a2528768d98f8893c3130486980cb0192019c0318f8324e23f4429389e1143a17a43438fd4a4e3018c26083e121a64ea47e083e70c563f4a871c55b0b25400e26083e124e249fc940900307d2434c9d49286a003031c03390ab1af6064c1c5815d06d20524871883120014a1e06580c9018e019c26a90ab234e35ec0c9815d03ee438c1b48149250e4002801c0cb0192031c03384d5216207dc8d38d7b0326057487383690292400c943c2750fb94a061f084c1004a4a041f492730196135483d5281a4fe0f8486993a90982032c80284d520f149fe94085fb09824a1c1f9927f250e0fcc26083e121a6032c033802509aa42ec939907f03ee2472943d0d3250e149c517528789820f8494349e18a4e146c4f092898de6477a943c0cb25154a0626083e101964a04943840908024a24945c4d522a54a2686980cb2752135489d528787c2032c26a9156a50313041f080cb07d20fd494084d5228d4a061f983f509820f8486980cb275213548b145f78fca0b5a2f9c5f70d8a17ca93fd1ed0e0149c6260927f09820f84065928109820f8406583f324e14a161f9911aa5073fb493e528189aa449a93fc3e121a6032c2a3850109aa49f688a927b87d2442a938c4d5222949b622385e4a4d319b40538492a4cf0e7421b524182d24902932d2551f551d7e3af93129af7031c0cb40078026001c6bd525787761d643b546778cca19da92ac3ef07f6441a928c76924a60f5a6c5cd8b0135493e013801707a1492e378830510d5178e37785e2890b0aec242524985560dc2923c06700c60fac2028f80a477019c0318f8320a2080484752199e0a227691a82d2906b20d444e51f18dde477a804c06700ca018c7b381172011477e03284df0a2543ce15a90f29ab317d46ac85f6a1a7434c77f80cb018e01942c986ef09ce144a8c2c74923094766377886aa327464c3a251b383ea3e8a8c9c017004a19b40e9518b8046005c07f50d38046005c824c53701fd40c606482b4a05b15b43a25029a0564c4a80cc1fb03ee4182803c1fb21a5401600b802503a13fb606584d49fc31dbc41183ef07ae00240374f3b8c8a191c2f8410da47604323adc75b03bd3b1611a822f058e39fe19a832a9cf70e5c1f283d69c7f067414181de9c1703fc07c8ded8aee141205ec3d9017a077a022c04523a9287e06781968f9f11f43d0c3a108a5156613c80d72561049e2ac9210801f1d8c0f64005862e08ec3d08127000a003c50f47a18f4249dc3e7877b104a001c04c4d31866e462a50fc2731d89209e0b48826943713a41d486d69417007407c49dd80aa0f3c1e985010851270e0ad8e6e935715ac21f8d5e934714e42d98eff22ed26863a7879b0c6d26763cd885e93271e243f1498d866639fa4c5c8a710f2173a4c4c72306661d124c3c4df13071bdc36b497f8e9647624bdc6f11ca925d62a187f492e31acc16949638b72173a4b0c6a70d5247924a9c9530f16174435286b30dfa482c16949538fd222b416986a90df925460bc8eb2928719740e182d30fd21fac3c587b10ba21ac427a493f912a) (ReplayFast.packedGroup 6 0x246629b91f081271d1c049490b8302356a0b2c04d02c91a36321868c8c9b0a3c32648ff8e46276247bc6b10aad23ce09b8562907b04dc2b086d523b920de29a8b86905b020c0428db68fa312d414980d28f571eac7b881fb20c91eae0fa81f71f3915562f485f9144511b68fc82d4829f25b43e8814f12da23fc32980870102021433585550e3611b449e89ef106e07141db824b105a11ba236c96d029e1554236871d0cd623fc22e80870102156c3d580af1b9920de33586530102021449e89ef13ae07146f08836905b1ef441e455592da1b7c329882d12da053c2aa89bd11fe194c6d38935031e25b40a780fd106f021c040865311fe11bc1d689bd1b4e24d43358083010a14cc738817b2436138494d8fe30c823f7a2aac6530aaa1f4433580830102267c3eb879f02a223ea3e8c9bd145515564de857b11fe1b7c3298083010e02043e8866b128220dc3a788b70f2221646d3846f0aaa24d41d683b713e2270495289de906f19ac0418081010a1c6c38e89f1134a04dc70282571b591f464de8a2b137226f42bd88ff0dbe194c041808701021f4471a8945106e1d3c45b879110b2369c2378555126a0eb41db893d127214cc95248378ca61c6c38e846d127a04dc49547d18af61b7c3298083010e1f443de834910b21c9c500855508da27e43d5c137135d11b60418087010a38543208e04829f25b441b814f11e626f43298083010a11b44da89910cd60af44978de5063d11b64de88ff0e7e1ccc3298087010223dc6d3846d126a12e42d989c10cd61eaa47bc83d0f221ef44ed47ab937a23fc39f87330ca6021c0408da708de11b449a84b90b6614cc48c8997127228041a48e34829f23fc36f873f0e66194c0418087010227143d5846f08da12e425e85b30a3214cc48c890b11d6278c6eb814e8f571eac335865311ed24be0408085125e27f44d949c58f5619ac4de88ff0ca624d46d388f7907a1ef44cf47ab937a23fc32988f7138a24d46d387ab1b45271647f873f0e66194c0418087010227042d984b91d1a11b24e0c9bd11fe194c29989c513bd23ce39f8dfb11e619ac50686df0ca627043a74a0d8e3627e24e0c6530692267a48cc3b7138123ce4de88f3126a23fc36f873f0e66194c0418087010227c438d874f0ea61e443da846d1b3612e46f989de91e726f447f86531b4e20f43c887bd11e619ac50648f38dbe27c438d874e906f25b44de88ff0ca623cc49a8da70f2220f43de88370fda2462506c653133d276e3298a0113b619ac4d24a018dbe1c743a749db8dbe194c3a7871d1255246636f86530e9e1aac48c899f810202144a789fd142d24ae0408085133e27f44954919937a194c335894124622462479c96d137a23fc39f87330ca6020c043808113b616cc25c818f08da20f43d788f3029e23da479c0870102194c47f84b908da20f43de87af01060214335814b11e623744fec1c50495276e4de88ff0ca614cc4ed89fd1381271650085391389280628c8087010228024e0c519010e020429c89c1140312f41d8846d106e212c27c4945928225124fec51911fe1b7c329808701020edc23788370f22212c27986ad0e9d276e3298083010202144ef866b1272276c0e2824b0fae1e7c0c7814f11d525063358a0c926b194c0408085140219ac4a0893513f936be8fb82d693a704dc95649bd8ca626f46d78a16937b194c38c89478dbe377a485c5450a8227041db89bc91ff285c329894711fe19ac33689d31b5e16e444587ed2462242a4a3c653010a020449ac1c504961f4c8fb87bd0dbe0b4c357872691ff194c49a8669128e36bc2dc888b0fda48c447f52d9858e0bea918c1c324614b5e4969222a54b138473846018c0207043328e789ad70a240f9400d90f21f02001d2a5000600346b552d585ce07c2969c1a903e14b2e32e85cea5931b4c2fa400781b6001a963c6d505fd4b161cb83da8eb712cc14986450d05001e003875aa587061c2c952c1909213d295ec3b71de94ade32a865f0cba342258cc60d1631343e32e8f050ba216e468752b58c1a181430b8d48a5030fbc8834ceb99da19cc678481b9036180c30c8b1e90372c843038cea8b3f167c40d44038b3e3f4c2018fd68b3f167c94052b39632339c30c8b1c9633186c30b8b4e824f0edc1da8b1881e703cc09352af833a0a040ee52ad89c21582737c1811cdd4a8636b8845253f170c01a436786ce0d9419991dc8cf306c433c529b82aa1602871c4b121c54a5e33485c5088a1792705c01f0742382a949c0e505d20452340c6f30be119fe33f80d10d014a461118266a51b1b1435e86cb0da21d8c14481eea5170144054475987ee119c02080d909320e5c73d881f25521d6442183b90a3e1312944c19312fe0642941c6630b9d262e37385b713161bf293ec157015549c626c84f2a42b197434d51938dea0c2a8adc38506211a2631686889d733ae42ce51598ab605028aac6d5060505c60b8810aa2970a9c1b85107a20e0fec2009156a20f44ec203914088ff15ac247438d87c2032c94584d508fe0e3403191071f563ea41f18faea20f0e3423f928900c6441c7df8fc707f23f2a883cfed1f8a0f8c7e950018de617d27afc3e31ebd3fb61f6927088ff11fc7f683fb071a452c1f0915924f911fe7f6840107f611fc8a583e1251245648ab409d848602727f6c47f071a)))) (q (q (ReplayFast.packedGroup 6 0x3241174beb8db22faaa0ec32b065a0234a0a541b8116023419654198182065aa0bc337282a00d409993c6a82b0b341678034a4071b7c90152ef9ac24bbc28b5413854e2f3aa08c71b0e3234da6eac8b11ba94c1e9838490a81f0a1c117540d875600d2346c3290d1a1b5aa05c8b710b245e2a04d3e72489501e1d08454a80b19549ef540391721352a00c5291d7136066c08552a7ff19543308bb8a7d719549f54ba78caa2e9a9fec6f725b14fee0df82d2a7f3046c8bc53f78aee4f4626f93d0a7eb20341b847d3854e0cdc3e9880d22da083c9a08328a7e71b7c9f653f18e3634e29f7c1bf25994e3e38d938ea7db1d444058370a7d719845e74a7d8a56149c53e53e9874211629f3c6e918f54f9628293e38a324ebe9d786a30d5e4912782cf050e014d7e0e2935ea7c3070c16b53df97a219946a753dd8d5e0b529dcc72327714f6e0e282c4a7b307140e18ad2a7af07149d653d18a6e14129e7c1c527454f3637a85c30dad4f2e0e281c315b54f262ba80a30792124a9e3d1dd06560a4411753af8db24eba9e1c6d91dde31d29e0c6d91b552b460e28ad09b871b646e153bf8a322e1a9dec6d3065138ce7199200a7730b1c4c3446d857611b40a853b783822bba03acb830dd201d456e53b58ad2138428293b387424ec602a83cea75f4c9c38a86a91bf52d0e0df8b42a75b4dd449e53ab83822ba29d4d23705ad4e9e163835b06514e8e36f935ea7431b7c691938717694e7e3708723058e1bc436b539d837e091a9cdc6df0ea14e6632b8f0312c512161508484a72f19943a8539592c623b6476887e959707140e18acaa727473c4b153898f8a4e22279c51b076a13ca698c7231a614e4632d8752a71f13648ba538d876e38ea9c5c1c123014e2635482d2a70f071499053858d721af42f85383837e2cca9c0c20f1b3d478e8f184f8a6934d2443f537f858e26341a986f1060a19e417d537d83862b729bdc71926d54de6378830505f51ade15d86eb0d6d48261a09208a6ef070c5675375a46a0b5a9b9c613166d4dc63e493388abb157436b51758dba45d29b2c723066e04dc9b2536f913a1752998c6e726614db60e292cca6d70edc32c86dd0ea61c546ad87ad0fda11bc11e89da907b15b419b883ca2c3458439353698666385a9a9d3531a814d9e0e282d6a6bb195c9ae53658ac21afc3a2535f9c9e1c9a684c4b301a52f2619982c706a60caa5d3cbc90cca198c5d34bc99792199c684535d8cb619645d15359896617e2125d17b0495388671085f8a6a714744b05351853a099a8fdc4ab0b6525864b091faa6931ec427c5345875217229a0c34106d54cfe0de82d2a66b13bc09e8560a66317fc37e532f8fd61f143d887270d5a13da4c5c66313154ca66c084f6a64f1b7c6d553258842012c21453238f4e202a990c7190b72195c98fd1cf0ba1268638c85b90cae268298dc6f30dad37d63918df4a62b0e2c8de807aa5af4b5c287531189561352985c08f09ca14141d0930981ea00d2983d1ad0956124a982c5270a5629ea981c0cf06c947ae2cd91eb0df54c0619c8e16a5ff039c07c52f78db21b6c61652f3871a271a977c0cf02294bb61438234a5d300bc018823501a246b290dc0cd019e486a973c29102fe0d8a96dc51d21c7197487152d58062007c07f52cd85760b4a94dc02725354af637087470e894a9627480349b3f195c6cf529b819646b2948c6f30a194a3637985f8a3531c7436f865d23514a0638e92698dbe46a2923c4f724731ec443f523189660a4c90dc235006646b290cc6d10d8a1432902c17d01da05028fdd201114e369e3f288491b4d47c635a84f4a2b314648f250e38c162faa832c8a70e013fb63a88715114e47dc92386fc9fc31ac46f24f9d8b6e17f432e91c49c8f391c27b4f719112225434d4f218dde14f42864f17a37a108a789c1150a2d3c162fb88a68b3f13ac36b44038b3e100a77ac4d91b3647ec2794e8d81da145a73ace3b114d39c6743837080eb184c03a4e35803e0742710c6b90e89387e30591809c2f1b8473a4e15819a065a6dbcdb7240a1c42709c6731a491a5e2ce869706e1381e06480349c0b015c2494e01878a124a6fdd1f705a937ce36c86dd18310c7e359831e9bcb1c6470f4957871a255a6f0c2ab1ca1377e14382b49baf229c37d4dcd8db6356a6e4c1b1051e08d26d6c0e7020132269898c88832b05d40ca4d5b8e32195c6ad4da789ea360635a82d49aef1c746e44d5b8b72387a6a6c65d1a992fae9878700976f1ba45f04b3d8e3a1c645f54a238bfa4862002c2770009280624f8d8093e305ac5db41a580be06924c5c5ff131527be06e8fe08ab302042ac48f58c1223d2238c66708e1278606e8d76834703740d149df8cba48c24edc6572579276625c928093a719ac948409d807e02724e2c3f51fd916962d289e0927715ac49d49878dc6261a4e0c03b1e2d26f62538f209143036445049b585163c4a4d9c0d91679209613e8824934b15bc91c48f38ada23ca4cfc56913a506ce0d992d4932f06048714991830245624a2c57924d1250614691a6926f15c449b493d8cae3bd249cc5fd1e0924d62b68dfa925305ec494481381aa204a2aac083010e385c70980851c0e4d1c70093cf1c421b2c3618554925f1c7c0648065004e1c8406591ad00ce4b3403940f3830203ca495c5ed2519) (q (ReplayFast.packedGroup 6 0x14747768cd326f61eea776c51d0db2182c9c393b70f752d165a28357866e50a41ab4d5b8cae4f7a663ccc7102934ce309938a968b205436c8b4527e24b6c6634cd38c262b72663c6d9176a349c60d9373270d2d1640a86d9168a14746698bd127be331c61a4cd3902a2d1428e8337026e477410786d90e32195c6ad842d11e615ec04a4b45866e04dc8ee820f197e2ed46938b45183607146994815839e35440e78d45039e334c5e94357826e477440a93c70cf20cdc09b91dd03720cac1ab89350b1e50aa669ccd31dda073c7b790d30db650ec69d87151096489454f50d39ede50ec09b8bc9209330dc9e78c7c99a73bb40e78f6f0db650eca338cd317761c54425922514a5334e0e78f6f0db650ec39387c519a60b1c61b936d18f9334e0e78d57039e3bb4a338f6f0db650ec45b88590e4e1ef419b8c3719aa34ec0e28cd31a3215e4824811b0d3e366a824cf6f23ba083c9b58b5c9edf199432b8bce9ddb073c6944e51a6661312699c60b28d645b2695c6d30d012f6e33286db17b6331e0e28dd497b7508c5ed4c2593be2b6a5e0c7cd0ee9133e3c584ce8f771eec3804bab8c0234ca5a2c6650cae2ec24ffc6fb0f7745fc7b745538aa61f8a162c8810f7645aa0e7c2c5039e3502162c1cf0db62eac5e08665184a0714663937f18d60aec4ff8b451a560b125a2d37f0dc20cdc39181370ada1bbc49a84e70b1e164416d8f29059e045482449ff839e2eac6128cc726fe31ac5e081c50cca27fc6958a0385761b6c16249ff998e4dfc0e78bab184a2f0409b833718d60aec0e2866513fe280c49a89ab0b22034c16983550fd20cb41a4820f048e0a945a24cc7a8ce073c5d58cc71782309419b8d2b038a199436d874f27460d246358eed22d9334e38c8cd29757073c7288b6b0b72195c38c86db175539460e78e51038a4eaa728c6db2642183c5a44bab8e9e1e2c4ef8ad293b71fb449c41cf839e353c0e789db26fe1d24370871926ba30bc9008c74839f2eac9f886db13b64dfc86981cf27be2f449af8c7a839f1d2432b8e510cae1b6c38a91f710964e74a0082bb039e51ce0e2937aa80329ac9128c60a73b4d9c5de50d38db61d2461a8b751842299432b8e5118362bbc28f81c1271e4c841da85fb0432301a5d5c9db0dde4dfc3a486e1066e04dc2b691a5126a139c4c4857b0b1e16442b28f2921a610b415c82cf022a412423d80d327ee0d54196820f28020b543f487eb06921e6c3db939d1b3e2eac54e54019b9a30d29aec6531a624d72568c1c315a1250e3078942a74348d44ef537d8c3e0862824c6ef08aa144c00f9048a6f74df45ba49dba8ce4fc4a0089db199a2e9ca3c536b838a0a841234e518dde1b6c2bb853727a219241d685fb2725334e218936a9757147c2cd49dba802519c66994730db62e9c9f889db17562f442188801075a0edc9fb8bb493b71b6c5d393f1054e276c68b84bf1ca2183c5ad49db8db64fc45d3874f0f1616e49bd81c513be24f41d68b3113b64fdc9d0537b8db64fc4608843110024dec1d693f7183551cea33940119a62e9ca394cd3974e1b6c9f88cbd17323314669843110024dec1d693f7197d51ee25f8eb8a803519c9f8940528023334a3ccbcd185e4fce15393f2a8ef50149f651f18a3e1c54901884b23e13bb610782c706520d04776545985565162a37c53d0bc15166307869c8d3f10b415386db0e4e1ef4126809122da1d3c3c5893d0c6a0eb4a2c869ea743306c69393a10c1e2cdaa00d46f0db65014a3393f128e651dc52a8715109650045cf88b9244a2ed2a3bd467280a51bca3ac6db27e251c2a39c6db27e22ef4a38c7511016452aa37c6db1732334c5fd93870c1e2c5aa36c5b90c714dc66668bcd26e22d42a35d4651edd51a63398c32a8cf24d42c881969e531c8c79493c6a7271c649c954658f7a220251cc1c11471518e07b83c128292ee638d87191771518615d945f838a517644e8f6e823b0474350544da89a0daaa2dc8970d41516625c848aa8031304a004e87876a183426c939486db0db474382d48bd716f4375867303b617aa9c0c4c701a54dbe5dc81c526dd47862bb813723c1300e2188468973b313c5ce935f18053bd671d882908152e4e21883b724e23bd4426811b0f364e048ee4b119726070458854578db64c82a2ac3b724e2514e91c85d6a8a3013407f400f852e003aa27c2bb24511a36391868ca7231c649c8544d8ec2203aa25c523180151260cb80cf09a52c3e15382a5161d4dc69b88726a88f12c46b05445854a1a72a21c4e90dad51062558d608d3f0a9c34f455390b2154aa1fc01d005e03fa731d1dd1cc60caaa1ec2a70d3950ee38c8d56825b16644368849025950e62588454a86f1c643a8540f915a1e642f552018576480a00ac19f002a1f2c99d4fe18356503a777c52512c12f6e7778bda8aa31e44426446f886211a42378597047a3f842a851eda3da48029fec35327f934ae38d87191a554fc638c93f09bab37543e282d30d5e1aa46d554359a0a0ec467254338a3a14842928a78a86334742938cdca85f34742958a8ca73b501459b8bb5054a4e728d5c089011e03148d5402181160084a0e542da82a0ca2a15c02503760894069541fa83e505aa14c08b00564f1a63cc6e90dce31e2a13c52714ad509625f84c117f9508e38d87191839508625f869aa83f) (ReplayFast.packedGroup 6 0x29662b985b302ba47242454931871a24c2525c1370ac928a626f86f702aa3ca23e9c7d3133a10846ab80750ae6137c2828c37075a4f2c9d647d3933a01d43a387d30d920b1c77247d3933a10843da8075066e15cc39192bd0cde1d1c37184df123222e407b87d312f51ed60aa87b4933b108429980748fa70cdca14872316f91ed603a83370316398a34fc31105fd133e2dc863688431a7c21093f1099d1a7e3e980748d1b0edc346442188421a7c3da489d80ea1b542d48e0e8f6b01d43e994111ede0b1c36d87b5230634ea3dad4111ede2ecc60c93cf18bd1a7e03a83370ae61c8c95e8653058e1b243e9869f031e4fc43da889d1a4d1a7e03a82c70a761f4c19b85730e464af4329818f0e8e1b2432485fb05721ed44ce8a290d3e13645259395076a2e7a34fc69f177928a661084d9272a0ed4603499d8bf6306ca2e81c526ed227669c84d913391ed63a385451dc91a7e0e287b5038a1c649d18c4c8993306ca308c6088431b6c03a842109921f4c44e94110d3e345469b83b724e2212c5d387148d3f1084264889d00ea1f4c19b869e913b10842648d288fa7161449a44c980ea15cc19b87230cde4af2210c89d084212160c78074884350ec7b786db00ea1214694842119a234dc3a888b7271e202c42c83ad076a33bc26687d3282613223e9c5730236366c2168157091510862dc943b1ede1b6c210855796e61d3c3c58c2488431214694943b1ede01d421087d309b2155a3e9c485183e071460f8daf0fa5108636d8cc317f228a426c8539099a4e1c8ba85fb075a1082514ccc31d0e32d244ec075031e235c03a8093039a1d1c29d8a2900ea169c44e4a2980ea15cc19b85b30316162c0aa942906564f1c8ee82eb037250aa4cec6db22ea0ed45ce48d79dce01d244ec075031614ec3a383370ae650a42d98eff06ae0d6c0aa832a8f6b0ed444e469f9a762e4c68c455797a63354a1d8f6f0db601d42b982a7102a34ec9c887510f6a202c264811b0aae1a7c0e28c36902b01d419b813706564774148818b102923560e28c06902b0cdca148075026e4f1c01280d3087e161c479468d876a335a264c33726820caa1abc4c901a5073e4ce917880eb01d46a080751a9e0d5c36486d5039e01d43468577102a146429593050a0a477c46a80f7077e505240ac357058e235a1abc357102a15dca0283372852073c03a87231452263426f89870372296428c93050a0a0efc1e3941e94b31c6436c8c2f179a2d443938dab037e4e22514d405039e1c6403a88d70a56299c9008a6091af01d446b81ce86af073c03a8357185e258469148d78e322f3432d93c2902b073c03a881511ad28962958e3291af1c6446b48d98a562a6246bc6d926e11a360e780750d1a205632d8bcc8d1b0d5c36c8c2f179a37540df8b5086af14742958a8a839f01d40e78d5080eb0d5c03a8d4286af0d5c16782cd0daa073c03a88150aee1a3428c850501ee289453e852b077e235c46c9414944b28a45128a9b006a14a41df8cee8d1b0d5c03a868d14b20b1c15c940894b31a3403a81cf1ede2f3ca1d8c62902b01d440a8a590a3a349a52cc357058e01d43468a5917a24fc433293cf18f529661ab8075102a1b54707857b058e4f9c719468d986a01d61ab82c7057229743468a590b72195c03a468d94ba0d5c1638b7517c21ba43468aee94c7511c9774a4b8e320ae45254a5d94ba0d5c15c81cf14b22f4a52ec1cf186d296632b871914971b6c9ed4a038e32502a4ffc52d248917fe37986d708df170494f435786ae350c23783570bfd24f632b871918c517fe32b87190db62eac5e244859772280a237cc2906af0d5c24285ff0a562a721abc4850bfe14ac23783570e36295432b8c628f771994631468d8b72195c699446f890a17fc2958a4314c616e432b84850bfe14ac293851906ae1c6c36d8b450aee137c52b8505272222e41d687ad0f6a1c5452c87ed08de17522ffc3570e361214267c6db21c50d5e242893d06ae2d142bb84df0f76133c28c852b0a0a292c54783ad27ad133e49e83571a721eec5a286e3127a501426f8357090a0cdc2dc89ff06a6263437b8ad10d1a19e426785fb0c2617cc2ff44cf899e17424ffc7bb127a0d5ca028485177a319437489fe8f7724f4a028357090a2da460e8a5d0a562b9c0e086130f7517fe2ff8b3a93ff071430589fe927b0cdc5a284df127a1bdc3718f29026e4fc45ed93ff18c62ef25edc33709be1bdc3718f29026e30825dcc337026e24d419593c70b22163c1ad80251de52df674f93cd282d280e19b81371ab624d249ec485168a280c5ed93ff127a2ee45be8a4b0dd214ac993493d97b6137c2bb8c6327ca1aac3578719075a4dba44ec89d1279280e5a2848514062f6e19b8eec94072da452e852b17b512160e78a030909318e36d8baa94071c6c7b786db140630da5d5c1c522c1280e38a93cb1b5d121640a86e3039e3dbc391848509be0d5c60f9411177607145018c63131a1bdc59f81b717760714371833728521c8c07b82d7283e1fa474f878b1755331e28283ad2759121624288150dc6073c19b84df0dee3ca409b8d3a890b20540e78337090a331c776c99f026e356e2c88e62998f2b4460f4485839e0cdc0aa832b06822f4c66a8c7d186e12145ae4b45902a1b646638d5b168a4fc47768d390e2a212c9128a9c9ddb))) (q (ReplayFast.packedGroup 6 0x294a5d6c52b0a4a2eb29c3c71f0cd2385a9bfc4e50a0948fe27585128f3716e43c5879b247e17427b8cf710c6d4dee8e4850ca6ef015c6bb537388f2134a9b8c7470a8a19229b7c5e90bba446a003c275000d4db66b9850ca6d708a410d8074a6bf056c0a0535d80b64eea9a0c76303e12406046808904ca2402999c4a51cf54c9624c8e7aa643127c1ce83d696070ffc2328b02837308c411681b90bc94c16076899086ef0e0c1bb8744a55b19149e24eff8ad24ab2719d0a105ba440a512c0db00e1285611b8098939f16fc6ec48018cbe20024c2c1370daa0caa4b9c337065525ae29592448dcb0fa48a343fda60a1bcc51086e512d64bcc37b80cb018e14d445c8eff0b26397c1d68973057626144e783fd266126164c58a1492e725cc4c589848dcb1b9446d49778a3a38ca372ca07260a25dc77f857b0dca2892982c6ef145d25de3778a2f12ee25aa97bc0c7032525de28c86f725ee25844bb52f785761b9428c9244a5df019c03292db8da61b1417f529f9efa17a47d5529985820d0c170523fa47e06f410782669b7f0cd46df525d9bb2088c9de4dd98cd63762920c3030daa144a4f7c49913dd4486377912093ff029c4ff44cf8cae133a525c56d149548fe32b946ca463191491849638cae258a4e9c33513a5027606b809c927719a449d46398ace18e26f9c56d1be5397e2b48e5e9d071b7c97b4d378e4634da705c3a71c15042602e8108891b0cec741448b891a1cfc245523387f600f40375227810649028ffce71262545fe36d93969e831b6c7a0516d855e034a8b5c6530e29448629d8648879b01541e650e3a41a47e49894def9bde1bf2869c4d909ea47fc9064d158caa197c68a50d184de09b41578234a197192c32685f8a16736bc159506f8112023c2484c5f8b4a3f0c62f8fd6a0930444289503f82220bfa2cfcb9b0b3d409636a8e24a0471b242894021866e022c04680c10186230c010400581ae00124cec56d1339381e0618e06a033136427b499d933a15946af818101a53ff637a85f49fef49740394f6f82ea48427adc2cb2421318e6318cd49e5300d4099941c99eb1bdca2149938a5633d2123c211048d18e62c28df8885f264c31c40b588ae02d42174ef38e3a1c646584ca18e361c746504eed811602348ee4d77811e35da772c1870655387e3908e1e8563030c1584e8786220bea70fcb9b130537ce09a88be9307139c4c14db785b6158a6d7c287051a192a6d5d0d11fee090c83744518542083205ad233016a08ec22848a1808222826bbc3a100690a4614882349ab71c7c91392989a6f00cc0178721242248fc0678d33a49a01ca668c3a708a5331e7d890d903f64282661c6df1be532d614a81ee98c732cc1a18c7c98bf0f9c7e44c4da8721592612c1310ac1307e01d89e0983b1bd45cd86d698332bf45858343162d2fe60df8db694fb29f47b6901920992fde0df820897b706fc3884bcf830e143a5dec2e90a252ee61f684071f55167e37b859e97370b245dc48d780ce032446b45078a0e1b5a53ecb9b14f92ee6165803497570e344844ba7852e07ba5cec17b032d0a0e89391212142440c88b8fb1226240fc14185e902d6068a5cdc20103ea3df25c9cfb521b607ec8524a9b953650cca184b7d814e09125b8c92d168b1bdc36a82fa96771b7c6bb4a9b99e634a428d8d44951f0d0c5364a7da11a40647ca4a5d85a22112001c0610005296602a80fe948f044c7144a2d8ae64af2514c0e90b3d226644c908d03fe3e52096c6dd025927fe2bc8d5c933b15b42af495789d20eaa499c317206924c6386910a8aaf12ec2ab48d780ca031c1b182f8917f13bc2b0489d8bee225244cc1fd040e3df22abc3b10a364512264c2ab113110861aa88be804f005c013806307a6108a1b0c075031e0d8421086e3066e0b1c5144421a80a0d84210855709924fc436d8b710e2a47dc9f08ad88aaf0d8426493f1280a10842ab940511ad155e36d8bab17ed1086a0284210aae24cc49885b90c16306c0e28e1f0d5251722abc5b906c2501421084c927e21b6c03a889d0aae1bdc28c87470c9217ec36d937b264122762108361280a1bdc26493f100ea227466a84c928e9235e36d9470913b146436d87470c9217ec9c3947117f520560e293a889930b1c40a43618842146403a88d7099222744ab8361173d255e210851911ae132403a889d12ae33c42968a9c92af01d428c889d0ae6255c0e284df198d255e603852d14c9132646b8421099224ce5da852514a9132646b8421280a1324499493d94b614b45ff49339a4e149454e44c9899224c6292893d14c9132630584c8924f249c2908525148d249e5cd852d1491235ea0288d717a650ec82448cd88ee1d1244ece6714b11f4e85982d28843121421047b5a04a3d6c1f79022884310843e987b500ea15cc36a899d0a0a227437c82c706160b3407b81d320e607144668ba7275d233616382b9078623344989462919b249c46689330dd227fa492c513145a143244ec4210fa61ed403a85730daa267428286f9058e0c2c16680f703a641cc4928957174e0eb437186db066e1c8c3378745113a182c38088a710f2173c3528a5c92af0f0c4ab9462924b02340448925219608f47fe4a67a64a46f252ed4231b551ed621087b5066e1b8c5144a598ae60f0c26687f509c62964399815d0925) (q (ReplayFast.packedGroup 6 0x26a82fd05f218a08f4835505f848608ec82f54e18cfe1a1c25986329adf022419b8d6e9e1709447854d6f81463ca2660c4410ceb19a46b74345810a016c01d82010472067c03887690ee233043f08e9526760ab41a286750fa93a9e0d48ea6a99f1344a6784d529bf19b44bf4e9b83623a6c13654dd87de52caa36c03b0f0351b403841c983ee067401d94b303921e043b854db8ce62d6a0f0c1e129b300ec91654d78ec607baa6ac37f06c9534e259828d296d21ee24c83e310f5534615a83850cda0acaa67c4d10ae21352a66c66b04dd532e1fa8e92a993043c8e99320a98f39fc33c8330a98b127414292b0a9770a1ca5d54c383f6289297ac28d25e953062ec83dca97f0f8c45a54bd836e08d25e7c47309a1060e0c18bcea977093c1594497892e0e6421c54b98f7e4d54962522da45a01c2a5bc06301a53a8e4228ea2a96b107496854b381ba01c2025c04b237952c625383dca95f139c8d653c788e64f1a413c31326751a2e34585168f3b209c3ce8ec2a95b52b47e183ef228952b61f183e91fa14216103820121094e2663a8ccd068632a2547ca6b151e29ca5c9c335172529265249388a957044c831c6f70a2130962b68c24a0b715e42445059a0c6416413b905aa0c709cc13e9062a9533634a318d94a94f0134080546380a21b8ca3154a580aa0402a31c3a128c5528e1888e24a9431b841848ed6a09700441eb4f6d9ece41d485281f71f693d9e7b381ff03f23db27b3d04d040a3df25c9c32f02fe0ca244cc899172536de0fc81ff1ef128762c98db701a507f650e8f67209607f450e8f6720963daaa4fcae115962c4a7b3ca1d040608140fc8f7a83fb07f47b3531b8e3a324a507c3ef07c63f12501c6591405269e26f931a91bf12fc2ce48bb8ca622ec507436791be0d9a4cdc99b132a10c44d3549d811202344304db78e420314060808f011636da8c7c3331dd9441e33588ba93431b6c4d048cb8cda463a449c5fb07ea441a1b3c8cb06ce17ec060886ba242065a1b3c5fb24960d9c0e58893119d0d9e06080c30bf6492c046808b292e0d9c364837b10d5412e0ff8207040a412aa4dd2a926413d461638eec9e9f023404582c7065d3d2e7a7949b1e9608e47a8549b847608f47b552c98d924b22a4cc4df0a66144aa4bc08d01163da2a4ac08d01160cd41964f6986660cb27a7cf4f1ed2090c7c654938e3219643a853c3806213b46c993c30abd524619a8251051647740bf80d2a823184ca08497592ea0f0c2719306a91f0cd4a47821f2859523e01a813d283952361678ed4a917088c19a9485815609b2a32c3b712c517566d294851e690936332824d28ca1752a44c4b31109521e22085e4a90b0fbc78e54838c16180c615548182f23892a3fc14928b54f6606e80db1d5907860ce81f703c1308e374876525992dae1a683dc95d32ba461181c116d52d0e9ec8b43177d51f63708622a8f31b843154b6783822d9aa3ac137179151c632e90e6a8df19c46ec49538cba254aa36c34d2641507e332941ea8d7088c4c649a38e761cc44d180d283bf067413a81dea8cf494c40b51a3a3464c82a31c47d07a55186213842928bb120c6c7545b81b24c842318d8aa88719742db91c4a467037491953938cae4e4a6f7c6e91bdd268e2c589a2a8671b8450954318dea0c0aa15c66b0b7e192a967c17503252fde9678bf68f0f1e1c3f1542986860c6c1b5820f26a11e6e14e879a98771b8c19e8c3aa84728a401a541f838a254a498c9312289505e71d8dd6a827087c197488d803a2232a08c1c312a5424e38d87148b3f167c01a4c43896a310a841d45b0bad41f622388f29dcb0604772505589ce334250ed055143a3dda82ad05503f607dc8355055a0aa0804849437d8e160df2567c2ab159d41ee841907d093a41ea841c499094e420a012c0330056009400e83372859502e37187210ad21d129bfc57726fd2d865c48b6103862b22a04c253056d501e69983a100e5500626f850527a7015468852578ade14cc4c8c0550a091576391855d23b92596374896481e319ac111832d06521b4c07889910c6516ee25a93d28027090c00980090f721ddc3ab809d039219742dd83af238922fe07388bea2bf023414992f4a2a300f41cc846524ae453e06a8070a1730a4c11a50b7a16e41d486d81f5214942de85b820303f2423285bd06103fa4132857c6dd0ea12f7e3a385410c912d565aa90b7229e17a48af4b5596aa42bc2ed90b896ab177c2ee915091471a14451868694272f7c5098b4f0bfa2d526a4c1bf038230b25efc6190c16180c5a54b5f96be2f7c0df8b7e96bf070c0e08b5e9427183c3038d48929b284c4a681c512d14ffe01c8098a7e3120433753e5a39649ca9f0c0e302514f7e0db822c992b05fc1928c94a7b715243d0c4b10f411f7e3ef82aca7af0e7424f83d8a79f00e403753c78956501a18ec2c106394f0e0c0813e94bb00cc0188a5ca7770214139823924394eb619e866b1459011620e84d5008a135c2558490a33706148cd41b183620a3c0f653ab82ee065a9d4c0471a214e8e1d09438a73b111c6c95397852e07ca8fdc58723f6157a0e9c05703a544863a39120a72b1bbca374f458c16197436d8f450d4a1a8c98f53918da215842b283a928714e2e2588452975b1b54364851094932eb4526851d14914e265d98bc30a3e) (ReplayFast.packedGroup 6 0xcd42a98c810e9e26ec19e955119160b543f5879f1562483466249bb85720aec15e898718711d3e19c89bb0e9e171c2a989610a321b148ef92a3074a495c01a80e51f111d3e3a7833d14151d3e2a989610a324a8c2da8c810e860ce419a833d2aa22fcc1d682370b7e32843a78c8519920af432a92028e9f1b7c32e874f0e4e1e2c3e285cf0c163222640c33917f52fce26f9400955f1974a89455392c2154c19e83390a322ae22a9d551067a0cd419c857b198a154c6408bf30f4a2aba2a9cab109b2322c5fd811f0aa52ab608f84d90aa7154c98947a5823e1e9205fc0830a9a128405f496192c20cf419c8aad157306440bb850e955b0cf42c687418e861cf43978741251121661f080708f4b05343d487a523ee21646c04aab8dee52624b0c5330a76554419a8aab155a2ae44b08cb321a634ea55ccc9d21c6346a556cc1b17de434c6104aab867a2a9c29d833d0a66554419a8ab7155a2ae455594e924852ab68148961155940a68149220aaa3554419a9548aaab1c741a1884eaaa70d0c18e49938a4a264a595c65d1655554619e833903314d4e9a98c2eaa9f1974686554d86720c42aa5c65d1509500637794010a2509f6140827d21150ff61fe91dea3f747eca9a5353a6a6348a45fc8bf27fd552665686389c33046c70c55478d921b0436786d5297950f6330943ca71b198c9c6434f82e60d3aa9ed5192a7953be16594ee941f0fb450749a78dc6269a9e1c443278503c619a80f0848f196c12351fb8ace47ea002c16b00093c6e0fd8f1aa4cf127c93354f588be125a1c0c407070148d62b89234a9a71c7ca7a54bf893252fa92cc08f29a502d692c80b4a75b1c7c9d641d3835e074a9e7c0d5279d453e01c914ea6e712ac9b952ad89664ab2010c02d004137f62b48dfca9bf057405554ad82aa537a92bc4df24ad3ca619b8f28933b139c4ce50d1867243426eac6df1ba94cbe36e932ea8bf196ca2f54558cc651524fec66513f94c2e2bb930a9403036c5004021803200824c1c7211305356e3918d5aa79b0b249e653658ada4d92404c05310114ffe07c80fd00aa397a963c23b27fd44f602883a108fa0f3a5e7c4ab179d0d3e142834e870300ec10294b286eb0dd41c087449b6b0a4c3228db492571b1c96343f787ee52b41f983eb07ca3f021fbc92b227a0ffc1fb8fc6a27b44ec2028fbe925724ac89e5265a4ca4452aa2c0f701ea11baaa1c41d082e2512a21c3ad2885550614a81f2a82f0edc28e94169ceb39d4380553f8a6e546c387553d80ea54ee3368d308c1315dc41b420b8c12076c1054e678a86399aa10c65f2841460e36e91829dd73bac37e55398de6137c28655378cda37d28a9c6610e2924ae4959152aa6b13442d94d57835e49ca3dcc3cb07a201448e04757a372229a389cd3b023e2b0a15fcd550ce6355a0e3c4af09a9004e0fa819d00be090c01f80810f72004c3bb87570e2602740e382bf0cbe480aa99c301022954c64ce844d01a630962c88c24aa5f19ac32640ef81de0b42a96c6330bca0a4c343552b8aea1412a94c15f070e0662a93c5012a05227e02a889eaa4b161496b55238a26039449245eb8c0e17aa441c05511054dd69ba8e78aa434dd449c551f83864dd44ef42fd85fa0bfc14a94d68c6f0aac86d41cf8862073c31b551d8a6e481aa3dc65f28f5382636e8e08aa37137c2828055079e00c41d283a10a1a144c0c2922b022a4a4c0398986aa3319a469855178dd24c5e36c9316aa2b070c32e86dd0e9e1c543c591f712e325c44ef551383865432a88c4e71c21543636f874f0e4e1e2c3e2950caa1f19940e288790fca54364b885d0aa172df4368939ca3e31b7c8f855098ec60b42a83c60d0c1633caa06c0f70a025032505d05f0b9247d45055505857a1f4aa71c5ef272d2c6e25894e2824f049c58d8b2aaa07015496a83d09b17036401c8d8b25c92c761db8bfe96372c6c09383b11639049e0938b1a93131d2c4c45501a9fa108aa7fc343196d53f62558452a9f70fa43c04edb89423b6aa7cd4dd09324942a7bc7150d56173a952c0eb254953d63359300a9e7198c32c8d4ea9e3039c0a054df81ce05d40a040ab809a02aa9d7d3af180d2c7e319826d09661f3a302cb1f0bfa181458e4b1f963e18345a5481ba56a206a2c4c589184949b6334926ca46b1ae436194de846700cc116823305264a5a8cac1c3246a0b5a6e1c51d1b8543063358223066a09b282bc6df232936de6db90c1211207dc7ed4db79b6e3e2c1029056a9df2f244c6835301da3cc418154ed876e4a0a8c0c6ab230153ae39a8492a9d31aa43528d2f18424e865a081c327420b4a91ad2350ba544162748512a083441486683172081539e32e9410a9cb01b47da544da89a1a72a71c3a1235950c633c9430a317462c194505f8062007c07c4d09811e019c14b8d089feb12ac23c8d609fe3023c2588f0e9fd3417c7fa8fe904723fc29bcc4cd23693d6e1638f5a9f932e9c32547dd84f21f72495d4ad07f63f22283c6e10de21d24925920726f20bf41c9892b0a0d225e32e85fd0b6e1a6c44b85ce8497199c04b824aa39b47349f7535f83862d2293bc66b044618ca862c93b078200d42e3822b16fb111c4fd47a38cd219b403a477b8cda2df221bc49b02e61f520eac0e726bd002624d80d908c6153409487a324ee07543bd84370012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1edc2ce89ad05820764035922500b101ae083817305c50166464849b0af6019402c89f70b06139c3be8517016e1bcc03580df04162882154c66b0c95076616081d9068e0b8214fc71b262d08fe0138017004603220d0d239259503260c780f880c71fb43d44027847e241c99b90050342009c03180c91eea38cc8188fa08193032401381fb20622422064c1a1004e03240339053056a38cc84841a191b6009c0649005056a068448481fb040240220d0c0c9004e401415a806700ca018c0d08f591eae07d47aa41a18192009c0639005056a06440ae8155029235ec46d89b700ce018c02c81a11ef63e047b08f4d20120aa414f808302d205143ba87d5093221ac2d3923a8343032401380c7200a0ad40c8815d02aa052411f8063121a07d47b181a105b20b7443b8f968343038c0b480631f36009c1c6810f0f3a53243c7879506261eac95f925b26aa04a44de85491f4a4a6c918862d1e9606847c6490d8192009c80282b5136e018c1558f6a9213236c01380671212045c83481f7212124260338065201a07dc8084907804e019c03180c9056a40140fe48fd8ce650f2451d25f0ed2530a435c06700c63e1c2528f80804f0e344848f85004e14f448e402790d60e3401389111f0a247430f890890d721ac11f8d590192019c2f980cb2326228a435c911004f009c47e80c710d523f67c2891c804f3e1448e8bab0bf608fc49780c70dc21c2448685b7120e23f401388cb0321241e32e89b700c6241c810811d101612e443c8423075a4b2a013cbab121a08fc38485fb018e452c48b81910cd624bc06593ad09a630ec013514b8cba1b6c03187190ce650dc44a869b0972510c2115021a29626da7c2c23f0df20c42719c06700c608040fa8f8492e321e43f2897095430aec55048d7867a029c336826e8a7f19742fe853e8fdf198ca0b43fd8a6a0ff229fc5b7238508fe46d8023002e08fc27880fe847f08fc51789e725e60324063806700ca065c29f88d705b20d943f78e3320411fbe06480c711ae0b641b2819100ca018c0cb815502be26dc03394990d92398c3f781171f4e0b747be48d7931e4bbc9dc88d69257019c032892b1c511fbe3f789aca6df140452c423f80ce019411f892b25de4e7c46b423f81920ad44db80c700ce01941b2898f12420aac11f4d598196032403386ed1ab14d262db940ea56716dc2fe85ce9f3b088c70d832d0da60b1c0c3883b1bb134ae36d8f9c93b31b5c19393de8dcb27647e986e522ad003e36986c90d9e1b542fa800f1a55283e2f2863305264f7a4ecc9d9141e3f2a723d32f05aa1abc35a8e469fc71b8c51484fd10112d0e231881295d32d0c5744d338d1e1a6487b4b91959e2e42590c9491a651ef63de8246937726ec58c92b30c1e2c82198c55b06613d6e04080871fc50cc67ad8331242118de30c8636a6470cd419453078c6a53d2955c6f70a263e2436686d50b3d4a2e1cb92668b3f33d42cf526780c2129c955524d89de13b401a51dfa2621a4c86c51d38cda4de258acadb054e2c528c5c2b501a213528b2d27709663762027c04f03a132ce38e8cb2842b140407e41a1834209ec10a51618cd6171c110864aa29b0cd41118860a2871b7c8b04331a3160cc23e8c08d0fa1001e1f78006a203033c26a48c58dc62312869c3330651433e8a690cf0c6a450a815c063008e508a7f6d47315de3be60e081c316e93b9e27385109bdf206c310912e9b0344cc9b790a49a37459434890ee915734a428f8d448bcf031422685630aca22ac36885e699930d7c8804cc5a3a609a264bc2b721ad322e9338ef9264132261db934929d932160c084b1242600c4926448f891e4a2c2444c81814e19b498346679902342c3338bca990319943318ba89873183ca8948d391a622025ffd02b24412eb65ff8bad2896304a5ffca5714be146c52d4be58e361c745f24bf38db619748dc4bad8a52147c5ff4ac38db64e4a55bc2ab0db619749f64aad8cba1c52554cdaf05692a863749148952312fc35047e38db23fb23a0c51d24411c4e29a80fc808b46640224695973600d42e38986863b0ce419e831d0331185e32a8bea8aa712cc229431d8e82154c30b834305822a44aa8833d0d2a30dc16a87e325c61c4c18e46958e82154c30b9551066a328419e86d90e9e2a841a18aa71842047c18e87c70ff21c9c405869495430d0c6f7474f86860b041b646178e82554419a8ca1152232cc3748aa117de0aec8a492030e9e185c649474f91721d3a550c33d01f91d063a08335067a55445508c448d2b1a541b54aa198ca2aa48718be095231d0419c8ee6946b1634a5549618cbe553a3d2c1ef1e620a2413247418e82258428c9551067a0ce45508aab175a15ec3d28a35156e149456147a58f4a2a445468aad14c91e963d285251a76438c61b47a598361e9468d4bad8322044c0bc8bad29452aae92b80f901ca2aaa55cc65f18212a864b08519067a1d0c5f99551067a0ce44b08519157215ec3a0855315422bbc5538c2105564834991837095431c7461c8c811542545455e4c81a3fe0aac8718b409873346c3d28ab68e83554419a8743067a258428c874119422fcc5f78b0b193a54546544ab181fa495c07c49bb8c164aca3f5c031003e04023a7c65d0cbe325a3a0d54d12c214643a0858d02262eb4a404741867a1d022a9c72f0672) (ReplayFast.packedGroup 6 0x295e292852114ad375e92b85331ba70f3c9514d5d8c1635726e2c71d22fd1a5638f86949b2f0ef42444d7b83d23ff26bbced1264d35ce38c8d4e9adf1c646524d5d8c322d426acc33524b933c68ef9126970f15dc5c34ced86f2274a673c3ad19c314cc951444f889e179266ec525248531fe63f8cf2992733a4603865d28222c8a63fc06319d2314463f865d2a2d31fea838ce8988f19ec33e80d2830b0614623818529fe31fa0c2cc93068631420c0c2c7030a0604a63830299b748141814cd98db64712162c2c50c0132de2da92ca992b04bc4ce48579ffe00e406a88568e2f0cf438b4c43856a099a60ec1bd1cf1005e00b8fe28fa3005c3e84bab802e4aaa5cfc0172499167e00b859e8d2b005c34a4809802e20222f3c0170bcd2e6e00b9544956b005ca984aaf802e5032517c0171fe1288600b92a488df005c23745ff802e17fa50ec0171add281e00b929493ef005c75149e7802e4dda4ecc01725e9272e00b94909347005c4d149c7802e523a4dec017183926de00b8a1c936b005c9bf49ad802e457a4cfc0172859267600b916c931f005c9b64985802e310a4bbc0171e51254600b899c926b005c6bb492f802e387a210c017084124ae00b930886af005c1ab4921802e2e6a48ec0172701246600b9414922f005ca0e4911802e4c2a486c0172541242600b89508877005c21d4907802e3c3a479c0171d6523b600b89b491ab005c6cb48c9802e37aa43bc0171ae5050e00b81428547005c15140d3802e034a437c01722ed00d600b803489cb005c272486b876e29d2412c39b1bb11fbea9b951906c11ef63078aae8f7319b498047ab876e1fbc35286a711da4a0a3ced38d1bad0d1e29283468f3716fc865477d867615e49c344ed89da46ca38bc66d014e09b22a0c7610cba1e6c34e44ed8f7a22021a3d38d20c90c8632e9316849b0cd47ce40f184464ef493b40638e36338412684e106421c6467889cb26361c5c6748347088e38449ce91e1023604f40788ab5173e13b404880630f5601341cd44ed802e43141e4893a868f1c6c670824d263633641a38ce509ae12fc276877d23c221bc2a0477d99b20c8438c8cf1263603c455a8b9f012e02bc6e9454199e61c6c670824d26361c948f093b527c6301a276c34709ae336467284bf19d21c6c670824d0ad213842af93b50a6e541c3158f36868f1c6c6708585068d018ea83871b19c209342b484e10e4a1aac27685190a0a0eb40a880630b9d13b667988d51e890d1e38d8ce1049a15a427087250abe4ed428c8541275e33ca126c71b19c2139c1268ce9068e13b498d871919e20c8438d8ce1088e1e740788b9f0af61df438b86af0e4a1aac3d585bf19da17f460381c5246e0b4a3d5d39d0dc2111c4fd926d0452276425a86ed0d0d1e7619b898514951df667286a319e62a6ca8391ea89db1c64678871b2a223382126c71b19c2161400b871b19c2159c38c8cf113964c6c674824d088e19a470885630da213b409d89fb04520d5c3dc91ee849b337438c8cf10e36338498d86ab19b20edc3ce8747104a1df41998335156a32dc5cf8c07054e025c0e2824c8f3b336435186ab19e6541c78194ec86431c64678871b19c24c6c43588c909c20c84238c877064a4e72190c71b19c223242b484e1064233943d5871919e2272c98d8cd9097e14dc9da850523c2159402a83ad156a046c09e839b08e21e7246dc4b505b5232643583210e3233c438d8ce126360d1c2b5844710ee0c948cf48778cd2111c5be86310b7e22ca435c7ab0e3233c438d8ce126361e544358dfd10df14dc9da486b86424c6c38d8ce10e3233c43ca83468f3b49dc5cf47959c2241f4368879c868f33a466e8ce519b2135c1e5834686431c6c67085850e3633842b387ab0e8e1c64678832109c215043ca43218e3633843d5931b104a0c8431c482599ba4c6c38d8ce10e8e1c64678877d156a159c3708717257a0e343358cd919d20f2c5cf83b7012e02bc6e247ab99e61eac4128ce50a5629fa412c8250e36161467048258f56146438c8cf10e3633844128a9b09c237f470893b4904b1eac28c871b19c24c6c2b38825266a33744cf93fe904b1eac679852514fd1fd61c1874c8f5733cc39293ae868f12fc1a3479d8ad6111c5be8c950ac51a3666d868d19cd1e5670891fa8efb23cc9b286411079160e1cd86d687fb15a490793910737005c1cd43a3855651321c6c56b10cd0d1e1db8efc85c719ac3a242c1843e15e405382c107460e9c6ae42c1802e03ac01a423f802e20f4707821f2499082e0ba81550321076617581b0833f0f04a954107a9be057407c80fd01d61fd2013c03f047a067c04c932d1049008e00b866b229a088c93b86310da62e4c97a4017804e008c00b891901fd037e1f490aa81970e5c1dc40c78576452205bc6ad2581009e013892080d7445c85085e92261009e1c68027138d019e32c900a804f009c11f83fc80cb07d46bc40598f2627ba013c23f25ee08fc02c8067004e032c06380650b2604dc5e4898e80cb01944c7406791b6016411f8a07145e1ba44f389770af624d437f89f680b3236c4f3823f145e016405b4065804e019c032806a816f281c295898f016e21bc2cd40b7804e019c032857b00d724ac37b8e2906f6455202cc23f140e28bc29586e922e625dc45388ad114a22bc42487c30fce)) (q (ReplayFast.packedGroup 6 0x190e2e282338466460a31ec67f0736190c31e80c3232547ae978850e9c27384c6934c658e3631927decfbd23d634827f0c66913f63f842f251eb87620ed46854fbd87660ed467d4d039a063ef2772cee52205478632f865d1a15477e3a385a0a3a3197caa548678e3e219a7aac7211ea90eae53183aaa3871b6c98f51a59ac621cc19551938b8a3ea48e88686a30711144fd51818a4a2a4a8bbc6731a9545ce4398c692586145a455c8ab153d357e2268d5ea2db1c6c8c14449984a11244a851698e3a32a28afc6611747197c32e8ba298f331e437e513f8c5626ec89f4fbb8c563eea89fc547153644ba6e1c6e91b8544e633f8ceb226544de315913ea26b1bcc23785f89f7726ec1cf4f05895a134262fc92500624dea531ca630062116259fcb3f16b11696379952287e3317c2d283f11e093ee67dc8fbb07d20fec89c4fb9a26e3ee41f79134a1631c7c2df89a694a7249c5d9852314a542a601883d09653130425e8b288f37311c3cd4fbd99ae12fc67141bb83761f442fc4a7594ea12fc53c4fbb9f760f8c7de4f8f8cd2445a7afcd3321612a0e26084bd1505112622480d29ebb42a47be47b58f6a3e3c7af8f5ca2ab1ee4315513f989e31fa88bc575092143ce2b7897e8bbf428408b90128bbb43cc2ee85df223943ce84d85db214d42c688b913f1f6142a684d83ef213d414ea70864aa04f135c3724fe1852608b27e7cfa90a2a53842e291d09f9b100c63f4fa98c9618c4047839a912701541e840df81be224a7c0c0cd0325093e1278fe09eff4e940c9489391263e0a14cc29925d5224e7bf83e31f01037e06f83fb07de42a206fc0df21611b9644986e49f1f0fec1f490268c6b3f547e686351f1d3e4e7e78f930c6a3f6a782c5a5254d399e9428fb49c3326741324c898986116c1f184a2989f313c644840707f23ea2644cfb507f644425cfcb9f191131ae9328c6b24f63eba699cd331f5e0fac7d54d3387e643ca68dcd1b22d243d4349916299133ed489583ef22352cfe5978431167d31de336928898d749541f18fa898d3034496e4835906a1a8262ec2bf1ccd0bfe65a82fe98af475c26a4c4fa2563ebc200910a8f831f041064c4d8bfa16dc6444b9389c2185c1d0856496073a7c23789bc95f3235c38b82872979279e46b8915128a1dec0d5808d00ae0e844f389771be64ba2534c6fd114e22a443c9052899f15b409b939084ff0234044826c802b390c2678d9f04fe00521a1c3432631262e06e806e8b37166c70c814c859b0cd4166821f23ba2e4ca78461789c2313477f40c78c2e2be40638a690a5a14942958c4f18ba31ac45c8ce11f92315c1d68c77131631c2063caf90dd235740638c3495f32be45358af90c2e149463086170a5614b457c85191aba2c0c6288ce1075a1b6445c8fc918f21bf49cc88a72926314a581c71918ce195c98b86e71a6631a257ccd5d0e321954a8b4a5b94b6147452f46178c2e30d430b8b031aba2be463881c31e092c0e6ae86e90df6229c3f2861716052d3632e8b4c9d7b0d7c75e514b83864b32898c6d90caa50da865c8d71bbe1c5a862c4190c5542ae299912ea06309b4976826e8c2f357438c86169d83188c8974b63928a24d43bd4acb9596527c0e08b629b0b36147608ecb072e40c2733c67f2261384696883e91f692c0e8f98c3492eb399c4ba498f81a2263a1aec0d5160506061ae818084831b24708423f848208fa3d5c51d0f551fbe2bc87ee871b1c841c6509181aa4b1a80ec6a3203903ae27e80eaa0cb197495940f1866a03c27adc56b27852abe0418f5a8e5f058427f80fc82431cbc395826f024209b227dc4fb155d2c7e58f864a8a0f0c1428350538db653da705c0311c154126377953e868b09cc1a249cb8112272a4bac57512e93dc632a8f70931f03144c74b0380822c0a55ac4e71569073e32c81cea0630fbca7c5021807a53ea80ec7252301362e2318d8a83c307dc0f0400982da0022808c66b29151ade36f86b6921f1c7448749c7a92a271a4cfd41b133d403685c85f2a0170ed41d98a80a013357498b45ff8e4246942ff4b1b80e62c6c28b4d338de6374a68dcd331a354016399873704cd2f765ee851d17b13ffe1a693d69dcb407408b8fa68ac71ba43738c6e827704ec7ff85630daa3b927ffc13b0ac9003e360800e9fe31c7438c8b069fc7348c2928a989f931bcc29a8dd389be548a6c9c03109d22492655cc6d0a3a31825dcc71d0e3232aa4e2d05f1ba5231633688c49127224c4e28fbf07f23f1a5cfcbb91f5e0fd488a45ff89ce17fa09ccb9f0272364a7cec0b5280d3e5e37482bb0a4a49127c6cf311f193d862758f608ecf15cc3a5876681d703ac52c4b5b8e322d6a7c6c1ef0512099a44dc0d109a50dce1b9889a9f0f07ac3424f858a7210a251ac4df0a6628d225bc4b700e53dee7988fc89ec71c7464e4f618dee41227acc3bf12553d5e0db82669eab159c3a24d6f8e3a35ba7a6d02529ad3d2e26f85169e5314d426f92d6984b139c61241b9837218c2787cabd179a025c6864f03858e0d4c03a8bc9131a4814a184efd8a6a54e2759c6e30e42138436b44b7896e02d2751c991006939e62af873b0dad27764ee84249c6701341374e1f86b60d740694cd399a62f32708c6d505e6145a707c29b1bfb0c74136404f84ce013c1354dd3a4ae374a6f5c11101f1) (q (ReplayFast.packedGroup 6 0x25fc5cb87f7023e34e2571cb3516d2269436d8bb70dfa197445391b917de03c48b78c20954f2a9c32e8afc954f2cd461a8aa7134a306c5718c290cba03c428e92a318412a9e38f89a50cda15c449b897f0d821af45538ae296d319745c94b65a83e2f4259acb3516ea19949db8dd4966b507c57fcaa117052b8e5db8bef0e3a0c82566d41f170511c605283c5127503c6223927701e21b442384aa79b7e45942104a83914e21a636d886882ff088c4e7867d02fd29a61da8b34934b182c4d2836b12a706f44a949a58e4e26941b581bd157237524d2c61315c51c9e305866306d606f46ea436b8e4e0dac68647278e4e197c53447a78c322c12393c36b185d1a9e055903089ef0edc27b436b86d619749858c108b9b36fc90489d28b370b5c2e6932886d70dac39382c71aba1d9454186630db22a9c52b83ad0766301c2cd931717d61a9c37385191866397c77e90b1184215ec8c48c348b371c6c3518c210dfa15a42708e5f114e22bc4d285190f4e1edc2cd8c288ecb35743b28d5d0cc64a92393ca830e4d26f62df89bc9507198c534cd5d17251c9e6ae866317de1d9438e86d914ae1c9c5f58aa7075a1ebc28c8e5f241a30823b2c6631ce91d5e33183b714ad0dae3b28757159a184c46c80c715061ba437e88a711621f943e4914b15fe2d944e9829d013e29a41b54b658c262d948c18b6895ff1b6455c8be29507539c5eb47658eae2b3446c8c490dd2184c5f8876522951d5e3318acd0c263754a0886630c26031c3ab8a831df12b36305900b15e61ba406386d90dfa229c6738ae3283e2b3454191b915fd339e8058ce715c5402e305900b0cc62e4a805c8d90cc6295c1d683b707662b7c6038ae52a2e1c6c57384e1134a0662534c3411ab1295e36c8a690d4a1a8c8e247578db22fbc5db87570df9264ea0f8bc48f3b264c295879c927b295c49e4a7b950a2a2c1d88a7a90d7402c43549c58a6627128c1c6650cc62d925c9c7e30d461abc8a44a779ac637e2224c02d0891283e2b48b928c2f15a430b4139803604e2003c1fb000d20163718a7689c717148c1419f89c6067a0f1c721233a01cc0f180b525f2201227dc71f141d05b607a84fa817f05b405f4139818204e273cc7211cf10b0604682c0820f013408347958e3a34aa238c4710f29001e24c8006868b036c1a248bf8ad222fa950c1c31845339e3318aa115e52da60e08dd495e30aec15e8af093a3375498b81c10e362da246ccd5d13a22364673865d28222d6c3f149d191b2339c6868d7329e61f8a46cc9d111b2339c32e930328222d24950852b14814a96a088b37076e4a924e8d30313a2325446c8ce70cba4c24985d41116614c269408b0b193a070c1db90e6a607274446c8ce728d6258457ed41115422bf246cc9d1260635044b0930919521c7446c8beaa6134bdc541530399ce2584981928119514c0e4e8818f15054bde4e990c10112028452f842122ca1b4c1cd81331c354bd693b916508a54aae331939aa3874adc98b50f3876e306a73acc1b076e29942928e7499cf30bc6088aef0c26339c6148a651b6714ac38088af0f6e237a673cc11185e2bbc30989d11b6630d453283471836339c5614db3982230bc5328347183632563718db294bf088c0788f691ab212cc64a479d98261e7452f4be3a3722f8a787c66b255536ce38f866b21e527466d989d122be3574a0f941115b9375680e91c3262d27466d98d5d15de3be480e915f0db2473c80e85d10d4a27426d9d15f185e2d445e681bf1baa063c6d94dd59a8223646ea4db39e1e2f346178b51037e457c6ae80af1b661f8a979d41f18354bbe1db85d6a5db2b745a8941f15dd4bae76c8beaa5bb392473981f71b492d4e61a81c316a54b1e19d902ca50b4a147c641e783ce414a960d42714bd2b3e1538acea567103c20985b2a55730942b6833d1abe2ad44ce821d04cd4a9e3a68c3aa54b1f8c99793dc9523197c54852a38e362faa600c4bd284a3002839d0731f62080486c52a197d64a6e38e8b0aa52b2edc98b4d058e32345a672cce5097a3412247c4af091d460628e9180a50b3cc40f38c42a5071bdc36b851305da01ca227c0a1188e113a66dccdb1cfd2e5e3a58f54966b1484938479d8a4a1e722c1c71f0b052c7e1108b1e962b2e5c58a4a3f968e28fc28f8b34a4f724742494b4d8caa2d32932c08d0112030c8ed525d805600b42e44b9785562e5a92ac44101a549363078bca9883472c6204d21966a183c6904b97854a2e5a923c65f0cba32e2595c65f16554706330865d15a9153e2a794b6a2231334a7e4c818af23202808c691048d2efe32e8bbe9deb0ed477a4fbd86ae47026a6c6551a99276e50d84908e2b276c38a4e11a2363844888486f90de108a346cfbd0d19219636d8864995f1c7438c8cae9507404402690c094eb2a0c53a4fa980765372119c39b046600d2227cfa9011a0e6c2278034a3871a948e15245896a54b291dd55324760c6a5dfc661177d490e330865d172948ee107811b2a1534ee38d8d3a99df33bc66b843119bd48e61db924729d940366e4900c82ff0ca41b2832902fe4772449c501112548de330865d179529de2ba886690d729dc4358a7a91271fac449463d8b8e18f2918d311092118f61cd863d011a3ea282dc3bd0cd21114266905aa3f7034498145418bfa1502816c7212059) (ReplayFast.packedGroup 6 0x19a41b081d10442458404f891485330a640e3802909121be415b832107861334649862b0c1614b418792d121b63ed40e685b320ea0cdc0b1820106be2a3c6d58a3687870a6419081c70052031c33484890df24f2418791bd0c6e34cc649432180520adc14c81c70df20c3c19084cd192618ac493860b0a422c3c86d43618af2028c70243218532071c063866909120f0c2c691bd064217ec7c243218912071c0c582990786031c49b8e1d0ba60c8419b83608ba716fc623928d03623aba2d9c1c70dc6031c334871f23410f0e6498927127a1844a0f43618052031c0e382991c3a14642448579126e19a42c6818b20b60f0c2d9832112320d84731458d8af2028c70043c3838e16342c58029018e387449b84890bee0c8214cc1c70052031c33484890df20a6405390cb0c8e0c3c2e9937907862a9a323c4890052031c14c90cb067a071c2d78805154d0a660e38029018e19a424486f9061e0a6429985d30c6f0f0c0ae937885331be4014830f056e071c0638489126e0a642e984cd031618dc5098ec08c6f311c67845d38df218ac305912e85331be4014830f038e031c2e98c930c56182c70e8701114e212415b90db039a41d414c8a69161e2e421b0c4cd20b619a40ab813326f2246c1e283608bef24641b081331cc5174e29c81c68a4f19a42f287d113f5138e09991dc86c30e6c55688850fed0c2e92285e4838f182c0e342df888a00d20e3c029018e19a438f84890df20c2c0e382df254e44fa16fd0cb263a22e476a42dda686453a0e3c0290df20b7432e830b038e18ac97541c79172071a16ec1c7091215e445c8c93277e14b429383ad258243ac52641c7818e122452d865d038e0b7432e8a5b0e02229c36d94110ea21a8c4e842dd8cba00a437c8a5b0e02229c18586db05ba1d442a38ed085bb1c0445386db0ea23d0452b8ed11db2010c20f84191b090a6615b8ad1162218dc57341c792d6071c9e0871d17de507c5c741c7866e292c36888da81bf4604a1740298c1612240c784890f3a15e416f86e3005219b4053833b09c6229c43c8189038e0eb41e183c1079246ac06f871f10ce2e8448a88d7043a06f406985d3123611042da84af0bc9037e43c896309121e7416f802901ea037c01a41c789121e7416f802913fe2514255940281bf1f9461a85f703864c4c0de8717043e2c1a014c489031e0b7c371879d0af20cec014872306c21e8c1bb949701be171407b87f681bf1b8c3918579031e1e8c1bb9497143900a63ce8489031e138c453887901be0eb44b182df079200a40c480f502aa13f428081c707364e744e592d6838f2d9461a40df8f3a12240c782df0af2057406f86691f1e124c220940281bf12240ae879d031e0b7c2bc88b901be48c424940df85be12243ce818f09be22e4968922301ea00a4371872b12921bcc5cd82990c8e324c94681c70f6a3ee406f82dd0fc525263ce86f905be22e46498621061a384214cc6f3091201d426f86e3053225dc4a4864692ef122403a829925190c863f186e90641254e6ad8456864332841904949852a0acc4a44647aa121b5a16fc48906761e742bc922f0312191c33680a712a61be452f830d227e2b041c882af1d36463416f927b078a46f403d89771196188c76b4ac191ae2a9e98e8ed489c71c0437e86e909c5297e9178189061a44fc52f82af133a2474220877a94bf19b40538579122a235c110821d03a20f1493d4a51934a20224c9ca5f22990b7e16f89d927aa1dea323c64712a6122403a8ef314a2195c4c94a51891201d461a93e7283e29445d88cdd1715264e3f189931b864bcc5da499f838630d24bbce210d8617e2323c95309121e742bc86f90e3e19a44cf830d245e44fc50e86bd0b8a171c1bb8977078a191a50ec6f9061a06240e6866921662a9c50e93970c4642dc9764aada52e3abc1158034943b311c553499f92a6296c380899f114d191e2e385c50da619a42bc90d3143a191c2484a4b888e292a52dc6f91492507c52d85250a56304a553c6691d5e17949b59254939719a42c992f1290d236e38f8579088e49b483e81370276236a4cfc99f17e62e3a4cfd41f1b8a2fba4a9c18f09111e763ce895311b11e764cf851911b206f4244865d176e1bf445388790bae0eb45c3899f0912063c3ce49a5806638d24cfc8d9037a3d123cecbdd14b61ba43ce4993932630a23fbcaa712ed1f8e5668be08ceb073446c44e398da32ac29388b918a112263058675018e269455687e30912507c61181bd15fe0cd411189d32182138c04480a51232267c8fd89ca89131ba437e88a90db62fec32e848916ea03c48498c2089131bf44568761114e21e4334943d0fee45c4338856b088e12e49368ac109111f8e55680c7134a2f84a0f8b830cba03c463287e28b9b06f42e64aad955a2a845568ae3114e1bf435186a90cba480a571cbf318892b061d68cb6955b19d406389a5176e1bf445388a90ff22b8c5fd8ac119421b6c5564ae3976e1bf44538bf317a92b0691d8bee954f08ac4cf496b8dd22b345db47f78dfa229ca0f917f0e36308233ac60b0fed04e62df80f108e2111c7ad867516fa088401a8139188d1fde3fb86570e324a5432b8b928fef269459a866d154e1b8c2ba8ae3186a2b049f38c7b05761fdc4c4896a8fef1b8c63d82bb27ce32c43fb896b9a8625ac54e47f78672)))) (q (q (ReplayFast.packedGroup 6 0x8bc84c804b1efa00e484680d900aa0e248528899080e52cc3b58777028a424404c904d211608dc9a6438988263df47f5909b113e18941d085d91b16427218bc22f2132423434c90a5062e104c449433181ca4dba18bc04b1efa4f4c2ef422f845e0a4e1f083fb051b4b447be422f9fd6119c1d684b9077608bc14680c312260a4c15a428d893a3df402d846701b2020472b8e591226425c1468237193e1dfc3bb878510421654566839107120c5c0c9816702ee4d2c2ef827d04a61cbc3a24317855e0e4411b8c9f0eea425c24e8e571cb206244ce831704fa094c2464317a12e036404087d5086e05bc0b590a3202640bc25880ed1ac62544a9982c71edd0a364899097093a3df402d80d901020c5c0a488a10eea1f3415993a504e20a1c14687d5086e422c853816f02d6428c9839013205e427407683311ac50c5e4899097093a3df402d846701b2020418b8841107e3b841598271050e0a343ea84372116429c0b7816b21464c1c809902f260a427218bc8210b2a3dfa149d097011602340479497205e422c2458317132908be1dd8f7d211a3fac20f84670ef220bc409809d0d2608dc11d904d214e422c0d58db5052608bc84e862d092d107e9548b6887773fac8de8049209a107c85285cb2136119c020839707762cfc40b441fa5a2107c3ac90a082331e5c08c449d893a126c853898521452e1e95488b4970b119c72888a0970748cc3b4925316d352fc84d4b678932426a3acc75921352d96846904d16264d0c04e4b3fa4a652fa59cd2a929612c4e7be8a7d1f524132524cf1b229d290e4cb902e858b0a940e082c489db0a940e0860f09d9050e223866d24da18c4368821d02864e7251fca2f10ee1dea41ec137044620f2277c70d21d104d609a84ef27390c064908300828715e43bd81430abd2876391921b242520f6126883c8dbb1b74723458d8cda24742c68b6293a319ac6df82230da6414a46dc91d0ef520164e891f29007188c50991328eab137c46d9062862b143428784eb062918fe54484bf152518461cc84651db62f0404d45818db628722a7c80518590d4e373934926610d2e00e8b848643050403a422b8dfa22a436c931722a62e8a0a0c6111aba0ccc2c0814128d6141c31181cd11b208ac7249075071e219a115c6f702821844a3581cd11b2141c2c0862306960ccc433898d04560b1c521838f06410d2e3088d5d0666263411582c70b02290c114918f28d62f241a982d91de239cc0ba82810696200c3aa924f166a4b742a78eb4869735741a98ef106260da416c834a8c231604a3585070c22284c31181cd02b23922308c333131a08ac16385811486083ca358bc906a6141c38f86f7060629249028a3f0cd218fc50989870c2128fe199898d04560b1c2c08a4327fa050438f8a3e94930ccc4c6822b058e160452193fd02821c7c4c1863f147f0e3c3a244e581ee13922c0c581295a2f22308c18f1a76199c6618b39147e29243088b12967334ec3338cc316ba18445898bcb17662ea4a2a8bba96270a948be4611962635249e58b728b0316fc37a82c728ea3acc07e41599fda2c4a0a0c14128ea15a407e4141979205645e481750e760b1c8c781410b02006c01886110dee53ba589cb4f1a922f2a51dc8d9167d196e33094448b3715dc824442f90921f942cd90ae86a3181c15281db17ee4fba108c65b042210bc9894247854a06fc123835117b522ae51d8b13054a2e5219fc15f067d037e06f88aa925f24bc08a40ef835a03ba59ac27503ea493a588c6f724812c3e3bc92a910f617643114013833a07d4009827503b92c1e39994ea95ff2bd4a278b3895972b2ca4f8bf5037e2e5257ecbaf270630523cec7231ea21e72525c0750461217e7d68fb30a9a3d9238acd5d1ba9149e32e871482770cdc2b68447149641f409d86d10a4d073e2dc865522f2073c42e885f0fda1e44965868f18051506339854095f7070457d4ae789be54ac1d688b91a7e338c5a386150cba309c0e190e68f0f17ac3c391f283cf3cc40f38f7a919b1e3492984a5209605c223ac4751199291615282ab14892b8e50f8e150d0d09b610e826c95a3034415a4acda6c2065a560c01b21512ab650f84d494d31bc48ef4a5f895e1a1a52dd09b094a428a51dc2ab054e2b5251bca37054e28ea52bc4e912ae145c2588592949b09b46ef826e94873cc465a83288f731c842b587b8927b1bdc49e4a39895e54b24a9c9530865287636e86df1829286e6d78fce93a347e40a949cb9f7623124dec1c316cd1ac68ba86b119b1141e391850692d730d40e1896a936b1b5416482cb13220a6407c4977a462135a4b5cc35038a2b624a4c6f10dc23d3417c47b58f6a28dc0e18a42927b0b2c81f448f8882123c0dc4937822605ec8128e288a0f0b1c1a983330a0d249e50d8458923714d407b829891b7044434a4885833e03dc49548058bfa30c2279c2c71b7d068635586ad00c613cc30681a08fef34641db8d288fc706dca4247b5838a28e23cec2c71605191e6238eae8c6f519c06546118e3e26f22fbc6f50a6a03dc5cd85f503d20a622e9c08d011209aa2d9c21f0049167e32e86a085c71c7c17143c5814a0f148e943c3a8ae30d21b0c6d50b3d0c861a992d885333d644da41c78052031c33484890e3e1be40e38299067a0c84266862b0c1652848d04321a196) (q (ReplayFast.packedGroup 6 0x84e05c80cb0322426c45c83e12142427c278800901563fac1059099082e3df44f7875d0a62165c851817b0325082ea5f804108ce18da0c8c0cb017210a406580b914cd059e22984592716033c34a83190a1d032e29a80ca82cb4a747be41618bfa180c54b40cb8172427c28090990526002453f40b98172135c0658161213a0f8484c839909e220dc0b28feb008211941dc881724a64c8484d4161817204fa065c0b9019604fe25584d28197032c2088f7d0172426c28090a1213a002405494df1fd5032e26b80b9a13602e494380b92142002424184731fd642748cc80ca820709a481740cb81523df205cc45d09e2002472c841b0a023df484c803d2136241406587830ee602c69e7806f1fd6036c12e908c81530fcc02dc39d093e49449e740098012427c94e8f7d016242842ef817724461bdc02d80a9032e481c54d84df131e1352054ce590012427c058929d1efa177c91186f700b605dc0728ab102be395c8d080bf029202e431c85a7214616c481780a91fd600e406a92d514b24264308909d08ea53f205fc5ab0b62169c67084df0902263ca9a40b9841605549fe813e80b74a747be80b10bbe488c07281770012427c0b084cb0206016c04581551c3e04fa02dc0b9211a4a747be80b10bbe05dc004909f02c2132c08188f3211609cc2d390a30b2a02a47f580d500b640bc31c80bf213a382c88841038012427c08181618012427c0548feb253a3df405885df02ee02e484692230dee03940c98197029205541b4902f02c2425c5a28005131e422c26989ad1172429c76a904d14fa1f720b0d29d1efa02c42ef81770326055481781610292065c91180e501523fac01c80d50012427c1ac8a07233e42748ce90a31e52184452c9098817302e44898009213e040e2d3929d1efa02c42ef8b71244502e694e8f7d0162177c91186f701ca05dc0548feb01aa002484f8193191e05240aa9097168a40bc4c7843b09a6422c45c80271daa4132058c0a91fd64a747be80d500b60204004909f0b5a02c40c9821702ce05e484b80b907c2106420690a52136296c84c839707ae4aa49aa92b10ee609dc13e914f211a52ec7b340b98012427c2d68c570163002484f85ad01523fac94e8f7d0072035472c814901622ab426a84d701a2125425584af08ba15e484d909d214e026c1ce87790eea4aa43e694cb0872429431688e522aa292a058c009213e103484c909b072e106485283e1029216b40548feb253a3df405c8a49211a02c40aa902e817302a47f5929d1efa00e406a8009213e1da43b592530eee3a4c04d90a708ba12bc26940b186ce426c0548feb253a3df406a80810012427c56689130312425c4ec816b214e1774142926681530574004909f05363df405481930b5a01742ef40a985363df402d8009213e517484c8e5902ce05d40bd8179205e428c84b808304ba537c846845d08f2036c13b909d073212846f88eda801302a411780090162064c2b880aa816302a411780091cb205e418b8199187a084a054c22f2136126400484b91cae39641298595062e064414c81031eba02c4054822f04a60c5c0c88103016202e43a583691cb2395c0048299213608dc944826104be423453e87df16250c5e004829b02ee08bc7be85df031b14cc07e410384a61654117909b0932002425c8e571cb2063414c8f7d1eba037408180a9815e02a422e8051098a42645c388428207396472b8009045e094c0c682991efa03743a583692136126403082612512413412b825f02050a666b28c772571094e004829b213608bc0c98175205e020c0bc909702ce475c0cc8f810932018400484b91cb23df47ae80dd187a42343498277214e4ac434392a9298108be0ae80088207423453e93bb21150176026934e80133fac0048175205e040c14c9013045e42647be85df0a02038c0bc9097062e030424e805d01b203f40a4818913e2377c8454103845e012c84c40098532404c18b822f21323fac24b80092142177c7be8d3525a242941f08103212e0a2ca6a4103a1360d9c24e805d01b202040b781032146261485385dd16725312081d09b01b2165c0819259213a08c623191a282071a3c8534009845e426418b8299202601747f580d91cae396402a8913212e040c0c88197041605240af81610b4616bc81787452146038c24d800913e2427484583a10c820a1c12989170461040e11790990a020154246818f0205123618b83910532404c72b822f213215f47be8913212e05bc02e8feb01b239640c9814902aa123481780e30eb2428c24d800913e242748458641050e094c525475981b2020484d849913e2422c14387d1145e429c84e828525763b7a24bc91305f10a660bb8319127a0c5c11790991fd6015414c8d35083e0e24047909d110e3df406c84b91dbe1de4954909b1eba4c8220fcf7d0072015425c83a1213a426c7ae947f1a210a66117909900aa24f418b8feb214a0d9c6ae838900660e8484e909b0662344452c846307da207414c83c119ad0e2602a891306010c5e11790991fd6012c7be8039062e05241c490a1080a107c21bce0b213a516c84d441f862e08bc84c804b1efa0e2485085df24461bdc02a80e5080a05247f580392136516c84e808f124203ac209c08f2136015472b8e590a1a20242c18b6508ba4e8a1ddd1bb14a10e2618b81491fd6) (ReplayFast.packedGroup 6 0x89c5c0432986720b8a18bca5d27610a6657892028527197436d916e852324ec270818d27390a362b8953684fb050401442718dae24849a04269858e336a130d10321fa0fcc7d34225844a4e9a12fc5dd1b0109765af8adf158e071457a42539fda2d445e681bf185d08ce0ac8e3081631ed4058423182b241d2117c7450d820ca2113cafb18e5085e0cf8ea284271cf436091dc8417086c2c641d5988e273a0cac33304360d541964191986a35749cc418d809a039c0ad80f882eb04d4223866908fe1dec55a80a3073608cc1138b7c82e305c432e8c2e82e319746918eef1531059ea41854e82cb036c74a803b10a904fe050826a82533edc0fd90dc82174a7c7db41038dbe4732080c65d01f7070c61c86af144503660e193748167070c155865d1e821f02054c0b9016602a402d865d1ba902e67f680b380b602a415b88ab039a0c448308acb06e2202c40687e511521bf435482d5185d02c65278a61037e28f2055c5710ae60daa054cd5d00b5026e9268ada80b70adc0e68b1502b20c448304059aa1a0f0a020c04100b23f6c100908880b3081c1018f78808343e47d2820520d900461928290801312ac23c85ad09a5000e2a491ac80030024001800119c203f2004c041213e426c00890a123323df41f98041213e46647be800328ba3fac02a8009279e1da43b7878d0eba0164278810101ca039c081901280b3004485080010b2a00242984041a1360044850800300120fac02088430eda016484e805b1fd64f3c0b2405b88fa02aa020d09b0082016c00890a107d6126402a80010b2a4a747be80dd098a11741e9405b80061faa02cc01121420faca4d4041a136004485083eb0932000c000859500820e840cf909d1b1e3fac06c8230808313f4278909b002242841f5849900021654004853110a61f6492988432642427496b858509624e2c3e7845d1fd60364262401180020634001c0b9253a3df401c8003213201540a480010012055481780112026039491186390082427c20f8f5d00b611742318e8b213a023c22c87a10eaa03fa020c0090b5a465c850909d0152426a008c00902d200442d390a304d21e3c92d93e10a9215348cb909c8023038c0b480091072427c7be803901aa00243ba87691dbe026c9e7909d08ba10141d08e8b2141000e00180d502c9000e0a480010b2a000c850801108364b4484f909b07c212645c24011829200247be89b30b5a427a001c1490006404c00885190082000400483ff00b626cc1ae845d213e427425585a724461bdc82a850c802307947be40038002004441180032135004600480fa80074c94999909f0b4e428a000c00901620f8400080112132000c0ca814900b2117423c8feb0082016c7be81e52136404c059809b0ef21dd494788cd04d2290c85140b38162000400483e1032a052402c845d000611e47f580112132010402d8f7d2136106c85081e5202602cc73d882301f705543c9810280b74f3c06a8abe80b3000409f800380b607947be909d01620f84004909b00b205740268003236e016e84e800101620f8400490130216106420e90a121363df407d805b26423fac41180ab0f2611741348c8b205e15240ba81d482174274008909901620f84852810b009a011c0298feb1efa41347b685cb22a1042e809909d01620f84004909b2642208c3c98269205e055400480b107c2426c99088230f2609a481780031b5903ee0089099001205241ae80b982ba3faa008c00101620f84004840d08223df484d8011202602e484e805b26423fac411945d0f26056c08140b99efa426c8508167027d016602d8fea8023000c00840018172426484f80030022404c5b380008023015407280fe800302e484c80550006426c0008169205e05546d6400180b2428484f80b107c2002400080110ed24a744c58f7c8023494c3c683d70022042a05cc20b213e02e4809800901f6426a05cc17703ca064c05c8f7c81f73314a5f4059a13e02c41f080030012064484c8055082a3df484d8129042e03ec8db90a301c2404c02c81708253427c7be80dd213600240a4815d02aa3fac8178039279e1da43b581a70eee026c76f845d213a4dbc19880e1202605a4466812927b6428a0c8c165000603f405cc009029205740c840b1801202e484c92d11efa02c45c1909e841740bc065c155259d02c606580b921324b447be803d213602c43b49253116a46c452d40b18012396405840cba5a2032a0cac00301f906464d98fea8197241405cc0cb0171059e004848308e63fac054909c8197000c56040b994b2000e84d81670196428405c909f09e200241f584df000603940c8859721464b440bd805d2446142c7be8feb11a2064c10580390152052407b9099086e427449083890825000e00180b9213e059c809828d001227bc3c98269295a40ba001c0cb214202e484f83eb0932059c004920f0426404c28785910b1e034c13892d11efa0374001922702de40bc84b81551cde0d540ca42138196397c02a920f02ce428405c909f0322165c85192d102f60174911858f1fd6065c20f80d306b20c020c8c0cb214202e484f83eb02ce002453c416783220f8406590a10172427c27880091cae22e484d821301ee03d43048d35077e3df44f787930eba14c42cb90a329be05ec0aa8feb205e02a4134909d2026023c0b383fd125d))) (q (ReplayFast.packedGroup 6 0x48fa017c111059600bc37b82ff294500c6389811100621bdc44f923e800b431c87f90d51ff2001481d431986ce023c046808b2082266c89142e18b6601d2024c0570092108a0ddc6f303750a663798d9284e32c3c64f41cb9216264497f412d88420caa08ac1b11ad6099a02cc5291cb5006e00d8058814714fc3f440598dde481c02c401b8036028c0c78b488147028c3a4801b240e1b842ca8115025a1df4a9e8b4d04e104b6903867b148204b428f8b36825b04b425f8b30825b1d24595920726fa0a640968af716962cb415d83b723c504b652086ef240e04b42bd81cb0ada29dc77341cb8396313457f41cb83962bca14cd2070cf62cda08ac01b022a0a645208b230a5216543a486ef0c92166c1e58127164a12ec26b89308533006c5208b230a521a1c2ca80a30e92481c3708298822b006c5208b230a521a1c2ca80a30e92481c370811505331df4a9e88cb280a09c67f88298822b045452084f1164614a49038af30576049c8f141cba89e2c9a08ac4f10dde481c22e8d93079a2c8c22e859509ae155a051caef0037481c3778dd3003603f202ccdd301f9006e138918505c20d441bd9207230a1bbc6c9874926fa0cec18c92d10efa19242fd8759039650140c4818f090a3bcc051802f003613ac44283d1252246c402c40a38dde364c9be8115242e03fc00e847b09aa0154051848b295e169223dc0d10a1e12d40f6927e80b30fdc67481c300b10c66903818906323e243778513031e062427391eb0e924df427384eb240e063c0c486ef0b3617e4287859301a207b400e80fe882b19aca1585e5036216fc32285f886a309c417083511a96481c3a486ef0c9219ec2fd865d038611ec62d8c55076e13dc35a841488f7481c33d8d250e921bbc32485fb0576070c32e8415259a0edc3f4878b0ba2343c355847b275a040c5d2447b882a0edc680863712850d46170877d0e921bbc32485fb240e1b840c783512a7a31bc6a38bb90caa48021a8c7ef1772070c32e805885c31d243778649240e1b841a882e1185611ec3be87ef186a2fa42768b6f119646443dc9543014e317c25b447b86a2481c33d8c1718562994606847b0a3e17aa23dc7490dde19242fd938d10da237c2f543518e924df4532835119d201b423d92d10c02121c0c78fd1098230a2300ca650a5217ae0c78c28890f461419d857925a22994674806d0e921b8434388cb1c2e07345b684871eea0a947a98fa1047a53441438f9088f71bbc324937d19d229942cd8c0b0796305425e852307623f0ca5a893086a31d2423d85eb031e4df42cd83cb09ae2eb46008351163a45122f5c74926fa11ec2cd83cb14ca2ff42f5806d0a460ed49688fc288f7063c3a4937d25a21df461a8a650dc230a43008bad0d0e232c0e68c0700da13047ba847b13791806903867a8bd7166c6044351a6fa11741d9859b09ae0f2c8a2427184e217643a482e18dde3952138c27111c60b84903867b06a217ec3a486e1179a16dc0e189df0d1e22045bd87c50e2218445bb87ef16f10d4690381bf05ae1fa43c5860106a231d2170d207230a238c33d87050bf609c43aa868f05c21d6435b42e183b60aec375834105c21fc43f988490f3217ac6a794d3275a15b454c8d2f1a82489469146b78e921b8435b856d06521e1c6a746b79a1a1adc69741cba836072a35bc71b1532348c26c818f1a82147c9129029109a211c65487990ec21adc2f594210b6a51bc6a747598e92481c37088cb0efa46443dc8c5f00e51d569038c75031e481c63685b713be21fc3d88a6b18c2147c27a86b512851a3e2db81c313be393c4404687a5a2136a33dc6ef1ba509c6347867b186a1df42ec82710e921bbc32485fb240e2f8460881db0d0e30a425f90bb09ae103c9fb90ad21e630ba347c67b186a1d2437786490bf629949038be10d0e30a428f8dd318351a1e9d68c2f058a2dd233dd1850ce61764316867f04e2481c1c58189031e19ec85f90f703ea07ec84392fb1fb119ee3168a65063230a428f85d90cfe485c7098bd903b6405c08b929d0bb219fc7098bd903b63e2a138c7490dde192490386e129c607c40f98d6b003a00ac0178033036a0344590827109be03fa27bc3b728a613da32ccd2b1aa91906a088c3482c3058454a863d8c16355231bca870a3e33e2308c2d30d6a48e22efcc351aba46ca2eec7bd1481170e19e82e28b7b357437e406380c61ef467445b1948233a453280630f7916be48f90928b571ccc526459797fe47ca0b2c20102c904fe19e813e8b1b1c8450e426d8cd609b22c2c179126d153e30592148a63170c6bd450b8e464da227ec67b1981113e335844e89a316fc8c941bb8b8606ea265d06f24f513163358b1e8963196460142498cc20922250c5bf0c7912761f08a528937050478144978ae61bbc37093d109be495c42281b712551236216880088ff00ec4518b3480cf16f4033447b8cae185477a44799092488223ac65923cd117e4d08e0308be3362233c6df0cc21d4a232c66527e5118e15282a7162d114e2d68aac8877291451b443784be2d5a20fcad109a1105632e860f03861f4a209c61325411046a8f86ab0f790ff630390da87873e543868fa287731f948a54399958632a21c4cc87194a247c9fa435da8d21a72199c4e10ad2159423d8a0e8663369478e83e91e0d0bfe18882fe844f) (q (ReplayFast.packedGroup 6 0x21141e78035036e1c5c01841938e4209ac1d0937a817f02fc353405d80ba33840c9405d84823384088831d014a137c37185771bda03dc28491d5047e09a41358c3b00ba09bc8ad844084d701ec915807284d347546708005005e1bdc3718269014e3fd44938c890866116c17f839e84d3044c088802f0dee0c7426f86e31bfa09bc13493b90f3a087c9a24269850e52f4801807a847f03dc2bb81130222001401786f709be1b8c3908eb3047e17fc2af8eff268a270c0db8dfc84830294315416d9f1a0df418140a582da14dc26f8991014a001401786f70062090439486cb0e421c3c13483c1014e4dec7fb426989be1b8c9f492828483001426f86e30dee029429b816d132200c4422801b27ca499449581b70e2e4ec4120810704c9090600284df0dc61bdc052853702da264401888450482006c9f29265125606dc38b82690e66192428993572646261c2fd802f256e03d458185b5075a0a74779826b17de0e641c4426ba56e49a461a8c2f0b9e21e444a835c84d30c740b686e309be1bdc9f280a50a6e26440028031108a006c932892b036e4af456682668483001437b86e3014a21144c3853709be264418e803101ea006c049870f07e2506439981af036e06d418082671bfa4b6c145818d0226230a018c03101f105b628180a4817f00743f140a58a6e001401786f7063a137c9e893f72a56397c39f87350e5a1c3c32489870696355c3538a0b0bda3e249ab8268800b00bc16382c9000a029405f853502d9029618e866d014a014c818416d800a495c01782c7059202fc29b8e830a324adc77982b900a603dc1b58d031d72480c61440c98c56313a05fc31d09be264439f85770c9e1a9a002c2cb05920b1c367802f0dee0c7426f86e302da23140648035048214ccaa4856f1c1626d465694df25a2417c3a29049017e546c0a4868b0a1a3d7c32982f305e233a412d9135217226141328005037a1c54677425b9036188489c42418592032412d819912361b3c18e816d118a3854120859b062109060b6870f04b609ac16480c90332246c367831d118a512450f8653058e00bc1488ef30d0a090440d8621225644cc6818a7519d614b45f542418596090489a429184b6032450f890684d7096c367816d1876066212dc6cf063a05b446282c9058e00bc12d8c3b1f02551c0e8948484b70b2c07c826b2a3a0324367831d02da2314164891b09ae0a4412d88d90c5626ec1e6429181920b24367831d02da062413582cb006a1b4c37b84df0dc60e4c17b83590892144c2808a5684d7547474182c90596032401a86cf063a05b446282c7005e1bdc173838b237a269446c8caf04d61cfc07c891b0c56546c0fe8519168e51ec597426b85920b1c367802f0dee0c7426f86e31876013c7c094bc81931b3c18e816d118a0324a0c951d241e0b1c017826b0c5648f41bf838b063109ae29a920f018a030426f85931259032616580c905961b3c37b84df0dc60eec932416d89be05b429985a9125905b6399831d02da24842e98391283105b682f82910dc61cd439986cf05be2e840c482c9005a246c1bb82cb058e1b4c01786f7063a137c0ae8cad04d652f46e480d105f213545b1816d0a12244416d416d89be37e46b0816d0a190b7e26f83d085230b2c164838f283200d4164802d071e1cd40cc891b0dee0a441e085012a350a4639a838f27a20c42017c02f05be0b9414882c90596023c4d2803485bf0a4401782cb05920b9449a808f006a03e49fb871f0cd630ec2bb891b0896338436982df0dc60dcc325821d01a606243a64441872216140cb43738cd61c7c18e864509ae21d43a688d9090d0b9601786d305960a4433586f709be1794319808d043a0b942808503125a144c07c84b50226232433586d30bca12d4163871f195a0b6a172c291005e0b24165866b0da618cc046895700690b7e33582df0c66023401a905f078227fa16fc08f05bd0a463358055009a495c14888b90aea445c249844109a90a46017805505224f4429b87350e1e0ba417382e516210a4601780f700aa014c33586d3009a0a4418e826f008e007c00c84df06e614d4a8085e50dee144c211811313b10dce01782c700aa014c02680f705220dac92b8047063a0dcc26b866b04de1c7c371848b0e8a13fc1fb448b89ae1cd424542918cd60c7413792570dc615a4a0582911abe20dc9e884d506d6122e335871f0e9a121e68189bb070a18ac895447b8c96154c31943d1973a291c0cb41938226064a1e6cd0322550bf62bb819885f71d34171402f8e3e261c2e390b10cd61bdc18e84df0dc600bc1e682fd0a6613fc1e8838506ea0eec7c682fa87a317142e383d107e3506401a42fd85fa1bdc38f802f0cd60c7426f86e3077609fc2c1925707a303dc0cc43cd863a137c371949d0b0603dc1e642fdaa3a00bc37b871f130e17141e890b10cd60c7426f86e305fa0eec968862704fe160c02a80f72a56397c1f888d906e7337c6028c9121c62aca17ed0b10cd61c7c18e84df0dc60eec13f8583078e011c3118426805f1c7c4c381111f1242c429b86e309be1c7c4c384ff005e04442e3866b0dee0c7417e830324c23e3217ec71f06e60bf21e8c66b0e3e0c7426f86e31dda386c11180e7031a20246fe43cd8cd6527438f905f101238cc07c435199c2066217fc5cb19d100c608886f70062) (ReplayFast.packedGroup 6 0x318c75e40e78e421b2c361871f0e4645cc0398a63190206249118a56818b1c84361871f0e46317c039887306be31a4288818f258502fe00284df0a6e0312056c403192633ca02ed1cb0b8e131202bc30d225500ae0028fc9017e0f1c1d680050242015c02e80291aaa00ac07c80e901ce056c70d8cb31a5500ae05680f5017e0f1c1df88b902b60294015892a82b70484002805700ba00a415f867f061a200a056c57700ae22e4907891b02c2309418e866b1abe2674056405d817e0f1c1df88b9063a056c335805d01ea00ac250891b0442458431984b30a2a02b6a6f80a280bb015c0ad8c95017e048474183ad0a6a22e4002805d0ad222fc9ff81cb01d2467c70d842d22d2059c0568d3e80bb056c05f83bf0a6a22e400284df00ba088c97a86d30d8a0cbc6b1851280bb02fc0ad8121078e0efc45c816d00ba0daa0b3c56320122ae432f816682db30b455d8d2d21c6329a0adc12102b635420b0c0bf11720554507415b800a158c6b98d5d1172470a051d35b04dd015e0908005014605b40b0805702b505b60518121000a0c3c05f85351172137c278818100ae12240b68d5480af0c7433580bf078e0efc45c80f5094200ac48d822122c2015c31984b30a2a18e40c68860830316541f080c718ba0afc33f852f10a6494ca9293e9224a4c8488e416d817e0f1c07c80e70c7200142448d3b075a34aa0b0c0bf078e03e407380e9000a048445c815b1c364e240b0881906d505866168ccb0ebe329a0adc0c71aa1028e0908005063a1b8c0ad80a30912031c2bb82fa8147056c09080bf075a355432c8c370d5e02fc1d680a305a9056e09080bf1d060f1c1df8535117200140ad8c2d23c2332c63982bb2aaa329c1b6920306821c6c4e38d2c82b7056c0b381610ac6319c69e82bb0c0645220b0c563061e05820b3cd071542314a0b0c65f1aee14ac0b08b9282b7299461481671b66302a090c535000a19ea062c6ef2a4502fe3048ce1033200147e485350036188c94e8426814b00cc02bc66b0b8e015a015c66b00560234061920f09a211ea02ec66b03a206bc02bc22108f5010601a89192825001626f802f000a010402e8535014a02fc37b851300ae1bdc08891bd0325029641b86090e5a014c4c38a0b0a6a137c6f5904e80bb1b8c26f86f7005e0014020805d014a031440d862700ee0e7a062c9a51881017602e80bf8dc61bdc02084df27c90176020802f014a137c02e87210d961bdc03b807b017e0bac1778b1a817f18ac2fa405d8e5a1b2c37b84df0a0a4b4403d926104c617d2020c005005e1bdc26f86e3018a017402040ad9002342a02ec02b0112497409086d68083031402080bf0c120efc26f80f701ea017405286f70dc600d40568f310ec60c443958e0f00f502b602e80a5000a1bdc34f802f008202fc30484df01ee0efc07a8035018a017429a80a5000a1bdc3718113015a06dc37b831d06223a1c0b691dd044a056c8ed416da67a012c53e8623047d031602080bf0c120efc26f80f701ea14d4002904f1dfa044c062803503d206ea062c05d24c902fe020853509be02fc2828991006102fe02085351172001401786f7063a137c371873f0e5a15bc2b48503130e02fc16680c50b92007c882850d23363c5a062c53509be413c77e919b2752108a02ec02f00ba0014062898724ba010429a88b90dee137c3718a0b0aee246c0db898d02da30949c892191386163c70c416d89be1bdc02085350a261b8c01780c50dee010445c8005124e01744c3925d1416246c0da80a503ca188c45c88d902d903160208535005e1bdc26f872d0a0a264401880f50a2602b60f2819280bb010429a88b9005e137c8278efd02220174390944703ca09aa02ec0410a6a137c82781111172001401786f7063a1b8c9e6805d12362c0c9ff920513222f2439f80be80bb010429a84df209e044c0888efd00320314907926f01f101060528005005e1bdc26f86e300ba1cac336898703021d8c12086210b92007c4228ce109ae19b496887a5174e1b940568ceb00822c8a120c181000a017439589870cda029426f86e31d3e17b49d88dd725a226ec26b86e519d22c8c12088d91a0630140e190808483017433684df000a1cac3718e9f1bae135c05281811376261c2f6926517360c441b583cc83030174336872b000a137c37181811d3e4ec46eb84d7048217cc96886e516463db44a081fc830300bc02e86f7014a19b4310873f03024b440fe8b23047e546c2999527204d08fe33f8436830300bc002805d0e56261c37b80a50cda282c39f818102aa4e420c0c6e3124e1884968816d11b20c4420f8b9f04b505b633f8d55057e097c5aa8db714760c4202ec16d003a00bc18e804d206209bc14e8dfd043603dc02a925700ba09fc05286f709be144c7a5851909fe15ec0c082a309260dac6818d151a8a26ec41a416d80ba0c7413f80a5000a00bc37b84df0dc608fc6708269130e05b41438763006a172407381eb0a2613fc3a287f51c4a3b148ad8266850f017437b8005060609a44c392db063a137c371851309fe0df43a2416d800a09a44c3805d063a1bdc37180330b82441427f8745050e4b6c37b8005063a05b2143c31d04d200144c385c100663e32134d1d5014a3eea11fc6f709be1404289405d863a09fc002802f0dee137c371811100ba140402a91d50326))))) (q (q (q (ReplayFast.packedGroup 6 0x34ba043c3c31f4102166108b410f7a1aac35793a08107020c11e82431ced020e713823b1c5502061f0922c80ff40441084059981e2a9404b8b728023004450b892329ce25b2011c8a70db245ba008c01100b226e46d1879f10224924491401191f628c402c8011004626e403f8a0d010202144a7896d0dbe04f203fc07f004601d409d89b91412253c0438081010a09243eb87ad1bfe275203fc023129e26bc041808512da2fe449140238046039c0418087017e056a011c0e702a204c40cb80230af21e8c0418081010a033c0978fdf044646b496a83a112ea03a2011c7a300fe021c040808513fe09147f78aaf075a008c10d812f11b628ac4e48a170caa390c2dc860d07a904c60ab80e782a2039c41e8a1f017e01fc09b8aaf010602140408fdf0436050c03f8137155e053c96a94390261050e2b687a3087e02fc098817b136d04c62b6833d026e37cc2b08ed50daa09bc4768e7e81cf039c0a88167026205843368087010202142238143048a26b47f74167955e111c0b0c087010a285c6e68a2a81cf05445048cad13aa2abc041808101ce12fc22684d31fc9056e4d789f913d2366c43187c7105a25b20a8c0a702a2055e0418087141227e44ea8e2f017e20cc6e089e882a3055c2b68a0902a2029c0ad84bf13a9056e19e86e10106021c04290432066095c12892ad205a40d48238691207a1c248224151a6e6467a096c4a124ed041605080a7107a04bc099822313a6075405284a11435039e5158087010237fc419878925c6197c04180850c760c7c4d7401182a20cf49d680e7010e020404287230e4215540088dbb025a373a008c5551a6e1c8439180a7020a004411a807301a23582082c555243e021c0428de71d1204146428e8e82a3020404281510aaa4bf497c8dba82a301640738337067d04f6124866122f504b6974858c81cf053c516405980b2039c090c53b0035039e50880e7144e390c096888e81cf039c4a58081010a259c508812d0fae27f2073c12100b21d2c04080850672325433589e3025a1ffc07389a9044605447aa82131b7204f4a53415191f2020c043808113e6366c43187af02a104b609088f9010602043cf81508243063c02c40e7905a259a02cc05901ce28c4090812d003614dc4f4414b8a7a006a096c01b0a323832090c01b0a321d24370808112be14dc29e89d7137e053c09089990a0e25f40968805139a34c4477412d810e020409641218ff620b2073c059140a27b400d85190a6e383468e405994620164283801b0a321d2437080830102039c0a7850b258e15ac090853d02b6052c3d491f7109613e427a86b505aa25641d8895a82b7021c04088e711d204b625d83b109f21544235412181060204614898108da23c2073c0590a0e006c3a486e10a6e02044ae8979029e201496388ea80b326bc00d87490dc2020c040814f258e039c61488e10a7a29944ac80591cd60542073c0830102021441687fd0ffe1e443cf815111e238bc59d866101cd03e62f78ba681cf23a43dc88dc81930c6c94c8343100d031637c80a8815b02b411b8252815b35743328dd480bb19845b64041802e00ac00284df25a2488c02085010a1e413c49486211f99010600b8350805b02940e84017817e001400b830d01f1005e00280c9005a1b8c01580bf018a137c07b92d11bda02b433580f50942039c02086f300ba297400b8f0e81f3001401580bf25a2032463f92b51bde1884733405d800a0c7426f86e30de642c402e82d081cf0c3c07c80e7030a2a3c2968fb100da3062073c35f061e3e9c88180e70b6229942048aa114d503e61af830f18c603e413085b0815b00b4064802b25a202fc00280ad061e031c54f80f986be318c073d2231dc902b601684df019237b401592d1018a02fc00286e3015a067c52e86f318fe1884201818f09ad02b600280c9005a010426f8ded018a03d401586e3015a202457c8316815b00ac05692351bad02b600292230312137c18e815501ee03d400280c9005a010401a8ded015a185c4d58333014e267405140ad8192143c26f80f701ea0014064802d008200d46f6802b239246bc3bd888c8083137c8c3904f119d00b626f80c901ea02fc18e815501ee00ac00280e7005a245c020887320463bb2016c4df25a203d401689250d921bcc8d2812d0c42143c25680ac81cf0c7449286c912e6060c73140c98192140429980f5017e0c740aa80f70aee00ac37180f901ce19b407440f98cd60b8c2509277044645943a6808f08423da2073c0c901ea02fc0aa80f701ce03e4519804081f302fc015853301ce340c26b80c90a02055426f80f725a203d400280f9024219fc31482bf1036459a090c02d0de611bc1d540f981f20c3c6358cf281f3065422440e7800a031a064c50100564b4406280bf000a1b8c073835f18d2533c06440e78a0214cc01592d1017e001407380f90cda135c064cc7f061a032207cc0c50aee1404299831d005603dc96880f5017e001437180e909ae04840ad80f9070a44da0add1c708dd048600280bf005631fc01585330aee140407484d725a202fc31486e481f3001418e84df0dc61bcc4d382d1035a3d5a074c0a712ee2512073c5010a660c74015857725a202fc00286e305f60c3c0638c6321f63e9c67983e921f9031605f800509be1c8c38f80c50a661404073830f018e) (q (ReplayFast.packedGroup 6 0x36a425383d92552143402d8d7f0d7e12b407685591ad205ec46a81eb0b4903b6256873b0dc61ce40b7816b1ada35c48ce85a701da156c26994510921035e01f83e10522176402d803b01ae3a9478e8ee30402036c13b80710ed2497c0ef8e610bde3c7c1a282db1d0a3c64046828f10ed035e01d8291007e02f41f085d900b61af435c80d7081e3ad477885f5270a080406d8277052e01c409287691e86494c51793d71e55035e01d8291007e0f842ec805b084e035c750820101b601c43b4925324be077c72e85ef29623c22092c17302a1035e1f085d900b60e5c06b8e9d05ba07dc74b8e530bde3adc0ce828500b600440b78de901ca049216ec03b07c2176402d82a30ed2494c92f83d90176129c72985ef1d6d0a8e1f08071033b041c16640d7872e00ec1f085d90402036c038876924a60f6a05ec3e10bb2016c79e8d9d1d623c54207803b0402036c7808071072e1da4929925f07b2129c79f85ef1cda02ee0ce80bc807f097c3708063054600fc3158f3c807f018c12f805b0dc60acc6bf8d891b2209dc03083e51b1a0f2c239848308ba36546b4849f007e035c12180bb02e646c46d042b380c6016c39e86e10dc61ce41ff83f31dee3a941e5848304de371c121849c854735d471c83f31c890a4614885ad0546097ca3e8f431de205cc6d28e490076016c75a820104ee036c79e81511e3905960b28e9082a30fcc252815082cb18b40b242918546097c14884d711360f8452f947d05b90a4612f805b0e7a1b8439c82b304de120c9b9829105be018c310833085bf0a8c33f825f0dc20f8431182dd80b6369475a8e491de23d0c7a380db040200ec13b82db82e612a40a842d184020b7404e42cd80b6036c06a8dbc8567097c370862304a63922151c6e3245e12b412f805b0546037ca3e8f071b4a3ad472480db040246c42d384d307c21174038876b0eee02746ed93731e56408478e40df81be36340218d7485471b84151840f0c410a8e12f805b1b4a3ad472480db040200ec8d888770b4e0f8444d807108ba120c3b58ddb0eee0272148c6bd0e7228e42f2428b8312034a143c5f5286509fe2ec8a1284d3013c0e6425f8dc62a9a127c6e1137508ce37183a108e60f4a0f3c76924a64b1206fc03d007638da02dc1e70d721b04127805b01be4c32089c4cb11b1037e1bf81e680b7093c0f386c104be093c37182ef0222016c76a8e3080b708cc37081bd0c56093c17a873d03ce0bbc02d82331d7e17bc76e8ebb02260a2416c83690bb21b84371873907c252c4159882304fe4d8c4d1834f1da6142406f8ece84bf0e2c1bf8e248467079c1c5805b03ce1af437086e31dae0d9c6ae823313761a0407e92d5031234244ec877b253a2772119c6e1039a08ca127c1e7049e00a463a8b5112ca229c3f291f3185d093e37086e3186e2d746a881c3049e2a9c718424f8dc20c3211ecd5d18ea094c117cc23185d079e46081e715a21ce402d86bd15521b841848ebb0e761af439e86bb0e621ce40638c63045e06c49e2928c83cf1ae436086e1056a0a2c1448e8680b71b8431186e11426016c1c58ed680b71b8450994a126c208f402d86bd0d721b0439c809f049e079c6ec933d1d0d093e370867f057e3d1a11ec23d2866065c453824f1ace097c217823d1865097e3718d24849f08f4a1986e3032e229c68f8d6702e242ba11ec6e114261af411e87391b5e414c12f92ad049e3d1a12fc6e70d7a1ce411e8daf0c5a0a7435c86bf061654b479585e5092a19c452f8f351e3a14341ce851904be1bec40f88ad1dc21d8421c84610d39097e78e8f35264252fc1f085d500fa3c1a127cf311ce617a478e423d9aba19fc7a3823d049e392412f82630ce630d40e194da84c719cc6a7425f9aba19fc7a3825f04c345dc6a3425f9aba093c724820f0dc619fc7a38e130e761ce406380ad114e21e44448b5312c651946cf83ad1a2610b47858490847b357433f8f471ace0a74748823d1aa645dc31786e31c26357406380ad114e22b43b0842f06b908f63398d4f1aba359c11e425d8baa018a12dc6e1039a1b8c1868d831c6200040ac825d016207dc0148b331f2e2baa12bc56d0cda029c22183bd0921018e5918063180d09461c38e16849316e422f4241814213cc1638e1f1c364594099839a847f5094614423d8426031a11dc4210b7e459211ac0d704860ab2118c2b720c10896046808f13f5084e32e81ac842305c45f541e597ca1d420e5cb29164506ee0e68230835b1b6498780ac833f21144ed412b943e04aa0cbc0ad18f1008e01180ac83271b6484940cf838a033a0c2c6d51cc5060e90186b51c11017632e805c830302b445386d902cf1d4438d8084815b06040568ce1075a00146ae85bd0d521a940b38bcd259622043e2800505aa2dd20b3c181015a33841d685bd0d521a8c3528d5d02ce30bc3308cd882cf198490140ad830200140b38181000a3574380852b14aa02b454c41819aba1c040c08525148205c47f1941114c9060660d8d230b7a1a8c3de8b3682db1ef460d41679a8202b45e241618dc6056e8e591fc82af2c2458280ad15910046008928a82a300449ae4109802204220a7c0112439050e2318b9905562b7209ed257006104ee37a8ffd1f0e17c2098c6cb280e4d6403941159c0e07ba073d2d30229033e332950c817f13bc8764085810a) (ReplayFast.packedGroup 6 0x56423f80a905b200a2008c00900b61cf4370873903ae00443118a131e62369475a8f35007e018472482670402056456b8ad50d260d4a030c05b0e7a1ce40d48268807f08dc0e6805b1d6a392411c8e908023018401f8009013a00fc05d808300c2002405c80108177002437083e10c56175205cc1cd0bb202e42f78f351e3a39241008c1e81731b840548369039a176405c86931c9a080401d89e11e3d02e679c8f111c8209e4100803b033a1da43b892530fc24f5c11a8f2328c63742008c6e101060734030803f0bb2002405d85ef0c5602e41f080111e2102ee2ea842500c502e606f85d90d7a1ae437085f10c560f843498f1f1e12393443d834d0339020e030803f0012020c04ecda50bde36a43498d988107018401f800901063c4478e85ef0d263c7a041c061007e1764004805b0e7a1ce404e85ef1e6a175403184251d4e09bc7249463007606740418f2a813b08dc03085d900121af435c86e10be218ac1f0809d002202e4784803d10f6207c9aa87770ee6327c0ce8ddd24c6393205cc69300c1004602d93d90dc23ce477d827900223b2418682eb05de3ba40b78df6813b016c39e87391d4e09bca31809d1c823c8c01d8fff033902763498e4d1e5a00ec0ce8083869a4b92030c03f0bb2002402d873d0e723ad47568d7f0bde03747528eb707de018404e8dbd0172099c0d88e9703b20bbc74e8de9050a05bc00881a301063a8205cc05b001200fc75a8ea51d5a01841298e2a813b016c75a8ead00c238ac39e8739012209bc129406180b61b847539263039a3a846de823704e100fe02d803f1afe0024756840700c617ec2ec8ea5084a101c02d8ea71c5601841c04083a8c63aa2030c49916d500fe2fd85d9001200fc34c8f1107ea018c2128ea7040e016c9ec873d0dc21ce4720803b1afa3c8ca318dd104de090c6698158807f002434c8d9880130184041803f001217ec213409b8bfa18f2041c6e30106051c3718a58810702ec041825f007e018405c809b07c2016c22e84c709060b3404e8ea51c560814a36409d859a081c04e8e391b6200e43c0409d807606743b4876b0f9a1ddc04e8dc71402127c1ce85d90bb610e43448ddc8177020c03083e104be016c05d845d08e6120c71e8ea905a2372a05dc08304be00fc03080b901360f8400483670bf6016c37180bd28c2518c0288f0d1c7a3aa41e9803b033a0e543b4925329963cb425780ba817b1b8c0a3808304be00fc03083e1294a0b3402d814902e638f47548dcb0406320c9a18144810700fc05c809b010605cc6ca409b8bf61af435c82970179020e041803f00c200240a883670bf6026ca3080bb9192134a04dc08300c2364412f8d7500b635fc1f0803f0dc235a404d8149028a1de4954827f27ad026e37181472949020e0308d91073a127c004815104be35d402d8d7f01720f8401f845d090635a404e87790eea4aa43e68e9327ae10e46d485d90c5a0a5c3414061849e00fa004c03f06ce097c02d873d0e7202e403080d7095e0a5c00482670106034a004c0b900c202ec01f85fb0d7a1ae436086bf001219e43268f3b1cf216b40d886e1093602a2041c6bf148e06c2004c0b901ae0a5c257825f0e7222f404d80090105026e01f8cd30dc2026c01f408380b6020c6de8db1047236e206bc03f0bf61af435c80bd8dc202f2030c03f0bf61af435c86e100c202f62f88a1280c302e414b8060817750cc01f40b9807e17ec35e86b9050d018601f836710ed00fe12f805b007e01841f080b9081a106406f8f071b4a3ad47248f1d033a1da492992c5116a176425284a71e8622cc7a340b98d721afc4c7806104be1b8405c8f3d1c8a02f431140b9824a01841f0803f04be016c0b58165081e037c05c890901761da406b8e2b2986388a06bc3e100b6067472981f7054502ee02d925324be03b406b80ba81db016c7158e231c4e07ec85a40bb9d4a394c750839703ee02ea06bc20103be03b49628e5c8173097c030803f024a05ac0b2840f01be242414a840f07c2016c39e873904ce02e43b480d70e761b8439c817911aa056408980a8833b080451240b980b61cf439c8267081e0f84929819d01723a049628e84833b0f8471c92c51c6d02e692983e100b602e475292c51d4102e61f086e10402036c139823900e21dc43f082ad06d202e20b2c3e100b63ad472484271e3a080406d803b00e21da492993d71e564f1c484816482d7049403083e104be016c0b58eb51c92109c78e820101b600ec3c08f2b02e70154119416b8bb251f20a8c6b90d7e263a092c03f0dc2369431186bf209e4d5c6c1406184be1b84092862b1b4a39241598f3c807f00fc0308da5083251e2030c03f0522176402d86bd0d7201840a883e1081a10642fa8f1d270a3c1c75a8297072e080406d8c830ed2494c1ec93d7094a3cac7a1808f10ed054601f81258dc21b8c2d6854681db016c75281df1cc1018601f825f0dc24314724403f8522176412f803f07c201846ba8e491c72391420780df1c6e079c06bc05b1c56036c37094c300de388c08b8e31061a0bbc6f14061807e0f8414885d900b61ae435f80d71afe36946c48d91081e01846c68397024a07d40768d78824b035c01f8da5081e36341488d9100b635fc1f085d9024a35e4a5c81de824b36442078d8d072e01846c483e10bb21ae435f80ed8bde))) (q (ReplayFast.packedGroup 6 0x88405d82c7002a021426781ea802b082c11080bb058e0c4c05688a71112216c43c8d5d004608dc12b89e51a4e16e44b1843108ea010c1d7820f002a0cbc26e93f884af082c11080bb015a229c43c8d5d2366349a05dc2c700463d3c32e80ad114e216c43c8d5d0cd609f470d80bb05ee046c09681bd010a10b447b85d08443197405688a70db23d8c3a8420b806e1c9a0e3c2eb298e37220b2c3c105e103c60028022806f03c40e380ad114e00dc10581bd03860594011866d044609f4172420b838e02b44538d5d203a21a201bc1c701e202b4453803716b621a20c9c12f0266029c19e866d122a028c105413584ae088409a803482b713342b884451b2d03c60e380ad1152008c37c8293051e03c432e8193010a0c743a6828481e3197414981c701e238740ad429b8a3a11e2147c1c7052609f4056828f114d0a4e0e380ad186a1c6454140f1815a229c01180f105260212147cbf317dd059e19d8579051d008e0628029015a229c43c8d5d00463fb48d940238cba059c011864115b1008e32e80c50052357405688a710f20a6c2eb83ad0ba216d433a88ad0ec2008c042926d23de19c425c854e80470314014865d00450a6e06280290cba059c05688a70db225ac0a091b916c109d62af808482cf09d433880c50052357405688a72a1e199443c86d90cea3fb42ef85d10b6a49b40b34275818a00a405688ad0ec2357432d88a72a1e2bba137ceff0109091e29c886e845f198c977414f85b200a424486f905ea0b64063862d00521ba430986f901521bf411b88a7114a22c443c87f90fce1f240a78413045e06f449c80c917f508be16c80c70052104c37486130dfa22c43e488a70ff219aca148bfa829f053c30587a6829f1ba437e88a716162fbc1dc8ca882472f1c6158247169502861d8806280bf08bc63a401d85f61cac19d801d04de0a6c17d872b06760074133934704de028446b823708ae01ec21e805f04ea4b7c390871f06d20dec93e807307be3584a2392e11cfa12540a7401d8e560bec19d871f0e46048c818801d2629048e14d812285f74bec03d87210e3e0dec039838b05f6018c17f8ff5227a322217fc38b06761cac051927285f71c8438f845705f651046b084c309661a4c2a542fb8e421c7c39188b9122a4ba476a412d8266088c0968631013e04fa17cc6df116d0bde09b856d044620f47b485e708410bd619e80a884571ba428e8d23005608aa178c3c912550b9619a93a718850b8e336857103b10b7e20f801b0c550b7688791090a9a40da16dc6df0991067e1fb842300c5019638c8064800f001c0cf42d1800e0ca2166c0070b850ace003879c855b001c1dd42a3800e2e5a14bc00725050a460038582851f001c433428d800e1d9a143c0070fdd0a16003838c84ff001c27d4279800e2eaa13bc00705ed09ce003902a84e3001ca8c4269800e54f212fc0072a6d0976003953a84b7001c1ba4255800e2622127c00713ed08e6003855c846b001c9f24233800e232a113c00719e907ae003898283cf001c51441e5800e4f320f0c0071be9077e003890c83b3001c4bf41b7800e06da0ebc0071741072600388448347001c8e5419d800e46820bcc0070e8905ce00386d682e3450c900822682af0b9c964407f82ae2bb45a78b5915b616e498987e906920af40e2807f28bd05ae00386d106c1059694d886882b702b445386d903c9007e00e801f0b91054600386f7177a1b5a09ecc95008104962b5808482271ba462540ff800e056a06fc0ff01be031207fc0ff0013002463a40ff802e30bc63a8a991f2e348a076c0d1091d037e06f80291aba2a8463a40df80522bac37c862b00c6187437c830d14ca4b44a7240dd98d6018a06bc54514d102f63078037055624fa05dc241218102e632e91f08167183c059409d8a52018a041c4bd00c501c61da806280cb19540c140618ade04f49e8405b800e0a3201fc171030100de0e189708023070422840099aba2a8416c8489185d001e94e80110012016c370803f0bb2018403280071afe39dc72993d9216a497c3b4803707c22c643158eb4806f016c3718c8300e238ac01b931d01fd001e030805b0e7a1ce400381cd009e007498e857e80cb004412f806480c301840d5927280c3016c0038e2b002235fc01d80091d5a019401f85d913c23a92003c6e10022019401f85d90012016c39e8739000e020c6cc8d790d32077c6d287bf0c5601849aa83e104de36449eb887b2951020e01f86e10022019400385d90012016c39e873927b2020c73486991ce618ac03083e104de3984641876924a64b9443d8e6528c63972041c03f0dc200440328007007617640ef925f0ed2530c58c80ba800f176400880091aea388c0038e4080cb020c0328d7503f6388a032c20100c9020e02d8d7f1c5607dc7294061807e1764370862b07c201842fd80110012016c8e080831afe38ac72993d903c2320c0ac86e90ed23bac92f8e3e810717641298d751c46001e0038e3880c30044004805b1b3239a47568e4127b207eca6c81de807f0044004805b0dc2188c5098da51d6a3cd473993d904ea07ec3498f4704ba0f8401f875b1e560184724847f19060b643b894a10fc20da4156823704b501860e68255046e376c8a79343168500fe3708a130c463cd43718aa7007e016c75a873d0dc21ce472482670392) (q (ReplayFast.packedGroup 6 0x1854031432587f2018a18fc3e700c50c6e20080628633148c03143178982018a185c3e500c50c2620280628607146c03143018c36018a17fc5490b250bee2a4845885ef152490840858ac2021217ac56501090bc6223808485cb161c04242cb8b1e0212162c591010904de09b8084857f15b404242558ad20212120c4e7010908ee39080848327022c0c9412b9c2a04aa0ead107047500c602a803081db19a407641c785ce071a0b5c6cd02d50226044824082631b0c09840c391724b42060c65d28b102d688381d480f30cdc12a4019811e01cc04480b511fe1c8c06080c306c61c7c052924b0036006403c42afa33e164a046c08d092d0ab636d85268553197484142178aea085a151c60705890a7ea4b8992853717dc7e44293831e010209ec6f309be19a42df813d04fd0a3e0d8867f0c42206c8ae42858c1a018a00fc01f02e509f65c481bf1609099e56180a484c70ecc031401380260002130c15910c909666148ca315d2243a12bc8c7005d095616784e2847b213c65f414f909e053a004c0091aa105c6004817080ff002403f41bb801206ea02cc00900b108e60048a9e845f00246aa415980120562115c00915cd088600487f6843b002469042138012340a108c0090d1908360048cae841700248f04209801248da0f5c0091965076600486668363002415f41ad8012318a0cbc00912990646004943a830300249f5417f801225a20bac0091465056e0048cfa829f002465d413980122a8a09ac00917d9044e0048b5c81e300245e140ef8012335206fc0091a3103360048d448193002463e40c7801234a2062c009193102ee0048b8c815b00245b940ab80122a92052c009186a0294a1d87bd1aa102960048b5880bf00246a6405d80122f4a017c009186d00b619292e68053098c130402589c2021200ac723058e05ca007c2ab1895002600780290c32065c45387e5001200546549313185d00260168025056e073400480ab11b20e441384025801e002401780250df2188c0168029039a0c3485b4025836207c4aa08024805b02ac111866b0012052400780290df2284c311843505ee065c45687c300ba4bdc02f8915027e00b202fc1bd044608dc316829d055e0964104820d13a20de442b90cc80bb1be400780150c4602ac335802f00120cdc07380290612352c47a8c74805f02ac004802f066e3d440a0822304824e9c021c2b5229900be0a080c48013005400480ab008600bc07e4043805218640078197114e1f9400a8c2f04a60b5a01fc5bf044a03341148646801f005401f800f0479008e2b88254801f02ac00782230b7e49dc8b283350e3e1bcc02180c920aa0b3c15680ab11b2008a021c0ab0b7e003c93b8335220e005401f80df0e3e111402183c505c624640bf4043802a00fc06f802b26a5003e00a803f01be02ac38f802900ba003c45c82e318ea350469189650a3a229c45787b70086166425c805f0536021202fd10702ea04e2021c8490af654443a08084801f02ac335805d0672010c15188d9002a00fc06f91690b7e1c7c37984e702e6003c2fd805f0af631d46868d41097e1ba411591ec80bf16fc379871f09ce05cc0778516808702ac00a803f00ba16fc05280bb200217ec021405d807e02ac02e805f014a02b405dc5bf036207b433e82a8815b005401f9389015616fc056928c80bf00fc055871f0df2017c119874d018e13f488388c880bb02ac8838015007e037c2df805d16fa11c409a813880bb00fc00a938900ba02b63388029002a33346ae89610745017637980ab0b7e105401fc05d017600fc02e82b9015a229c3f280f103020b5455c40f181e200fc05591070cd6017416582c905721b5405688a70fca1c7c2b381d9029e0b4c0de836b059a16242278112829f00546174113867a0b4c0de85aa80bb02ac01f80f10b7e089402e814f0226018a0a7c669078a056c4904113807e0b1c0a78113002a348a089cd5d0a42044a02ec0ab007e0b1c16482b9015a229c3f285bf1fc2111c0c082d500b9053e0788571015616fc112803f05960b2436a8533042d03c601f82b9015a229c3f2802901e2001400a9352822700548b4821081e300545e693fb185d032638f817322ca49dc668833524ee088c11c40c78b7e0894066821d0c8d00fe05585bf03d61c7c4d3803e81771be433a80a88157031c05688a7002a44c46a7405f802a0022021c8d9037a017a01bc005015100a600a8b50804719ac5548266802b00540118017091203c400ac60b00861d9400a84890046031c3358435005200dc055811301760bdc04286ff14dd02ee3b28037002a00a40558c49029e2c32055c65d0eca00542448023018e19ac21a833d0c5a00dc11b8c590dd21bf445388a5116221e43fc87e70f9202ac64d80c9183a50a2055cc590dd20bdc14f808480871d9402140159aba00543ab80bb0156064400a80ad11621f244538d5d006e197464d820b058e42bc01185cd203902ee00a80370176341401b92b7035902ee05688a710f23574a7686a50d5602ea055c0151aba1d5c01b88d9006e357405688a710f202ac0de91b31a2d02ae0c88015015a229c6ae803704fa326c13e80230cd61c7c43c87ab045e328c0de80ab03b1082e00a8d5d006e32f41a38a7283231c7410940bb815a229c1db92ab0321005600a8043806e33f200ac0370416) (ReplayFast.packedGroup 6 0x63c02183ad005a140411c84df1172085c11580c3013a136c0f2881b0c4246c418b91628087140426f892c807f1a54a1c4025800a001c0188ce1001207ac01287bb005d00b600483671362065ca82817e804b02b409c80bb21c64a040c081d901da0de41788e6f058a0aba003c00700062aaa003c00309be0d840038025141605040cc4025800a08241638009216202944dd837a800f000c01888368007000c0034021842626ec01240038086000c19080211426188c18681ba8043010c001802d0f46008403a803f09fa0a2a016c003008600b41908009019a032408980df0382183c15184bf054a08bc01282a91f920882021c003031e02a2016c00300b9009631584d702b2073484040218e460084146843500e9001e0548003804a063c023812f0266017c0168003014a001c1ad80890085001e33580211d5620ec09f4003808e00940c7805f005a04dc097811b0012000c7558915008203a2001c62d008e017c1918025031e00b409b812f0e4600841ad86f700ce15cc0c7866d014e24540038fbd15a2000a033c025031e01040048047026e046c074405f804a063c02080671b7e4c8c107821b001200940c78047026e017c03c80a5025e046c01086db140616e436d8de5085a037c1ab877a80cf011c09b806700f313640634067804a011c09b811b031e0024033885d00f20294335812d085a366c06340798db6195c8494067805e011c19382b9026e046c00486db23ee019c05282d3140606f438b80de80cf47dc012802f0572011c0c7933f0cd6008408290c0808f00943918009066e0214023832d0656083c111821f005e0ae416780a50b72019c05a8dfb1115019e33680a7033a46d45b193c914b1011e012809b008e16a402d4047804a026c023818f030e008419b80670daa0cbc731821f02d5019e012809b008e00240c7824d014a16e402f808500ce01e4017820f016a1e2438d82f8808f011c02a85a30b4e067a033c025031e026c126805f030e16ec0428009066e028c0698e6306ca1b243698295005e17e4052822f0362019c06f40d3814a16e416382b3065e08bc10780b5111608843f6906481470a4c012409b804a063c0208085004a063c010872300120cdc04d866d014e067496a91b5048a0eb402a8a59085a246403c8e1b041e02946cf888b0fda212c4b190190439026e1a080850e3600940c780090db6082c04d823d004a082c042871b031e002436d83b7029d026e012818f04160d04042800901360b1c1978e1b041e02942dc80b51116224444787ed10961f243d689632032056c65f843108d21a641b7409b804a063c051809b066e398c36482cf1e2502d623a80de8147062c012409b804a062c27480850daa386c012818f0042026c0518723065e087c10d86d10d8e063c272827301d6091c108831105b9028e1d382fa81371b54197821b0cda029c160835700aa46d2042c0250ae6026c1208084813700940c78021066e15cc051818b05ca026c70f818505e9028e2b98337065a0cac10d86d511920b94042409b804a063c01080a30416002436d8337049a0b94a1c85bb030e02940c88e1f0752034c73182950d92037c2fc809b03620922051c2d1004b028c06f80cd00121b6c05a8025057e05d43a682cd0322090400b82f5044212320bac025057e02d40b2c19501df09041658084804b028c066871b004a029406f843100121c6c06f86db1002005c1104025816a002405180df0cc6009419b866b0446386c19682b90682075412b802f01de06f49a89056816b009409780b5026e046c0518009014a005c074c0df018e08840e740a382ea096c134874d014604cc2bc866d004a1c8c1c181d705c2245446b8193064e03a4379824e814715e4053818904d219b419b819507220e0c51f89e701460cac48e8977059e059452c4025866e1c8c1bf8137057e009406f866d04d21d341c181d7002e0caca4688d6804b0dfc15f8137045e002422e82e3070202940d8837d112e10b4012822086ff0dfc05283818012096c06f86630cd608bc2db80cd02ea1c8c1718a13053e225443c92cb127208840de8c3b25ee1d3214fc22300f219ac34d8a910ce20a7409fc13f1049096e111866b0e46029c2bc8269122a1d3412d829e86ff08bc0668009066e0dfc06f866d0a82213400b80c7244a08e21bfc43106fb18b4004822f0b6e0b8c0d88a131ee1019e38c894700cd0b2e16282cb136d0b8e25f80cc85a30974391833d0af219b409b85a9033a0214075894481f71d2c07d85710c46284c1be82e305a206c433f8f4881f700241058113045e03ec017437d801208bc0ac9521005d0dee2dc805d02a720540174097a41a025c0a9437985e209d2062c02f00ba037c13190ea812f02ec04b80c486ef21ac53d4291852219ba1bacf930692433a121cffb21ae090c838437389460d3c261436d877e0f0426b436b8de6137c2568f12804b009417a43698bf6284c9b886f106d22bdc3078c6e86d3181c2fe8af486c70d8c8cc8fb50b5a44bc1a2911a86c744ac03e8fb5061242aa1b0c6f7002909d61208274839f13640e7406f87c201ba1aec3e107ad0d661f083dc80c7102c031435387c6018a1a7c3ed00c50d361f5806286930fa4031434787de018a1a2c3f300c50d0e1fd80628673101c031433387ea018a198c3ff00c501b603680628653)))) (q (q (ReplayFast.packedGroup 6 0x284181927080431c3426d86cb0c3e1bb4251834d09862f3c039926b24ea17e200bc04f03524012004d11920721534889400785e20bd2002c02f022610440044003800e00ac4dd8043002e2064001802b000e010c00b831d000a1d2c01f929d13950016003802300560c5c0664003800e01040018005000e0c3c0188023001200ac26f9527062e00841b185a50c4100c60038023001200ac67083170041000e1d680230056001c1a88003000a0c3c1a981ad06be43f2011c023000e010405440238096008c33680428047015c018802b0046338462b4043800e0024002820900ba010c3558152804700c402584730906001c02b802b000a016407d802306960c3409e90d1008d0166015803118ae015e0258031000e002401580170006015c02c805f075a063c23984d501a212bc0dc826680bf01642ba802b19c205744bb4059802e00ac003800509be1204334847719c254ac0529101083603d426a80d1095e0dac525862106ea0a3a02bc007002e02a2025c04b000e010401580c50011012e018802b000e001426b85331bae0a6407d4043841205c4017403f80562712018c031000e00ac315403784c6451a018c007000a015a016d2d11f5d00ae29a800509be1694003802b1172076411780090c46284c2db800700121b6c0ac81cd0ba2392c8e74025a0ce0c247b5401982f60bfa00ac317010633fa003c6ef0a6e374c002c0070ade001429b801b05f9001600380050e5a1bdc26f8161000e15d400281d91d06002412a871b002a046c3a980190f3e053200ac0070aea00142bb80af002900662bb8005003100560038575000a07642bb8009002a00660558019027100560028159002900660e282550e36450a00ac0070aea00140ec857704aa1c6c3a18015228602b200ac1d91d06002438d801500320b1c1958bc923ba0d04107824b029d006609a809723f24d9a00ac1d9023e3f744878058800f005450c8015000e4f4401880f500aa14dc00d800509be00642fd806722422e6c0e983a50736172402182b7115619fc01481b520da425401f81f915d5006600a800500322db4003853700362fd40168aeb05424f44049804b006203d402a84df056e115c0128150805b00540038537003600645fa800516da4f445759339101e1d8401884df00aa03d4021805f186a2f9c03088fd1736048a00cc015000e4f4401880f500aa14dc00d800509be0064021802d056e22ac01f81cd20d500b600393d10062137c002805501ea006402180150a6e006c01681cd1a6a00fc219402d803200dc37b84df000a03fc00393d10062015407a804300be005429b801b056e22ac01f90610e1205440bc8b9b005900fe4558acb23fe09f201bc4df000a001c9e8803100aa03d400c804300be00546b786df0a6e006c39b870f02a22e6c31288b922be22ac8a194771595006600393d1006203d402a85370036001400c86cb004b1b4c5cd839b011a009419f86f717be0014516802d8c4a22e433740258da60cdc0aa91dc803300140038537039a4f44049804b09be05441298432802b001c9e88031075a14dc00d86f7000a137c01285b50d6616e400a8067006e024c00c805f186a0b543f4878b00590066158801902a100de26f800727a214dc01285b500ce006c37b80150b7200c401f8c3500be022c047803705e9019e37b85fb103a19243948150807f009435982d50fd21e2c37b84df004a16d400a85b9000e4f441d6853700360014a0c805f005b50144b585d6804b009426f8005000e14dc00d93d1075a01540e6802d006203d401f804300be2cf432e825310c9018600393d10062137c002805501ea010c02f85370dee018445c83bf136a05cc394823b0e1e0bec14b4061800e4f445328c290062015429b86f709be4b4404e84db02e60b24490888506da08fca8d912680bf03d402a85370dee001426f86950736190c70583bf04fe1ccc2cd4043a73e0e6c03a403f800e4f4426f80050a6e006c1d681cd005a00c401f951f0cba010c09b80610bf60a142fe829b2536017a030d0eb0b9e234c564403f89be0014003853700364f441d68055004a073401682b70dee00c407a951f1482010c11d826f05ea24441d0803f03ca06dc34a88b908fa11cc302867f0c4a3fa468d809d15a5010e38d93d1075a001432e80430bf60a142fe829b00bf1eec56b40438db616ba016c2b70116023c1b382f5006e197401640378e36255455b8902804b001c9e88055075a14dc00d86f7000a137c3a38bdf012628d403085fb1a6a03d40e680252a36537c95982b722be057c2c585131f3a4a4c0bc8291005a25ba012c005000e14dc3a381cd00c203d49e886f717be34d42fd8055075a006c26f88b912f60adc012896f117600b68ca8815120100961e082171242077c0f489530261001e0038036804303c48758c28800f0094002818f005a18240108025005a182426f8007000a03dc37b91d5008601ec07f804782b226ec3159074808708e41c78159039a059c4dd862b00fe01b47bb402d800e009407a8005041203dc00483ad005a010c1df8695014a08342dc82608087011c0038025000a082407a818f008632b40c483ad005a140411c80f70dee137c9d8888d2766546c78292d1074a09e417a826b044e09dc38d82ff05720bcc25a9203050602746144047800e0094002820901ea) (q (ReplayFast.packedGroup 6 0x68c40f90c9000203cc95f827b104d011e004928501cd00b60098a65148200b4023833500be070c83891e924e5017e0098a98809f187c9ca402d800a002400a8ecd005a013c9ca861f1c2a32349d58948809f035c002402d8012004c5478cc8802b00548939115068a0c2c7d7807d221500560048005002a001402f802d0e0e442c0018ecd009d00b6885912b063600b202fc009002615f47d78a4100be44ac10381ff21ae4cac000405f800a000c7668707008e017611983ca808f004c023404f8026011c11983768027004c94e8faf00da001a009c009000a4a747d7804f05b23b1c765805d02ee000c04993950222287c70a8acd0bf6187c46a90d71ff650fc76a81ef002641c202ec005253a3ebc80f81170a7a449a029c0090331013e0118053009e3fea029c00902ba0662027c04f2446407a027c009033205245668e151d9a0554a0c903d000650fc0f68001009e014c0028003287e1bbc5108234809f05a407190d7012241c4121814510621de43ba928f0f66069c08789c10e9e3b0a023c0090876325a00ec00700560c5c26b92d1000a0024023870d1d963b1c7d7806d0039011e004830100e63cdc799801d94e6007454440338066246410f9322808700240a18230804b00240e6825302860adc0128030808300240e6825302860adc7164031801207341298143056e41a2003cb51000e2cc40188aee805f2d44003802f166100de29d8004805f00bc577400796a22bbc0038a40806300c433183b70db9001e0018b37000e15c40928b490e3602e2003c009000e06640028747006e19b40f091a91615001e32e8007000a1d1c14392811615001e5a48003166e47c438d929b16b6090409b8006806f002458b81cd15ba3fb40a182b71c5a1192018c003166d00be13186630db900ae0018d1d18523504038828526be51c200ec3010cbe00c200dc9f50569005604981988013001401580150006052c00d8a8b00122bf400e80fc80370014017814b002a000c03181c3151a0026002802f06020054001807b1a3a0c5c004801b0e1a01b401b908108363dda01bc005005e0054001807b1a3a0c5c015800900361c340e68077003a315c039402b800a00bc00a800300f63474004801b0e1a018c0158a8119ee070c307814b062e135c0398077210100ae002814b000a00bc015860f002a000c03d8d1d097e006c004870d09ae0f2c01b402b800a0054001807b1a3a12fc017800900361c34545814b09ae00aa017c0050296001400a800300f62ccc32e806325022c043a4802f04d203f200ac015000a1abc356806322b2006a00ac00500120c1402086610cba00545bf80050ca6006c004870d00c614642cb915f024a017a00ac0050cba197c32a865300360024386804f00c6146498080430b2e049454280050012006c386804f0ca64c0428c80630caa197c32e80430b2e049403d80050cba2cac0a5801480870014004830500c6006c28c8043024a40a491088510f8a0b5416b82b9037a31c461f8ced1b7d010e0028009060a314a020c005003614640c18062805f0014004801b0e1a000c26b83cb0396049c1429146802b135c00a80050012006c386802ba5a201ca011c09300090026033800500ba1d240c7802b04d20024001801b00463474a1a8ce51106442a011c0050056063c001801b00ba00bc38d87490bc617ec13480630a320c5c2ce886d10e21edc3ed88490ec2119c0118cfd13d62ed432f829f1a4e12c41318d22804748940118a88805f063c0178485057e04dc0b2402f86760afc09b80ef06aa08a4196402b800a011c00180630dbe006c28c802b14da2a3438e947b15121df40328a9c80570014023800300c6006c28c8749005632746d3806510da32c446f8167193500ae023802f0086001438e924b0bf6000c03186df00361464042800500c60af438e86df003614643a4804124524c4c005802b23ee45aa021c00500c60af4001801b0a321d246919281008248a40214047800a000c0c780630036146468e8ca3057a478c0a580711a81010e0058042805f00140c780630dbe006c28c802f14da29ac549871d28f62a243be801d280a29540818a40805f0014031807f0bf6000c0c786df00361464023802f0e3a020c68e8085819e51ec5da801d19f9020e00280630106006c28c91e300ba01c2017c0050006063c6518c9d029600ba041c2bd05763112023c18f1a82001400180630e9245a463a8d23289e011c900407fa3b20012004c005029600140c4818f003646bc3a485e30e06135c13484d50af212ac13a807f003a1df419d92d103c6385c9f8800880ff0bdc2758e8c80f70484002401d800a1d2400e823280f30ca433b402f8cba01c40d0802e80cf000c07e4063800a006c29d814b18520c5c5778005003629940a5806d00ce000c28c8c2f183601c432e80631c7620a2033c0050296019a03ac003287d01ce03683011fa5019e142830115d5018606a885880bf0014027825080bb052c002404f800a052c11d871f25a20e7c02784a3063e116c9e381e280b30c6c18f8fc68097012c19c8325069e3efa025c04b1f8a0d4c7e54057a2ae0d247e9404f86e60e7a025c343068e4502004c00905b9011e11d80438ca600aa020cda7023100fe1558a728013217c1a480088063020c6f0402f860601c414286b080570cec15f81788047) (ReplayFast.packedGroup 6 0x134025803e801f4adc166915e80030004007929d0192549c06e401390da1a5a007c0930003001c00780870002004c61984111a95004e0118003016a004c28f8c1b0202348a009ca9902022992000c00f0002021c04f8ed1000e0264399801700d630cc3de8d4a801f0004011802b015a01ba000c0070002021404b807500761ccc39a808d0056000c00782ab062e009c041801300e20c0c02280472219003e000809700ea021401d808d000600ac00390d91d320c0c0104001816217ec0008c33003e001c6a582ab0cba3a64a8940018002008c06640018002027479380c704a64182000c0070002076c01c803d0116003c1fe4039800e00040ed804900d2189420e80130072022c055803b1ec2000c05a84bf008630bc03b82ab1d322ada021c5fb000e010c013865d01b1010e0218417083a01a400380b31a1a550ca538b0680732f8463a80b3007101260038a7d198e029c33f8a5f0026028402481d1008606ac0d7866b20a5029e0538006816b30a40808d40814f0004094810b0bd2401a021c1cd04a6010a04ecf3103e63c9c04590050075021e03a8096808f331c7539072802f1cdc7988031008e3cbc00b40198112144c2878019048101be18b801280b30164037809d010d0286184834d1f5502761a480be81032efc12c406f86160cc47cd40599f3243841a290e480af0c5c01540338006002e0059503001600cc009804d25a200fe02b803e8067002c019405780b2015a01fcfc1228e0ccc89d4033a5a2540c0cf402182da348a00ac08300e20284040400b800e000c00a800b253a2a9c7b9803300ea004c5538f7325aa03f42618033011e3e0c0fa8f9f00c208cc05c80b50a2a3f54030833d0986029404e84550052029c31a899e802b4a74005800300de0052004c009007d003e004800e800b00240108004810f021c00240bf817e0012066c0091c2903260048452818f00240a140c5801210ea061c009191902ee0048aac8173002456640b580122b42058c81d000902be0048ae2815b00248c540ab94d20012054c0092195027e004809e814f0024a0440a5a75a0012051d37100090276516800481370024a0c40998586001204bc6510009024e29e800481231924002408f8e120012046c7470009022e378800481131bbc00240858dda0012041c009197d02060048cb880ff0024539407d80122b8203dc00917e901de0048bfa80eb187c002406180120ada026c70d000900f62f080048077168400240398012312a013c0091999007e0048cce80371c2c0024015800a004c9308f7309863e7c1018fd30e0a187c03b8015000a187c7988265009a50fc96a8114802b4984798826503ce47d443a816301f9002e00d800b002a001400486f126e22b32005c015000a00ec005908f003643c40ff801305b21bc49b88053004e0bb480d887d02aa007c81a876902d2038c3c6810e804f423c86f828105b205240ae8d871fe6007c01c87690ed6497c3bb92af03ba0264833819b1055007e6c38ff300722162005c005003600ec005801300c201d400a86f105ce0bbc1759371003e437c385854301fa1cbc0ae81552a5205240bc8d871fe640d44b9807b2186009c01e407baa5e071a03ac00900260c1c00280090036002c03480130de20b9c03a81c908522774385821504660ada03ac00500d2006c03d4061803600ec030806f80124caa030d0f11482081401ed26120cd006e002803b00261c3430f803d002a006c9308f3103660bbc175806120ce430c86f801f01624c8c1328a6d031a24ca030c28900ea07ba00fd0ef022e406a00dc0050012004c00a861f0e0a1c34005908f217646fc15b8061046a006c08b8003063a405496a943f020e469c07282e9006a09b400f406180d203ac0cf401b800a00240098a6514821c142fd800b046a41440e18a710012423c15b811d0036432c8e8403d8076001c01e81f7001229940018aa700de2b34833403d800e07dc009803b001622742fd859f000a00242fd870900c21a84921803d248d01862fd91710d4200143848961179a00f645c823301f900ee01e806100760b6400a4061800a000c01e80150a7a07ec520806f287e03f455380090292004c16c81fb01b641fc08b815f020e055470a900f1fce4d5c174803900c20694195876b20ba1ddc50a822c80df00140348545154e41fc08b900f01ca29640cf40558432001201dc1fb01b600ec0408b34807b000ca1f8005007a015455380db053a002c0098007040e080484090510e1a1c1430f80f924f23cc40d981f120fe41ec83b905903920b641778115201e038408b816f021100f6553943f000e001406d8013040e0804840905120f21c3430f8cb5007a41fc0f8907705b20bbc807811702de0434037407b8a7a10aa03bc00905562b2a039c0091155006e004801a80cb002418340638012287a02fcab71829013e004812a806700cc85e8205253a3e0a019c1f903ee4a747e9402da242001200ac009060e004e009801520e2299452081c300bd00560028015009e0014016808b002a4c740e682370a7a018c89491150092143c79084a503a205f4120819b035606a417b90c900020c4c019827b26761f2c954835d06b20e742f4911f291244b2031c005002a14f404986ef005a265c88f81cd046e00b400a8ecd222a012424f839d03a20d740cd81ab0352))) (q (ReplayFast.packedGroup 5 0x460d83b71822006438d871d024a097c5f74019956e01da008c003002201c460d401194ca000c60d800b00020024036831900ce4b44343805d1f8500361948079001a004200bc0750015001600580050c49002e0058003003200ac00b400b8016299454c80410bb90066005807f001629048e88a65005a2a6431f80bc802f00b4029400b802e30bc001800b0b2a001400c80171866306c28f8c4d182200ac029400b800600140058019002e02246148c3318360234051831900b63134608400b802e022400580a30036008c049801c8047000c614851f15ca3d8c02f401d8112002c0518019000603f400280b900c602bc01584d31a35006e00180170112028c614808300fa147c00d8093003a2a9c84280b921e9007694e8fd6803701f4307807a8033000c00b8c2f1836002c00c8003002e160432e8c290a3e2dd403b82a706e2202c05b93ec801700b4001801718520c5c05d800a803302240514013a3e2369c0094017802e00b40018007055610441b8880b1a46369c28f8d40802f001c2088026802b060c35686af23c900060478000801301340004005800600040028009002e01d4968804d0796067a002c01700ea4b4400280670002005c0478233001201d4968804d004900260018001002e01d400c85fb009a4b4416f83cb00b2005400480070556020a004c00100ea0134017801b0632002200dcfc300da002200ac1270556005200cc001002e01d48d892d1011e01342fd8085000a0c54287850d24320bbc120801901fa4a341198941280a007402c8073004601c400d401d802e01d4a81401b818a008c18c938e800b000403a804d09b6001422d830b0945006600b807509fa135407e80010cd216fc112871f002e023c042818b04e208cc3cd40178002006400d801700aa032200bc001003200dc00e801b002e015402982bf0af215dc28c8038803b000401b95290002008400c803700c6006c00e81790e3e1b2c09d401da53a00cc0008017039a00dc0668f25253a0072019c02100020b9c1758019006e005c0298519019600cc4b9803526de1094025403580020bbc3958653010a03d40f385810b7e3bcc04080950af6482a00ec1fd000d005e0008019006e014c00b801b04ba015400e40178006000400c803700c6014c00d80c3002e2514a038232802f000401b80650186014c19e809b00c6021405c8017280e051c0ab85310392093c01a8051299a403413240178032024c968801680731c6c2c0915f0072015c75c4039a2da347201bc037003100ae55380a880472b3c0414019810a0244046809b00c6013c00c402180ca000200fc2a705562b1200bc001033e) (q (ReplayFast.packedGroup 3 0x46918d410a3e00546d387251016004a000c02100360024003801900222af400082d90bb215cc0528d73001600341b4867f0052007c00782da803f000411995430a9500760088a988037000c0a480fc803300445e680c7000e004400481bf004e39c416b40018002002a008c0090202001a004c009000d0036312800a801330bc0058011001201d40208253055a30ca004c01900e201dc008801f001600242fd803104a62dd415483090019006600180110cba01840e68077003e1b6c4de8e2d27d9004600c800b002201d403b8c3320ca220443c87c9112a03043388673186a4c641a08d590f2a2fba00cc0030016) (ReplayFast.packedGroup 0 0x5002e00046a5800708220022000c011004e000c0048011003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38678 : (runProg 6 (evenMask 217) (s38678,get4 s38678 0) p38678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7011,(R u1 Z3 1)⟩,⟨Z982,Z4659,Z982,Z982⟩,⟨Z1834,(R Z5356 u90 90),Z1834,Z1834⟩,⟨Z2670,Z6244,Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,Z7559,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4849 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1962,Z5511,Z1962,Z1962⟩,⟨(R (R Z2873 u120 120) u127 127),Z6462,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),(R Z4124 u84 84),(R Z7736 u28 28),(R (R u74 Z491 74) u90 90)⟩,⟨Z1392,(R Z5105 u84 84),Z1392,Z1392⟩,⟨(R u74 Z2177 74),Z5733,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6614,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4343,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,Z5220,Z1641,Z1641⟩,⟨(R (R Z2426 u43 43) u63 63),Z5988,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3382,(R Z6811 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7253 u28 28),(R u65 Z24 65)⟩,⟨Z1056,(R (R Z4706 u63 63) u127 127),Z1056,Z1056⟩,⟨(R Z1865 u99 99),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6292,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z290,Z3833,(R Z7593 u28 28),Z290⟩,⟨Z1193,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1193,Z1193⟩,⟨(R u7 Z1992 7),(R (R Z5565 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6502,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z612,(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7755 u28 28),Z612⟩,⟨Z1476,(R Z5136 u84 84),Z1476,Z1476⟩,⟨Z2256,(R Z5777 u114 114),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6652 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4400 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5260,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6018,Z2485,Z2485⟩,⟨Z3447,Z6835,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7360 u28 28),(R u1 Z42 1)⟩,⟨Z1086,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z1086,Z1086⟩,⟨Z1900,Z5426,Z1900,Z1900⟩,⟨Z2755,Z6382,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z324 71),Z3878,Z7632,(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5053 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2047 56),Z5628,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2953 121),(R (R Z6543 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z647,Z4227,(R Z7801 u99 99),Z647⟩,⟨Z1553,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨Z2280,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2280,Z2280⟩,⟨(R u126 Z3208 126),Z6700,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z877,(R Z4491 u114 114),Z877,Z877⟩,⟨Z1743,Z5294,Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6064 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3509,Z6858,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R Z7512 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R (R (R Z4793 u76 76) u90 90) u114 114),Z1119,Z1119⟩,⟨Z1927,(R (R Z5472 u63 63) u127 127),Z1927,Z1927⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6422 u99 99),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z387,(R Z4059 u90 90),(R Z7705 u99 99),Z387⟩,⟨(R Z1363 u28 28),(R (R Z5075 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),(R (R Z5686 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),(R Z4284 u90 90),Z7843,(R u80 (R u74 Z691 74) 80)⟩,⟨(R Z1602 u127 127),(R Z5194 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2344,(R Z5926 u99 99),Z2344,Z2344⟩,⟨Z3335,Z6766,Z3335,Z3335⟩⟩,⟨⟨Z941,Z4582,Z941,Z941⟩,⟨Z1818,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1818,Z1818⟩,⟨Z2625,Z6172,Z2625,Z2625⟩,⟨Z3550,(R Z6922 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7202,(R u1 Z7 1)⟩,⟨(R Z992 u28 28),(R (R Z4671 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1838,(R Z5363 u90 90),Z1838,Z1838⟩,⟨Z2675,Z6252,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,Z7566,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1971,Z5519,Z1971,Z1971⟩,⟨(R Z2877 u127 127),Z6472,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z514,(R Z4142 u84 84),(R Z7742 u28 28),Z514⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5113 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2222 107),(R Z5739 u114 114),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3115,Z6626,Z3115,Z3115⟩⟩,⟨⟨(R u80 Z787 80),Z4352,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1646 80),(R Z5229 u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2431,Z5994,Z2431,Z2431⟩,⟨Z3388,Z6816,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,Z7308,(R u65 Z28 65)⟩,⟨Z1064,Z4716,Z1064,Z1064⟩,⟨(R Z1869 u99 99),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6356,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3860,(R Z7605 u99 99),(R Z294 u72 72)⟩,⟨Z1199,(R (R Z4965 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u7 Z1997 7),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6510,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,Z4197,(R Z7760 u28 28),Z621⟩,⟨Z1495,(R Z5141 u84 84),Z1495,Z1495⟩,⟨Z2260,(R (R Z5788 u63 63) u127 127),Z2260,Z2260⟩,⟨(R u126 Z3195 126),Z6664,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4415,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2490 80),Z6026,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3454,(R Z6840 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7489,(R u65 Z64 65)⟩,⟨(R Z1100 u30 30),(R Z4774 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1908,Z5432,Z1908,Z1908⟩,⟨Z2766,Z6394,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3971 u63 63) u127 127),(R Z7647 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5059 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z5639 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z6550 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,Z4240,Z7812,Z652⟩,⟨Z1574,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1574,Z1574⟩,⟨Z2295,(R Z5855 u114 114),Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6712,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z887,(R (R Z4511 u63 63) u127 127),Z887,Z887⟩,⟨Z1756,(R Z5299 u114 114),Z1756,Z1756⟩,⟨(R Z2556 u114 114),(R Z6076 u99 99),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3519,(R Z6865 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3755,Z7518,Z141⟩,⟨Z1125,(R Z4809 u76 76),Z1125,Z1125⟩,⟨(R Z1945 u46 46),Z5489,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 Z2806 126),Z6430,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4079,(R Z7714 u99 99),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1370,(R (R Z5081 u84 84) u90 90),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),Z6582,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4308 u90 90),Z7851,(R u7 Z716 7)⟩,⟨Z1606,(R Z5200 u90 90),Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z5954,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨Z958,(R (R Z4587 u63 63) u127 127),Z958,Z958⟩,⟨Z1822,(R Z5335 u90 90),Z1822,Z1822⟩,⟨Z2632,Z6190,Z2632,Z2632⟩,⟨Z3568,Z6957,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z7216,(R u1 Z16 1)⟩,⟨Z1032,(R Z4687 u114 114),Z1032,Z1032⟩,⟨Z1857,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1857,Z1857⟩,⟨Z2680,Z6264,Z2680,Z2680⟩⟩,⟨⟨Z247,Z3809,Z7584,Z247⟩,⟨(R u71 Z1169 71),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1975,Z5530,Z1975,Z1975⟩,⟨(R u56 Z2885 56),Z6486,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4170 u84 84),(R Z7746 u28 28),(R u107 Z535 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5119 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2238 107),Z5745,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3119,(R Z6634 u99 99),Z3119,Z3119⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),Z4371,(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u80 Z1652 80),Z5237,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u107 Z2440 107),(R Z6002 u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3425,Z6825,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R Z7333 u28 28),(R u65 Z32 65)⟩,⟨Z1073,(R (R Z4731 u63 63) u127 127),Z1073,Z1073⟩,⟨Z1879,(R Z5410 u90 90),Z1879,Z1879⟩,⟨Z2731,(R Z6362 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R Z7613 u99 99),(R u7 Z304 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z4990 u63 63) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5583 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6518,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z629,Z4206,(R Z7765 u28 28),Z629⟩,⟨Z1499,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1499,Z1499⟩,⟨(R Z2264 u43 43),Z5828,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3200 126),Z6680,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4420 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5273,Z1723,Z1723⟩,⟨(R u80 Z2500 80),Z6046,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3489,(R Z6844 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,Z7496,(R u65 Z68 65)⟩,⟨Z1105,(R Z4780 u76 76),Z1105,Z1105⟩,⟨Z1918,(R (R Z5453 u63 63) u127 127),Z1918,Z1918⟩,⟨Z2771,Z6404,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z332 71),(R Z4004 u76 76),(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z5065 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5648,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u121 Z2961 121),(R Z6555 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4256 u90 90),(R Z7822 u99 99),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2316 u46 46),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3318,Z6720,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4532 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1762 u114 114),(R (R Z5309 u63 63) u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2582,Z6082,Z2582,Z2582⟩,⟨Z3527,Z6874,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z164,Z3761,(R Z7526 u28 28),Z164⟩,⟨Z1129,(R (R Z4832 u76 76) u114 114),Z1129,Z1129⟩,⟨(R Z1950 u46 46),(R Z5495 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2825,Z6440,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4095,Z7725,(R u65 Z430 65)⟩,⟨Z1379,(R Z5088 u84 84),Z1379,Z1379⟩,⟨Z2136,(R (R Z5704 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6594,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4316,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5204 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z5966,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,Z6800,Z3357,Z3357⟩⟩,⟨⟨(R Z967 u84 84),Z4635,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1826,(R Z5341 u90 90),Z1826,Z1826⟩,⟨(R Z2660 u99 99),Z6200,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3574,Z6980,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7238 u28 28),(R u65 Z20 65)⟩,⟨Z1049,(R (R (R Z4692 u63 63) u114 114) u127 127),Z1049,Z1049⟩,⟨Z1861,(R Z5380 u90 90),Z1861,Z1861⟩,⟨(R u56 Z2684 56),Z6276,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z268,Z3829,(R Z7589 u28 28),Z268⟩,⟨(R u71 Z1175 71),(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5540,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2897 56),(R Z6495 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),(R Z4175 u84 84),(R (R Z7751 u28 28) u99 99),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨Z1464,(R Z5127 u84 84),Z1464,Z1464⟩,⟨Z2242,(R (R Z5752 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6642 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z4391,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5246 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6010,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3441,Z6831,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R (R Z7355 u28 28) u99 99),(R u1 Z36 1)⟩,⟨Z1077,(R (R (R Z4752 u76 76) u84 84) u90 90),Z1077,Z1077⟩,⟨Z1894,Z5418,Z1894,Z1894⟩,⟨Z2741,(R Z6374 u99 99),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z314 7),Z3874,Z7622,(R u7 Z314 7)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨Z2030,(R Z5602 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6532,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z638,Z4215,(R Z7777 u99 99),Z638⟩,⟨(R u126 Z1541 126),(R (R Z5166 u84 84) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2273 107),(R (R Z5834 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3204 126),Z6686,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4467 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5288,Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z6848,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7501,Z88⟩,⟨Z1114,(R (R Z4788 u76 76) u90 90),Z1114,Z1114⟩,⟨Z1922,(R (R Z5463 u63 63) u127 127),Z1922,Z1922⟩,⟨(R u62 Z2780 62),(R Z6412 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4036 u76 76),(R Z7693 u28 28),(R u7 Z338 7)⟩,⟨Z1341,(R Z5069 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2089 57),(R (R Z5662 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6563 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4267 u90 90),(R Z7827 u99 99),(R u80 Z682 80)⟩,⟨Z1584,(R Z5188 u84 84),Z1584,Z1584⟩,⟨Z2334,Z5878,Z2334,Z2334⟩,⟨Z3322,Z6753,Z3322,Z3322⟩⟩,⟨⟨Z922,Z4564,Z922,Z922⟩,⟨Z1788,(R Z5317 u90 90),Z1788,Z1788⟩,⟨Z2613,Z6092,Z2613,Z2613⟩,⟨Z3534,Z6880,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3776,Z7541,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z4842 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,(R (R Z5502 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2837,Z6452,Z2837,Z2837⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),Z4115,Z7732,(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨Z1388,(R Z5098 u84 84),Z1388,Z1388⟩,⟨(R (R Z2162 u10 10) u46 46),Z5712,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨Z3071,(R Z6604 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4331,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1637,Z5211,Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z5978,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z6805,Z3375,Z3375⟩⟩,⟨⟨Z974,(R (R Z4647 u63 63) u127 127),Z974,Z974⟩,⟨Z1830,(R Z5350 u90 90),Z1830,Z1830⟩,⟨(R Z2665 u99 99),Z6216,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3591,(R Z6995 u28 28),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R Z7017 u99 99),(R u1 Z4 1)⟩,⟨Z983,Z4660,Z983,Z983⟩,⟨Z1835,(R Z5359 u90 90),Z1835,Z1835⟩,⟨(R u56 Z2671 56),Z6245,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,Z7560,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4852 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,Z5513,Z1963,Z1963⟩,⟨(R Z2874 u120 120),Z6464,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u90 90),(R (R Z4128 u84 84) u90 90),(R Z7737 u28 28),(R (R (R u74 Z492 74) u76 76) u90 90)⟩,⟨Z1393,(R Z5107 u84 84),Z1393,Z1393⟩,⟨(R u74 Z2180 74),Z5736,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3105,Z6616,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z748 71),Z4344,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1642 80),(R (R Z5221 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z5990 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3384,Z6813,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7265 u99 99),(R u65 Z25 65)⟩,⟨Z1058,(R (R Z4707 u63 63) u127 127),Z1058,Z1058⟩,⟨(R Z1866 u99 99),(R (R Z5397 u90 90) u114 114),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6350,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z291,Z3854,(R Z7594 u28 28),Z291⟩,⟨Z1194,Z4935,Z1194,Z1194⟩,⟨(R u7 Z1993 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6504,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z615,(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7757 u28 28),Z615⟩,⟨Z1485,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1485,Z1485⟩,⟨Z2257,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2257,Z2257⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6654,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4404,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5262 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2487 80),Z6020,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3449,Z6837,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7383,(R u1 Z45 1)⟩,⟨Z1088,(R (R Z4768 u76 76) u90 90),Z1088,Z1088⟩,⟨Z1902,Z5427,Z1902,Z1902⟩,⟨Z2758,Z6384,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),Z3879,Z7638,(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R (R Z5056 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2048,Z5630,Z2048,Z2048⟩,⟨(R u121 Z2954 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z649,Z4228,Z7806,Z649⟩,⟨Z1554,(R (R Z5172 u84 84) u114 114),Z1554,Z1554⟩,⟨Z2282,(R (R Z5849 u63 63) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3209 126),Z6702,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z879,Z4496,Z879,Z879⟩,⟨Z1749,Z5296,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3512,Z6859,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,Z7513,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z4795 u76 76) u90 90),Z1121,Z1121⟩,⟨Z1928,Z5486,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6424 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u90 90),Z7707,(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5077 u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),Z5691,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6574 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 Z695 74),(R Z4288 u90 90),Z7844,(R u74 Z695 74)⟩,⟨(R Z1603 u127 127),(R Z5195 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2345,Z5930,Z2345,Z2345⟩,⟨Z3337,Z6768,Z3337,Z3337⟩⟩,⟨⟨Z942,Z4583,Z942,Z942⟩,⟨Z1819,(R Z5329 u90 90),Z1819,Z1819⟩,⟨Z2626,Z6178,Z2626,Z2626⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7203,(R u1 Z13 1)⟩,⟨(R Z995 u28 28),(R Z4676 u114 114),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1844,(R (R Z5367 u90 90) u114 114),Z1844,Z1844⟩,⟨(R u56 Z2677 56),(R Z6255 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4862 u76 76) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1972,(R (R Z5520 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u56 Z2881 56),Z6476,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4147 u84 84),(R Z7743 u28 28),(R Z515 u43 43)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2234 107),(R Z5741 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3116,Z6628,Z3116,Z3116⟩⟩,⟨⟨(R u80 Z788 80),Z4356,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1649 80),Z5231,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u107 Z2432 107),Z5996,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3390,Z6817,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7309,(R u65 Z29 65)⟩,⟨Z1067,(R (R Z4719 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1870,(R (R Z5403 u90 90) u114 114),Z1870,Z1870⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6358,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3861,Z7607,(R Z295 u72 72)⟩,⟨(R u56 Z1200 56),Z4971,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2007 71),Z5577,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6512,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z623,Z4199,(R Z7761 u28 28),Z623⟩,⟨Z1496,(R (R Z5142 u84 84) u114 114),Z1496,Z1496⟩,⟨Z2261,Z5819,Z2261,Z2261⟩,⟨(R u126 Z3197 126),Z6666,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4416,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u99 99),(R (R Z5267 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u80 Z2495 80),Z6028,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3455,(R (R Z6841 u28 28) u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7490,(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R Z4776 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1909,(R (R Z5442 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2767,Z6395,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z329 71),(R Z3976 u76 76),(R Z7648 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5060 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z5641 u114 114),Z2061,Z2061⟩,⟨(R u121 Z2958 121),(R Z6551 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z674 u10 10) u16 16) u46 46),Z4247,Z7813,(R (R (R Z674 u10 10) u16 16) u46 46)⟩,⟨(R Z1575 u63 63),(R (R Z5178 u84 84) u114 114),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2308,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z6717,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4512 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1759 u114 114),(R Z5301 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2576,Z6078,Z2576,Z2576⟩,⟨Z3521,(R Z6867 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3756,Z7520,Z158⟩,⟨Z1126,(R (R (R Z4812 u63 63) u76 76) u127 127),Z1126,Z1126⟩,⟨(R Z1946 u46 46),Z5490,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2807 126),Z6432,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4083,(R Z7715 u99 99),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1372,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5700,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),Z6584,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z5956,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z6795,Z3352,Z3352⟩⟩,⟨⟨Z961,(R (R Z4588 u63 63) u127 127),Z961,Z961⟩,⟨Z1823,(R Z5336 u90 90),Z1823,Z1823⟩,⟨Z2635,Z6192,Z2635,Z2635⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R Z7217 u28 28),(R u1 Z17 1)⟩,⟨Z1044,(R Z4688 u114 114),Z1044,Z1044⟩,⟨Z1858,(R Z5375 u90 90),Z1858,Z1858⟩,⟨Z2681,(R Z6268 u99 99),Z2681,Z2681⟩⟩,⟨⟨Z261,Z3823,Z7586,Z261⟩,⟨(R u71 Z1171 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1976,(R (R Z5531 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u56 Z2888 56),Z6488,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4171 u84 84),(R (R Z7748 u28 28) u99 99),(R u107 Z538 107)⟩,⟨Z1447,(R (R Z5121 u84 84) u114 114),Z1447,Z1447⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z5746 u63 63) u127 127),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3120,(R Z6636 u99 99),Z3120,Z3120⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z4376,(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1654,Z5239,Z1654,Z1654⟩,⟨(R Z2451 u127 127),(R Z6004 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,Z6827,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7338,(R u65 Z33 65)⟩,⟨Z1074,(R (R Z4732 u63 63) u127 127),Z1074,Z1074⟩,⟨Z1885,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1885,Z1885⟩,⟨Z2732,(R Z6364 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R Z7614 u99 99),(R u7 Z306 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5000,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2019 71),(R (R Z5586 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4208,(R Z7768 u28 28),Z631⟩,⟨(R u126 Z1530 126),(R (R Z5151 u84 84) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2269 107),Z5830,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3201 126),Z6681,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4447 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5275,Z1724,Z1724⟩,⟨Z2501,Z6047,Z2501,Z2501⟩,⟨Z3491,(R Z6845 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3725,Z7497,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1106,(R Z4782 u76 76),Z1106,Z1106⟩,⟨Z1919,(R Z5458 u114 114),Z1919,Z1919⟩,⟨Z2772,Z6406,Z2772,Z2772⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4012 u76 76),(R (R Z7690 u28 28) u99 99),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5066 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z5649 u63 63) u127 127),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z2962 121),(R Z6558 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R Z4260 u90 90),(R Z7823 u99 99),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1580,(R Z5183 u84 84),Z1580,Z1580⟩,⟨(R Z2318 u46 46),(R (R Z5865 u63 63) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,Z6727,Z3319,Z3319⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4539,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1763 u114 114),(R (R Z5312 u63 63) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2584,Z6083,Z2584,Z2584⟩,⟨Z3530,Z6876,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3762,(R Z7527 u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R Z5497 u114 114),Z1951,Z1951⟩,⟨(R u56 Z2826 56),Z6442,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4099 u114 114),Z7727,(R u65 Z431 65)⟩,⟨Z1381,(R Z5091 u84 84),Z1381,Z1381⟩,⟨(R Z2157 u46 46),(R (R Z5707 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6596,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4326,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R Z5206 u90 90),Z1633,Z1633⟩,⟨(R u126 Z2390 126),Z5968,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z6801,Z3359,Z3359⟩⟩,⟨⟨(R Z968 u84 84),Z4643,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,(R Z5342 u90 90),Z1827,Z1827⟩,⟨(R Z2662 u99 99),(R Z6208 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3577,Z6987,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7243,(R u65 Z21 65)⟩,⟨Z1051,Z4696,Z1051,Z1051⟩,⟨Z1862,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1862,Z1862⟩,⟨(R u56 Z2685 56),Z6280,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z269,Z3830,(R (R Z7590 u28 28) u99 99),Z269⟩,⟨Z1177,(R Z4899 u76 76),Z1177,Z1177⟩,⟨(R u7 Z1986 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6496 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z599,(R Z4176 u84 84),(R (R Z7752 u28 28) u99 99),Z599⟩,⟨(R Z1469 u30 30),(R Z5128 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2253,(R (R Z5767 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6644 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z811,Z4392,Z811,Z811⟩,⟨(R u1 Z1668 1),Z5248,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6012,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3443,(R Z6832 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R Z7356 u28 28),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z4755 u76 76) u84 84),Z1079,Z1079⟩,⟨Z1895,Z5420,Z1895,Z1895⟩,⟨Z2744,(R Z6376 u99 99),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),Z3875,Z7623,(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R Z5045 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z5606,Z2041,Z2041⟩,⟨(R u121 Z2950 121),(R Z6534 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z641,Z4216,(R Z7798 u99 99),Z641⟩,⟨(R u126 Z1542 126),(R Z5167 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2274 107),(R (R Z5837 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3205 126),Z6688,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z859,(R (R Z4468 u63 63) u127 127),Z859,Z859⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨(R u57 Z2515 57),Z6056,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,(R Z6849 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,Z7503,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R (R Z4789 u76 76) u90 90),Z1115,Z1115⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨(R u62 Z2781 62),Z6416,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7695 u28 28),(R u7 Z340 7)⟩,⟨Z1352,(R Z5071 u84 84),Z1352,Z1352⟩,⟨(R u57 Z2093 57),Z5670,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6564 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4271 u90 90),(R Z7828 u99 99),(R u74 Z683 74)⟩,⟨Z1590,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1590,Z1590⟩,⟨Z2336,Z5890,Z2336,Z2336⟩,⟨Z3326,Z6756,Z3326,Z3326⟩⟩,⟨⟨Z926,(R Z4567 u114 114),Z926,Z926⟩,⟨(R Z1789 u43 43),(R Z5319 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,Z6094,Z2619,Z2619⟩,⟨Z3545,Z6883,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3778,(R Z7547 u99 99),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z4843 u76 76) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,(R (R Z5505 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2863,(R Z6455 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4119 u63 63) u127 127),(R Z7733 u28 28),(R (R u74 Z488 74) u76 76)⟩,⟨Z1389,(R Z5100 u84 84),Z1389,Z1389⟩,⟨(R u74 Z2166 74),Z5715,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3092 u64 64),Z6610,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4332,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1638 80),Z5212,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3376,Z6807,Z3376,Z3376⟩⟩,⟨⟨Z976,(R (R Z4648 u63 63) u127 127),Z976,Z976⟩,⟨Z1831,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1831,Z1831⟩,⟨Z2666,Z6224,Z2666,Z2666⟩,⟨Z3593,(R Z6996 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z7176,(R u1 Z5 1)⟩,⟨Z986,Z4667,Z986,Z986⟩,⟨Z1836,(R Z5361 u90 90),Z1836,Z1836⟩,⟨(R u56 Z2672 56),Z6247,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,Z7562,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z4853 u76 76) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1965,(R Z5515 u114 114),Z1965,Z1965⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6466 u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z493,(R Z4136 u84 84),(R Z7739 u28 28),Z493⟩,⟨Z1427,(R (R Z5109 u84 84) u114 114),Z1427,Z1427⟩,⟨Z2183,(R (R Z5737 u63 63) u127 127),Z2183,Z2183⟩,⟨Z3106,Z6620,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z749 71),(R Z4346 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,Z5224,Z1643,Z1643⟩,⟨(R u107 Z2428 107),(R Z5991 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3385,Z6814,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7267,(R u65 Z26 65)⟩,⟨Z1060,Z4714,Z1060,Z1060⟩,⟨(R Z1867 u99 99),(R Z5399 u90 90),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6352,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z292,Z3858,(R Z7595 u28 28),Z292⟩,⟨(R u56 Z1195 56),(R Z4950 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1995 7),(R Z5573 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6506 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z618,(R Z4192 u90 90),(R Z7758 u28 28),Z618⟩,⟨Z1487,(R Z5138 u84 84),Z1487,Z1487⟩,⟨Z2258,(R (R Z5782 u63 63) u127 127),Z2258,Z2258⟩,⟨(R u62 Z3181 62),Z6656,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z828 1),Z4407,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z5263,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,Z6022,Z2488,Z2488⟩,⟨Z3451,Z6838,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7390,(R u65 Z62 65)⟩,⟨Z1095,(R Z4771 u76 76),Z1095,Z1095⟩,⟨Z1903,(R (R Z5430 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2761,Z6386,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),Z3881,Z7641,(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),(R (R Z5057 u84 84) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,(R (R Z5631 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z650,(R Z4231 u114 114),Z7808,Z650⟩,⟨Z1556,(R Z5174 u84 84),Z1556,Z1556⟩,⟨Z2285,(R (R Z5852 u63 63) u127 127),Z2285,Z2285⟩,⟨(R u126 Z3210 126),Z6708,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z882,Z4499,Z882,Z882⟩,⟨Z1751,(R (R Z5297 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u121 Z2550 121),Z6071,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3515,Z6861,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,Z7516,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),Z1123,Z1123⟩,⟨Z1931,(R (R Z5487 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6426,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4064,Z7708,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1368,(R (R Z5078 u84 84) u90 90),Z1368,Z1368⟩,⟨(R u121 Z2119 121),(R (R Z5692 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,(R Z6576 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4292 u90 90) u114 114),Z7845,(R u74 Z696 74)⟩,⟨(R Z1604 u127 127),(R Z5197 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2346,Z5942,Z2346,Z2346⟩,⟨Z3339,(R Z6769 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z943,(R (R Z4585 u63 63) u127 127),Z943,Z943⟩,⟨Z1820,(R Z5332 u90 90),Z1820,Z1820⟩,⟨Z2630,Z6184,Z2630,Z2630⟩,⟨Z3564,Z6927,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7204,(R u1 Z14 1)⟩,⟨(R Z996 u28 28),(R Z4679 u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1855,(R Z5368 u90 90),Z1855,Z1855⟩,⟨(R u56 Z2678 56),(R Z6256 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R Z7578 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1973,Z5524,Z1973,Z1973⟩,⟨(R u56 Z2882 56),Z6480,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4166 u84 84) u114 114),(R Z7744 u28 28),(R Z518 u43 43)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5116 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3117,(R Z6630 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u80 Z794 80),Z4364,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1650,Z5233,Z1650,Z1650⟩,⟨(R u107 Z2434 107),Z5998,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3422,Z6818,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7310 u28 28),(R u65 Z30 65)⟩,⟨Z1070,(R (R Z4720 u63 63) u127 127),Z1070,Z1070⟩,⟨Z1871,(R (R Z5406 u90 90) u114 114),Z1871,Z1871⟩,⟨Z2719,Z6359,Z2719,Z2719⟩⟩,⟨⟨(R Z296 u72 72),Z3862,Z7608,(R Z296 u72 72)⟩,⟨Z1203,Z4977,Z1203,Z1203⟩,⟨(R u71 Z2012 71),(R (R Z5580 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z6514,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z625,Z4200,(R Z7762 u28 28),Z625⟩,⟨Z1497,(R Z5143 u84 84),Z1497,Z1497⟩,⟨Z2262,(R Z5826 u114 114),Z2262,Z2262⟩,⟨(R u126 Z3198 126),Z6670,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4418 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R u80 Z2498 80),Z6039,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3456,(R Z6842 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3712,(R Z7491 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1102 u30 30),(R Z4777 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1911,Z5446,Z1911,Z1911⟩,⟨Z2769,Z6398,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z330 71),(R Z3984 u76 76),(R Z7650 u28 28),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5062 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R (R (R Z5642 u63 63) u114 114) u127 127),Z2067,Z2067⟩,⟨(R u121 Z2959 121),(R Z6552 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z4248,Z7817,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R (R Z5179 u84 84) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2310,(R Z5858 u114 114),Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),Z6718,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4523,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1760,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1760,Z1760⟩,⟨Z2579,Z6079,Z2579,Z2579⟩,⟨Z3522,Z6869,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,Z3759,Z7521,Z161⟩,⟨Z1127,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R Z5493 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z2818 126),Z6434,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4084,(R Z7716 u99 99),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5086 u84 84) u90 90),Z1373,Z1373⟩,⟨(R u121 Z2126 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6588,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5202 u90 90) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2384 126),Z5962,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,(R Z6796 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z964 u84 84),Z4623,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1824,(R Z5338 u90 90),Z1824,Z1824⟩,⟨Z2643,(R Z6195 u28 28),Z2643,Z2643⟩,⟨Z3570,(R Z6972 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7222,(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z4690 u63 63) u114 114) u127 127),Z1046,Z1046⟩,⟨Z1859,(R (R Z5376 u90 90) u114 114),Z1859,Z1859⟩,⟨Z2682,Z6271,Z2682,Z2682⟩⟩,⟨⟨Z264,Z3827,Z7587,Z264⟩,⟨(R u71 Z1172 71),(R (R Z4889 u76 76) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z5534,Z1977,Z1977⟩,⟨(R u56 Z2891 56),Z6492,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4172 u84 84),(R (R Z7749 u28 28) u99 99),(R Z540 u76 76)⟩,⟨Z1459,(R Z5125 u84 84),Z1459,Z1459⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5748,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3121,(R Z6638 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z4380,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1659,(R Z5241 u114 114),Z1659,Z1659⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨Z3430,(R Z6829 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7348,(R u65 Z34 65)⟩,⟨Z1075,(R (R (R Z4750 u63 63) u76 76) u127 127),Z1075,Z1075⟩,⟨Z1888,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1888,Z1888⟩,⟨Z2735,Z6368,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),Z3868,(R Z7615 u99 99),(R u7 Z310 7)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5001 u63 63) u127 127),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z5596,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,Z4211,(R Z7769 u99 99),Z632⟩,⟨(R u126 Z1535 126),(R Z5155 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2270 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3202 126),Z6682,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4455,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,(R (R Z5276 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2507,Z6048,Z2507,Z2507⟩,⟨Z3495,(R Z6846 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3727,Z7499,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1108,(R (R (R Z4783 u63 63) u76 76) u127 127),Z1108,Z1108⟩,⟨Z1920,Z5459,Z1920,Z1920⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6408,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4028 u76 76) u114 114),(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R Z5067 u84 84) u114 114),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5652 u63 63) u127 127),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u121 Z2963 121),(R Z6560 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R Z4264 u90 90),(R Z7824 u99 99),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1581,(R Z5185 u84 84),Z1581,Z1581⟩,⟨(R Z2319 u46 46),(R (R Z5868 u63 63) u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3320,Z6750,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4551 u63 63) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1764 u114 114),(R Z5313 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2585,Z6084,Z2585,Z2585⟩,⟨Z3531,Z6877,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3763,(R Z7529 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨(R u7 Z1135 7),(R Z4838 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1952,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1952,Z1952⟩,⟨(R u56 Z2828 56),Z6448,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4100 u114 114),Z7728,(R u74 Z473 74)⟩,⟨Z1384,(R (R Z5096 u84 84) u114 114),Z1384,Z1384⟩,⟨(R (R Z2159 u10 10) u46 46),Z5710,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u121 Z3059 121),Z6600,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4328,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1634,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1634,Z1634⟩,⟨(R u126 Z2391 126),Z5974,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z6802,Z3372,Z3372⟩⟩,⟨⟨Z971,(R (R Z4645 u63 63) u127 127),Z971,Z971⟩,⟨Z1828,(R (R Z5346 u90 90) u114 114),Z1828,Z1828⟩,⟨(R Z2663 u99 99),Z6212,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3579,Z6990,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7248 u28 28),(R u65 Z22 65)⟩,⟨Z1053,Z4702,Z1053,Z1053⟩,⟨Z1863,(R Z5393 u90 90),Z1863,Z1863⟩,⟨Z2686,Z6284,Z2686,Z2686⟩⟩,⟨⟨Z270,Z3831,(R Z7591 u28 28),Z270⟩,⟨Z1182,(R (R (R Z4900 u63 63) u76 76) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6498,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z606,(R Z4182 u84 84),(R (R Z7753 u28 28) u99 99),Z606⟩,⟨(R Z1470 u30 30),(R (R Z5132 u84 84) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2254,(R (R Z5773 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6646 u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z814 1),Z4396,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5254,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6014,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3445,Z6833,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R Z7357 u28 28),(R u1 Z39 1)⟩,⟨Z1082,(R (R (R Z4762 u76 76) u84 84) u114 114),Z1082,Z1082⟩,⟨Z1897,Z5423,Z1897,Z1897⟩,⟨Z2746,Z6378,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z316 7),Z3876,Z7625,(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2042 56),(R (R Z5607 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2951 121),(R Z6536 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,Z4223,(R Z7799 u99 99),Z644⟩,⟨(R u126 Z1546 126),(R Z5168 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2276 107),(R Z5838 u114 114),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3206 126),Z6694,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z864,Z4475,Z864,Z864⟩,⟨Z1739,(R (R Z5291 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6058,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6851,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,Z7507,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,(R (R Z4791 u76 76) u90 90),Z1116,Z1116⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6418,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4055,(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨Z1358,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1358,Z1358⟩,⟨(R u57 Z2102 57),(R (R Z5671 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6566 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z4275 u90 90),(R Z7832 u99 99),(R u80 (R u74 Z689 74) 80)⟩,⟨Z1591,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1591,Z1591⟩,⟨Z2339,Z5902,Z2339,Z2339⟩,⟨Z3328,(R Z6757 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z938,(R Z4568 u114 114),Z938,Z938⟩,⟨(R Z1790 u43 43),(R Z5320 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z6098,Z2620,Z2620⟩,⟨Z3546,Z6918,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3780,(R Z7551 u99 99),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4845 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R (R Z5508 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2864,(R Z6456 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u90 90),(R Z4122 u84 84),(R (R Z7734 u28 28) u99 99),(R (R (R u74 Z489 74) u76 76) u90 90)⟩,⟨Z1390,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1390,Z1390⟩,⟨(R u74 Z2171 74),(R (R Z5716 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6611,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4339,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,Z5214,Z1639,Z1639⟩,⟨(R Z2423 u43 43),Z5984,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3378,(R Z6808 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z977,(R Z4651 u114 114),Z977,Z977⟩,⟨Z1832,(R Z5352 u90 90),Z1832,Z1832⟩,⟨(R u56 Z2667 56),Z6232,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3594,(R Z6997 u28 28),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7178 u28 28),(R u1 Z6 1)⟩,⟨Z989,(R (R Z4670 u63 63) u127 127),Z989,Z989⟩,⟨Z1837,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1837,Z1837⟩,⟨(R u56 Z2673 56),Z6248,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,Z7563,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4854 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1966,Z5517,Z1966,Z1966⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6468 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z499,(R Z4138 u84 84),(R (R Z7741 u28 28) u99 99),Z499⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5111 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2219 107),(R Z5738 u114 114),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3114,Z6622,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z751 71),(R Z4348 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1644 80),Z5227,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2429,(R Z5992 u28 28),Z2429,Z2429⟩,⟨Z3386,Z6815,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7273 u99 99),(R u65 Z27 65)⟩,⟨Z1062,Z4715,Z1062,Z1062⟩,⟨(R Z1868 u99 99),(R Z5401 u90 90),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6354,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z293,Z3859,(R Z7596 u28 28),Z293⟩,⟨(R u56 Z1197 56),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1996 7),(R Z5575 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z6508 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,Z4196,(R Z7759 u28 28),Z620⟩,⟨Z1490,(R Z5140 u84 84),Z1490,Z1490⟩,⟨Z2259,(R (R Z5785 u63 63) u127 127),Z2259,Z2259⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6660,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z830 1),Z4408,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1703 65),Z5264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2489 80),Z6024,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3452,(R Z6839 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3707,Z7391,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1098 u30 30),(R Z4772 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1905,Z5431,Z1905,Z1905⟩,⟨Z2764,Z6392,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),Z3914,(R Z7646 u28 28),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z5058 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z5634,Z2057,Z2057⟩,⟨(R u121 Z2956 121),(R Z6549 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,Z4239,Z7810,Z651⟩,⟨Z1564,(R Z5176 u84 84),Z1564,Z1564⟩,⟨(R Z2294 u76 76),(R Z5853 u114 114),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3302 126),Z6710,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z885,(R (R Z4510 u63 63) u127 127),Z885,Z885⟩,⟨Z1753,(R Z5298 u114 114),Z1753,Z1753⟩,⟨(R u121 Z2551 121),(R Z6074 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,(R Z6864 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7517,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R (R Z4807 u76 76) u114 114),Z1124,Z1124⟩,⟨Z1937,(R Z5488 u114 114),Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6428,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4075,(R Z7713 u99 99),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1369,(R (R Z5080 u84 84) u90 90),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5696 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),Z6580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,(R Z4307 u90 90),Z7848,Z705⟩,⟨(R Z1605 u127 127),(R Z5198 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2377 126),Z5947,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨Z954,(R (R Z4586 u63 63) u127 127),Z954,Z954⟩,⟨Z1821,(R (R Z5334 u90 90) u114 114),Z1821,Z1821⟩,⟨Z2631,Z6188,Z2631,Z2631⟩,⟨Z3566,Z6954,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z7210,(R u1 Z15 1)⟩,⟨Z1023,(R Z4680 u114 114),Z1023,Z1023⟩,⟨Z1856,(R Z5371 u90 90),Z1856,Z1856⟩,⟨(R u56 Z2679 56),Z6260,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3808,Z7583,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4879 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1974,Z5527,Z1974,Z1974⟩,⟨(R u56 Z2884 56),Z6484,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4168 u84 84) u114 114),(R Z7745 u28 28),(R Z519 u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5117 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5743,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3118,(R Z6632 u99 99),Z3118,Z3118⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4366 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1651 80),(R (R Z5234 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u107 Z2438 107),Z6000,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3424,Z6824,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨Z1072,(R (R Z4730 u63 63) u127 127),Z1072,Z1072⟩,⟨Z1876,(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),Z1876,Z1876⟩,⟨Z2723,Z6360,Z2723,Z2723⟩⟩,⟨⟨(R Z297 u72 72),Z3863,(R Z7612 u99 99),(R Z297 u72 72)⟩,⟨Z1210,Z4981,Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z5582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),Z6516,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z628,Z4203,(R Z7764 u28 28),Z628⟩,⟨Z1498,(R Z5146 u84 84),Z1498,Z1498⟩,⟨(R Z2263 u43 43),(R (R (R Z5827 u63 63) u114 114) u127 127),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R u126 Z3199 126),Z6672,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4419 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5271 u114 114),Z1718,Z1718⟩,⟨(R u80 Z2499 80),Z6040,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3458,(R Z6843 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z7492,(R u65 Z67 65)⟩,⟨Z1103,(R (R Z4778 u76 76) u114 114),Z1103,Z1103⟩,⟨Z1914,Z5450,Z1914,Z1914⟩,⟨Z2770,Z6400,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3988 u76 76) u90 90),Z7665,(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5063 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u72 72),(R (R Z5646 u63 63) u127 127),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 Z2960 121),(R Z6554 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4251 u63 63) u127 127),(R Z7821 u99 99),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1578 u63 63),(R (R Z5181 u84 84) u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2313,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2313,Z2313⟩,⟨Z3317,Z6719,Z3317,Z3317⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4530 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1761 u114 114),Z5308,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2581,Z6080,Z2581,Z2581⟩,⟨Z3524,Z6872,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z3760,(R Z7522 u28 28),Z163⟩,⟨Z1128,(R Z4827 u76 76),Z1128,Z1128⟩,⟨(R Z1949 u46 46),(R Z5494 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2821 u114 114) u120 120),Z6436,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4091,Z7723,(R u65 Z427 65)⟩,⟨Z1375,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z5703,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6592,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5203 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z5964,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z6797,Z3355,Z3355⟩⟩,⟨⟨(R Z966 u84 84),(R Z4627 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1825,Z1825⟩,⟨Z2646,(R Z6196 u28 28),Z2646,Z2646⟩,⟨Z3572,Z6976,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7226,(R u65 Z19 65)⟩,⟨Z1047,(R (R (R Z4691 u63 63) u114 114) u127 127),Z1047,Z1047⟩,⟨Z1860,(R Z5377 u90 90),Z1860,Z1860⟩,⟨(R u56 Z2683 56),Z6272,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z267,Z3828,(R Z7588 u28 28),Z267⟩,⟨(R u71 Z1174 71),(R (R Z4892 u76 76) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R Z5536 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2894 56),(R Z6494 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z555,(R Z4174 u84 84),(R (R Z7750 u28 28) u99 99),Z555⟩,⟨Z1461,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1461,Z1461⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z5749 u63 63) u127 127),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3124,(R Z6640 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z4383,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6008,Z2459,Z2459⟩,⟨Z3433,Z6830,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3674,(R Z7354 u28 28),Z35⟩,⟨Z1076,(R (R Z4751 u76 76) u84 84),Z1076,Z1076⟩,⟨Z1893,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1893,Z1893⟩,⟨Z2740,Z6370,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z311 7),Z3873,Z7621,(R u7 Z311 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5020 u63 63) u127 127),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2024 u99 99),(R (R Z5597 u63 63) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2948 57),Z6530,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z635,Z4212,Z7771,Z635⟩,⟨(R u126 Z1536 126),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2271 107),Z5833,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3203 126),Z6683,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4466 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5287,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z6847 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7500,(R u65 Z71 65)⟩,⟨Z1112,(R (R Z4787 u76 76) u90 90),Z1112,Z1112⟩,⟨Z1921,Z5460,Z1921,Z1921⟩,⟨(R u62 Z2777 62),(R Z6410 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4034 u76 76),(R Z7692 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z5068 u84 84),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5661,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u121 Z2964 121),(R Z6562 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4266 u90 90),(R Z7825 u99 99),(R u80 Z680 80)⟩,⟨Z1582,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1582,Z1582⟩,⟨(R Z2320 u46 46),(R (R Z5871 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,Z6751,Z3321,Z3321⟩⟩,⟨⟨Z917,Z4559,Z917,Z917⟩,⟨(R Z1787 u43 43),(R Z5316 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2586,Z6088,Z2586,Z2586⟩,⟨Z3533,Z6879,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3775,Z7534,(R (R Z190 u72 72) u84 84)⟩,⟨(R u7 Z1137 7),(R Z4839 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1953,Z5499,Z1953,Z1953⟩,⟨(R u56 Z2829 56),Z6450,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u74 Z484 74),Z4107,Z7729,(R u74 Z484 74)⟩,⟨Z1386,(R Z5097 u84 84),Z1386,Z1386⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z5711 u114 114),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6602 u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4330,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1635 80),Z5208,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u126 Z2393 126),Z5976,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,Z6804,Z3373,Z3373⟩⟩,⟨⟨Z973,(R (R Z4646 u63 63) u127 127),Z973,Z973⟩,⟨Z1829,(R Z5348 u90 90),Z1829,Z1829⟩,⟨(R Z2664 u99 99),Z6214,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3589,(R Z6992 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7252 u28 28),(R u65 Z23 65)⟩,⟨Z1054,Z4704,Z1054,Z1054⟩,⟨Z1864,(R Z5395 u90 90),Z1864,Z1864⟩,⟨Z2700,Z6288,Z2700,Z2700⟩⟩,⟨⟨Z271,Z3832,(R Z7592 u28 28),Z271⟩,⟨Z1187,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1187,Z1187⟩,⟨(R u7 Z1990 7),Z5561,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6500,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z609,(R Z4184 u84 84),(R Z7754 u28 28),Z609⟩,⟨(R Z1472 u30 30),(R Z5133 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2255,(R Z5774 u114 114),Z2255,Z2255⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6650 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4399 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),(R (R Z5257 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2482,Z6016,Z2482,Z2482⟩,⟨Z3446,Z6834,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7358 u28 28),(R u1 Z41 1)⟩,⟨Z1083,(R (R Z4766 u76 76) u84 84),Z1083,Z1083⟩,⟨Z1899,(R Z5425 u114 114),Z1899,Z1899⟩,⟨Z2752,Z6380,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z317 7),Z3877,Z7629,(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R (R Z5050 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2044 56),(R (R Z5616 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2952 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z646,Z4224,(R Z7800 u99 99),Z646⟩,⟨(R Z1547 u90 90),(R Z5170 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2279,(R Z5841 u114 114),Z2279,Z2279⟩,⟨(R u126 Z3207 126),Z6698,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z875,Z4483,Z875,Z875⟩,⟨Z1740,(R Z5292 u114 114),Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6060,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,(R Z6856 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,Z7510,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z4792 u76 76) u90 90),Z1118,Z1118⟩,⟨Z1925,Z5471,Z1925,Z1925⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6420,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4056,Z7700,(R u7 Z344 7)⟩,⟨Z1359,(R (R Z5073 u84 84) u90 90),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5685,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u74 Z690 74) 80),(R Z4283 u90 90),Z7842,(R u80 (R u74 Z690 74) 80)⟩,⟨(R Z1601 u127 127),(R Z5193 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2342,Z5918,Z2342,Z2342⟩,⟨Z3333,Z6759,Z3333,Z3333⟩⟩,⟨⟨Z940,Z4575,Z940,Z940⟩,⟨(R Z1791 u43 43),(R (R Z5321 u90 90) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2623,Z6100,Z2623,Z2623⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3782,Z7557,Z194⟩,⟨(R u7 Z1145 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1961,Z5509,Z1961,Z1961⟩,⟨(R (R Z2872 u120 120) u127 127),Z6460,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R u74 Z490 74) u76 76) u90 90),(R Z4123 u84 84),(R Z7735 u28 28),(R (R (R u74 Z490 74) u76 76) u90 90)⟩,⟨Z1391,(R Z5104 u84 84),Z1391,Z1391⟩,⟨(R u74 Z2175 74),(R Z5732 u114 114),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6612,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4340,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1640 80),(R Z5216 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2425 u63 63),Z5986,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3380,Z6810,Z3380,Z3380⟩⟩,⟨⟨Z980,Z4658,Z980,Z980⟩,⟨Z1833,(R Z5353 u90 90),Z1833,Z1833⟩,⟨Z2668,Z6240,Z2668,Z2668⟩,⟨Z3595,(R Z6999 u28 28),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38678 ok38678)
