import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s24947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794070) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 8634085142770878251080) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 7453340374375221149722) (lf 7449747535) (lf 7449747535)) (lf 2105581)) (node (node (lf 1269899) (lf 1008892085149630492) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 666609712007053320) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930377) (lf 7305793449980110340134) (lf 136904298930377) (lf 136904298930377)) (lf 3293467)) (node (node (lf 14161191059) (lf 900814488574951468) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 1044942872669356040) (lf 12953559213) (lf 12953559213)) (lf 55531981545509) (lf 3342673)) (node (node (lf 103364630315148) (lf 5771984950) (lf 103364630315148) (lf 103364630315148)) (node (lf 56630687899719) (lf 7231799298206673846292) (lf 56630687899719) (lf 56630687899719)) (lf 130307900334283) (lf 105557411561483))) (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 119853479051340) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 909820588183601184) (lf 16040845519) (lf 16040845519)) (lf 2105593)) (node (node (lf 385041) (lf 136347495333928) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 882787994900283400) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120410617757850) (lf 1044936280431722544) (lf 120410617757850) (lf 120410617757850)) (lf 3244331)) (node (node (lf 954848892909928580) (lf 1053936877919043628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325103) (lf 7231790286609372577804) (lf 12819325103) (lf 12819325103)) (lf 128108608643271) (lf 3309929)) (node (node (lf 14966579351) (lf 1053965465221333046) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 7674737328758622568468) (lf 57729259987013) (lf 57729259987013)) (lf 13503516619794991923246) (lf 954857684640038923))) (node (node (node (lf 1409392645) (lf 8043555121041219354652) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 1008922871475208276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 7674593222366639472676) (lf 5839167571) (lf 5839167571)) (lf 3449251)) (node (node (lf 1695883) (lf 116553870311464) (lf 1695883) (lf 1695883)) (node (lf 102266595197074) (lf 855774093314916360) (lf 102266595197074) (lf 102266595197074)) (node (lf 12913153249393756454942) (lf 999907981276201030) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522871)) (node (node (lf 14497022102) (lf 981894675969933364) (lf 14497022102) (lf 14497022102)) (node (lf 4765294659) (lf 7305604284502109274124) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394278) (lf 3408249)) (node (node (lf 15235063971) (lf 8265123232001670463546) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 7674638250666331865110) (lf 128107668906183) (lf 128107668906183)) (lf 2007251) (lf 119856096297014))) (node (node (node (lf 319495) (lf 8043645193033766928412) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 128657893703776) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 8560226089090658467876) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 3288604689) (lf 123152013983784) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 1071947978161569800) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490641) (lf 8560226107782356140102) (lf 141302345490641) (lf 141302345490641)) (lf 3162439)) (node (node (lf 8043618172539877081226) (lf 1053965465221333044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 7305676342096147333132) (lf 46734412161093) (lf 46734412161093)) (lf 13282128667113555558440) (lf 85771235524636)) (node (node (lf 11074289796) (lf 116561118134336) (lf 11074289796) (lf 11074289796)) (node (lf 129207314768067) (lf 6493992588950267789338) (lf 129207314768067) (lf 129207314768067)) (lf 7986667575) (lf 1035937874786959432)))) (node (node (node (node (lf 155659) (lf 14630871130) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 1117002666804543560) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 8560199061995336056858) (lf 6375989319) (lf 6375989319)) (lf 1941693)) (node (node (lf 42334217805837) (lf 10469802012) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 909804095508938760) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554312) (lf 972891879862042662) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244321)) (node (node (lf 12013756563) (lf 1008900880974053420) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 118761215098888) (lf 1564735) (lf 1564735)) (lf 13134550210374361710628) (lf 3178845)) (node (node (lf 4228128799) (lf 622646) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 7305604288900155785236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419) (lf 9060401192))) (node (node (node (lf 1204363) (lf 16643981323) (lf 1204363) (lf 1204363)) (node (lf 129204361715875) (lf 123152013983820) (lf 129204361715875) (lf 129204361715875)) (node (lf 101553310987325458780586000) (lf 127555697704992) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018049)) (node (node (lf 385031) (lf 126450682740776) (lf 385031) (lf 385031)) (node (lf 864788446912544912) (lf 747682203089190920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 745501) (lf 7674737344151785357360) (lf 745501) (lf 745501)) (lf 3440941)) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356162593) (lf 972858892767887372) (lf 35738356162593) (lf 35738356162593)) (lf 131407277777063) (lf 3162479)) (node (node (lf 10625612834976808796176) (lf 15704342582) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259986953) (lf 972891878654083092) (lf 57729259986953) (lf 57729259986953)) (lf 16040943847) (lf 11543863340))) (node (node (node (lf 4630683653) (lf 954848888547082268) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1117009263874310228) (lf 97318390292645) (lf 97318390292645)) (node (lf 102157552558725185994768402) (lf 828759099465662500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3211529)) (node (node (lf 1433759) (lf 128649974612008) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 1044925280483049480) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195679) (lf 1044957171689521246) (lf 123710025195679) (lf 123710025195679)) (lf 3473723)) (node (node (lf 85232590831888008332066826) (lf 119852807847988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 747674506507845644) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 3506553)) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 128107668971721) (lf 7305793441184017317910) (lf 128107668971721) (lf 128107668971721)) (lf 2023603) (lf 1138742))) (node (node (node (lf 1630343) (lf 85768618475548) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 15704342628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098995421161226388) (lf 7674638259462424887334) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 14026940557) (lf 136347495727144) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559963) (lf 118759067353096) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668568) (lf 1071975472529522768) (lf 140752589668568) (lf 140752589668568)) (lf 3293511)) (node (node (lf 2214830107) (lf 15435874356) (lf 2214830107) (lf 2214830107)) (node (lf 97926090784102505085681668) (lf 7453277316283856453644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16644907238) (lf 900805696709787676)) (node (node (lf 56628540153895) (lf 12885721152) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173196812426) (lf 828753601236353050) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2039929) (lf 119852807847947)))) (node (node (node (node (lf 548883) (lf 15033171979) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 1008922871206674508) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448519) (lf 891802890870751264) (lf 14027448519) (lf 14027448519)) (lf 16577847487)) (node (node (lf 86321394720901) (lf 94563100622888) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 747678904554258440) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1044936280029069354) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 29139004465171) (lf 116559775957036) (lf 29139004465171) (lf 29139004465171)) (node (lf 96111964126363120197550110) (lf 5682263784414951669772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61029942616135) (lf 3490145)) (node (node (lf 6375596059) (lf 119852807929910) (lf 6375596059) (lf 6375596059)) (node (lf 127007486173379) (lf 891794094777696276) (lf 127007486173379) (lf 127007486173379)) (lf 1071986469458493610) (lf 123154362794024))) (node (node (node (lf 1597587) (lf 85767007567900) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 819276) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085524113) (lf 1044942872669356064) (lf 123709085524113) (lf 123709085524113)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 12482723880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 96760244731912) (lf 105564995944592) (lf 105564995944592)) (node (lf 696397) (lf 8191291214212866113584) (lf 696397) (lf 696397)) (lf 3244337)) (node (node (lf 86871553228934) (lf 123151745204276) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421881) (lf 5682272791614206427148) (lf 106115691421881) (lf 106115691421881)) (lf 131407143526599) (lf 3342703)) (node (node (lf 1335331) (lf 954865381221695546) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 891795194289324054) (lf 57729796874249) (lf 57729796874249)) (lf 16040911023) (lf 119856096297012))) (node (node (node (lf 13221601413) (lf 85767007682588) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 9150593986731289870426) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 8560081973902582349860) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 1187857) (lf 116554944118824) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 855775192826560520) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070879) (lf 972891881472655422) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 102814874558611) (lf 622644) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 909804095509102604) (lf 13624729795) (lf 13624729795)) (lf 57731273498665) (lf 3416479)) (node (node (lf 55528894275619) (lf 954868679756578880) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874766045380) (lf 8560181045397803286550) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1108019663920054450) (lf 12482723851))) (node (node (node (lf 9740205152082650513412) (lf 954848889621086236) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719403) (lf 134705744510984) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 882806693175001126) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 1543675923) (lf 864785690750517292) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 114361557975048) (lf 102816351084699) (lf 102816351084699)) (lf 6913040483) (lf 3195211)) (node (node (lf 2214830093) (lf 102261292744758) (lf 2214830093) (lf 2214830093)) (node (lf 116561655931074) (lf 7453376395475658784780) (lf 116561655931074) (lf 116561655931074)) (lf 16644907208) (lf 981870490002604060)) (node (node (lf 88859811120685952352403462) (lf 981894675969966152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7231889373497756303386) (lf 42336231399437) (lf 42336231399437)) (lf 25233924200) (lf 622603)))) (node (node (node (node (lf 1138821) (lf 819211) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 14227767372) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 101166210138144) (lf 14966972619) (lf 14966972619)) (lf 140753999085758)) (node (node (lf 702640716170477700) (lf 105557411659816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1450033) (lf 936830091722391560) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 7674755355251759988778) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 10537312389) (lf 8634058105779951190060) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405471) (lf 6272559594774731063308) (lf 106115691405471) (lf 106115691405471)) (lf 108203214782563847118798918) (lf 3424613)) (node (node (lf 10671579287) (lf 704566) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278150) (lf 7674638249566820237332) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15906717868) (lf 1105960))) (node (node (node (lf 872488965) (lf 1053928081825529884) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 8265123246295321624660) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 6272640672762163413028) (lf 123159329751184) (lf 123159329751184)) (lf 3285391)) (node (node (lf 1433745) (lf 1008916274136809512) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 127550328406024) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 936856486981271620) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 14564139157) (lf 954868679756480564) (lf 14564139157) (lf 14564139157)) (node (lf 1153027620231151800) (lf 6272586616372495335436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 135805726941351) (lf 3424627)) (node (node (lf 6644097059) (lf 102261292892218) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 828753600967917590) (lf 119310502125765) (lf 119310502125765)) (lf 811059) (lf 1138740))) (node (node (node (lf 882795696851353733) (lf 10469425180) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 97318390243469) (lf 128657491050586) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933445) (lf 8560172045895129923620) (lf 5704933445) (lf 5704933445)) (lf 3260685)) (node (node (lf 5435957261) (lf 1008926169741606952) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 936839987327189000) (lf 16644571321) (lf 16644571321)) (node (lf 6510223393) (lf 972891881875308612) (lf 6510223393) (lf 6510223393)) (lf 3522881)) (node (node (lf 120409073868947) (lf 123151745466420) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 6272640659568023879692) (lf 15235375299) (lf 15235375299)) (lf 66527500738633) (lf 9060401163)) (node (node (lf 55528894341157) (lf 105559827775552) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 855768595756744730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147495) (lf 109956263641099))) (node (node (node (lf 221195) (lf 8486484144393913319452) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 134702523793446) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 118759605190694) (lf 15101272277) (lf 15101272277)) (lf 3162395)) (node (node (lf 1812127763) (lf 1008900880973873196) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 891817184522125320) (lf 846779546229620890) (lf 846779546229620890)) (lf 15504007363) (lf 3178833)) (node (node (lf 86321998758028) (lf 109956934729782) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561454579844) (lf 972888579582279692) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545429098538) (lf 10469212171)) (node (node (lf 126455045701766) (lf 116561655005256) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 8191120065332397817882) (lf 1695823) (lf 1695823)) (lf 9445854497302812360920) (lf 1008922874092453972))))) (node (node (node (node (node (lf 155653) (lf 1106006) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 123158724870216) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 7453376403172240179226) (lf 5302214727) (lf 5302214727)) (lf 2105533)) (node (node (lf 1400971) (lf 8634085118581622439964) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 747674506507681800) (lf 7449600047) (lf 7449600047)) (node (lf 15101272265) (lf 7674737338654227218470) (lf 15101272265) (lf 15101272265)) (lf 3326235)) (node (node (lf 10403111059) (lf 8265042159511796252716) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 936857579513495560) (lf 12953559197) (lf 12953559197)) (lf 57731139018789) (lf 3277139)) (node (node (lf 1302559) (lf 119852807847990) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 6125012668180596998164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 130307900137643) (lf 109960223064104))) (node (node (node (lf 1204359) (lf 1117019160754192486) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1053962166686400588) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 891809487940616224) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105569)) (node (node (lf 647185) (lf 102258474139688) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 891795194289242120) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 794715) (lf 7305766433879904206896) (lf 794715) (lf 794715)) (lf 3260715)) (node (node (lf 1237015) (lf 11543543852) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 7305577262904345001996) (lf 12819325087) (lf 12819325087)) (lf 128108608643239) (lf 3359083)) (node (node (lf 14966841503) (lf 15033172022) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 972886381095862292) (lf 40136939708425) (lf 40136939708425)) (lf 1648378493627121710) (lf 981879282806915083))) (node (node (node (lf 2483134469) (lf 8633850931400998748188) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 123159530176596) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 972868789983297572) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 1302663) (lf 119852807847976) (lf 1302663) (lf 1302663)) (node (lf 169328347856932) (lf 891802890870751240) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913148743045081579550) (lf 1071965575314260038) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359035)) (node (node (lf 1269787) (lf 1008916274136809524) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 7453178237092054122508) (lf 5033730115) (lf 5033730115)) (lf 8781695141208057757862) (lf 3424633)) (node (node (lf 11476983971) (lf 1008908577824047162) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 882806692101259286) (lf 119311039013061) (lf 119311039013061)) (lf 2007219) (lf 128652189450294))) (node (node (node (lf 581639) (lf 8265006121918684200988) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 9150639026026098540640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 1044953871812460580) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 5436088337) (lf 15033172008) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 891806189405683720) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345441489) (lf 1044953874094161990) (lf 141302345441489) (lf 141302345441489)) (lf 3211591)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 7453250294686092181516) (lf 55530505183301) (lf 55530505183301)) (lf 13282196222757367775272) (lf 85771235541020)) (node (node (lf 11544076420) (lf 12885606464) (lf 11544076420) (lf 11544076420)) (node (lf 981897982089117834) (lf 7453223280784909303834) (lf 981897982089117834) (lf 981897982089117834)) (lf 2040055) (lf 13422878792)))) (node (node (node (node (lf 286731) (lf 123154362826848) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 747687700647411744) (lf 7449731143) (lf 7449731143)) (lf 140753864851644)) (node (node (lf 80999653353768227677749252) (lf 126454307012636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 118756651139080) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 8560226090190170095654) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 14161240211) (lf 1053936877918847020) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 1044949469739221000) (lf 35738356244535) (lf 35738356244535)) (lf 1603336999258325028) (lf 3162463)) (node (node (lf 6375612447) (lf 136347495530550) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 747678904554356756) (lf 113812943986883) (lf 113812943986883)) (lf 129207851638955) (lf 5771689995))) (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 1053965465221333068) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396576851988690042896) (lf 891817184522125344) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17248821441)) (node (node (lf 385055) (lf 442408) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 891797393312530440) (lf 105564995961004) (lf 105564995961004)) (node (lf 794709) (lf 972886382974910512) (lf 794709) (lf 794709)) (lf 3457325)) (node (node (lf 10256777031044682629126) (lf 5100716084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028272) (lf 8191020978444014092300) (lf 175926223028272) (lf 175926223028272)) (lf 135805324288199) (lf 3244399)) (node (node (lf 10625756950164884652048) (lf 900822185156345914) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874309) (lf 8191291198819703324692) (lf 57729796874309) (lf 57729796874309)) (lf 16040943823) (lf 102263909990452))) (node (node (node (lf 4630814725) (lf 1008892084880834588) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 15033172054) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 7010555471708161441828) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 1695903) (lf 622632) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 765703198936973320) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 1071984267011932264) (lf 15101321423) (lf 15101321423)) (lf 3244351)) (node (node (lf 85232590957989897410068490) (lf 123151745384500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 765688905285763084) (lf 13624713411) (lf 13624713411)) (lf 1908841) (lf 3539321)) (node (node (lf 15235113123) (lf 900825483691229248) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819716) (lf 8560172038198548529174) (lf 972891882211819716) (lf 972891882211819716)) (lf 1859795) (lf 102259682131979))) (node (node (node (lf 9740061023700435124228) (lf 1035913683047907356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 16643981412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070629994644) (lf 972874287675736102) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195157)) (node (node (lf 14027202705) (lf 15435874344) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 1044931877552914440) (lf 105015911276715) (lf 105015911276715)) (lf 140752589668560) (lf 3342663)) (node (node (lf 15944730714125) (lf 15704342580) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 891813890684928012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638249672) (lf 85767007469579)) (node (node (lf 88858040197222780681601030) (lf 126456722931776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 7453232287984164061210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 206716307161192) (lf 119856096297036)))) (node (node (node (node (lf 548899) (lf 1117015861950873696) (lf 548899) (lf 548899)) (node (lf 10920940892388331929636) (lf 116554944118860) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966989007) (lf 1044925280483049504) (lf 14966989007) (lf 14966989007)) (lf 16577716415)) (node (node (lf 95118293082253) (lf 1053936877918584872) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 855765297221763080) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 972885283060613162) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 46732801187861) (lf 1008900880974135340) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732417495893667069982) (lf 666609712812425228) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 61029942616103) (lf 3514795)) (node (node (lf 4228112407) (lf 123151745466422) (lf 4228112407) (lf 4228112407)) (node (lf 927851487757353094) (lf 7674584206371291693076) (lf 927851487757353094) (lf 927851487757353094)) (lf 1062978719843958954) (lf 6711214091))) (node (node (node (lf 1597603) (lf 954848888546983964) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 136347495727180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123159329751240) (lf 936857579513495584) (lf 123159329751240) (lf 123159329751240)) (lf 3227907)) (node (node (lf 1187979) (lf 105559827677224) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 12348293128) (lf 1466419) (lf 1466419)) (node (lf 696349) (lf 8560226095687728234544) (lf 696349) (lf 696349)) (lf 3309873)) (node (node (lf 12416376981) (lf 442420) (lf 12416376981) (lf 12416376981)) (node (lf 106115691389105) (lf 7453160222693544607756) (lf 106115691389105) (lf 106115691389105)) (lf 131407143526567) (lf 3482023)) (node (node (lf 2617548835) (lf 102260353368122) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077023300) (lf 6272631657866327261206) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1076488969238724782) (lf 128652189450292))) (node (node (node (lf 11074183301) (lf 954848888547098652) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 1053962166686482522) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 936849888569327652) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 1140957193) (lf 1053958868151468072) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 882796790993436680) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 7674737355146901635140) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375425)) (node (node (lf 120407060603027) (lf 1008922871206674484) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 6272631652368769122316) (lf 14161600707) (lf 14161600707)) (lf 66527500755017) (lf 3383707)) (node (node (lf 29140078370853) (lf 105558888251456) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 972891878788300822) (lf 1663051) (lf 1663051)) (lf 2040053) (lf 12483387450))) (node (node (node (lf 9740205152083120300038) (lf 8486457122796149047324) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1103463281961631756) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672326) (lf 891813892429758502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227927)) (node (node (lf 1812111379) (lf 11543150636) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221098) (lf 14497021960) (lf 855787295844221098) (lf 855787295844221098)) (lf 7181475939) (lf 3244363)) (node (node (lf 86322065875085) (lf 12482723894) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 7674737324360576057356) (lf 954873085387358340) (lf 954873085387358340)) (lf 1925227) (lf 1008892084880637963)) (node (node (lf 127005338427555) (lf 1053952271081635912) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436448837) (lf 7305676349792728727578) (lf 5436448837) (lf 5436448837)) (lf 141303956299961) (lf 1138764)))) (node (node (node (node (lf 1204357) (lf 1138788) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1117009263874179148) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 891803990382395424) (lf 16040714443) (lf 16040714443)) (lf 140753998954686)) (node (node (lf 774698310208405636) (lf 5100699688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 118757188075528) (lf 35737416622121) (lf 35737416622121)) (node (lf 122060489244874) (lf 972888581595545642) (lf 122060489244874) (lf 122060489244874)) (lf 3457321)) (node (node (lf 14295474325) (lf 119858310889516) (lf 14295474325) (lf 14295474325)) (node (lf 12953575611) (lf 6493920523659648335884) (lf 12953575611) (lf 12953575611)) (lf 108203214782563847118798886) (lf 3457381)) (node (node (lf 12819095707) (lf 1053962166686400566) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 936849887495585812) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 1138728))) (node (node (node (lf 1409359877) (lf 10469310492) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 8634058127770183745620) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 6494001601647080685604) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293443)) (node (node (lf 1695889) (lf 109957874253864) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 747687700647411720) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 999906881764573252) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 12349259924) (lf 105559827677236) (lf 12349259924) (lf 12349259924)) (node (lf 1153027620231151792) (lf 6493947545257412608012) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 131407143297191) (lf 3473779)) (node (node (lf 11208532131) (lf 1035930175722324026) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147973) (lf 7305658333195195957270) (lf 128106595147973) (lf 128106595147973)) (lf 679987) (lf 5100716043))) (node (node (node (lf 1105927) (lf 837755297698627612) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 136354072559706) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704818709) (lf 7674737337554715590692) (lf 5704818709) (lf 5704818709)) (lf 3293453)) (node (node (lf 2214731785) (lf 119853479051304) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 118758396182536) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 8560226106682844512324) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 1008926169741606964) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 828753600296828940) (lf 1613893) (lf 1613893)) (lf 66527500738601) (lf 123154362793995)) (node (node (lf 94569074278532) (lf 1035933474257207360) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 891797393312579610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147479) (lf 954873077803057163))) (node (node (node (lf 352267) (lf 8634058096983858167836) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1103509463195516966) (lf 4228243499) (lf 4228243499)) (node (lf 136903762026697) (lf 999900283486847014) (lf 136903762026697) (lf 136903762026697)) (lf 3195163)) (node (node (lf 10134659219) (lf 11543167020) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 891820483057057800) (lf 12953559227) (lf 12953559227)) (lf 15504007331) (lf 3211601)) (node (node (lf 103364630364308) (lf 1008916274136809526) (lf 103364630364308) (lf 103364630364308)) (node (lf 116561655931012) (lf 8191264172823892541452) (lf 116561655931012) (lf 116561655931012)) (lf 1630361895557480490) (lf 10470121500)) (node (node (lf 126455515504774) (lf 9150539933640156676168) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465227) (lf 8781415875692177211418) (lf 5436465227) (lf 5436465227)) (lf 9445854497302812360888) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 1138774) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 1035937872303915080) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 7674737332057157451802) (lf 6375989323) (lf 6375989323)) (lf 2007277)) (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 765688905285599240) (lf 11879702699) (lf 11879702699)) (node (lf 16711950553) (lf 972886382303821862) (lf 16711950553) (lf 16711950553)) (lf 3178785)) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 118760543928328) (lf 12684992669) (lf 12684992669)) (lf 1603338648727339076) (lf 3408215)) (node (node (lf 2214846491) (lf 6711509046) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 6272586620770541846548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962059) (lf 109960491499560))) (node (node (node (lf 1335431) (lf 15704612970) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 14630469708) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 936845484885409824) (lf 1712209) (lf 1712209)) (lf 2105537)) (node (node (lf 253963) (lf 116553870131240) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 936831191234035720) (lf 106114751783085) (lf 106114751783085)) (node (lf 745557) (lf 7305793455477668479024) (lf 745557) (lf 745557)) (lf 3309867)) (node (node (lf 47830836371475) (lf 1116987273641754668) (lf 47830836371475) (lf 47830836371475)) (node (lf 864796144299262110) (lf 7453151215494289850380) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805726957799) (lf 3391851)) (node (node (lf 999903581552459926) (lf 819254) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 8191246162823429537812) (lf 57729796874311) (lf 57729796874311)) (lf 1648378493358686254) (lf 1008900880973791243))) (node (node (node (lf 4630618117) (lf 864776894657495068) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1053958868151599188) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151171) (lf 8560036937906308562980) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 1433735) (lf 123151745384488) (lf 1433735) (lf 1433735)) (node (lf 169328347856916) (lf 936838887815544840) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195727) (lf 118761215950928) (lf 123710025195727) (lf 123710025195727)) (lf 3391803)) (node (node (lf 50031738724379) (lf 13422362676) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570601027) (lf 8559982881516640485388) (lf 5570601027) (lf 5570601027)) (lf 9076843046387410583718) (lf 3449251)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 891813891356016662) (lf 128107132035269) (lf 128107132035269)) (lf 2023651) (lf 1105974))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 136354475212896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098997070630109380) (lf 828755801064947750) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687)) (node (node (lf 5436219409) (lf 128649974808616) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559987) (lf 118758664650760) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153045214564909264) (lf 999917878491463760) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227975)) (node (node (lf 18143888236565) (lf 819252) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 7674611223571009454092) (lf 55531042054213) (lf 55531042054213)) (lf 136904835915977) (lf 837755301926486044)) (node (node (lf 1368103) (lf 8486511185782886891584) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 8560027925209495666714) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130791) (lf 13422911560)))) (node (node (node (node (lf 548875) (lf 1035951068658057312) (lf 548875) (lf 548875)) (node (lf 57727649128485) (lf 136352864600136) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 765702099425329184) (lf 7449862223) (lf 7449862223)) (lf 17248936127)) (node (node (lf 81000833945388945089052676) (lf 864785690750451752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 675621309442588680) (lf 11745452199) (lf 11745452199)) (node (lf 6107586635) (lf 1044953871946678310) (lf 6107586635) (lf 6107586635)) (lf 3326241)) (node (node (lf 7748434236364146507923) (lf 11543347244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 127557845188616) (lf 35738356244527) (lf 35738356244527)) (lf 1603338648727093284) (lf 3244383)) (node (node (lf 2080595991) (lf 116554944118838) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 765693303332274196) (lf 127007083520195) (lf 127007083520195)) (lf 1071986469458690250) (lf 119852807553035))) (node (node (node (lf 1597579) (lf 774704900767809564) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 15033172044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 936853181466918944) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162371)) (node (node (lf 647199) (lf 102261292744744) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 90162369658888) (lf 97318457409680) (lf 97318457409680)) (node (lf 794701) (lf 7674755358550294872112) (lf 794701) (lf 794701)) (lf 3178801)) (node (node (lf 10256777044239291965446) (lf 116553870131252) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 175926223028256) (lf 8559955859918876213260) (lf 175926223028256) (lf 175926223028256)) (lf 135805324288167) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 8265042167208377647162) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 8560226080294565445652) (lf 44535120437257) (lf 44535120437257)) (lf 16040943791) (lf 5100699659))) (node (node (node (lf 10000375941) (lf 1035913683047710748) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 819286) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 7674638258362913259556) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 1695919) (lf 136347495530536) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 792724797103849480) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321375) (lf 7305793463174249873470) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 102815008792731) (lf 6711509044) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 855760899175350284) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 3187075)) (node (node (lf 8338730055520019054755) (lf 7822320312737077985344) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747652) (lf 7674737329858134196246) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1859763) (lf 954865381221548043))) (node (node (node (lf 9740205138888510980100) (lf 1053928081825824796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 136354877866086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 8560081975002093977638) (lf 47834326425623) (lf 47834326425623)) (lf 3227925)) (node (node (lf 114361021636748) (lf 15704342568) (lf 114361021636748) (lf 114361021636748)) (node (lf 105015911276699) (lf 107764488110088) (lf 105015911276699) (lf 105015911276699)) (lf 140752589619408) (lf 3457353)) (node (node (lf 18143888187405) (lf 16643981364) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 1044936278015803404) (lf 117111478853827) (lf 117111478853827)) (lf 136355080093896) (lf 85771235721244)) (node (node (lf 88859811084653856798556166) (lf 128655746220096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 6494019610548032061466) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161192) (lf 123151745384459)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166162020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 1035944469373550668) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040730831) (lf 765703198936973344) (lf 16040730831) (lf 16040730831)) (lf 16040845503)) (node (node (lf 95118293049477) (lf 11543085096) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 882786895388639240) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 7674737340853250474026) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 10182981046450943836164) (lf 11543429164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732412989545260630046) (lf 6051198665889813790732) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 57731273252903) (lf 3375461)) (node (node (lf 6375596055) (lf 6711590966) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 828753600833699860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071985919098699946) (lf 126453166161960))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880736284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 15704342604) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008921229322158224) (lf 118760543928352) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3252619)) (node (node (lf 1187975) (lf 109956263641128) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 108856349032456) (lf 3691421747) (lf 3691421747)) (node (lf 630813) (lf 8781587024572645507120) (lf 630813) (lf 630813)) (lf 3375413)) (node (node (lf 14563860629) (lf 12482723892) (lf 14563860629) (lf 14563860629)) (node (lf 106115557171377) (lf 6051225687487578062860) (lf 106115557171377) (lf 106115557171377)) (lf 127008828350631) (lf 3359091)) (node (node (lf 2885984291) (lf 981886979388571706) (lf 2885984291) (lf 2885984291)) (node (lf 12101532530700077023240) (lf 6493992586751244533782) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 974947) (lf 1105972))) (node (node (node (lf 13221666949) (lf 85767678771228) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 14630551642) (lf 130303739125901) (lf 130303739125901)) (node (lf 981901281160872082) (lf 1044936279626416164) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195149)) (node (node (lf 2214731789) (lf 14227767336) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 891803990382395400) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 972886384317087812) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 120409073885339) (lf 1035944469373550644) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 7010501415318493364236) (lf 15235342531) (lf 15235342531)) (lf 66527500754985) (lf 9060024331)) (node (node (lf 55528357437477) (lf 981890277923455040) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 747682203089240090) (lf 58829979623499) (lf 58829979623499)) (lf 2007253) (lf 12886007872))) (node (node (node (lf 1138699) (lf 8634031075386093895708) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 134703462531104) (lf 4228259887) (lf 4228259887)) (node (lf 123709622493385) (lf 909828290939273254) (lf 123709622493385) (lf 123709622493385)) (lf 3277079)) (node (node (lf 3422724115) (lf 1116987273641361452) (lf 3422724115) (lf 3422724115)) (node (lf 855787295844221082) (lf 122058139484168) (lf 855787295844221082) (lf 855787295844221082)) (lf 7181492323) (lf 3293515)) (node (node (lf 103914386186389) (lf 12885426230) (lf 103914386186389) (lf 103914386186389)) (node (lf 109964384813188) (lf 972886380558991372) (lf 109964384813188) (lf 109964384813188)) (lf 61030076604459) (lf 1035913685531148316)) (node (node (lf 95668720124038) (lf 13422395464) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 7453250302382673575962) (lf 44535388872717) (lf 44535388872717)) (lf 136905775456441) (lf 116557292945492)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 136347495612492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 936839987327189024) (lf 14966972615) (lf 14966972615)) (lf 140753462083774)) (node (node (lf 774704907479523466) (lf 123151745187880) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605737) (lf 999880487445102600) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060489244826) (lf 936849889374634032) (lf 122060489244826) (lf 122060489244826)) (lf 3162411)) (node (node (lf 14295408773) (lf 8634085127377715462188) (lf 14295408773) (lf 14295408773)) (node (lf 12953575599) (lf 828743704692031500) (lf 12953575599) (lf 12953575599)) (lf 108203214755541699262988326) (lf 3359079)) (node (node (lf 14966579355) (lf 14630469686) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 7305793440084505690132) (lf 1646665) (lf 1646665)) (lf 61030076833839) (lf 136348502523944))) (node (node (node (lf 2483101701) (lf 1116978477548240924) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329702032) (lf 828753601907441700) (lf 123159329702032) (lf 123159329702032)) (lf 3318163)) (node (node (lf 1302667) (lf 1053952271081603112) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 792723697592205320) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001951) (lf 936857586492899398) (lf 53332690001951) (lf 53332690001951)) (lf 3359031)) (node (node (lf 14496743572) (lf 12885426228) (lf 14496743572) (lf 14496743572)) (node (lf 1153027620096901296) (lf 828747003226963980) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 135805189808295) (lf 3252619)) (node (node (lf 11476967587) (lf 1053944574500241466) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 8560036930209727168534) (lf 119311039013063) (lf 119311039013063)) (lf 1666396739890462770) (lf 116557292929078))) (node (node (node (lf 73735) (lf 8043618171436002656284) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 15033204832) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 972886382169604132) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 3288473609) (lf 1053962166686400552) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 999890383049900040) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179345) (lf 1044953873959944260) (lf 123710025179345) (lf 123710025179345)) (lf 3195205)) (node (node (lf 8043492070650799079562) (lf 14630469684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 42336097181763) (lf 7453232280287582666764) (lf 42336097181763) (lf 42336097181763)) (lf 57731139051561) (lf 136348502523915)) (node (node (lf 11544076450) (lf 12885524544) (lf 11544076450) (lf 11544076450)) (node (lf 120410416439491) (lf 909811792090497050) (lf 120410416439491) (lf 120410416439491)) (lf 8121147447) (lf 981894675969933323))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 134705745166440) (lf 7449468971) (lf 7449468971)) (node (lf 14564368585) (lf 1044936279760633894) (lf 14564368585) (lf 14564368585)) (lf 3244315)) (node (node (lf 10403094675) (lf 8633913990591875072044) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 936856480001851400) (lf 12685107373) (lf 12685107373)) (lf 15772442819) (lf 3244369)) (node (node (lf 103364630364300) (lf 13422362678) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 8781559983183671934988) (lf 1630279) (lf 1630279)) (lf 131407546245323) (lf 3489988619)) (node (node (lf 1035923583015338118) (lf 13422477384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 7453277323980437848090) (lf 5436465223) (lf 5436465223)) (lf 9445854497302812229816) (lf 14227767307))))) (node (node (node (node (node (lf 548869) (lf 14630469643) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 13422592072) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 972888580521803802) (lf 7449731147) (lf 7449731147)) (lf 2007229)) (node (node (lf 1155085) (lf 1053928081826021404) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 891789696731021320) (lf 11879702695) (lf 11879702695)) (node (lf 16711885001) (lf 8560181054193896308774) (lf 16711885001) (lf 16711885001)) (lf 3211553)) (node (node (lf 14161207443) (lf 981879282807177260) (lf 14161207443) (lf 14161207443)) (node (lf 864795044787617948) (lf 1044943972181000200) (lf 864795044787617948) (lf 864795044787617948)) (lf 1603338648727339044) (lf 3490135)) (node (node (lf 2214846487) (lf 126450682921014) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 7010456383720266088468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411962027) (lf 116557292929064))) (node (node (node (lf 1597575) (lf 16644104312) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 1117012562409111628) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 108863999754272) (lf 53331750395977) (lf 53331750395977)) (lf 17249018081)) (node (node (lf 385035) (lf 5771804712) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 118757322309640) (lf 106114751766673) (lf 106114751766673)) (node (lf 745549) (lf 972885283463266352) (lf 745549) (lf 745549)) (lf 3391789)) (node (node (lf 47832446984211) (lf 128654404042796) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 7674512144379207122956) (lf 1581121) (lf 1581121)) (lf 131407277777095) (lf 3441003)) (node (node (lf 53330676293661) (lf 15435874358) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 7674755343157132083220) (lf 44535120453641) (lf 44535120453641)) (lf 13503516619794991923246) (lf 11543085067))) (node (node (node (lf 2483200005) (lf 85767007666204) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 14227898452) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839151123) (lf 7010528450110397169700) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 1695879) (lf 6711509032) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 118758261948424) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321435) (lf 1044949475108126800) (lf 15101321435) (lf 15101321435)) (lf 3440955)) (node (node (lf 85231410240267290920763402) (lf 116553870311476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 8781343810401557757964) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266164902) (lf 3473785)) (node (node (lf 15235080355) (lf 12483067962) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 1044936278686892054) (lf 128107668906181) (lf 128107668906181)) (lf 2023635) (lf 442379))) (node (node (node (lf 1368199) (lf 109961632350236) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 15435874404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098997070630109332) (lf 828759099599880230) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455)) (node (node (lf 11879456909) (lf 819240) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559979) (lf 101166881308680) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709958062288) (lf 1044953874765250640) (lf 123709958062288) (lf 123709958062288)) (lf 3260743)) (node (node (lf 18143888236557) (lf 136347495727156) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8781415867995595816972) (lf 55531042086981) (lf 55531042086981)) (lf 136355080093896) (lf 864776899690758172)) (node (node (lf 30239321546787) (lf 123158187999296) (lf 30239321546787) (lf 30239321546787)) (node (lf 1053962173398212746) (lf 6272640667264605274138) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2023655) (lf 116553870311435)))) (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 981901273039798348) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 792723697592205344) (lf 14027448523) (lf 14027448523)) (lf 16577847519)) (node (node (lf 81000834017446539126980612) (lf 900814488306286632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 81366008102920) (lf 12819226795) (lf 12819226795)) (node (lf 6107586587) (lf 7305703380186586021930) (lf 6107586587) (lf 6107586587)) (lf 3162407)) (node (node (lf 1220629) (lf 8634031084182186917932) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 5534689831825006821388) (lf 35738356211759) (lf 35738356211759)) (lf 1892455) (lf 3318163)) (node (node (lf 4228112411) (lf 14227767350) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 855765297221861396) (lf 127007486189767) (lf 127007486189767)) (lf 1071986469458690218) (lf 119856096297000))) (node (node (node (lf 1335443) (lf 85765396955164) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1117015860944044108) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 891820483057057824) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 647215) (lf 1053944574500093992) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 91262015504392) (lf 105564995960976) (lf 105564995960976)) (node (lf 794653) (lf 972891880533131312) (lf 794653) (lf 794653)) (lf 3211569)) (node (node (lf 84023517546408279781031942) (lf 5771804724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926222913568) (lf 8781316788803793485836) (lf 175926222913568) (lf 175926222913568)) (lf 128108608413863) (lf 3309935)) (node (node (lf 10625756967207516225552) (lf 109963645616186) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 693636808134836246) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055) (lf 116557292929076))) (node (node (node (lf 11074117765) (lf 10469408796) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 123159932829786) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 972874287541518372) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 7600842271574581133446) (lf 981901273039798312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 101166210138120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967070927) (lf 7674737351848366751806) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 120407194837147) (lf 126450682921012) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 891789696731185164) (lf 15235326147) (lf 15235326147)) (lf 57731273498697) (lf 3219847)) (node (node (lf 1351717) (lf 8265042170506912530496) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045382) (lf 972886381230080022) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1728691) (lf 954865384912748602))) (node (node (node (lf 79791760605864921497911300) (lf 10469605404) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 134700106678280) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 855785095410728998) (lf 52232641372183) (lf 52232641372183)) (lf 3277077)) (node (node (lf 1204243) (lf 16643981352) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 108863999754248) (lf 105015911211163) (lf 105015911211163)) (lf 1859683) (lf 3162443)) (node (node (lf 2214830101) (lf 102259682132022) (lf 2214830101) (lf 2214830101)) (node (lf 117111478853765) (lf 972885281047347212) (lf 117111478853765) (lf 117111478853765)) (lf 136355080093896) (lf 954848892238331932)) (node (node (lf 88859811120685952419553286) (lf 136352327729216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 7010528444612839030810) (lf 44535388921869) (lf 44535388921869)) (lf 25233924214) (lf 1105996)))) (node (node (node (node (lf 1106053) (lf 1106020) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1053958868151468108) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 792724797103849504) (lf 13893198023) (lf 13893198023)) (lf 140753999085790)) (node (node (lf 6346382602072256233604) (lf 1116987273641295912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 891794094777597960) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 972886382572257322) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 14295408787) (lf 8265123224305089069100) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405487) (lf 6124985642184786214924) (lf 106115691405487) (lf 106115691405487)) (lf 61029808136231) (lf 3391845)) (node (node (lf 6375858207) (lf 126450683002934) (lf 6375858207) (lf 6375858207)) (node (lf 1035937878814244998) (lf 7674593213570546450452) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726061) (lf 128652189450280))) (node (node (node (lf 1089541) (lf 85768618180636) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 16643981388) (lf 1417261) (lf 1417261)) (node (lf 114912791167120) (lf 118761215098912) (lf 114912791167120) (lf 114912791167120)) (lf 3260675)) (node (node (lf 1302673) (lf 954873077803057192) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 14495776776) (lf 3959857203) (lf 3959857203)) (node (lf 12839366270349736509468) (lf 891820490707484740) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3391797)) (node (node (lf 14564139159) (lf 105558217064500) (lf 14564139159) (lf 14564139159)) (node (lf 141300197695665) (lf 6125012663782550487052) (lf 141300197695665) (lf 141300197695665)) (lf 135805726941383) (lf 3391859)) (node (node (lf 2886000675) (lf 1008908577555447866) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 7674584207470803320854) (lf 114912455614661) (lf 114912455614661)) (lf 974899) (lf 425995))) (node (node (node (lf 13221798021) (lf 981870486713974812) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 126458467762266) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 972885282657959972) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 3288473613) (lf 704552) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 909818389160312840) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 8560181070686570725444) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)) (node (node (lf 120409073901723) (lf 14227767348) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 8560027917512914272268) (lf 14161633475) (lf 14161633475)) (lf 57731273269289) (lf 9060319243)) (node (node (lf 55528894308389) (lf 1008911876090331200) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 765696601867157530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023543) (lf 12885426187))) (node (node (node (lf 106507) (lf 981870487385358364) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1103509463061299236) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 936849888703545382) (lf 136904298930389) (lf 136904298930389)) (lf 3293463)) (node (node (lf 5570207763) (lf 94563771793452) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844155546) (lf 127555697704968) (lf 855787295844155546) (lf 855787295844155546)) (lf 15772475619) (lf 3342667)) (node (node (lf 103914386137229) (lf 109956263641142) (lf 103914386137229) (lf 103914386137229)) (node (lf 954873085387358340) (lf 8560181039900245147660) (lf 954873085387358340) (lf 954873085387358340)) (lf 1630363545429098570) (lf 10470088732)) (node (node (lf 1035923583015338118) (lf 1117002666804346952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167947789) (lf 7674611231267590848538) (lf 5167947789) (lf 5167947789)) (lf 136904835801273) (lf 981901273039798283)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1008926169741606988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 891806189405683744) (lf 16040714439) (lf 16040714439)) (lf 135255903944894)) (node (node (lf 139275) (lf 426024) (lf 139275) (lf 139275)) (node (lf 91880723694654925561987088) (lf 747680004065902600) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060489179290) (lf 118759605272624) (lf 122060489179290) (lf 122060489179290)) (lf 3195179)) (node (node (lf 117108525670533) (lf 123156845821996) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575583) (lf 7010429357724455305228) (lf 12953575583) (lf 12953575583)) (lf 131407277777123) (lf 3457383)) (node (node (lf 12819095703) (lf 1035951066443415606) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 7674728321559367811092) (lf 44535120453701) (lf 44535120453701)) (lf 1648378493627318318) (lf 94563100622859))) (node (node (node (lf 4630585349) (lf 774704902915325980) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 9150566961834990714964) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7010510435711887654948) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 1433739) (lf 13422362664) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 101166075904008) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938767) (lf 118760544862278) (lf 52232909938767) (lf 52232909938767)) (lf 3408183)) (node (node (lf 118759605059732) (lf 109956263641140) (lf 118759605059732) (lf 118759605059732)) (node (lf 1597507) (lf 7010456379322219577356) (lf 1597507) (lf 1597507)) (lf 9076870068535266394310) (lf 3375481)) (node (node (lf 12013838499) (lf 8634031091878768312378) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035271) (lf 7305703369191469744150) (lf 128107132035271) (lf 128107132035271)) (lf 2023669) (lf 119852807667723))) (node (node (node (lf 188423) (lf 864776895462899740) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 126458870415456) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530389) (lf 972891879727824932) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 5435957257) (lf 14630469672) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 1044926379994693640) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490649) (lf 972891882009526342) (lf 141302345490649) (lf 141302345490649)) (lf 3227973)) (node (node (lf 8043618172539944263818) (lf 123152013983796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734143692867) (lf 7231889365801174908940) (lf 46734143692867) (lf 46734143692867)) (lf 66527500509225) (lf 85771235426332)) (node (node (lf 94569074278532) (lf 954868680830386240) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 6272631660065350516762) (lf 129207314800843) (lf 129207314800843)) (lf 7986798647) (lf 109957874253835))) (node (node (node (lf 1155211) (lf 9150566931048665137180) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1103509465208782916) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 1071957877524906022) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 12013707411) (lf 864785693166534700) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 118760409694216) (lf 12685107357) (lf 12685107357)) (lf 15772442787) (lf 3260753)) (node (node (lf 846763051944411276) (lf 116553870311478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834058006599) (lf 5682272796012252938260) (lf 47834058006599) (lf 47834058006599)) (lf 131407546245291) (lf 3624206347)) (node (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 909828290133966874) (lf 6376005711) (lf 6376005711)) (lf 9445854496202495295672) (lf 14228217940))))))
set_option maxRecDepth 524288 in
private def p24947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c2fe4cef810233ba0aec08102b9056e040815a872f01a41cb439980d20e62685c3511a1507f603381fc9c4b188c3054e23852e369234ec69d043936fe6df806a9c4301e40798165028d13f627e80349b771aec355c7330d55365e06e8d968d3f09d40708329053d19ce0ff82a08cc3063c03082cb1b7512fe1a4837481631a8434f873d0e9e19cc33080b102550e6e034839a816312fc05846cf8e1e1b3a37bc6d10ded19e63a686789ac335840f841f580ce00bc0fa4e1f81e204a270ec26b01ce0aba6abc0671aad35ce6b9821e99f3020c67c46658cca02c270dc0eb0822033a70cc0eb0826033a31fc63f011d385e14582ae8cdf1cb43374e15846e0a826a4c0e90301197e0588d490cbd384e37086468c7b017403e863d1bdd384633d86e287cf02141f34e0f80ce0efc29783989c1b0f1421b4e0b817210da6f1c3471bc5357e13c8d5e9c1303ac7024e078dc61bc63a786f09c0b020c14280ce9c070174058865f0e9a191c03780051bb137ae02e8dea9c0301747004d85816236140954e0180da001c1c143eb810a0faa6ffc067050e033a6fec3ad085137ee05d80cd05591a5e165869687cf103c1f34df98072023a333c0b10cce37de387872f0b4937d605d82ae9be7192c3504ddd81ba100c6ee4def87f601741a38dee9be301746f7c3a70709198e33180b09bdb18fc04546638cc6192c0374deb800e01b2334c669016137a611b82ac9bcf01740954de5816e03241564de38aea0f6a6f0c0c9018607d26efc64b0df9377610883a90c6b017431a4ddb8cbe02c26eccd6103d91cde3a887370b79375e1de843a9bab0174100803d00d5374e32586b09ab7356c0394dd181b6081413986969b9f017401f83af00d9363619482a29ad3135c216469780ba3634387869703d6003c0028d689b1b017432786771b191b3639686cc9adf02c46b781ae9b9b08dc15446a58e1e1a92681c4d707fe340a36fc73d0dbd1bae36886ea9b970ccc157463f8c7e02c26e4c04f1b8f09446e2c1bd03b5370e33080b09aeb0b740588d75028d340e058842d1a06197a6e0c0e7055136fe6ce81a89b7b192c32b4dbb81f204a210dc2dd043536ae0338daa9b7301ec10d4db7853a0cba362c7510d8936d602e80db030e06a40948d870d1136c60738db08cbb1c04368865c872701a42088349072536ce352870f0cb5365614382ae8e8701fc07382591b291b5e3a186d69b6309641564daf850e07d26d6c6bb0d371ccc34d4dab850e355a6d4c3bf086d1d0e3a287429a4b199c05846c3856e0b1234ec69d1a4a0a7a322c32b0c8a1b0a6d3c2b70585369620a80ce9b4708746b9c0b11ae61a7a6d0c74d0d39367e0db851703e11a4e39e86929b3b1a24325c73d0c95365e03082051b2d366e02f80b11b0a04ba6ccc08507cd17b66a685ec8d5f1a7c35782a09b2f00ec03546558e9e1952356c6ad0541365602780969b231a446c1c74f0d3d1a3e0308d908c7f197c3a686528c7b1bac058863f0cd118be34786970c5e18f432386e91b051b9633180b08c6b02c432f86630c5e18d432386e51b07360c0374d938e7a1b926c8c1b703d9363e1a3846f07113636035800302511abe3a786ae9b17021420780ce9b13361405846398c7202c26c3c73d0ce53616339873d0cc518e631c86648d6718f43594d83800e0e12338c74d0ce136060eb88f29aff017c01e80db1afb01ac6adc0b11ab6191a6bdc2930cff019c0fa46758e5a19fa31cc6390cea04a204cc07f013135966b2868e9af306340944d778e9a1a3a33dc74f0cf51b863a686e09aeb19ec6b9c74f0cc135c634281aa9adf356c342415f8102057a6b6c0b7055135ae33a872d0d2935a6094806b1acf19c46b2c74d0c8d19ae3a7866a83c7020c0f14d638c7a1a5a392c7510e49358634b80b10c7a199a0f1c28f046107760ee801d03c5058604081609abf06dc0f54161820605826aec29f0d5b02c43568d5b8e9a197a6acc0670526355e0dd81f49aab01a41a483969aa7007c01981da8d8302040b046438c861b026a8c1c5038e17426a7c5d308f615942fc4d3d9a7a1b0a6a6c7410d6f1d4435b46418e86190436b832a9a970a641954d498c5e1be421546d39a1a00d2322c6450da5351e19682d10da61af63a986bc9a8b046c0bd4d43856a07a416747398e7216f26a0c5e30c3134fe02981de9a7b1d4c39f46b98e8a1ae269dc1cb052208ba69cc3030c1534de147822c887b0a341174433886602ec21e4d358c4217ea699c01b00620dca5b7cb6f047e329a698c1bf037a0be2697c2f505f2020c0de828f045d34b60de824f045934ae18d82f49a030d446804d2996120e945824d2785421a3c692c74d0d59348e17e82f89a4302dc05d84d29a3f189468ec3010c15346e03483929a331b9c68bc72d0ce934561ca8d138a4214ac2e84d11834204c2687c0c1018e00d2686c1bf03821742685c069082e0e4a684c421019d115608084548bff18a42ff470b8e9a1c2a683c5d30bc617f2682c4130875340e3a686f89a03021420b83e289c313843054cfd810a0d2c67e4cff882201a41db8349072933f620783e299f715fc67cc291046133de0e1822c99eb17b42838cf38e821c5e3a8871699e314ec0fe442f885e10c40674cef82160572676c5dd0bdd33ae226844f00690b7e15d830b05bd07f60e1828d03f9) (q (ReplayFast.packedGroup 6 0xf6a78bc0eb087118b603081b30c5939ee1a48e7a9e2b03e46c24f1380fa10143894f11842231f2787c27f032e1b92786c19b05de056a785c41f07313c2614282ac9e0f104421b4f05850a09240de822c941715645054f038aa615345034f0199e617aa285c4f30a153a5674a83829dff0f8c2ca4e1387fa0e9c70983869dfb15d43574efb80720fbc0464ef989220f5a32cc6750cb202320a3c18d01f2051a77bc5750b453bd6041828f019d3bce07880f916213bc608486c09b0b017c6c24df39be636e2777c23b1ddb06dc6dc4eeb80ae0782774c05700693b9e0da823d1b713b9631186169dc709c40da823904393b86205851107093b7e0cc8edd820604c21bdc41706f536260c38d8902593b6e0cd82ef051e0c9276cc2ef1a6d0ac612e80e701350aae15880b905553b5e27484eb090610da4b6c96d113e156c4b24ed589e2141a769c48509d13b4607e815a9d9f112c2324ecd88ee3b22765c0e908710dee1a8839486e30dc400f837a9d93112c2334ec7889611a2762c6c70d721b0a761c2271a453b060aa849c9d7f1d242f74ebd8e8217ba75dc44b09351b5e36b832c9d73046c2334eb7844e163a75ac13902f53ace11382f285c70adc1714eb180fa01ec2bd4eaf8c260bd22bdc4f30af53ab603086e91b26358c372800b03d93aae03e84070e2516f61a483b91a35146e28d871f0b793aa602880989d4f0b7418a4ea580a60782751c34707523a861c28e139c2601ba68cc05f08de1ce468c812e9d3f05b40454e9d84ea0ca41884e9b807e037410883af00dd3a6627b858c8c7f035c1f880450c7d3a5e01f83a3070a3a56709806c994f32ac1d18ca696fb2df428b8b709d270a2c748c4150b653a3e0c982cb02513a360ad815f0216126a745c0eb055913f627f84fc8a6f122c26945318a6214dc2e8435586aa0d4c2e84d7580f609ec6ba4d7380f609ec16e8d729d1335940f64e8785120ccc73e4e8588220e52741c25d01353a061de8d1a9bbb039c6ee4e7f836637546b281ea9cfb03ac1574e7b87760e5273cc167035139de1ff87129ceb02dc1924e7380ca067c0674e71866a182a737c039075a0fd40368e6d9b7a0232735c7010859377612c8ddc9cd3013404d4e6785160aa2732c28b0559398e245814a9cc3068c1924e5f86660a2415743198632033a72ec28903463862684c1a31a11396e27b85929cb3165c13540fb81f604c2711c19f00ca388a72bc41d0735342614b8d089cab10741cc4e539bbe10a2728cd9d0355393e20e8d1a9b1f00e40698d8e9c9b00e40354e4b895a06aa724c3f50119391e01981e09c8b104468d4e4385861adc36a832a9c830eec68d4e3f8a4e0e6a71ec12b1ad607c271dc411086938e62fb857084bf098412f860a9c6f0e7421b4e358692346a719c03306e9349e69381ec9c6311bc0974d718e2635c2717c1a309a537c66f883248cdf045433786369c5b0d241cd4e2b804a076a714c2db0649387e35982a29c37143c1cd4dfd8c9601ba6fcc63b0d6937c614b86169bcf03341924267883e033a131c2670c12098a6f1c6f908513776027809a9bb703a404c4dd985b60c9c1924dd181d2026a6d9c34906ed367e2cb82689b1f022c6d9821c8d3b01ec11c81b50d3936361a7834d0ba135fe0278261013535a6200842a9a0f188468346af84e208e40da86af043902c60ca80b08d3b09c434e463f80ee18fa68ac0611bb134460348d148ea701f46ee463d880618f2317c0630c5d1d460c38d7e843701ec10d474f81be37f23a6c3ff1ad11d1613a8d8c8e7b01f46f1473b80c6367a39cc4051b1d1cd60c38e1e8e6701a470d4731830e379a397c1871ba11cb61fe8df08e5301dc6fc472380ca3442037c05d00dd01ae02e806a80e30174038406d80ba01b2039c05d00e5051e03c814683d701840f5408f80ee023a10ec07b0439052603c8148829701e40a5438580c60e12045c07701150f6603e83d88707018c1c1438980c60e221c3c063070d07c603081f083db01840f641ef80c207ba097c05f025d04ae02f812a825b017c096412980be04a21ebc07d07ad023603b808c843f01ec10f43db80fa0f6a390c7450e711c663a287188d4f1d4435346338e7a18ca336c73d0cd91c4e3a68dda8c5b1d3431646ef8e9a1ca236dc74d0ddd1b6636d86d88e231c4c38847078e261c1a38fc7330e3d1bb639986ec8e371ccc38d463b8ea618ea38ec7530e451c3e3a9871c8da31b4439847018da21c02384c70f0e5d1c0e387872088931cb4224468b8e5a1a2a318c74f0c611b763a786dc8b7b1cec2de463b8e6a16f225bc709096d11263818448802b18ec00a46378c6e0052319c633002918c631880148c5b18b400a4dbf81b601746df4e2785ba063c13d83109abf01846af4d7981f2017c6bc4e21830a3882707c4111c1d36be0338dae9a9f17946a74d3b810634ea21ec083087934de0418d369a6b174c69a4d2d810634b22ffc5d30bfd0f8e04283e2813701fc04d4cf180ce33c21f2c08507c90fa604283e883f3019c0fc41f780ce07da0fdc06703f508d60418234845b020c116422f810608ba118c083046133de0418cf68467020c11945f98ba617e2233c5d508cd33ee0418cfa872b01a41ca413180ca04c204bc07f012d027603f809c88d7175423544658baa1192234c5d508d117ee2e985fa8bfb) (ReplayFast.packedGroup 6 0x109c3f74a9580d22a541d383ad17392a560348a97073e2a527aac3a7075a32da7a6c027002e0dda36ecd0705ae1e6406280b500ce005c01281e11e9a2b6c56381ff0db93d3606280b500ce005c01281e11eaa310c1058f4c9eab031405a8201040a0abc6274f5185ae341a721c2b51c853a5e1a08e969e9737e416147838f063d2c06280b5002e009415781e11eaa1e647a88f5983fe08045744f578f820b0a7aac0b5018e019c21c8c889ea32b1c62f82051ea133a6034806517a6337c165851719a218546744f53855e32ba7a8c0c5002e009473e8f4f83c2313a7a6c2af18d51b761578ae886d31b741b44f4b85ae1e0c6834ce5818e02d421d8ce49e930c9c7a24aeb83fe2baa7a3c15502f53d1606280b5055d2b1612482a88f0f08141008c488f07121c23f878308fe121c06380c5016a019c2fb82d70f0e2b1421d82af15b2322c1088c68958b1e1c06380c5016a005c01281e108760abc7a18c61189a08445624f438406080458547878f2212ac3c34783818e18842e980b5004e005c7a1843b1e8a0ddc5788069197a32e41d187829e8b2bc406280b5040a080464e8c53055e0ab4180825b0c153d0e06380b500ce10ec63b4f41802e00940f04e01818e02d421d4b8f8c0e2e3a373c64d0dce0e9c7004f3f8b12162c29f4e9d83123a7279ec2731a293cee31781ec9a8f06340c78d469e730bf417a4f3783663cd614081ec9e6710a46fecdfd0df93cc668783949e5f107c1ca4f2d8a5e3c72795c28d049a0ab2793c34b07c53a8e13b80d70dc93a2624a86c09cd3354433f4e5b8922052a68ec19705060c52097c18d01f204ba625c05f032a3492623c3590ba130fe05a80b30696015401a4c0d892e34025f0c27903e12f7e083813097671b5c2f84b7f860a05f40c080fd0d812d5620d858506b20f924ccc5db0bba26625a5c06502792cf603381f70056033a412c7410e2e1412402c5e70c2d1ffe2ec85ea8fa718ac68e47c986ca1ee627985048e1f0d8c2ac85048c531824300833a8bff18240be8e6902f517f60ea829d048d17ee23c8ec88a3b02140418e5a85ab17fc3e9876f06620b5459e451b959e31c41d18c7285ab18a404280830f921e6c41082bb03d2177c40d82d509e2165c2f185910bf617f42cd856b08f6146c40284410ffd0b5640d88210f360b5438a87b91da90b56410882509ea030405f85b30bbe1e6c0f486290d7a1c3c31d851d1a820c2416a846d10092cf62b485ff017e00ac33f83310f921e6c41081e918f917fe59e854b06621e6c41085550aae20ac3f284870bfd2cf62f3854b066217ec3c7882a967717942fdc6290bf52cc6314847f0bf92026744806e8edf1dbc3e947f98bc612142fe47f383aa14323d8c5990c151ea60428081093d1dee015867e8ee30b042e8476f98721dbc3bd84a90f611dbe3b78c390ef61dc425987f88ee31ea461c877b0fe60cc403f808101122cf40a28b8510111dbe03f8081158212bc3b78f2d09461dc23b7cc3909561dba560c30302f91db6269861c86633a8c16b882b06621f4c3d487eb017e00ac33f87c906661db4180807f010600ac40d8ea5158209aa3b6c07f010205e43bd8b4b0c860b743b64ac18f3617742cb882515821ee60eb87b8958313cc3cd855b19e91fae03f8083167e098a23ac47508c91f0e28387c18e361aea3d9c2b505890cc619887d28f1f1e6c2ad881a8edb01fc0408b310c850cc675182d7105630e4198878f0eda1dec5a581451e561ec679688088edb08dc05f80b316fe1ec4156876c8f6308643cb87b103a61eca3b6c7c1188e1db40a287ea8f83021404180810942127c2e585950c4a185419d47b18f8617742f787b30e821adc6d3478f846e006401587b1187e1e3c0ed8be08f6302fc11b80b300fe020c0408b3916fe2f7c11f82ad17d90cc603f808301020cd456083311e4e1e3e03f8081047a08e459d433186620cd43d881450f1e1f045a54ac186620cd43d88237003200ac0ed8be1028a30343c787c185ba190a3d8c237003200ac0ed80bf0cfe01fc04187630ebe1d840e98be117660b745aa823b18951e3e11b80190056076c19a8331017e19fc7958f2d0f821e3c56087b0971b13cc2834b85810a0204263849e9697020c5c28b4b02ce05ac5c64b4b970a01fc0418b1902ca2d2a606c07f01062d4c0b38c0c988f20243bd807f010602040a2808917c22cec11c8b38987f08dc5c34c3986063ca2560c08303a62f845d982dd187e2b041028c4a9767311c5d982cb18713cb60428081175d3c9e59c823f17d92f8603f808301022cd45ef823b17c12ebe22584a096ff006401581da96632f541658b7f175e05b45984ea3817a00a4098451f8a3e17425eac07f01022f545c1816d166d2f66180807f0032020c0158b8f83c209aa5c2c07f0106020459c8bd702da2e12134c269017e02cc1574b4d88063a8a59fc01900560782321c07f01022cfc32142d18bba0b4259fcf27171e05ac5a64643967e2f62168c2d10bde190c3a54f2b805200640904dbd807201b46de87289e5301fc040817c8f57044c3d54b87817e02cc1564b3f970e05b459f4f2782ca059c58f4f25850e3c72468c051013522de46888c106c622da791c1c903961742790c5d103960be278fc07b04e2349278ec1bb03ed3c6e6e8830501313c6605b84389c0f100c1a383891c0e))) (q (ReplayFast.packedGroup 6 0x1b7439a80f11e921c4236ec069073a019c38286dc8e6b01a40328bcf1c722f42388c0db007601a40c38db503520b2c3448ccd0cda045422b8f4c8e0f122454880c708da01a40338065197a320c5e680f11e8a0c9c19987111b691c1671c8c868973061c07880db00761924326866b0d1604540d5845709aa3d9a244ca91018e11b406d80c3016a01a403380650046005c0b1816d02ca12e46418bcd16e630140c3809702b608dc16d84890e86092c62d8c951baa06cc13c8df28913008c061815b05b601940348bcd00ce320c65484891b2e081434b8647199e36847868eed192912e62368163018e0ec40b68069073a3da45b58b771c722dd2244c069004609cc13f827919463c3464744738bb611cc3838ebe859311b40878065027506e600b8e2a818f01a4236839d03722ad406382c909122c0a164c4d500d20194551818701e204ac6c38689016a005c07182c903550b360b682cc876b01ec0db8630859b035404641b980d22c140638479090a06e431180c6837311b403480c7156a0ed41ce80b5002e13ac25c87891e9a152c57d81b90593058c0b68099150d06e6236804900d20ed458180e300ca2a8c0c380c709aa03c40338ad500b606ac344866d1b0e045439a844106be0b2416684730e0a1c1c39b8749037217c43ae8632876b031c236810f076a2d2c242878980d22c1c413855f0f310ed62368065021e04f42a58069084a2bbc2fb83b50dda1d1c2f88826818f0e7406380b5087601a47a38b028eb301a43ac8afb16060eac58347598f3a2c041cf8b0a88db1e2454d839d00d211b45778aed073e1224578446d8f121d64034846d02722a5a236ca9b0f1211b44018aa08f3b0e943ce4aa1873a0194550839f09122a92397c2cb0e5d2bf6728806a8f132e4c1d68afd073a2e5c3c4806909122e825cbcb93075a2a6c1ce80c7016a01a421b8f6c972701a454d8afd196e1d6409c8b9c97031d1c2f84afd874611b454d8759100601945e1813917012bd67a28337866e39c254dc39d1003009c00b83748f1304e43ac475b8bb617ba3acc46d09721d645488a9b0eb62bd4400862309c91d6e3c480690dba12e4032802519be32ac5e783ff040a09cc7528c5d09ce30d426b875b0ea11e260338065074e32245e98789195d2be62f58d4d05892a9e06e820504e61c4c6c28647000601aa3c4c46f040a1e2254dc06915362e8c1d38ba88eb30e743ac848900d22bcc65f83a719891d662368759066e3d12401c46f10051d6625c84e91e8a0e74700833315f21d64400c065156e2c2455384d708de20023acc40900ce019402d83a7186e32245e98cd101b611bc3ac8d8895f30e74700806915ea141416b857095eb01a45824aeb874e0ea46734adf836e345254ec2791dcd2a563e0850c8d1f09e434744db840239fa236c46d09b62a44549c62309d92a461ce8488951f1a4c0f64a6f864a2be219ac3351cf920360ff8f3c9017178c2fc44718bda1eca236c4db08da202c23884dd02722bd2238c46d09b6202c4068a6f027211e41cf847115d92a3606280b5055929be236880b02722bc2406c80b08da01a409c8aee9017136c236880b07460eb41ad806914de13744064a6f80d204e47b6480b89b611b41ce80691016137409c84791e9a3d5465c480d82723302405c39d08f23d3409c8cba8f23080462944db89b6203a388c2cb199d1b7603480671909141666f83b119c511b61ce8069004e005c236850517420dd454a450580d211b45d280650dba0e74700446d88da136c1ce85051c020e9c3888f4117251c460338b9704021e42282c39d08da0e8c1d38027002e14143888b9f175211e41bb471180ca1b7626e813c8a0b2eac244c0c7016a10da236ca8f153a019409e846d00ca04f426e8a99152a11e4238c39d1e9911b60328a8d030e019c5488a9d14de136c1ce80c7018601a402d86dd0eb62004269881309120e04236847106fe112c40684690bce380454c83a501c617ac3a087170a0a17442a482b30c2a1cdc54981b904fe0b2c6b0450586b613bc282880a89b70e7406380b509aa3d6c26d871108762a62388c4d50e211e761d08afc8e233d6c26d839d018e02d4388843b15e11c4609c84db018e02d41ce8f5b08762c222a3caeb15bd136e2a384db02723dba26dcf710a96151c7ad839d004a1e742f887490e22136c2578ea519c936fe378869099d309fc34b4ce581b6031c06280b500ce0194672843b17a6322462f8187007a08040d9806b1b7e191c1938d771ea6019c644806517a609cc3978ce903d91e762a38f5b073a1b7406380b500ce009421d8c891d4a317c100879c9ee3151c7b78f5b073a031c05a80691ee204e421d8cde9ee30ea42a38f6f1eb60e7406380b5027210ec67345479eb60e7406380b51ee2151c1d4843b17593dce35b82c68a8f3d6c1ce80c7016a01a47b945438a8e17142a14f7388762e827b8c39d0dba15c27b7cf5b073a031c05a8f6f08762e6a7b7c06502820e7436e848908c6031c05a839d00d23d6c21d8f6d997a3dae1d18cb89ed302d400b809897b73da45ed816b169d3da60b6816516813626165827f1b113d9e36e84889e2b063478a4f658e823d8e35b82c29ec307642864777895e1dda7afcf5515dd3d7600980051d413d1e7ad880e9a6b178c69a478385fe3d1a36ec7830dba121c40787e31eb7) (q (ReplayFast.packedGroup 6 0x16dc7ab4a51823611aa510c4ad09462882517ca51094e128c5174a5194a212b45134db5823611a26cbc4fb0ba136260ec81d7112d35d64a584a712b535ce17c82f5051e08ba6b0c5cd05e5353622584651d920d2c6a5c05506e9350608787b29a77043c23449d788fa119a440c881095a12bc43448639a76275c25a88629a7712b4257885e906b12d441a4881945212d44404d2f9a5e252c25a884a9a5f12b425788468c8319042f54d2d9e021ee2446c1d903ae2232695c4a50962252257ac2b50e6e3af250fc4a5096212ac50f4ab588de2caa119cab50466106c57a471f86362a6a28cc3810aa614620abc157064612742e3861a8a3317bc3a3871f0a3134a61848d4a893312642e84d1983b225c64b88cec99ef0764672c2b51eca17ba22dc5ef0e821c5c35b850b08b60b1a667c2ff02aa333a66bc5e30c2d334e0ec8cd1856a0b0a552c2ff1549311e1ab8c46999f12742e0860a999b171c24e4cc5895e12d45084cc1853209923ffc54d0ffd32fe35e82ce9977114c0ac849c996f103c1f24cab86a232a620b83e495372a6c30d4ca585b204ea4b8c2b51ec91b0e36182c5056a25c236bc30b0dad328e3108c1a992b00bc0188235019a0faa60fc0c90196307a647c10f0589321e2e986270c15321631188049907189430b4c8188360a4460f4c5b8bce152260fc23500660faa559c31b183d1d762fb8ab28a0b14143ae4c33803e0782617c025018a08d2615c2a704d9307e3128c1e984715242a085651a351b5e36b8cec983f187430d85e71169306e2f1861a95fb036c57e4c1181be3cca602c18f1ae92f860c78d72876b15341da4b8f8c0a2e3a373c0df0dcd2f4e03b8ea297a301847874bcf81b606aa5e6c0df1c252f260ca8d18900309ec753463d81be18f2212c425100112e62cb84b88f3b0ea43ce4bc58322396a505c54d14152f0e06c8e48977f03ac7834bbb80823a7a5d8c0d91cdd086e13d821a8e9b038c3a6474581c21d1239ec4030e791cee13e873a8e73018c39c4bab838a07e2394c0570e511c161fd870489c70a1c2714ba5833a0c42166c04105992cc616b8b30974703a478d4b9d81d23a0a5cbc2fb1a551d260ce874883730a3c0dc480b8c42202a5c9c5871a752dde3108d4096e70a3467b4b6b896a1fb25a7cd9907ca112c1a58468846736641f2803306ae3b041194af58c02185c30e85c705de1272577c51710492bae0aa849e956b1824552c155093a173c17c42e380f201ec1714aa388420a440674aa1883a16f254dc5c905e509160ec82448fbf055438847db890211dc3ef83670fb52a5e14381fa952300bc00d81e0951b06ec0fc4a758b9a1512502cd6700d90276074809c8d3f08e434f48b588360a442c485b2904b3d7479d4813836e2f82406c6230c35200e029812090030e9c05545058a0a34a23c4c2f9049234ba3aecb0d0a0b2bac282475986ce0d9445a475794123c0c502474982163a2239ac1b304fe07aa394c2491b891c46225849c8e0f0674768470586860fb41eb46dd85f60be232dc5271e5d10f60e1843c849f015c0ef824f04a603d4219462d83363b72271c52903f512e6113826489130c0c236c62506710ed62ec84f1104a17aa1afc5171e690d760d9880c80b7137429b4027802e0e7402d802706e90c4624b815c859303d421d41b985ce34b207ac4e30c15016e02d80f505920e745488e390eb1016e548805b01ea0b241ce8e3907520e9c1d1839d1002336a07ac46d021e2d2a063c195018711bc09540ab81560eb41d78ce08157334c1d88cd6812f095c0dc405b818e11b403480ab184e025c611805b151a09740348a7515e9016e0348065176203c40338c1b00760e7402d8027002e2d3c03b80d3018603d432b808b011a08dc0dc8c111baa06cc32486310cd60d7408a8c2f08ae0dca07ac0c300d201945d880f100ce306c01d839d0cda361c08a8e8f08ae30ac7a68e87185e0eb461940c380d22d3c0698065176203c40338c1b0076031406180b50046058c5ed815b05b60d7c615819304fe0b2c74786970cee08043678c1106220c9c1548237049203d460f435f8046030c0ad82db018a02d403483331e1a307c6e680f580ce01a460d81b704f2034c03b839d00b6009c00b8db90d421a94319865b0e520d741ba8c2e812f11b4034806501562ec407880671836031c06180231b2e09cc3238da10ce23a3c61580f502c6025c5a78bdb1e1a056c60f82db1ddd025e23680c7015601a407a816300ce306c6cb864f0d6609cc10280dd016a005c70a809681eb01a40328bb101e2019c60d8d970c8e1924335865501ba00ec1ce805b022a115c7a68c2f06c20d7c04683b5169e307c6e48c110eae18b2055c46d018e00ec1ce806900ce019454884890dba12e4055818703122f145dd8bcd177e0eb41d88f5b1b2e08145e48bcf17a2191c32485f71aee19ac7a68457022a003c07a81eb05a211e440944b9818e11b41ce806900ce01943828c83179a32a46cb84b919bd1c16063846d01b600ec1ce806900ce01941d68f5b03561a24325866d0e0e365c5dd870519011c1e0348065194a2efc382cf4d01e2115c08a46dd85921c1c7ad80c707620eb4244846d01b600ec1ce8069004e005c39a80f1030e1b7419981ab0d1219b408a845706e60b6466a8485101d1b761ce846d018e122438383ad0762) (ReplayFast.packedGroup 6 0x70c146867e9f57105c1a8839a9f533ab41c28013801a004c68a42d380be01841694cf5898e12722dbc29503f516d667a85b50b6d33d667a85ea9f4f0fec2154fa5821e119a7d1c5cb093a12841ac8a389f4310641f14f9f87c2126a7cec05713312b9e5178ae69f3712445f4466380ba198a7cccd5103f13e5e2978e7a9f2b00ec079816501b605247ab806c9f270e6c01981f89f23020c14680ce9f1f100c1a38382846303cc0c28148839708c411681cb0b193e360818ba49c6306547184f8b89ba34127c4c0e9081e026400f83e29f0f121c6834f8581ba01ba7c1c4f71d6d3abe2e485c702aa3b0417f8eae9f0316241f24f7f8d8a3df2089c1130f65275e08d89d68e3f171c38f849a9efb0adc1704f7b81b606a46ce806c99b70e8c66d4f798d6e0adc647863a859f0aec18582ce9d670bf47594f779d6e089c6b04eb78b2e3ada400c18f10013dd631584ea998b12cc6624c818b12320225cc2fd09713b4e3138ed2977f0efc5df4bbb81aa2eea60dc6211835093e1e2824e8c73017c31c4d47830a351a058c05f01613c560c38f149d2b0eb401f806c8e631a54326806b000a07b2373c6e7074e345c398801100063a527b8c2a7054a033a7b1c6231ec5306e2f18617052e306a7b7ce930c391fe631187f89edb01541b94f6988f2119a7b3c31f063a033a314c623063a186414586289ecb11e42744f63898e13aa615c09318553d6e0408085094135d62e385c9021925264a48d749eaf19ec3244f5386060602646c44b089e1b02631cc63161a08046464f4d823611e427481790e92119a7a5c4ad1135270611c832a936f3d2c4e084a7136d3d2e25184ad13693c86040808305f126660428f2082a7054c4cc4f49850a0a2c2c74ebd816e3af26b6c0c91ad92f0e0228bc29e8f066c3604f21869600d278ac0f102553bbe14782349dcf15d410e4df986ae0f8a64fc47908d52bce5798c9f040a31e2695c29303ed34662378f1499cb114c0a98ce519ef28e42504ce5893612741f281531a1d32860a7849c94c700ec036478794c62afc3c38c3c8427074c1094107820e17425b7c0511ba1298e5b78a62954f01845534b6f841607fc5674af595ee2b9e650820518f9298e633878715cd29661608d8c947f03fc08085d0947b121c2fc4a2f92fa319c1048ae694430d2c50cc41b07c527de049817c9337033c0498b7e9333114c24e498f8616390a4bec20704222b3a18cc951084e251218bc31706311f4e2cb87d292c311441f2495b883a0f3a488c55912f91ec62ad889484670bd417f82330baa244431587b092b32a54161491b89e61c3a488c23312223b9c16c891b1dbe046c09f491b85fe3512488c23308f20bd23efc4f30aed153e2a78a6c88b715642ad88be846708cc3ef89991222246c22d84a514b1246e252891a88b734ac0ec845a92232664488895703b233944c74931947a129c50c45e186ce178248bc4c71d81244e5b78c5692131794313848111f315942fc47df84663b9c3ef84a5094e286a3efca3f0962289a2f0c36513ed142e1b1855d0fe508ce17a8623098e2bac1198cce85eb0bd452e850b05ea2882285c8f90896178217acee70a160bd44b0891314c50bd617a87df1336142c4988909122d24c668c89a285eb0bd428587df13360acc49885dd12b613cc2f787410e6e110c4ac450b91f21f7c4cd8a2f0946142a517c7df1291266e7738a2f0fbf0bd42e788f90bc31f7c0aa8eee85eb0bd42f08a608b6f16dc2834909894e24222f0c4f311f23c842f082f589460bd22ddcaf50a0d0bd67a388f905ea3c84285c91b1322076408d899b09e637e421f85bb08d20d6c7ab850a9337264467b899a9bf337e44ce4f4791f23c844ae42f589460bd40aa8f4685eb23e477382f514b53c860aa82f585fe0bd42ea844b0fbe184c79049918bb617744c84f479dce296a47cc8f914ba23e479d4b818cba10a2329c6db0ca52bd638d8b809343177457a491d880e0f5a47ccf4714863d244a588f91227247468c89a091f3264c279845b03b2244c47c844115e9252e7a38a430962252a7a4cee714c93d1e2558a1e99e717ac6798b8c8bc3178448f47c38f86202a6fcc2b51e9517864d18a4f12c6292c0ec82b5088617846fc8cd091b3231425388d89e1f188460d8f0f09a51c8615a85e10e413d0608d847f08cd15e627985789e6b075c79a4f219e4235ca79dc4ab148d3cd666887c117193cce0ec8f1b9eae2e32787c62116ee108460d4f038832134a133c06904cd1f0e161854b0f853bbe26784a102362d3a5d7c155175d3bb623f880a9dcf174c31082ff0f613afe1aa839a9d7b032c21a476d8c4a1db2753c5e70c313a8e20c8d9882ff01440bf4e9f8b362aca51cc41907c928b62588a2c943f12b450c4a0f943e283a508c01d00660dca507ca11095a128c5074a119422129c51c4e89856a17741674e839cde0bca73fcd991ce3106420d8ab2925f17742ed892e929312b425189488fc7020404182f6804f009c3f14e6f857a0afc01a4e5b810201fc0bf49938bb617744c94e518c4a0c6c30d4e4986960f92715c42713fd384e08d847d08d5380608d8180991f10fc2dd8c8e9be7107c68d4c8f991e11a2528c47f14a137260e98cd099af12bc256886c9567188466b471f85f62acc312871e9b8b0d2c1f44cf599ea1d042dc8f628b6f)))) (q (q (ReplayFast.packedGroup 6 0xd7628982730b3d06e613980611a2a34941ae86ad036206dc3848b15046e2c642d081b91db234dc2b982eb1ae51da628988090ed1063e0cb818f1656125c58848098002002c4044a8780fa0fec7014a8380e62a0234bc697161d29d61fe8a830e56364c1c2834114ea2c82541c27707fa169253acfcf092e2c440c6865f91322c3a006c00d04ee03941fe80630cd2197c38084ad085929be1058b14945f28bc1088a80945f14441d2827707fa28bc1c28df70dd128be13b851107fa28bc39585a4945f001c07283a50c9601bc5404a15963a04dc594489996260614415cedf1621149612c8b6e8a3f149428f48238776196a40dc3050126060240ac4671d723b423f2c7e515fe0e9c66c47e5873e0e8c5844307860e182a3f0c7e1174e0fc459347e187ea0fb4592421f85ba087a3e7c0df1bfa1dba3d5cdeb0e591e6e0698dbc8f1f0134090478587da1dbc2ba86fb0de20f623bac05502411dbe1f68fa68ed30a041048e028ecf107c1cd4765881a1d423b1c27d1ded004600883828407080c62a8c7d04022bda101c7630412080c55f4763987a083c5674761890a17e2386ca2f15e9190e084815a8a8f151c38687690c86151c386876915791d7e44c888d11651c362a3820d041e080c5664643840e2aea2bbc3a7073e2c022abc3ab19bd147625984b5142900863c78020898733b469e82de855301fc0418d9e804320ac060802d0042346c2a581db890e202a0b5c5970a39035e016839a817b17242e6853e8157152c1d480aa8043035c4158775004205ac05e875f00fe02042a585e30c4228f43c283a90aed02f605e816b8a9604e440540bd80fe02040bc40218eea1dbc2a582090422083c405816b017e02f41928021018202cc3bd807f010211fc09c817903b61d9c3b28763131e1d820edc07f01021c343218bd50f9e0b743d5416b8c42152c40585e304121dd401080bd018202cc05f877b0ede01fc0418081147a04e40bc81db1a46130c0b5855683b702fc059801900560aa40ed87688eeb008405e80c1016602fc3bd876f0a9602fc05982af15ce1e6a3b7c54b0ede0cc459d82d48edf0c6c3934769841208441078c3a8e1b01fc041808117ce2d640b38c1482d72f543e7816502d62d222bbcbdb1705155e3af87750aae1da2281c0bf017a1dbc19244c38b9229d211ecb150a062c8206bc577047a02fc01581f701ae130c57085111041130e2a585150985035e06b85151041130e40a88231016121c3f0855d0f29035e01480bd017e00ac0fb80d702622a7a06bc0bf005607dc0428ad7068e100c03f8a8301022aa40418acb00c6030405e807501f206342618add0c2a2b4413d82dd15b61c34269848b02961a0c33a86f70cca0f6c06b80d90ae62b347498ad88e1b137456c8aaf01b2059c60244c381022aa40c6808515ae0d1c201802d003211bc24884c30e1a364c1c1839d07420dd4569473982ce06aa393c08301021c8617d82f68aef08f42bb882a8dbb1ce47088bc48aef152c40586210bce0304059802d0032152c51e848506ea10ec3ce87e48aa3179c27b8ff0847b1544415854b047a34d22a2c2af04c508f62f2850f017e020c01580810a9619fc2a285cd047a1b74198423d817e00ac33f8ad5003215dc0418ae3040608f46c8868e847b020c57181b701022aac03f8a87017e02f411e8a9d04360b6c53745518e42206c2a8879a8e431e5405f8019005607dc56a82030aef078456142c1806600c416043d588860f5439087270aed365e2f38d96985f09ac1368c2f1c093c862ac85db1a5931b62ad8c6c85730c147fe4111857204441624b8f86ce1ee2303c5c30c0e00ac041801900fe3c845c7876e9cd717742f68cd09c8f39ac328437780ae391c1bb45b98b720b0a7fecf7106753fee0748fc89b5b037c74a42139b5a084a7fcc4f70b52163a660c30b05be0cac10b8cc09fef1754182860a9feb0d5c24983ea9fe707642da4ff18b5214fa719c01d1c653fbe1498e6898db075c2da4c458b522aca564c42108323a622a0c5e70b5215022a3cc450a8e2b22622cc45040a08046284c45988a082c63641ad89ae06b2612c0df01b630927f6c05d01ba09c43324feb8c1205f27f4c1bb1d490a7e7e3820b053d3f9e5598e5d16ed3f960278dd08933126417c4fe38b2e089c17b82f30b9a04245d28592893b03f4080849c95df102c5774fe18b66108430d4b91852208d25c5c5df03d20b3a322c2df061619125c4c6251ece186a5c1cb8916451f3e5c18b168f571eac3e74b899722059c5c44b839706059c5c54a6d8a9a29b4477496791d222840ec889691d7074c0ea89668a9b3f84473854d11d53f862aa855b14cd29b6535855114d93f7e2ae8a6a8ef71dec0674fc7807a3f1a7eec21100e53f6e01e806c9fb313b407584e9082610da045c03901153f5e6868ea49fab03e40a44fd39e4608b27e8c419092e3c9a7e7c4191e4d3f360c38f7a9f97122c0ae4dd39e4634da14fcdd3053d3f2620784369adf09d46b74fc7841601aa7e2c3b707253f0e1a3840307093f0601c806c92f317742ed89789f7f02dc06584369f7b18ac23c84e9027a119c0d08bde9c93103c7244fbb8062006c1ba4fb985760b827dbc47909d93ed603d807916711a7658d8b150d3a2c6252cc033006229627d9c27105453ec61828597190d3ebe31384ec9f5b) (q (ReplayFast.packedGroup 6 0x2c7a0f7cd770cf202bc0838b171bb2143c34781ed03de2c640d8800f1bc22c3c1658b1f03462cac2028b251a1637a61de8b289bc3060c06580c9033206845888b2b080a2c941a88589046a0fac16d8e629bb3028c0838b170306376458f8d51165606846748b0e9bb3068c5958d51880a3eac59241a587620692566c0dd1501030e0c1819f0336068c5878ef301862caa400c0dd1f8d071e0cf819b159a2c3a083ca811002041c58980db03322c440cf8b1f038e02dc064806b0c8e193c6d086b30cfe3eb40d881bb16322c5434f821b1bd22c6a400c0c9007a2b421b9c52f03ed041e5878107162506961ff8662820f2a040e380db06e62cbc6f081bb03862c5458c803d00d6191c32786710d66041c58f81a50d3e2002083c1830336041c779812a86e7071c1b9466788162cba0e3c0c903f635445968a8100ba060c28785290a5e2cbc591840b038e2c3c0cf8199163e2c44589828300f2036c33341c7950202dc064867f03762c541058b1b055e2a0458e820b16360ccc0e38b129aa337645404801965a354458d4751881610042038b23164e2c94318c3bd1a1511764008b1886e7032433f8fad03762c6458a807b04fa0dcc3188a8086e73eb458c827d00f6032433f81bb162a07ec54081a50ea22cb4205852f1645071e0d28b2d1502036c58f8183019201745398d570cfe3eb40fd8b15003a00cc0e381c51632143c297852d0a5217445918b2f08162cec74b864b16423f6c1ce8b2908ba0dca6a8c0cb016e03242948e65055e16cc0fe83011cb1087e03c8638834b2a040648e091c0e06945978a8101b62c7c0c180cb019201745398dab162a00f42db867f1f5a01ac28785390a7606c458c86470c963544591827b167636845a68409164a2cac7fa819d0ae6087c5884e07834a2cbc0648b1b1b2f2a041088b1f065209d406d8d57162a00f414f823704722c640e18cf103fa08bc591850f0b122d3459241a59502036c58f80c9034a2c6c10887450d62355c3258fc71629069654080db034a2c440ce8d970192381c704c20f15a1381e595840d1b562c546fec7511bd73eb403d8b188c6b092415641a59b2e060c5408079034a2c8c288840b075218d46eccde1041e06ec58a41a58246050c0d280791b2e032c2cd8a8114e6378401981c70376070c58a839b041e14f43a88d51080e2ad45924d97819209f458c81c30cfd30ee14083f90b491d960178d908c63068c5898765165504960e18b1900f606ec58a8b0f1bb20a4c2378b2b034606c42878a73020e2cbc205863118762c940928b2701d62c4c58d820b0ea130ee05d81c3038a13ec0198d97156b124c77f8ff48c632c54587846f165606c40158025019e104c20c8b27164a2a04092c34700c600f46f7863d0dc60494318410783862c640dd8b150056009461d853b020e2ad45914c3b80661d9c61d8b229bb3070c58c81bb162a00cc015802504fa2cbc60a8d09165611bc5918dbd8a761d9a60ac27d165e09c458d810718292b86570850f0b6d36460cf813095c302846c88b1b1b562b8458a4d9184e235ce7d68b189acb0fec1a183d89a7b00240944d23873a0ebc1ca834916412f36287828d16320a1c58d8295165e017c1378df71e3d223e1468b1900f60a1c58d8295165e017c13780e50802199a2b0c009001638f2097c1f11ad604ba299c2630472082c4474107950214ec5918529165a034401e83a9041e01bc323864f020e1acc58d823d84e208e4150410781d62c9c08383fd08022c8c29d8b2e820f2c4c0758b2701a202dc01e850f00f629cc11e8b23179a158413d827d163e2cbc2998539020e2c3c61dc46f157b1854595410782620414083456180ba1d4455e8712847b03ac59380bb007a14bc59683b115aa143c0e786470c9e35dc3818c3b162e14bc596820f0762158411e85bd165130ee0da8279040207b260ac0eb164e30ec0688a8101d62c9c5898c15162e02e469e8b231a4607da69ecb131502061c03d805d01d62c9c06883a70dce11bc7ed8b2b0c8e192c3898b3b04fa301458f4d23806602ec1cd4c3b87f60ff45928fab1645305603d818704f208043a88ce907fe100458f8b2b180b18545974bdb84e208e414f8dd91b712f562378ad6974f0e740688b27077e2a047ee8b2c970709241554b49831209d43894b3b80f609ec3724af584e609e458d8e0916312b9e6b2807295c73634774482b832a06444154add9636082c072827703fa0a84271c23916310036006842c8933070c0dd82fd04d6165c0e28d2304c62c640f9850f006600bc0158067030205742458499164e03ac70c8cb70ef62cac592841502622cbc587857508de381a24cc1c50386348c01782fd03020574589823716320b6c0d883fd01c61264597827d15b9126617e81c30376098c5398b150a1e07140e384e30a722cb424c8a81164a2b86107803d16992b7e1998b1c95bb018c03d8db91b06370c0c38ad782622c3a55acd0915692b5606f806e95a703942164a75874e2a02339c2390ce512f65558b170376039437786f90e56364c20583a7085a003428781f8801b0e9c205872d1bde0e1c0068b25097a29d45954ad19aae2c52566cd7916212b1605d828f15892b2e03d8ade95872c6455fcedb16212af60c2882b90562c3a55dc20515012aae5408aa981ca0a041028a9f874e2bba54ece491641) (ReplayFast.packedGroup 6 0x2bc077803109222f1433e86830c961bdc1ed8007068e2c8c6f9839d0f552bd658b82731636030c014826f015209fc58f8023019e09e458c802f1a6e0a9c19240a9962e0a04597841b164a107c591834708422cac13c8b1904e62c6c13f8b1f0152029c13780ef005e16ac117823504920b6c1778b15162206cc5e2867d0c6600f4540476585022cbc061841515e9161e30885870ba110ee02e83ff033e10ea0d8c03307363eac3b38397083a2c94597807d03622c5c70381c3163209f40dd8b151656067c5968a81041e00f40d28195032e2c3c3b28b1e836306c47038b2d0d322a0261dc18b1a051a662898281041207b434c86d11875381e1e08b2899530efc72245a1805e030c56b8401033e143c019805f1bb2381c58b81c3163201ec13e8d250e1216842b9857519522c92703cdd9033e06c41408e0700f62c640de8b15150208040f68d770c8e3752703c28100be10040cf81b101861b9469286930d4a07c41658b1d163e0a24199832505b60aac11b82231b722c626ecc187162529b62b48a6d165904be140846f0a2e04ba6d2c4010816101c5938b23164a02143994d79833e29cc74a8b211b1a01b41ce83a707622c8c596852f072d359e20082830dc9357e0308b1900f6191c3898d51963e34f60c48b1297c308147c24a05851636923d5c0db00d91da6415840b04fa01ec3b487ab0a2e0c4a3d5c07b04fa102c031819f0cd21bac3898647074e1eaa3b4c063033e19a437587130c8e0e9c28787aa8e6b0ff420c8183164a37bc37487091f5a2c6413e87318aea169a356c27d1dcd060e287818306272a5c58b41838a1e0ff40cf80630186145c5978421051616cc30a8573163e04b470280cf163202040db8be1162104b613f8065161e064c1658f45064e0c4c36586cd1b0e34f4332410780f608e435640c39502041c0618b27025a2c8c06583ad1bb22ca2083c0c3164e067c0968b23020e2c5c0c1840107fe0fec5978b2b164a06840d1819d06a22c3c58f8b1105962a047038d790412345c596864d1046198674a8b2083072a040618b27033e041c58b818300f200040048b110332066c5878b1f140a3a3a0c1cb1301862c9c0cf8107162e060c59682091c0e2cac03982c98ca21c043a641839626030c593819f025a2c8c0838b1701960b2459785271cf62c840c1827f04f22c7c58c81a3116a2cac74a87e109ae394a22ec7010851060e065812d16460b2459785271cf62c840618b27033e041c58b8061030610ee37283938c963a52164c0c3164e067c0968b23020e2c5c030818301960a04372864b1d2a2c840f7c3491c81067e06f8a80825b030c5938107162e01840c183fd025a2c3c0cf819903422c7c5888b2b162609fc03c84d701c61b9433287131b261b3437c8a81074e10a40f78b2905922cbc1c9850f0a2a2cb41e38b21007e1f8433188b503d211721c9c825070a08241a08b2d078e2c82164c0c3164e2a041d38107162e01840968b0f1626038c1fe8199162201e40c1819f163e09fc372864b1b26145c10fc06d000e0e120f7c107162e04b4587819f163e09fc0618b271626038c54083a707fa2ca40f7882504122c7471c8b2c83df04b45878107162e067c0d0850f0a2a2cb4651856e825b030c59383fd020e2c5c0c18b1301c604b42378b2b0346067458f8b111de609fc165821e825b030c5938b1307fa038c3738a8081872a040838b1700c2060c0618b2d025a2c7c0cf819b03462c4c5878b111de62cac06d8079059207bc591843b163a3a1c1c98b1b164209cc102803f1af910ee2068405165e1cc459241ef825a2c7c0cd8b1100f22c4c06d81a31656067c5878ef3020e2c5c0c180c9081211bc0638aa71a32345c58d82790c9a2c646ea81ef16290b261ce83c5077e2c84591803f140a031a096c0c3165a041c58b8183019602dc064827f025a2c3c0cc81a116222cac589807901b60b2458d86610e6a1a1421d4735820e2c5c03081831e261c4c592840d08122cbc59183bf0e630d4432d4661864e39f2164cb1301b6030c5968107162e060c06580b7040a0ca4164843b835e135421d833587922ca2164c12d161e2c4c06d8199162201e40d08b2b020e2c5c13f806103061a1434587130e6210242878d51164504b60838b17059609fc0c180cb016e032453987350cc204b45888b13033a036c3978b2b09b62c6c2378b1d162a3a2c19a8b291646096c1de82c88e6b041c58b82cb04fe060c06486770d9e358c39a8205163639f419383128e6b041c58b82cb0306032467487351abe037458a8b19163607be1248e8a8187030c0e3c0db1625030e0f78107162e08240c181c7164614541d48fa904fe2c7c0618d6700e5071e6f48769164a041c58b82091c0e2cac0f780cb1652071c6e78dd98b7a2c820e3c07d020e2c5c0308183019602dc323864d0c9619c433c8f130d162f4413c8273163e067c0cd81c716262c3c588843b1de6124426a814b0c8a06ba3b4c107162e08240f781831a160e741db8b21007e1da45978dd904f22c642c48caa9bb3041c58b8061030635f403c8b110332066c6ec476984120a043b44de19e4608d20f7c107162e082406580b71c6e378459780a31c0e2cac2048b2303de382632380729c0f041c58b81830342068c5878ce9163d378605180af020e2c5c0c1840d165606840d18dd98d2e))) (q (q (ReplayFast.packedGroup 6 0x2f458d8acd00b62cac2048d1880b704bc58f805b180904be05e812f163502f602d8b2f017a2c5c50a8b0f031a01e40dc8b23015203bc011802901860a2c29a814b019e03ac59383fd1a3218e45f08b2a8297016c5978a15161e063403c81b91646017c05483f90836108420a8669164a2cac59386eb068e11bc53a8382825f02f458b8a15161e2a043978b1280b702f458b8a15161e06340dc8b230152145c205853f00b62c6c56682e715020b2c3668b1e80b714fc06681b9164602f458b8a15161e063407780c3050a0a2458c8b1f036e0b74165812f0e760b9c5958b290d22067c33d8b2700b6052a29fc1b9164602f458b8517142a2c3c07780230052030c29f80d1033e2b3429180cf164e2c6c1658413081e2c7c58e8b2b164a0ccc71486dc8a7f06e4591840b017a2c5c50a8b0f031a01e402f80a91a4a358c29f8b1b15760d7c54085a7800a35f229fca15161e02f458b82e7163a0b2c58f81b91646102c0c680a900f2017c33486eb1a4a1c246e1867b0a2e03bc01880c306660c9416d85a7029615cc2458a81055e39f405d8b2707d637bc59242e783720b9c591452383722c8c50a8b0f01de008c01480c301a2067c0678b270826103c5958bc9164902f605e8315805e07e2086c41309ba134a05ec02f1af6143c58f80bd165a148c294810c85cf102c50a8b0f00f20634151c0ef015218e2086c1b916462cbc2058a15161e063403c805f015203bc018802f0d022c6c566867f1f5a370c69280cd163219ec38482dd0296122c77f83eb1ba902f650a81b90286152c05e829503e902f66ba80bd0a7e172c08641b9942a2c3c6ec8a15161e198418a8b17163a0b2c58f8a8105ce19dc287805f015200c400d80230052030c53986cd03722c6c3998333164e0c940cf85e71cde0a8c1048201165a2c5429085270ba22cbc0858b1100f2349438485a70ae60aac17e8788854700c40148a15161e19841658b1f015219dc28782e715021b340618b1d03722c6c1998733164e067c5658b191db62c4403c8d151c0606cc1ce8b15158a346a0dcca8105ce19dc28780a900622b3410281b9083e346c1ce88091c0506e60548acd05ce19dc2878a81040a2b2c58c8a15161e19841658b1f165e06e41518079064e2afa151cacd03720a8c0058a8f0d611b36144828f16362c64566820515950c5654082e70cee198450a8b0f00be00bc2978daf1f5a19fc5968b1b16320a4c5668211163e064c18a8f1f06161acc7d942e78cc2285458786cd164e10041ff8b2f16560b9c58b8be185962e9e30a8b1e8d9b00c41fc8de91a351b2e50a8b0f004600a406186ca8cef00c433b839a8d9739740758b1f1bfe0b2c58b467788222c9c0cf8a15161e017c1fc841d165606540548417164a01f4389864700620e5c59483b916423a5454046618cc210745958a15161e0fe40ca8411164e067c07780a9082e2c9403e86388cc300c468d839d0d9a345c3268a810cc22c5c33b8b1b159a1a545938acd1d2a3f745908f9716591a561df83b7165a373c59042e788020b9c5974677805e030c34a82870d95198654086cd1a2e193433b8d63073a02a45f086611636028c34a4661873a02a45d38209165a0efc1dd8661164d2e9e5d3806e97c308145f08ba7800a07aa366c51f142a2c3c07781288d2b2854587805f015203bc01886cd05160a1c1448285165e2c5c58f8b19032601ec34a86e5033e2c9c68d83bf165a144c4098d630cee3a3a367cd6b10251b3650a8b0f015203bc01880230052030c53980cf0e6603445938a811626061c09486391a2e01e4000864d162201b4084810b073a0ec46888b2c8a3f28546ec8b0e862b0c5458d851f0d022c5a365cda5165e14ec0fb4681850e07d228fca15161e064c03d805f01520b2c36583f9083a107c3328b2b165e1b3468e4315942a2c3c0c9805f015200c428f8b1705960c541fc841d083e3c7c59586cf165d147e3408b11021604240178a730a3e2e9c06681f68d9f1b3c68e4ba794e61a0458881090216147c68146cb942a2c3c0c980a900620b2c18ac6950d960c5234ac6931c36204a340c0ef142a2c3c0c986810296122c6de8ba7162e0b2c018839b0a1e204c34a86cd1d3a2c4a6dec41d082e2cac2488b24974f02a450a8b0f0326017c5d38f1f0e1200c46de8b2f1a06143c6808dd58e622c925d3c03107f22e9c6dec53b07352e9e59784071a022c92340ca15161e064c03d805f015200c433e86750c9619941fc8681162e2e9c14a8b2f08022c9c6de839519fe0efc5908a811d362cb26dec3f9006214bc5968d1b15020e747ee4ba787f200c401180290186033c1cd853b165e10045d38d1a8d031a0436786a50cfa1a4c0db82cb043607ac14e8e269a0700c41cd4bc5964a143c7d54af59d0e2c72341c20900e514f61048a808a6b008c01480c301a2067c0678415164d08be11a8f39045d147e29a853d0ba102a6137802f0cfe02a2173c0311b7902a6050826f01de00c400d802300522c5c140827f04e609e45978b1f16362c640548a8115ea0b6c73782ef05ce2c443418789162a18542d9803d04022cac308851f08a60fac5928dd51eae2f1228fc50f014229cc2e885310a3e2c8c5968b4d16aa2c92341cb1704fe2c7c1408b2f157a2c5c13c8b1905022cbc2c48b250ae609fc58f8af505de2c4416d8a811626) (ReplayFast.packedGroup 6 0x1f841a1857507b20e4c37940d7883a105c5958b2500fa06c202cc0bd162e143c0388b2d1502016473282ad165e03341378289050a145c58c8b231cf62c8401f80d7072a0dec19f8b2501de2efc59340ef880e2a040cf83ad0f09035e0388b2d15020e741df8b27033e10046af87ab1625016605e8b170a1e01c459680c3054a04bc59380ef03062c8c0348059163201ec13c81b11656107406b80ce83630eec5908a81105610ea02cc071165a0eec0348023018609247028059071606c4687418380e204bc593850f0306071c53640ef80e20a940978b270a1e2cb42b780ef1646060c0e3cadf194503be0388b2d0a1e15bc06180ef083a3a7c20f8b2e81df01a4067802d072902f62878a9680e301c4287831300e2008406185130a2a2cbc591828b04cd01c658e8071017a03146e540bd9502019c58b820900ca071c58f827f02b101c654080710412083c1c48b1680e30e0c59780210a962a04061852300e22c5c2a184e31c0a033c58c80ef051201ec3478b1f0d2635dc323807315020ebc5908b2915421d445e88b2a80e3148c1c18b2f00422a040618dff07222c8c1d48387164e103c5928347017a1bac3288dab162a00f40384387833e0e1c1c44391850e008401180c30e6610741c88b27165614d401b85a11a1d14d654082870042030c3998b2707622b5432887010e9a2c4a291c52306250e1e54083a9007a0fe401180c3169a01bc592864708321b845958bd5070d148e1c18b2f1502030c14084e31c0a2c64077868f1aee191c2918b2308160faa291ca811a462a0a271c28100422a0406180cd07f203bc1f58b230e66107420b8b2716562c941d88a870d3206440cb81b716222c7c58c82ef1e0a06cc58a43eb875220921c1c02101860a2c06780c3004200ac5938a8108362c9420f8b231bde1bac32883b1033e0e0c58b806d150200f41c4cdab16290e0e3418a8086e700d41a4835116422c941d5876e86bb2c6c58a8315850a18d2173c2770dc90b7615682370d590b6e0ad8b1085472c8c58b827300c6067c1fc802301862aac597841b08422c94595807d068e29d441586e51b262f541c14107965e10845958063033e0fe40dd81c3162a2c64138882b020d083658d8acd083e105c5978b2503ee06ec0e18b151632083477e429f83620dca0fac19f05260a3414a8b1f16322cbc0c9807b1acd079e5948aa103ce39545908fab078200fc5928b2d152e2c6c10887ce83cf0e741d88b2d0a5e39520dcc205159a192c0394159961e064c34b412f965a2c7459483c91c71048e1a4882281df071c54040bd87523b82054c0c300ce3e4458c86470dde00840678295165e101c3b140a383163c4a04bc3b7164200fc1df8b2d00420e7420880690186033c39980d1163632ac03785730c8e1bbc1ae405b80522cac2048b23080a2c941a883f91d02048c09e402b81d62812014cb13150200a402d8b1b05ba028c0578067162e031405a83f914e60b2c26d8b15055a025c12d84e1087100a600c80c300520a2c70c4019804600ac00c802d010a00845928b2d08062c8c29383bf1e61016e033805b162d00a65898a811636016c58b8615163e0ca45408029014602bc6cb8d57165a2c54294829f03fa138a02dc72f174d00a614a8297162e1cbc58f4023806206e4591805b1622008c1fc840908062cac592849707c5008e0ac8b17017a2cac0dc8b2301862ca4054819f159a008c5938b1b019a1374365828b050a134c5978b190a2e204c6df8028815328545878dd902b22c5c0dc8b2301de2c7c0548289051e0a5c58d8b19165e01ec0db851715763cf2054c0a9025e0b9c59740a9942a2c3c0ac8b1703ea2c740778b1f03722c8c05e8b2b00b62c4402f80a90186370c6c182a3062a079c55d8b1b06663b6c1928b1905b636e411b82aa862b056458b805b16222854587805f015200bc5658d15163206cc1778ed91db62c547828237064e357458d42a38a2e30120fac2a3062a2cbc09781f481df28545878159162e02a407782cb05460c54597812f0c710c5650a8b0f015203bc31c82e783722c8c0ac8b170a2e166c05e8b2b00b62c44018807b00fa207c58c8b250832125c1f5858b18b50a8e0ac8b17017a2cac02d8b1103722c8c01880cd03ea01ec03e8b19164a0a4424b83eb165e162c28b8c5b103d07d650a82a3161d05660fa8315050e2c6c5668a15161e0a4c58f8193179900a602d8b1103722c8c24584970e7a2c92011c0230052030c068819f019e104c59340bd817a2c5c3408b1b159a28545878195005e07e45e6867e817b285458780bd05960e2458f40bd817a2c6c0dc8b2302b22cbc28b82e7142a2c3c0ca846f015203bc29185611b350e2658980bd163606e4591805b1622285458780a901de2c741998edb163201ec1c480db15010e260ca846f1b090b9e0dc8b23142a2c3c077828505122c6458f82cb0d9e38c216ecaf5163d056605e8b1b142a2c3c0ca81b9164611bc05480ef051614d46c2812f80b62c44018802f00f601f458c812f164902f605e8a80829716245c840138a2e2aec00940bd959a2854587819503722c8c237805b162202a4018802f040a004c28b8b2f017a01ec03e8b19164a0a44097c41b0b1208d40ac83ea817b285458780a9032a06e4591846f01de3612009cead00260e2202dc1b91646285458780a900f2)) (q (ReplayFast.packedGroup 6 0x2cb410883b1117d00360388295165e01640378b2708020a3458c807b05262c7c13780bf00ce2b34540802301860e740778b15037602a40068b23020e2cb401b8b2b03ce143c0988b0f0326223a01bca8100ba008c0cb81a50e2600dc37c8372801b00342878a8c801b003409640a995020164038826f051a2c640378b2700f6084459681071646060c0544107950214bc0d881e7165502a65908a8100b22c745668071051a2c641ce80ef162a01bc593837d06820f2c5468a8100ba143c39681371b2607d4587406f80e2016454080a900de084419a8b2c80df09bc14a8b2f051a2c641498b1f00de0e745668a81020e382437785a2820f0a545978293163e2a042058b23077e0edc5968b21020e3a6a037ca81159a0e742b98575164a3924590803f00de041e32786b30e8a2c4a077c03d041601bc32786b3047902a6038828d16320a545978059159a2a040778b2d042202a458a86af047a15cc2ba86b1164a192c7248e9b164102a602c80ef165a2a041088067004606ec0548f9d16420ebc45f40a983760164540821100e20a3458c8295165e033405f806700462c942ba80a91d362c8402b803506920d3c5918595075222f2077c0ef1c1e2c8a077c071051a2c6403d8293163e0a54597826f00b22b34540805d081603bc0838b251c920d2c67e857306ea063c02b8d25162a1a94771410780e20a3458c8295165e15d40778293163e016456682990306041c34e83291625060e540820b162a041e0dd8eea81df2a0459083a301de01c41468b1900b20a645468533162903be0388295165e102c1468b1900f60a4c58f826f019a01645668a810a1e07cc7068b21007e0d041d18ea10a1e102c5668a8100ba082c58a8b1d1dd62c841d183851652364c09b86e503262c3a038c067018601c45938d8b164a041c0778b22820f01c4593806701861044067802d00422cb429783bf1d0903be0388b2700ce030c0778b2b0826033c010812e81df01c45938067025e016454080c30042033c20a8b2f0a2209dc415875280e3019c02c82991502030c0388b2d0042084406780ef041a2c8c517810703ed03be5408b2d0762016410880ef16460e3c45f40ef8a1e2a041d88059159a28bc597841b164a37bc37586511fb901c602c8a8100e22c8c077850f0a522cbc13b800d025a082c568412d959a2a0406b8037000e00f43968b150dd206ec3598e1503bd00361fe8a81074e2b3432386510dc21c0400640ef80e22c8c02c82991502030c78e8b15007a082c06b864f0d662b740fb8107167901c6297829e80b32c6c0388b2d025a016458b852f152d01660778b27163604b403480c30366016420083fb165e2c941458085019d01660d98b1d163604b403480c300b22cbc1458e17019e0cc4199872680b32c6c02c8183163209e40778b27033e2a0402e81c700f61b943498813036604b403480230186086c5928085019e0a241248b1e84372c6c02c8183163209e40778b27033e2a0402e81c700f619a43688730838f2c7458d8e5f1aa106ce0c18b19036e09e454080ef164e067c58d812d00ba03341fc841d082e107c5958b25165e20ac03d8d250d4a0b720c1ca81030608041ae418381de2c9c0cf8b1b025a01a402c80c3038e38140c183f9083a105c20f8b1516562c9459781b300fa3cdc1408d63043e34520e3c0ef164e067c58d812d00d201640388b2d150201740618b1900f609e434786931ac6086c0e380cf07f210746928b2b043f22646258b0e838f2c640428795038e2c9210dcb1900f6067c540805d05160a245978b1f1aa2359a0e3c5210a4e165459785750f2d060e18a8b1a817b00fc05e40ef81de2c6a096c071025e060c591805901862c9c0968b25043e2c640418e051bfe2c5c0e38065161e2a046ec863d04fe086a10fcb2300b22a04593812d164a099c13d8b1704f2087c32f863c84f7060c0618067050e1dea133c12d164a2c8c59382671b2a2c5a133c059150237bc3718d83036e09e431e8e17165e354435682891b9904b65918b2707fa2a040cf818300ba008c06180851bfe2c5c09681c716320abc70b8289165e2c7c6a88b3b0d261cec124c2cb15ad071e0618f451c0904b60c180c3010a37fc58b8b2307fa067c02c8a8100ba071c597828b019e00940328b0f043e2c642c48235063604b458f421f87fa2a040cf805d163a0ccc58f8d5105962cec3498812838f0ff454083a7033e016402e8281038e080458a8b1d06662c4c58f8189062a2c646af8b3b1b26087a10dcadf163d071e540819f153d060e59180cd03060ab41fc80cd1502017401180c3046e071c30482af049a096c58c8b1500f606d41008b17163a0ccc5898181163e036c0c4827b1a4a2a5c6d786a50932086c16d41c7819a0abc53981c6830701645918a8114e603bc59381831cca385c20d8b251bde1bac32880d7007a2c5412d81c683070fe45918a8100b203bc593819f074e18bc7ae80cd14e62cbc1af8b1703062c9420c8b2b0ed22c6479582af038f0cdc58e418387f22c8c02c8a8101de2c9c1d3819f1eba18bc597835f162e0f4c39a842281df01c409740d7874e2b5205ec3ad0f9d01660388b2d00b2385c59780bd162e145c591850f0ad602f458b8071165a016470b8b2f05020efc1dd8b271642035c06180691c0a2c642878fab164e10040cf8a81164a) (ReplayFast.packedGroup 6 0x1453740298006008c59180ad142a2c3c00680d1017602e454080c301d636945938b2f07fe0fec0148b2b164a2c5c1a88615163e33a429e8e3f165900a60118b2315020ffc2008b2b165e14ec0f34023942a2c3c1fe840b08122c9c004c029165d00160dd800d01722a040fb8005163608445968f2d0a52199c5914005801a02e406180eb1b4a2c9c59783fd0a762c8a001c00900062c5c0028019942a2c3c00680d101722a0433f81fb1ab22c54105820f16362cb4075852f164e2c4c59181250dcd001650a8b0f1bb20012009c1b517b500160048003162e001400680d11502017400c8d7c800b0034011807b00f22c6458881c31e1a206c76c40038006003406880131636016419380051c3e193a002c003001a0344540806b0a3e0004002405980122854587806f1bb200160098b1b00062854587800d01a202ec540805d0e261b946be8aa70c8e1a4c002807303da0e741c0850f07322c8a009c00300122c74199806f142a2c3c0068b13030e03ac59380d101762a0402e87131afa191c01f801300e5000e0048a15161e003406880bb15020174102853d16362cb458e80eb06662c9c589818700de1c4c37286471b263a5402c8b21000e000c31c81e90e5a07bc591406f80f601e45614059801a034405d8a811d2a01b4009cb21074e2ca42de8b2280132854587800d01a202ec540805d163e064c0098b1b01d62c9c02c8b17059633a410484db165a002458a4059942a2c3c540801316362c4c58f8dab162a37f401bca811b562c5401e800d152e285458780eb164e064c068805d041e36bc7d68b2d038a2c642968b3b0c9635e2009ca810026082c1028037162a06ec58b4013801a03445408a15161e2c7c0c9801319d22c5a009ca810026006601e8b150376003405c867e802728545878b1f03262a0402e800d01a235f458f8a15161e003405c807b0002002c58c8013162a06f401b80190c8e35dc02c8d57162d016616581ea806f003405c8a81040a19fc58b4019801a03440358a80802728545878b1f1502082c6f58b1705961dfa007c1bb15c5002600487130dca18e432386930006003c74a806d03e22c841d3850f1cf62c8a004c00d01d62c9c50a8b0f01a22a0403d8009163204a43948d171642193474a400d80262c8c00c800d083a20ac595400d80262c8c5408059001a2c5c1028019142a2c3c0c98b1f018601a477a8b1904e62b3401b86470c9e35dc359868f054219cc2878237162a354c1cd4037806e2c9c0098b23150201640068b17040a2b34038807316420e7471a4019806e2c9c00c8013164601640068b1704e62a041028acd00de2c8401f83ad0cc6202403e8bc480df03bc58c80830032004c591806900b2003458b827315020814566805d01860d2403786e500fa2c9420b80cf05222cbc054850f10120e7468540a980262c8c03e8b25082e003458b8e7b103e144c596406f80262c8c0548d1b0152004c5918417164a01f41cb850f00dd03be01b8b270032004c5918059001a2c5c1398a81040a2b3402e807b15963c7c372850f0e12192c0388b21069202a41bd8f2f164a3bdc59740a9950201640068b17073a06e2038c03f075a2b5201bc01900262c8c0348059001a2c5c1398a81040a2b3402e80c3082200dc0978021019e0a4458c807b00e21b94565864b0a1e3a6c67f8b2080e300dc0098b2300d21044061812f0042033c14b8d50806f004c5918411006e10da037c01900b2003458b827315020814566805d00e100de59780131646006402c800d162e09cc540839d077e06e4596872b0a26169200cc013164601a402c800d162e09cc5408205159a030c1fc8a1502b22c7c77a8b19006e2c9c00c806f165e33fc2038b21164a00fc1bd806b077e191c5968d770a261a3a01bc037165601640068b1704e62b345408205142a056458f8013164601a420083fb165e2c940428d0880df030c0098b2300d200645978407164a0fe402c800d162e09cc5668a81040a28540ac8b1f1dea2c64287868f1a1635dc3238694803300dc5958059001a2c5c1398acd1502081450a8159163e004c59180690032342201bc059001a2c5c1398acd1502081450a8159163e004c591806901860ffc2068405164e2cbc59282971b15004e28f8023018604c401b8b2700b2003458b8273150208145668b0f00de143c0098b2f025e0fac204802980522caa009ca8100b2003458b8b0f006e2c9c1398205159a2bbc2058013073a11bc5948f8b165501be02c800d162e09cc5408205159a01740378b2f0a2e102c40f80718b4e3452037c037164e01640068b1704e62a041028acd025e14541d48753164a22d458c8ae70d1d00de1be8059001a2c5c1398a81040a2b340618aa905460e9c1fe8b2f006e2c640418291019e019458780710eaa01ba038c19301522c7a01bc00d162e2a0402c8aa9165e0df41518037163e0a5c03880a9161e39cc0408b1103222af2054c195157901c60068b1700f60ff454083a700b209cc1028acd00df01746ad4037801a2c5c03d83fd15020e9c02c8273040a2b3402e8d3d1ab5003602c8acd150201c41378295051a2cbc58c806f164e10040068b23074e03bc58a84bd006e143c2d24037950201645668071051a2c640378b27001a2c8c1d380ef151a2c52006c00d006e14bc2b54037801a01640378b271502))))) (q (q (q (ReplayFast.packedGroup 6 0x156c40b40c58616270416f40b582f62e8c0bc40678ad2151a00bc017004d009608d813c802f02d414c87c502761f540338065002e009406286350aca004c0f0810f0f6a1e6440e82b50f6603b42ef81e90d6a0ca465f40c5818a202c31a40c58276121c16c40b58f3204ec06280b5055e0b642438067002e00945748c6b04023d3a31cc6231d4d18d616c813b8c7218d432187f50eb61d0435b80650276043c3d787b30f79190e013806508fa050231ac635104d18f60c581aa8c73009c31c8065028118e624184ab101d18d67c380268c5f13dc2d48c5a8b87082c56d417f80aa05fa2dcc597044e3b0c17b85c30b9a182c3068eb68b6b112c67745a78ba20bc47e945a5899e1c422d1cf6708d90e4e1c98b0b19b633822d0c5d90bba22a2212c58d0b260a447e94393884a0e4c583459f989217dc62742a38baa28fc23082a28abf167c22dc45b140e157c473459f941a3f7c477455799060c921d0c3a10aad162e66e8ce3073e339a0c9c187032630b22c0c07700fa2d0a2bbc493083237e2294c4d70a51100620082770b4915d617e82f28adf0a74494456187f60fbc214865d011d155603d807700fa2d8a2a4c54909a5154e0718c3a8a9f114c22880348a93188c30c4543880210b222ac46108a9150631184e88a7f00dc20d8eb68a7b12b441a453b816e02e426383250c3908760db8279043914e61188f5700d514d617e82271b3d14ce20d8f808a5b020c551452987f6038c0518de28a47066c17686428a430c6c17d82f280c3017c0308bbc8a3f172c2c084a080d700ec06d806a8a3301ec13886e48a131804276450780f601dc5b044e38c4a0c6c01144db8e921c1c23344c18372152225ec6bd171512662d48e98887b17642aa85ea827f0b6409f443b80fe098a211c031003e04821f5cd330ee90f4e0698e4c876f0c2c7dc43b38b6a25c4488439b8956212a1ccc1d71e3504b611a8262823b2d5424d4107820a3642060c131027901a6034847d1a3637cc20e80c1003a1724641811d0c3d0306083806908fa346c06081171a1610741cb8df308fe11e42e788050c023a64234835b0946280c5328a5d14963c84530410780d211f468d80c1022e10746f985c90c3e11f46858d1b083a3aec06580cd072e37cc2e485cf06fa320c402860308d20d6c083411d819603340608e6f0649045e08b811d0069041e23f847d08f20dd4028832505da05f4527810710fe12d45134107825a264408385ef0e8e1bb41d9855914a90a860c282a0843713dc10d4395830a3e521c9c3a50aed0e4617e8fe2871301ec7f640dd81ba3f7216dc02f05b50e1e1818c2a87070814788438187da35921b9c62b1ec90db631584e886bf03ac733435d89ee15021a7c0dd18490cde0698fc0866b103c765423182ca08c20d8c62303610c5603b8fb482c306640b0431381d23aa2127c1bd049d0b9e2ed851885bb179461142db803633920abc4d102ad025e24b80968547014c36942a181aa1ce2045c23b01150a7e028834b06e90a56260870b0d0901be3f2806f19a90a4e7af8cbc851b11dc31384e484ff0a4c0fd427b8b9e171c7288495172d099e1e88e2d079d092e22589d681f72f7c07d846684930db4232424188f23ae2037c06f19bd08f611e80cf09a22e2211ec4cf0b56320a10fc1d303aa259210dc5a91d3216542cb8b72841b13dc27d823483eb01ec6d141f18bc62cc20f7c3fd085507b60ec87170d6e07ae2dc850683cf0f2421941df830e06aa0e3c2b712b106ee29485b68363179c26585af0c2d06960d281b1118d06e61aa8d1a836b0a4c73041b3830e2bf20d8c8b7034a0d8445d41a58eb222da0cfc5e70c3506566f8861a8323101477c418f81963c620c1c17d009a05ea0acc0fd02b904be0268dda8133013404c412d9c562892092ca210b25041e25689f0801b003408385590aa6299a083c54f14d503be2648ca08153075c05482c681db03b40778ab10402305a077c20b03fe2aba076cc0f155a08146054045808a03540b386590291030e1778748815f165c11382fd04d502b6182817a81531f042844097833a3c0a037c7e5075a2c12007c067001d016e1208dbb058501662ac850c806f165c113859280530384173402386060cea00cc0e31ced00363ab8a0b141900260288998800b039c1258f088007002458b8a15161e000c00680051b562c5460a8d72800b002458b8a81000602bc00680d1163603b413b8271000a2cbc58c8b23025e07f4570854b0a1e14e45928e971e7e2a72004cb1d142a000c13f8b1f04e62c6c199800900270b642fb813c80132a04589800d000609cc58d827f163e0ccc0048281165e02d43b28b27165a0ec430a860d05b22cac3088a3d0ec2135c45c400980062a040048b1704e609fc13c820116362c7c58c8b15163a0ccc5c14009800602bc0048b1f04ea00dc58d4009800602bc00c4005800609c458c8277165e09cc6788b168007000c0148b1b150208140028b168007000c014800d01da00245928b1300462c8c50a8b0f01722a040098b171a16025c02d8b2e801328545878407080a0022009c00d01722b4454080291636003406880b901863f1c323864f1b421acc02c8b190d3e004c58f40598c9e1acc32386ef00522c6c00180231646003406881fd19e2143c59782a1046e10f42b9859e800b00a458d80031502) (q (ReplayFast.packedGroup 6 0x173c3da8cf4904f363402a83788b4716bc2d1463b86ca0d8c4d8445989e634b422c863a904b12a425a8a22901f3d4c07e8ac08f9f046c05647898f12291a3bdcf4b11391d5e05b8756816b02d43e784ad104d116e252877a816b116c24185e9101e2094709811b06de20ac09f8edf01f602d40d084e69057046c7de482590562092418ca61095a28d2415c4b1104f232c2ad8a30904b291c2ad88d48fdf177445347cf8fde29723ccc7cf0f311fd631584ec8ecb189418d819e8a3b1fd428e87649047208c42484b1108d208e25984b5128d207643a84b110d9205e41b84b5118d203e40b880f1461206e7b7833a902f156c409c83b096a232a407c4b51111202620984150aad1fee2ed85dd13291fbe2ad88e28fab0ad44b9424988fa119c23e8249022d0e361e783d1071a0de23b1c7ef0ec517662ec87d48eb33cec3ac8a288ec71d8c43847f58a3a21ca29ec53d118a12bc41847ef896612c443447e599ae220a3bbc77712fe12d44294777896612c442847698eee12cc3b447e1919212d441c47d58bb617744cb411d8b8a04723e7c4a914a91f163de886f094e21f23dec4b5095228923dac4c70f69086653489a51246271c10c89e88f6b148c406479d895a2622055c0ab0f3a2bec1d58b028f5f12d425489828f3321dc25388688f2f270c25689b88a1318242848b6f03011e562588988843308642614789896228c2239c1390671110e2218472823b172c263811d0cbd1d9e3b38e570c2d1e16027805303010e6e1cd8849095e254a3bfc62b1a7112ae2558a1f148512ae2558a2c8ef712c45124777918212d44194769896220c23aac75511a9132626484ea8ecb12c44354763896a284a3b0c01b01351d6e1818e008eb312c452047578606053c0c1c18301362b023aac4ab096223123a9c051030113ee2ea844b0ba113e627d85cb09f2045c2334751882206e21cdc4b307351cf6266842e898b188c2418a930e2a10ba1eec4c509363dd41ee83df196d1cee17e8f768e6318ac01141b3807a06ca397c4d11946066c388471d8baa34e238ac4cd09d11c1e17f8730887f10fc7d246918e2a1c742bc41c7838e1a4443384af0952280c33189fe8cbb053436841c7838e1c1c18186910baa1894305872f0b32380432e84e28e73140c367470b899a16cc30e47078d22071c38383030baa1894305859902360c0c2ea86250c16060438585c70b8a11a47198051053e234415880b9004608b430885948e170c0c0bd86250e72112c227870a8e730c0c0c08e5b0baa11a47198fbb00a213f43b847078d22046c383470b9e8e1d2430d4707838e0c0c34885d50c4a182c38385c708d202b40c0809504ba0a7c1ba833b0062184c75d8f468e0f071c18186910baa1c2c225846903020254383470b838e0c0c34885d50c4a182c056818104ba0cec18f8f47191a00c438547358d822b02365c4cb099a0c743654733899a1b42395cd4d175d071e34881c705fe1cbc39587318236188c23c818109da2dbc235472f8d221ca4395ca03095a27d2394c11b0dd7188c23c84e909da206c26584368767323c4d041c78d220ecc23f8f4102362944405844d06b6152c3758905135e281c4a281d9038d1bae18286eb0e921ca2383ca5906e91bae2f1862119461bac0ca43b38abe1c1c3488a070e5e0ecc506472982fe0dd21d9c69108961c1c2f8873f0e8225e4394872b06b60ecc2808f79136d1cbe08d8a0d08d20d6c394c5f10e821c5c3dc850d039e17c43a586d90e821b1439483050e6212b44bb89f313561cbc4e54731935a273c4bd8a010e5f165c660472b9286128c4a047298e523fcc48084ad12051ca64a184ad127d1c7e2d48cf88e17046c23483051c0201441ba42659c3a0992384c2c103711c1e34886230dd113062e585cf09811bb62758d49019d1bae0cd817a8dd33d34120811b08f211ac27684e900a21d2405a469f8b92148232ec625000a039c29082ad0b92197232cc36d1526133434f42a3898e196200bc017054514b600b852c8b47005c2d14117802e045a11ec0170479002600b80088dcf005c7ce402b802e00aa15cc01705711b8e00b8b888dbb005c7f346d3802e3a0a368c0171ee11b3e00b8f668d9b005c4cc4317802e0c5a365c01713351ac600b8e6e8d5f005c77a46ad802e342234fc0171c31033e00b80ce885f005c2174035802e00d234ec01719d51a6627e8eb68d2f131c67a8961093d1a5625889ca8d273a3424f44b7802e3dd40158064865b3efc275416985760edc18582d11a8e0cb407c8169029219e425b469193f212c44fa4551802e179c0d88b8888db12147d7428f846a2e441478618867b005c236831f1ee20cf21aec55106ba340410d468f89ee16a42ca45b985fa16e2341c2271ac200da340cf491b8119de17f860a8bc327ec2f08a088a9f005c2a78f9f006919ce26385cb0b8a126c2c2865e8ccf2bac6678583154913f600b84fc8cc7131c3118f648cc316a47c1465f898e3b9232ec3210b5a186232cc71f1ca1190e2d488048c6b131c2a0413b8b2e182a076c017154a3b04111854e804f13dc2d4858f0c02201200bc017004e0b5c09d4027804e1e62032c62b06060cf2013c02701da18d4032847d027a203c08d87768c6b1fec25887ee8533165c2c740ed8f8a120c5a5810f104e03b43a086b70f661ed2076c5dd0bd6) (ReplayFast.packedGroup 6 0x476225811d0f690e3e2ed87ee843716a427b838f0832086c62d44a9894612b446144a18d3a3da2246c31f02b5032631280c901960c7c385447592b6099a1b0c3610bc1116e1ad847483c733e40f18618888f171c7ad85c51c4a131c24d854f0b060732222c22d1a6e032406685ad0a92187a168c57f05a10f867a386c1033a18720afc15f0336067430d43a589a2328206bc03d01ad0b466e9861885770aec18582d081df03bc06742f385e6066c17c43a182aa11441f084a086cb162c1d08cd9074a33521b0c44514920d841b28a32888b0d8c1b28a1a84db098c13685971bc110fe1b88292876f0a1c73443b3840232221d5c8e3084e232a134c26907660eac1d68b0c87672c241d78ce6873708043f143938d9e206a187c30f159d05a60b481c6868b0d14289851519850d16639851118fd0c3e63983a718ed0a46148822c85a7163c2c8808509f90a4e05581c684d3337466c83b115fd08ce1198f59158e0814627423398d6170c62141b98a5606e210cc59901e9000e01d80390005074606d81ae815702ac1c94179882613a20b4c29302d23dac578416f9caa3c2c55941699eaa0e7c576413f95721d7455b411388b624c207bc0f7096a129c42040f7907e12a448340c5818a12d4253885c818b26d4254885a815b00c40ad404b889620d41a584a0802b00544d48015134a02b400a80b5018a012c3a087170f720d6c07b87770c6e12c4119898081ef11e4767846b0236212a062c0c50f2a18da062c5e908f204fc06285db0c6a1ebc42a40c59a5a0d6c767884a815b00543ce89a2809717ac2ed8501125d00562ee804b016a17ac3a086b7015a00544b582b515f2043c07b80c502d2221c0898a450bf612a45294169856a02d42ee8af9021e17ac3a086b71fe6210c089890f0bf612a448c40c5818a0ad405a85dd15f2043c2f587410d6e1e0c3af80b51fe6242c2538918818b177405a85eb0e821adc362873f0d7a1d2c36c80c48223020c03f8268815b02b400a81110bba02d42f587410d6e25ac40e81130e6d044608885dd016a17ac3a086b7002a25ac3d9810f015a17ec412886d094e21ea088c0ad002a044443684af1455044625a87e4815b005408880f70096177405a85eb0e821adc3ef80ad0d8a050c1db89bd02aa288c2f4813f094a285a088c04b0bba02d42f5874101ee005435b87df015a17a409f85dd016a17ac3a086c502860edc00a84a7096226fc0aa8a3a81ef0054418404b802a27b2023cd910e46186a00ac21902f203dc1cd8823016a13543b185dd0bd61d0435b87b31cd6011c39f86bd056a0b4c3a586d90e4a1b142798d2d1d62012c41981d1068a268425a8111095205bc00a844502d22ecc319830f0d421bcc6dc8579123a15ea1cdc39b043211621cdc163043205e405a804b0f1103de10c80f7073608640bc80b50f12331402540f781ee08643ac40f782c608640bc80b51296012e2ee8cf31a5a012c2f587410e4a3ac4279873f0d7a1b1435b82b50f6607444d0834505a603dc22284470cdd08662ee80b50bd61d0435b83b3087e0864238810f0f66259210cc43f091a0ecc3838218891b10fc1d985e9027e259405a85dd0bd61d0435b87b3021e11c62fd8798827f046c09f86ea887f0ecc23c85dd016a17ac3a086b709e634b421f835b08d63b3c08d8449909e12a44ae43b3816a0ecc52e84ad14610ece2ee85eb0e821adc69683b31a5e17742f587410d6e34b41d9835b0e2e384c246443f8f6610fc4d0417982f202d422484708f6b179c3da85d0889311240bc80b50bba17ac3a087c90896211425a84a913a9211642f84a710c11f2635b8f690f92043c25a87b310891f267b4810f0f6624da34ac4c7190911c649e85dd0bd61d0435b886502262782224c17910c5110630182ff0dd105e60bc80b510a211042f4813f0bba17ac3a0871708ae215c3e486948883043c2ee80b50bd61d0422b86b70f6611020bcc0b510a2177423885e9027e05e42f587410e2e1adc22441798dd63c0442989de827f120c09f8edf02f605e430184e909da06845d1801b026111c62ee810f023611c449c485793be12c44ec485393a2246c4e6485193ce12b44ee4835889633dc38847df9a8225aa31bc98d125a31b445240c599a202d406286371b9220d2062c893018a22ba3afc8e51b92248239bca4511a61a960eb8cd08c8312bc4b146378bba334432081ff1d11123e14e891488b311644ab448d92a2246c0e3445989622542224c449116623fc6e4893a88932e34446875f03aa23c2220c937096224e21a2cced0e7e177415a845881ef334c00ac04b1d6213cc2ee82b50f6607444d082d3068a03dc00a86370d4a1124246848f0fbe15ec1db827d1b7108ce22085db016a17c43a0823309622612119c4f3096208cc39b892b056e25ba425c7af10a2129c42b4849895a257a280c9951fe623da1d9c97106b614041d94847872e0d4c23247158c461c5241dc30302f51ce618d873881db1ea40764543860227da072c0e50a85022e069808a86af10641ab41ad81c606b23dac5c90f691a0e3158fb688ab0bf4341434d869a115216dc03105b5160603c8580824b04942c7483980ba35f241bc0e1169100660c5801886af0d5c55a4815991a20523f1c28115dd06b60c581ac8da71f8c3694835861623f2419c2b51e6513062e384c08f6b))) (q (q (ReplayFast.packedGroup 6 0x67c2d784d105720cc4244415f8b663f8420d84210b8e126a064c62504f6055476081570a5a1c82055c62500460a9461c8659090611e406481c70ae20dc415c802b083e02aa0a9c0b5013a0244312802302be054c0e5ca0f1fee09743ad415f8c4a18642e3861d09a2133c7ad82b882a730e40af40c5812202d404e862500460a9415383170b2e151406285a905aa14ac0648a0f074a171c11e40c9898a133419640c58b2e189430c85bf1a71024605a809d012203140a985990a8a032418f831b0c2a283c2e182b11ee903262cc85450c4a008c5c3828b1bca00ac15680e70191054e0628091016a02742f485a90ad216dc0a982fb03960ccc2a384a882a702442d680c5016a02743128023170e379401582ad01ce1d6c064ca0f06061fd42398f52818b024405a809d0c4a1d5c06285990a8a34e42e0860702a60c2418e86150936106c14280c882a718942cc8d390c0e15143ab802300563d8c31b8754818b02d404e8757012218942f485ab0b5216b406283090636140c30a828502a616843bd87370bd62be43a0810f0d8a20ec44a814303da0b8445641538ad20b4c1998152850b0c0c27484b702721bb2062c5a90b6e17a42b485ad0b561d5c18180b50c4a008c5c3802b055a039c7a98f6306721d6c09c875504ce15ea048c0b5013a024406285990a8a283c2f480b5013a02440628599050a0c6c281831d063e151418185c30efe0ac45498f75099617c42f0874101ce1c5c03285011d6a13147a38571005e35ec31942858606189401186191bca37ec2df8e250ed9072e2f48153095103162f480b5013a024414280c50c260bec18d831f0c4a134c6fd841903961a4425441cb83960b42062c5e9016a0274048828505f618943218c830bae09fc2f48569095202d404e830306120c6c062894903ae3154199854685f70c6c281831d063e170c1588f75105613142b8835d1caa10fa158c0e91ba2060c00d8f46850b0c0c31280230c3218746f28dfb0b7e134c14285c305623892048c0b5013a189404885990a8a34e42df865f0c320c24064c755019231b422c42d189321a3c30282d082a715a43374091816a027419d836506e60c6c18180910c260bec22c8c6d0ea9024618d8503060618943218c8302a609fc2e385c90b7e171424d8d390b060f7c0e687390a9e024408c818086e70c6c18480b512ca1fec2f587410d6e1b14361810f060605ec0a18f7d138d0d962f480b5013a0cec31280231bf63c5c31286190bce15a42e2861d09120dcc08d813908ea39541b2437386063d4c0bd8005012e165219dc7570606189461c84c70cbe190c30e81530b8e17242df827f063a0f7422381190dd90bee2ea844b04961a7c6da40c985ea0c0c3fd80c58a22031406481431a8a18da0a2cccd190503262f587411efe1e5a062c8491299027604e853d013a22046368d2f013b02740648817113e051417d87690e4a0e3c2f587410e7e03143f084f30a7e34b217dc71d0ed1051644f83010c4a0c6c39382a3028a057c2cd88df1156232c46b88ed09e60f52064c0c918da032437586630891032604e896501921fec2f587410d6e1b0c08784710ec5057e18086250c3a132c26686d106750326180862506360bec39382a30192166c0a28a31134a293452a8a6907aa13d453381b10e661d920a2c22707222a6a064c31b0e4e189439d86390c3a032426586d081ef3fcc44a409d8cba02746978c6d0a79027632e8373013a1d4c3b485d5023a03da04ec4db06e6179c39a865d0c4a23cc0ea88230baa04744ae815f126a25444278089028a2cd404e868286e719741b987591fe6224425a882c8eb30dcc3a9cc6d0cb90dce1b984db913612d441743738bd215a439a865d104623cc0ea83730d0611e460984db013a2f945ab8167109d1cde15a82b711451cd632e82a3089203de7f980f68e4b131c1b942fb86360bec312833a8cbb197440b4445888a269232ec965134a111449145bb89e616ea29fc35b1ef10c5e2cb84b9015e0e1c03f80950cba0c5c29f85cd09fa054476140ef98720f740774037806e14fc1f1471d8baa1f4a32ec22708aa1c8439d841b0cb90d9e4a7836712a91c2e3d889228e0f1f047b046eb98da208a34fca5909da0dd2348c27f00cd19be13f820285a7151c7d681f90b6e09fc00e802f0046180416946378eb231b44a545e183060c5c2f0463394ee29ec1008a708c530b0462343ab875622fa30fc1d3189113ae31186171d2213aa2fdc6230e0e1ba22b0c0d90ac113b608c875282f305e427645ed823e06022f0cf470bb71d842e141838606060a2e1c80f0e69162e47184ad119515be25388ca8adb129c4a842858efe15b461c84e3098a18a4142869e8adb18ac181831b09c63f642398f53000a039c29082ad0b9218a22a2c6250e3911162ee85ed1b9104961138124855308fc5ba4229844a049205fc56f11dd02ce05980bf055e0aa210dc08300fe02cc05f85448397172c2d4835d004e15c45b984450436316c11486011a02072a1b2c3710ada0d940e34027804e15dc347457f882a104c30e456f8ade27ba2bdc56d18c515e63488b8c8a5716b42d580ce8a23231c25688e08437179c2d486430c32086c71744a989522362280c501094a23744618b8f11b50ac626585c50c261cc400282b1003e3bfa280c8c1094e233a147cf23051d) (ReplayFast.packedGroup 6 0x1a2c0458c7f159e017460c80e916b603ac63380d10476100c0f58c7509ba185404b8c6f17d20ca473c423b8c8e01dc41b8c6f0c2a31ec0b0c011021b04d45dc408b959e03a45ad803901a20d34086851b00da0434639840b02c231ec0758c6704ee2b3c02e80e916b601dc60c80d10c8e022c389818517d1043663c816118f60d3463880eb18ce09dc0748b5b017602dc1de8e551a360434685850f067e122c63a840707e20f5c6fb86f482c330640c580e916b62b3c20680d101d6319c13b8c79069a31c402e8bd30c963a6c63e83c9011e146c1aa8ca91a1631d431f82371aa5023e19b8ace8117192432a8647069a31c40758c6704ee2b3c02e80e916b600e403b8c1901a20d7441b871318de061c5dc8103011e0fc463a84971f1a05840b1808b05de3192047c08f011a08ec0b18f0d18c90d76205840718e6303463a434d98f23f14639840b01d6319c13b8acf00ba03a45ad8077183203441e1834d1b8619541aa805780ae0dd46a9823717762e541abc46306e10d5603b8acf00721e1c41c434d983206140c38be9067b3b7c5dc433b8c42178c5598e610c310ce60aa85b886671abc2968548866333f47e484331c660dc47dd8c3f1d990cb606d8d7086373224657820516110c5e24b8fa083230d0c1f881910ca6023217dc2fb12cd02260ee883d11d2225c450808911990bee17d88eb1b1223d217dc8e911d62492109cdc9053a084a01bc143006d000e1d3800283b307644f44003800601b2176c0db00e50b9e031807d08061b920f7c70103dd09ee0dd827a85c327a444481a714b90b6e08e801485ab1c5c35387f307ee091a169c7091a350b4608d84410301098608d8c9e809f013c5d18fe504c2138215cc0b91ce90ade2938f0a8563032c05b83c9086d0ab61fd83ed0e9d07be1cf81ee818f0bb477840118ce21b8423784090022031a152c03f00da36b406d8c1c85130d543b34285891e278a140cae5192e0e8c649427b96ee06d4559426d819a37d212ecc47196d096662383e2849b0a245bb424b84fe16dc5bb42299caa3c2c30b41ed88be0d341e541eb98e6102463d41d991ce0a7449141d58926134a0e5c2ab0abe15c462841b3853a23ca0bfc17f1b0222520bfc1d503b2227a08fc11f02fe11a20d6ca65095a28da0c1c5971c26092c4eb836f0b9608a434e416b812a17b20a9c0830875047605a811c826f171c1ee411d8156008c08e8625026e175412f875a826f17c43a086b70046073c09b871703d504de4a58625004602ac181878503c206fc0de85210dd202ac08e802306061e140f081bf037a14840a94067826e0a940334153839e17c42dd87410e2e1adc0a98f731b4e043c7a9850d04b218ec09b8483038d054e4b5850d1daa165c7fc8366828700cc619413798720db4398863509c61b2a096c1830bb61b0208ec1dd0045035627882e6818b0adc3ea40ab815628c425a80c481930dbc23540c581562222056ceb31a5212e2055c81318da25444098c6d0dd634bc22485d5023a112c05580ad08b60ed2056c4a7096a071c1b183b50a3a198c43c40ab929e12d4426408983b202245ab409d8c561322048c5cb06ad019e61c865880c3188c29d4045830a0112021c0ad196d008e05a809d0122008c0218067054e01842d485af02a5018631280b5013a0c0c04880230636019c2f48043015601841998615063e0b5425b8a0e81570ccc1538615063a0c7c1818163064e122c05587a902a600ac2d183f90ad233246148cc70316135c14a81ac80cf008c0218615063a0c7c04880b5013a0c0c31287eb00ce16bc367833d012603147a98263050a04e47d682330ea9019e01180430c2a02d404e8611012217a43f5831b0192019c37184151eea0c7c06a8a0e819315a430a831d015616cc20d8415083e126c75d8451060610fc1e684ed06f1010e05a809d06060244011831b008603243128061026e019c18f8805028604b40a9c31b063e0c0c367808100fe3fac61741438b2e05ac56486d0826f189405a809d06060244011831b008603240308333063e17a42b48a7d026e283a030cff704ba01840be41378b8609743bf40c9816a027404880230636010c18f80d5016a027404887eb00460c6c02180670d9e0324096c1b1141d03260218023063602d404e8091063e032406ac75b02361f3c04a8f47102a3234018847d06ea11a2064c02304fe17a42b480b5013a024402187eb0636019c367831d141e058c26a806509960db426281370a8e0dc40d28c5917962c040d98c3080cf0c0c1c380931fd601860c080fd1e8d010e011831b063a0c7c04880b5013a0c0c31285e901560b6c0988067054e010c40284cf1e521b3a021c333046e058c2b4827f05aa01846148a7d18aa31f46658bc70da234e4140818707f2093412e8c9116da01ec02180d51bd9019e05a809d00460c6c18e8091060618943f580670bce201426786cf070e150c04986050e9209b2033c0b5013a02442f487eb00460c6c184856904fe176403380c50d9e16940a185470bd61d0436288b11efa227a062c0930eb5019e011827f0bd202d404e8091063e0c7418d80c500ce1d52062c0ab1872197c7b184c70b8e10bc24d80ef07ba0f947fd82a7006604b2055c597070e347c5ec85bf0479008e04880b5013a18942f48023054e0a9406281530156072c31280c902be)) (q (ReplayFast.packedGroup 6 0x2f45ad8167183102f60048045091602d43888be900d2058c60c8165172a03fc3c740b580d2058c02b8c77001231ec1ff8045016e0424291815b18de0bc40cb8c65016a2d6c0738acf18ce30641c484d706521a2c0e840b5808a01a40b1852318de042405b815b05e231940048c7b032e015c63b83ff01a22b3c02e8123167501a60348c18811f0fd45c08bc280d3002463d818b00ae31dc26b80d10356002463d818b00ae31dc26b83ff05290026022808b00ae31dc0688c1901ae00246388acf054a00fc32386490c9a19e432a868b01fa2fa40348bc31ef606ac5ad84d501ce3484633848b0652052463780f9017901a60048c710116015c56782a50ca21c04326868b008a306406b8c7701a202d45ad80e718ce01a469084d501ca06bc63f8329069901a605a8b5b183203f45f48165172a011407f800918e2023c0458057159e0a9432386db01ba31dc245870518ea0d443c780691d9d03f60048c710116015c56782a50c8e1b6c06e804518ee02dc084815d174a049a05ac00918e2022c02b8acf054a191c36d80dd1832011463b80b702ce02d45f48c7502120574245870481bb03745f48163001231c40228c1901ae022c02b8c7701a22b3c152803f1762191c3268f7b16b619e434580e70356319c26a83291a4231bc2458107029203e45dc40dd82c6002463880451832035c2e685c90b9e022c02b8c7701a202e453c8acf00ba0a945d8864b16b6039c047809318ce169c6068c6518ea0fec28c400980122b3a06bc189030e31bc05ec107177100260828009028102d60b680bc80530e545f44009983204145dc818700ba011402b8c7701a22a8463983fd01ba039c0288c6701ae192c28c8c65039200a403e807918ea2fa40848008805330645508c7301ba039c633805d020a2ee40c3805718ee0ff402880d70c9602d401440d7808a015c63b80d7037e078205acc19154231cc06e80e718ce015c63b83fd00ba022c41b8647016a03f2082c045016e0414098412789161c1463a40fd959e022c19b82ed16b6039c3864045808a31e205ec0fd172901c60ac8be8808b01c40228c73017a306406ecb5b159e015c63b83fd0116034409186890dfa0374638812708520a841f781b997d23f4463a412780ae136463b40dd87fa0fd421540bd808a01c404580d101ce2b3c633808f18e202f403680dd007631f45ca83c706ad02f602b8c7700e2011460c808f18e2039c63386470c9e1bbc35980bd18fa1c343a28c6f0c2a31fc1a28400817b022c05ac3c7038d023e5678c730116034401f806d0c8e1944325870100ae31dc60c80e718ce0ff4031808b01a21dbc2168c7509aa025c5f48079030a20dc014c02918de185463f404580e2022c02b8c77017629e45508c71011e31f40228b5b01ce2b3c3868c671d36193c05e870318ea3eac28780b50ac5011653c80bb00e2023c5508c710116015c63b80d107ea306456781b91ad231fc022860f1d7d0116638805718ee0fd463e80710116034405b8a790a6215dc63a83fb085213546908d350916125405a8be9143a2f7c4c58045024e2ee20dcc1230df9023e1e081b91ca901c602b8c7718f601c426b8c1880e331ec038808f16b5048e045864b066d01c60388c7300c631ec045805718ee039c6338c19024631d403e823b18fe09dc2a9423b98ea0d1c60c80e718ce2b3c031805718ee31ec045859b059a08ec63842cd87fe00fc15683ed18221bf437d852912fa082c36f86f104e20dac2bc8380847731d403e8c1901ce319c031805718ee022c11d8c65049f09c42a9423b80a2039c02b8c770476371c06bcacf0f0e035c61e423b80ae31dc1ff808b01a2391a091c0e718ce015c63b83ff01162b4c60c8acf00ae31dc04580d10032039c63380bb14f209d413b827118de31fc632858907ca1844623407198f608ec0388c7506a2093c5ad80e70245093e63d808f811e2b3a091cc6704ee09c463f853318c9023e02b8c7707fe022c0688e4701160cda038c05718ee0ffc045824f0dfa1bec32586df0de201c463380e7011e2d6a038c27704e2022c567807101ba31f2038cc7f0116015c63b854b024631c401f83ed00e20d0c1c0836b041615e2127c08b00ae31dc068842907de2d6c0738ad318cd08ee02b8c7718f60ffc11d8b5b01ce319c1278acf1832015c63b808b01a2006602e86fd0df2192c00c800100d9093e045805715a631da11dcc1900ee015c63b8c7b0476006402e8ace8477022c06886471f822b3a045cc79011602ec11d85bd18e108ee02b8c7703cf0eb4567408b861e015e0688a7901d603a46338b5b18322b3c03b803900ba022c63f81e7100201b41e98c3d073a0d541c18af3047631cc28d8057049e19542b88c65066209c463a84031b8508ee0458c7f01d6319c56780e916b6079c1e9838300720344036839d056d079e0458c7f159e30640748b5b01a202ec05c86470db608ec1ce835518f20b345ca81e718f60c447e28c71075e31f4293865b06f616cc19f8c750ae60fc420283d886230e741ab851a83cf2b3c63c84dd062231cc1d481e718f90c4663c839d154231c415b83af18f908ee11d8c7881fb058c0b38be901fa0c4211dcc19011631fc1aa80d101d22d6c1668b9504760ef40e342cd8c9a1a2c324865502da392c16643558316062463d834d8c2a31ba11dcc730c9a) (ReplayFast.packedGroup 6 0x7e00c8c7500122a84638801f18ee038c022839d159e36b432887010edd0116004801f18ee2a840458c70803f107426e8dd6803300e45ca8c79183200645ad816d000618c400c8b5b183200e45ca816d000601a463c401998320114638807118ee038c00c8417083231cc63d808d073e062c26b81ab02c601ca00cc01900e231dc60c8039172a021c00f8c731a0230342458be9009f0e54567401f959e01c463b8c1909b201c463b804518e236b4326868b07fa018c00c8c1901c631e40428039172a002402780cf04de023c5f48097092e0c5c26f8d990062007c1ac852b07c23adc04d408f80f206140b2832c803330640388c7701c601146388c7b0316135c04681ab02c62b3c1d68018811b011406e8c70810f0114638839d073e342c6394071983231e43188068808b00e45ca804516b601c4001816d183101c663c8099011901161a58c7900a20a7c23e8378808314ac34c402980722e540cc80291831000e01c8b95000603c45dc80f30089000e63c80bd18ee036401c8b9500822b3c0018c7507de3bec0688657073a19b408a845706e1000e56780bd18ee036401c8b950082021c04c8c73061e000c32386490cf219ac08a8c1918ee00e45ca80bd00e2023c63d84d5012e12941188be881a7109c0e340bd98ee31c45d88ace81330ee4685408d80d23062038c039172a05b426b808e80d32b3c0348c7300722e5406d80710c8e1934345808d02c605b45ad8f890626125c28d8c7b00220cf2046c40f001210e426a84dd0356062c63d407181b600e45ca803b081e002471b806c80d300e45ca8be901e605940c28acf0076036c03886890d0e192c33d806d029201a428d4071959e036c01c8b9517d206140b2840f001206ac26a8435073a128c1ca4069891633f2027c039172a06840ce8bb918322fa40b281de809b36b46ef82ac808b3b7c5f4403998f202f4046803918e2118c0384039808a00240348acf01322d6c01c80d300ee017405e84d5009e31dc26e8411183231ec0c580df18ea10141a183f101ca2fa404080f503a2013437986f70c96039c334404d864e31d402683d7091605640cd8c6f065235b463340f581a600e40728be90102062c02e80090d121a143258f1301cf373c1378c7d0562033a072c1670321037e05e808d1a15013e046808a808b02645ad80bd159e08dc06f8c77008a0e741dc879b07ea31c2022c04518ea342c05e404581be31dc11b8069009a2b3c04c8b5b007202f426a83fb0ac2013c1ce83b118e231f423180450ee9037e00480bd08220ef421b40998012013404c40bd959e31cc04680bd18ee0c3c1fe804f18e2118c0278c7101be013403484d500123aa47b68b5b06960cdc63a865107de117205ec08d009a02f4638846307d502f60348c1909ba31ec56780db18e60e8c01f806d02c2191a046c48300d1013e026806909aa02346d68ddf0e9d013603484d502c602f45ad817318322fa40c2804d18e2013c63b80e303560376344864b1b5a2b3a027c04d18e202f45ad8c1902e62fa40c2806902c613540048acf007e036c0d586890c9601b41ce8f070a35013605e8b5b183205cc5f4818502ee01340b1806901ba3f1456784d514f2036c0d586890d16192c0278c3d1002319c63c8b9d01e9013e5b78a790a4a09440278c6718ca07ac1c440dd817a2d6c60c817317d206140b1806909aa31dc07181ab0d1a1c0406e8c7307fa0c3c21640dd959e02f45ad8c1902e62fa40c2806909aa058c63b80e303561a243258177001203741768fdb187a35fc6438ddd0e1a0eec2b840dd86920e7407240bd80d2058c26a80bd18e22b3c60c80dd18ee023c1ce830f0692039663c84631ed9023e0698337011e193463d868b0c79037605e8c7118f2118c1e18370817b02f40698ace817b01a405e8bb906b6058c26a8009159e2ec463b8c1903be1a2432583371b9e035e28d8c7d082236a2068c33701a639b205ec13518f102d6209803f18e6008402f800901b6061c7e68dcf1d2e191c1a286790e2618541378c6f019e0c340ce814717d1023e07183370c92193432a868b1df60a840dc4073959e00663a6818b01c61bf437f80190c961a2c19b80731fb607445ad829b187a1d0c633406980d212aa003cc7d06fa2b3c6c9864b066e01b40398b5b000e1c34101872d068a0a2c6d8408d80120fd404c8b5a8117079c0e34045820203fc1a48a79008901c602a8db280d331e423e846318e201a463b8457011631cc6858acf18ea0eb401f8dad07da0d0c038408b88c631c40348c7708ae00241cf8341023602645678b5b007e36b41fa807186d21922034c00900d201c471d8d0518e631ec63c851b13fa11bc086407188fa31e2034c46318f1015e7e28c72808b344c1cb400980d22d6c56780e718ce002463d8c1900ae31dc045807118ca0114128878705920bb2038c05d00f6093a022c06916b62b3c02e80e718ce002463d8c190316015c63b84d707fe01142e685c90b9e034405c8a79039208b42d382eb17d231bc03c83291add01a60048c7b1832062c02b8c7709ae0ffc04580d1011e10a437f868b035602345ca8c1900d202dc0b1816700e1023e02b8c7707ea02d4638408d80ae31dc0048c7b1832135c1ff808b01a201040b6808f18e202d45c0808c816b01a402b8c7701760fbc7938c7480d3122c03480b517d2)))) (q (q (ReplayFast.packedGroup 6 0xc62cb81248053001c2b788de80430b5c3fc401f973617dc5d4400d86c615740eb8a950d49001e0068021098e188c003819f0c8606c42f3801f0d2e066c0ca8cbb1b223292006c4c7093a001c34a85b10c46190c0cf86350362179c00f8b8508f23d8c006849f0936066c76d85c1019e065401580e902aa0ba44018263043100360038f63098e188c32185e7001a17042e7825c801b001c26386230c86067c31a85e7003e33d40cd8195122e00c2003c0211ec618d42418fbf001a007c00385c719ea3b7c6524007801a007c26386230c36001c1928cbb02623292006cf630086105431a8485008a010c0148f63007e04bc263801f093a18d4311847909063b5c1f5812110063efc075801d01561a4c0a58567001a0d842be826314fe0c1a022c03f008600a47b1812f003e18d45c2862302ae00ac29a84850011010e263801f007e19cc3118ab30cbe18742e38cf51db60a64004403f80523d8c021865f082a00fa021cf630c6a131c2e3849b006300c465b403f800e16cc32f403188f2108a014c6351ec6007c26380290b8e16fc2f18eaf093633d420781750062120c01f8061086d00fe7b184c70b8e126c20786230c22382c0af4031803e188c09d80088053188c00384c70c36007c27586670572131c32f8f63082a010a010c4c71da5007e0108031098e188c31a8f63003e00a434a861d0e720c7421880eb01d20122014c01f1ec6008415184c70c46011405b803f0c8600a434b403f803e011405c8f63086203a401f863500620126242800d0ace07ec0ee80ab0a8e0222022c4c70042010e3118ed6807f3d8c018828b1d15007e7b184c70c4600fc398880d0c3a0a2c075801e807f0c0c7b18635004200c42638b850c460c7c39c831d0dda03ac02640218062131c1518623019a02ec0658f63081e15fc20a80210d2500c626382a30c4600fc0218045093600c42078f628063131c31182a3007e010c022849b170a0c04018813b0b7e001c32f823d0b120a9c7b180e91b3d010e01f86230602131c1518b8500ce3dd40a78043063a012437686d1009b04e40324049826e2022018c4c70c460a8c01f804509360c041f2803102b602dc04e8551072501162e38453091a186a01fc4c70c4633d424f81450b82114420d803f07c9010e31187310afe1b4201fc301027500ee52c8d4a8073189c2f18fbf032900a60218e8c8043155c096801f8b8e03ba00cc93303d2227a008c4590022258c2568950802315b4331895c8013004400480191246239c222896480330044004817f003223cc73588fa80330024008801902fe077400f893d0366072c1ce8021125e17aa010c7410e8e1d2c38b86a705aa1a6c36c87f3048e08546db803f02e2034200fc00900223fca00cc0f7113d004600481dd0e1625b416c80110ab602ac46584b10b1617ec46a40118556076430f88e680130aac05f81dd05f60b646244007898e197c14b880c8007000c60c400585de3bba001c009000e062c0028c770006038c26b8b5b004231c4754816303561a2400c800500062d6c0108c7100a2004425f4019800a0c3c325800518ee038c01c8b9514c62b3a008c007000a31dc26b801918ea007c0088c70803f0e74002800316b6001c63b84d7031600e45ca8009159e007c0384021803231d4003800518ee135c008c04d159d0016003818b003231d401c8b95000a31c4024801118f200841ce83bd159e31cc06d806d0c960b9a010c005004231cc28d801100722e540028c710092001c0c5801918ea018c173864b00da2b3a010c0091e0d004656780a100722e540028c710092006463a8007080a013c1ce806d0c8e01146398e97002231e45dc83c9007600a463e8c67004200ac1a2404f800a31c400481c7075e035a014c01918ea06647cd8028808b0ef463c403b801209d4138827718de319463f80831c450016003818b00722e5402280051772015c78a8d871a2e1a24326803b04de02840d48327159e013c035405788de015a002c07317d2001401dc01918ea00ec567805d073a01140038405031601f419684d5086500160818199010200e4004826f019e105463f8277050609f46338c6f18ca39f47868303000a0602039cacf01b600e45ca805d008a006463a8007080a062c03e84910a7208c433a86790cca1a1413781a9064e013e14d8e7d18cd00ee022804f17d202040398199159e006463a8007080a062c01c8b950012017401d80db00da191c32686e10db6028c345826f0356033c20a841118fe31cc1a38f8f1f8612ec2ce83da80e7001c01c8b9517722b3c01d80db00da191c0088056809f001c00c8c7500722e54248804e80e300ec034c7ab1b3a2f3a022c039172a058c0b6831316b5007e0b18ea8800f31e463d801f008a0c3c63d800700123e2a022c04518f5000e01c8b9502da000a031c0db159d01160e38007808a0e7400c8c75003e31cc1a3840300c601f401c8b9500120f0c1e38c77159e31f4071803b00da008400386470cfa1b843388385068a1ab46378189106e2cec632852d033a06845f48bb901e605947108fcd0c8a04a2022c39d003231d400f8c730806018c03e8039172a0024638804508260f245678c7d01b63a5c6e78021068a191c1aa871304de033c0ce81a117d22ee40b280b4808b31c400c8c75003e31cc63b80e307da2b3c6d681ef0ca1) (q (ReplayFast.packedGroup 6 0x1ec14e81d300b5000600280010f89001600284af000e2dac002c001000e01143b94001905200840008005100e128c25387ec800b006c0aa800505ea0e8417f85d300ea178c310860b0a3e12ac225808d09f5006e002807900f6178c310801b006e00fc559804b17f22f5c18a807900f60cd45fb84d71021012e2c481e2807f00dc00d80050bc6174c01f804b16ee01a403d807917de0c542be85850d0201645eb40698c5228e202ccbed06521f5a025c037000a006c01f804b0c2a068c73885e309a63e8c04885d30ba201ec03c8bfb058206d45f382dd103e3eac28b8bf28097006c0028037007e1854048807b00f22fec18a804b0b1e1824255811f0572026a025c07900f613dc27f881f1f562fcc28b8d2b17cd00fe73886210bc6174c0f1858916ee068c0ea8dd2806f006c04b8ca31836066c192401b806e006c0cd84ab191a3d0200dc037000a006c2f185d300f201f403d8bf51a6e374c00e803f156612ac04d844b1a4100fe03e807900f62fd400280371a6e07245b98beb0e3e2ffc603881f0c42178c2e9807900fa0a242fb8c030a2a302201bc005003618842f1807900fa01ec5bb803717ea30045b981e3052233ec5c98beb037a1a045f18bdd17fa07fc1948780806f328c3a48f410955006e31085e30ba601f403b807b16c616040f1801b19462ddc3a48cfb1726109200dc6210bc601dc03e807b16c6078c2c085d31a6e374c0e480c316f63114144862d16e20aac599846f16d20a143c540058ba601f403b807b0036012c002803700b22d8c2c08ca31566306c7a3803f005e042c2c3823480b339c401b804b0036174c02c83150bc6328c01f825880b300140258c81156600de002804b003601e403b807b006e06740d18581167232045bb40378096001400d8f030bc6174c2c086c11de21d2401785d109a601dc03e807b16c60334210841d041a016440f4005803601dc03e803700f62d8c11182270b0200140a6804b1e1d00de0258037044e020a01bc04b00360c5403480370107371452884aa80d300fc73885d30bc6096201bc0af0e762d5401b405996fa07dc5ae404b80360c14025815502f9012e255801b060a112c2e985e30c421cbc09d828f062a155404b819480370c142e9807900fa01ec00d862100b201a4305813b04aa1edc5fa84ab066a39c40258bf7169e2fc408783f301061f2a034c62100360c142e9807900fa01ec2558ff70276095473f8bf480b301d42e9801b0c4201640498095060a055c33b80ed04aa133c17b8321019d016603a8305012a024c02686210ba601e403e807b1cfe2fd412a860a809b3b0c11382bf05ee0c8c020401b8c4205cc18285d3009a182c12a801b00b20a7c25584691d8e11341f44059886601f403d8c2119321364408401b803611ec255401b84aa006c255846b1d92371200dc07d00f6326a000c07d00f600041828c870036095402c8069193501667d8808a80373ec400d83150aaa01642aa8cab0a0e189c03b807b1d4637141f38b5f16ca13941cf84810fb61f62045c0071cfd006e00d806988ee022a00dc01b00ee01f45bc401b860a05f47d8801b02aa3a8c1f3828d0115006e7d8801b00b3125c769401b983e32543604001804211b4047805908621204484862709aa058c27485ff003605cc1ce8001092e0c5c0198c0d013e01dc03d8ea30b0615f469f8a8516a6141c5b381f907362d62000c001014a01f403b8b5100d22a2200dc481086217fc30481811ba2006c31384e9033a0302047c0590902189c6438faf09d2023c0ba819d1dba04f2047c627090213a417f8909011e05dc6e8801b0e4604f2047c81f00f201dc03d8b390b022dcc45a8b37168e145c2898b41077e2d1202cc7b7090a0164045808f103201dc03d82450d521cac35c809919a61eea04cc07700f609143548719094e1f74285878c811f1e7c39584a70f45016631386e900b2023c17186c90d5601ec03b8243048a0762047c7cd09621f2a02cc7a1094a001c3d1402180b20084414408b8ffa12c43f840839d8a0b8a02cc811095a1fc2022c4af0ef100d602284ad011e047416d808b09561754055804d060a3ca401a8db51c663eec04181c70ab20d6c1da8597132627142f587410e961c5c36286d900b2073c04c89e51982267a04cc045011e0b6c04584ab0baa02ac02683051e5200d46da8e331f76020c0e38559132617ac3a087170e1e13bc2f387708117022c48f84ad008b022c48680ab0956175404782db060a013479480351b6a3eec7198083008a071a041c083053e1b9c0574083844e165c22a860d0b21011605584ab008a02ac04784ab023a0b6c1828f29006a36d47198fbb0b2e1b3427e858d0b26166c10b808301aa026404e89bb0986261a04ec2db0b2e126204cc5a913b5020e4e989b30986260201ac44f0896113404180450069023e05584ab05b6023c08e80098bd20022047c3051e52060a046c11f0d61022e08e80898bd208dc00440878692352a042ca5f03d2268a041c0330b2e13fc112858f1432164a040c17f1245019e03381c680e707ec0668f9280e31c1c6694019803225a2035c1fd175609fc2ba40678a0a355413440658a4e393c559406385160932030c79115e1015e6538ae8809f179447c404d860a04ea014c0290b1501262e084c0808b0c140b54043831a3f5201fc19b018d) (ReplayFast.packedGroup 6 0xdc00f80290422082c6308c410002159400185f500b601cc0154037803e00e402a803700660de201bc001006e00a4108820b18c2012c6204039800200dc24383d100161594014820b00e6310201bc01f005200040018211006e3fa464585f51d4a06fc03b4037800600dc09c83d0806f000400185f71fd2322200fc001003e00040ed8001006e007c5d64037807200dc5cf4039807201b45cc806704da38d201cc54b007101b60148211153100de01b8a9880cb082401440619e86322c1078ad8809715940fc400380023e1c0008061000632f420e841f1565000e0008003011a11fc1be8377009501860008003011a11fc1bb81431a3605a2001cc5300063274578820b00d9000e0008c53011a11fc578806d041e018466380030ad614bc1438065009501b6000808d08fe01b2046cd070001014617e807908ce11ac2e7844d089e38cc1ba8051030204f40208edf1b220884117408b8066022635882230ae9020e23f800080ff3554423400d801a092203ec001000e1902033c001000e019c255406d86e2069465c406783e20002032ca110cfd017e2cf8000804706540118de70a6d016600085f90bca019a02bc02903ae271a021c007000101062e782f30b6a0be2006c47d089a1a7408b80c88013015c00280428003002426a8000801300340208008801f044400781c303e6099201cca99175a00e45d04057805e0af469881bd05e63f2a025ccb915e2012c65e4023804614da027c39d00d9012e1d181c680930e9c0e340398752071a01bc3af038d00b62b280648057112c0f640278bbe350a00dcc270bee30d200ac38d0095000600081ac801b000451b400980022992002c44b0019000600480ab0062001401583050166060c0004013853a25d2008cb3f0435001e242880b000e11b41e28013006600b402c86270e2a05e40088437017219fc03f40139f5e00540038013099a006c7dd81308037001c00a8d4b0279004e00380151016341c7a885e30c4e203401c8f65064634cc7b68131002500560248014800f012400380158c4e013c02c802904963d441558232800f01644058f510092071c236801516ee0d7c0dd82b704660124003800d0036129c448401588da202c01382b70822202c02485e30c4e2acc114807d00f600541728599006d009e2368d071d0e016404481c708da202c6838e8700b2006c02b854b1ea201242f180290466017c125802703b2249c4798f3511f5006e02b80590bc6020c07485410036022c140823918ad022e04583a3050208e462e408b958e08e4572408380ae020c563823f1515020e48983a30552317202cc1dd0093189c0418059010612144058a91011a2acc5bb81a3000e11b459f85e31ab2132c09880490e7a0c845bf800d0116023a024c04900a604f2024c1e1008601242b5408d9da618542668083000e189c0a1808d060a2dfc01a878504a61b4a047c4a710dd0236045804110dd022e00387bc81071214041808b01d63eba045c08300c612147a882ae8037001c266801a81071214041826301133eb403f4083890a054c2a084cd0996020c05c8089121210dc2364089849601fa041c0cf01d23eba03fc233005101360268d4a8083001c253800c8077010401d407d80821d4203dc04105a501e6020813a80ef0104413407580820eda007c041001d01be0208fd680d3010452c405f80823fba02dc0411f310166020825e809b01046c640438082343201bc04109c100d6020860a802b01046858e4f06a6344c175868e800300c4055811b000200d40558005002a11e412082d104c2110479487290a12172c14f805116de05ec2c984a109ce08ac3a44001800a27a44d28005002a15cc0e380ab0bba058c0268037061617bc26182bb0dae1d0439f874b00be061c36286bd0db23ee4167832b01f209cc0db821d01c21a8435181f51b0e19d4021812b00020dfc2214037809a02ac4e3803712450136002808880970f3c1e8826707160de2022c205005101062ea8030807f0c644b1403785fe00ac2b98163000a17a411b8597044e198401b853504d63c942b4854d05b232445b6800304f206dc6c78af6806f0bfc03f8093012a01340a8814d008100c625580070225002600280088057001400a40238c36108430c4001800202c2010c0010e25006e2658332802300ac36e400d94aa2574008899d11be003451240118022257452d81c7003624242408a5714aa13c446f81d7133a0ad43e1401b949e12b4512401192ba29546368028801701bc1e581c6800b008c0e78011023a25c44d24001805200dc00d800100421d0421e881f0016198400887a7000a1f1a005c7d10f6e01ec00d87c705be1b1c35c80010c8a00843a085dd0bd61afc1678207013e002c05380310ffe334c693403180f6000400d87c700421d042ee85eb0c8a1afc16782070f2500860188021000100c63db86c505c61f4401886a700ee01ec40c82450f3e129c3d184ad000e1e92018c037000200c419c80aa8063006c01f874b0db21adc01b8045039e02b42e782b30b9a0b140188d3a808b1adc66887f1094e1efa01fc03f0fce00fc02284a50d8a00dc3f487ad05c612cc3e583390ed5011640c86a7003601dc03d879f048a17f43be403f896212ac00384a70fed00de000801b064e0052010cced0f8d006e3eb8001023a2062002c2b500ee))) (q (q (ReplayFast.packedGroup 5 0x12c0298465001600140c7801a805700a40eb8a668043013c01a4015802a00d2000c001186d006602980468027020c0098eb9000a010c00c84a3001d006601480630032024c0ee802b00bd004e00380590052020c02180930a96004c00789a314ba084c15a839900e207940428a6106b618bc010802c802700d4009813301260164257802903a6152c00c803910b201541098e43059607745da401380b200a40338013109d019e02c802900fa004e0e98093010611ac0ee835b0a96006402f801300e2023a02cc04300b2247a031c05500c6010c48f406380aa0166256890c80ab0a740144049806a002c00a8292807b034c01e4035806a023404184aa806b0154046402b843e0202011c0630055007e44280d310dd00062a5809500920002003c07d109d000e0018007003e04e40298059009e00a4584802319b20dc4230806f18be082c1008caf00ea3222011c0070006007c09c805300b20d6c0058023005b119403f844d0059008e00f80030272001c029805900520dc40058023063614bc039402396120dc4005806d0032018c2a585270a5e01dc01a802280b7046c26d40238766008a01ac2fd04b600d2003c00700b62c22011c00318c2005462f401380ce004a00dc0670045000600d8000812b04fc000406380c60002008c067002100b6016800081273bb400040918002019c13d408f80ce0762044c06705c101de033833b000101ce125800080db05bc0004065947a0002030ca51000101766a7800080b7121c0004055890a0002029c6210001013e2fa80008097178c000404588f6000201ec06713b900e60338864806f019c4f4402b80ce0aba010c5650001006603382aa802b17dc000400f80ce279a003c01f0006001c007801900520084015825b002a095c00080531d4a050c5488b3f0382048409c83d1006a17cc00b4015800604e400a402b80c231041048c60802b046c1e880550029008603382ab003300ac0078c69000e0194659400f800e00ac00f80190002019c54b8daf0bca00bc0e28a3d090e180430182ab001e0f4200cccb30052083c7f48c4c800f00ac00f80070002000c2fb8133191200042b280030bea017454b8fe903fa06ec02d827f03f631345e0834f196a09bc01e8193009e191c0108eab081a32b40488cb0800f001c00085650031001e00080670052159400389eb03d225d2003c001003e00ac01482011ee61b542b282c70d761c6c01b80011042000c4d38133000e297c197832b131e069c18482cb1392222c5db81191d4a050c04481dc806f00dc100854b1da900de000856514ce07a44d2402b808a007c01b802b00023fa423d8c888057) (ReplayFast.packedGroup 3 0x21c016400f886600542a5800101120e64530400b807a003a002c04b000a002c0228013002200340178019027a046c003400b8096020c00b80b7017603ec03d801b0015005e002801700c2001a00bc02300260044049856b010613e40488005009601a47dd8019027a016c00b8232800b012c002802701063eec00c801b807604f2002c0270086012c029808301261194016800500923af400d40278096014c02e804500260044006802f006600643b3800b06b604f40878029009601942a580c5004e0b140eb805700561ad44d284bd006d009e06282c30d761ad438d86bd0a1a26944e3803714ce0c2c013400b8086)) (q (ReplayFast.packedGroup 2 0x1400080130022003400e802f011636440128043000a00540008021002600440068223057a014c17e805d00d6152c0048041039a119423384ef06b6043c003802901522202000c0150026001402980510236043c17e80790042010c2198003007e007c1d5800b002e000402481a7009a0acc0074017802a) (ReplayFast.packedGroup 0 0x188093002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24947 : (runProg 6 (evenMask 217) (s24947,get4 s24947 0) p24947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h56 h64 h68 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4594 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,Z5689,Z973,Z973⟩,⟨(R u7 Z1987 7),Z7364,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5036 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6713 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2285,Z7605,Z2285,Z2285⟩,Z3447⟩,⟨⟨(R u65 Z422 65),(R Z5247 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z6861 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2570,Z3696⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5455 u91 91) u102 102) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1773,Z7045,Z1773,Z1773⟩,Z2751,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4700 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R (R Z5726 u102 102) u114 114),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R Z7428 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z305 7),(R (R Z5086 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R Z6756 u68 68),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7695 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3521⟩,⟨⟨(R Z491 u90 90),(R Z5299 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 Z1594 127),Z6893,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2642,Z3799⟩,⟨⟨(R u71 Z749 71),(R Z5490 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,Z7153,Z1821,Z1821⟩,(R Z2848 u56 56),Z4215⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4929,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R Z5768 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),Z7496,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3333⟩,⟨⟨(R u71 Z326 71),(R (R Z5138 u84 84) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6797 u68 68),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2425 u63 63),(R Z7751 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3579⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z5355 u90 90),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u1 Z1663 1),Z6925,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2661,Z3859⟩,⟨⟨(R u65 Z847 65),Z5559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,Z7243,Z1852,Z1852⟩,(R u121 Z2952 121),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5847 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2171,Z7559,Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R (R Z5172 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6817 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2488,Z7825,Z2488,Z2488⟩,Z3642⟩,⟨⟨Z651,(R Z5399 u90 90),Z651,Z651⟩,⟨Z1723,Z6975,Z1723,Z1723⟩,(R Z2689 u56 56),(R Z4060 u90 90)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5614 u56 56) u120 120),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1914,Z7309,Z1914,Z1914⟩,(R u57 Z3034 57),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4640 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R Z5696 u114 114),Z980,Z980⟩,⟨(R u7 Z1995 7),Z7386,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3208 126)⟩,⟨⟨Z267,(R (R (R Z5044 u56 56) u114 114) u120 120),Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z6725 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u107 107),(R Z7623 u44 44),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3471⟩,⟨⟨(R u65 Z430 65),(R Z5261 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z6874 u44 44) u68 68),Z1553,Z1553⟩,(R Z2584 u58 58),Z3742⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z7061,Z1791,Z1791⟩,Z2761,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4723 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1062,(R (R Z5732 u102 102) u114 114),Z1062,Z1062⟩,⟨Z2052,(R (R Z7451 u28 28) u80 80),Z2052,Z2052⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z312 7),(R (R Z5097 u84 84) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1229 u84 84),(R Z6766 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7713,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3530⟩,⟨⟨(R Z514 u12 12),(R (R Z5310 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1614,(R Z6897 u44 44),Z1614,Z1614⟩,Z2646,Z3818⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1828,(R Z7163 u44 44),Z1828,Z1828⟩,(R u127 Z2862 127),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4942 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5777 u114 114),Z1103,Z1103⟩,⟨Z2105,(R Z7512 u28 28),Z2105,Z2105⟩,Z3352⟩,⟨⟨(R u71 Z330 71),(R (R Z5144 u84 84) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R Z6804 u68 68),Z1355,Z1355⟩,⟨Z2431,(R Z7766 u28 28),Z2431,Z2431⟩,Z3594⟩,⟨⟨Z621,(R (R Z5365 u90 90) u102 102),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z6933 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,Z3863⟩,⟨⟨(R u65 Z854 65),(R (R Z5578 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1861,Z7265,Z1861,Z1861⟩,(R u121 Z2957 121),(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5006 u102 102) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R (R Z5857 u56 56) u114 114) u120 120),Z1126,Z1126⟩,⟨(R Z2187 u110 110),Z7583,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390⟩,⟨⟨(R u71 Z364 71),(R (R Z5181 u84 84) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1476,(R (R Z6835 u44 44) u68 68),Z1476,Z1476⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7845 u44 44),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3649⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1734,Z6986,Z1734,Z1734⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4076⟩,⟨⟨Z926,(R (R (R Z5640 u56 56) u114 114) u120 120),Z926,Z926⟩,⟨(R Z1922 u102 102),(R Z7322 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3071,(R Z4523 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4663 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,(R Z5710 u102 102),Z989,Z989⟩,⟨(R u71 Z2010 71),(R Z7404 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3255 127)⟩,⟨⟨Z284,(R (R Z5062 u84 84) u102 102),Z284,Z284⟩,⟨(R u71 Z1171 71),(R Z6735 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R Z7650 u28 28),Z2310,Z2310⟩,Z3500⟩,⟨⟨Z446,(R (R Z5274 u56 56) u120 120),Z446,Z446⟩,⟨Z1574,Z6885,Z1574,Z1574⟩,Z2619,Z3762⟩,⟨⟨(R u7 Z720 7),(R (R Z5473 u91 91) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1803,(R Z7075 u80 80),Z1803,Z1803⟩,(R Z2769 u125 125),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4910 u84 84) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),Z1073,Z1073⟩,⟨Z2074,(R Z7466 u80 80),Z2074,Z2074⟩,Z3319⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6782 u68 68) u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7724,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3547⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5320 u90 90) u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1633,Z6901,Z1633,Z1633⟩,Z2651,Z3825⟩,⟨⟨Z811,(R Z5532 u102 102),Z811,Z811⟩,⟨Z1837,(R Z7195 u80 80),Z1837,Z1837⟩,(R u127 Z2869 127),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4955 u91 91) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5821,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z7520,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨Z334,(R (R Z5151 u84 84) u114 114),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z6809 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 Z2443 127),(R Z7787 u44 44),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3613⟩,⟨⟨Z631,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z6940 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2670,Z3875⟩,⟨⟨Z873,(R Z5598 u102 102),Z873,Z873⟩,⟨(R Z1870 u68 68),Z7276,(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5015 u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1132 7),(R Z6022 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,(R Z7589 u28 28),Z2209,Z2209⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R Z5195 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R (R Z6843 u28 28) u68 68),Z1490,Z1490⟩,(R u57 Z2509 57),Z3663⟩,⟨⟨(R u46 Z667 46),(R (R Z5425 u91 91) u114 114),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1759 u102 102) u114 114),Z7016,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),Z4092⟩,⟨⟨Z943,(R Z5655 u102 102),Z943,Z943⟩,⟨Z1931,Z7335,Z1931,Z1931⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4543 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R (R (R Z5714 u56 56) u102 102) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R Z7413 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z5075 u84 84) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1182,(R Z6743 u68 68),Z1182,Z1182⟩,⟨Z2339,Z7673,Z2339,Z2339⟩,Z3506⟩,⟨⟨(R u76 Z477 76),Z5288,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1582,Z6889,Z1582,Z1582⟩,Z2634,Z3778⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u107 107),Z7123,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4917 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z5761,Z1077,Z1077⟩,⟨(R (R Z2080 u102 102) u120 120),Z7489,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3324⟩,⟨⟨(R u71 Z321 71),(R Z5131 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R (R Z6791 u68 68) u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z7743 u28 28),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u76 Z588 76),(R Z5342 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1655 u80 80),Z6920,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2657,Z3837⟩,⟨⟨(R u1 Z827 1),(R (R Z5536 u102 102) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,(R Z7217 u28 28),Z1846,Z1846⟩,(R u57 Z2946 57),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1114,(R (R Z5832 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u46 Z2141 46),Z7544,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3376⟩,⟨⟨(R u7 Z338 7),(R Z5165 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6813 u68 68),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u46 Z2469 46),(R Z7808 u44 44),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3619⟩,⟨⟨Z644,(R (R Z5383 u90 90) u107 107),Z644,Z644⟩,⟨(R u65 Z1704 65),Z6959,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2680,(R Z3939 u107 107)⟩,⟨⟨Z882,(R (R Z5602 u102 102) u114 114),Z882,Z882⟩,⟨Z1894,(R Z7298 u80 80),Z1894,Z1894⟩,(R u57 Z3020 57),(R Z4471 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5031,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z6410 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),(R (R Z7593 u28 28) u44 44),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3441⟩,⟨⟨(R u1 Z398 1),(R Z5215 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),(R Z6849 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2547 121),Z3689⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5445 u91 91) u107 107),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7023 u44 44),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5669 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1977,Z7340,Z1977,Z1977⟩,Z3118,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R (R Z5690 u56 56) u120 120),Z974,Z974⟩,⟨(R u7 Z1990 7),Z7377,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5038,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6718 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2286 76),Z7613,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3449⟩,⟨⟨(R u65 Z424 65),Z5251,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R Z6864 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2576,Z3703⟩,⟨⟨Z705,(R (R Z5456 u91 91) u102 102),Z705,Z705⟩,⟨Z1787,Z7055,Z1787,Z1787⟩,Z2755,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R Z5728 u102 102),Z1054,Z1054⟩,⟨Z2024,(R Z7437 u80 80),Z2024,Z2024⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z306 7),(R (R Z5088 u84 84) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),(R Z6757 u68 68),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7698,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3522⟩,⟨⟨Z493,(R (R (R Z5300 u56 56) u114 114) u120 120),Z493,Z493⟩,⟨(R u127 Z1595 127),Z6894,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2643,Z3801⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z7154 u44 44),Z1822,Z1822⟩,(R (R Z2849 u56 56) u63 63),Z4223⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4933,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5771 u56 56) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z7497 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339⟩,⟨⟨(R u71 Z327 71),(R (R Z5140 u84 84) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6799 u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u63 63),(R Z7753 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3589⟩,⟨⟨Z599,(R Z5356 u90 90),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2662,Z3860⟩,⟨⟨(R u65 Z849 65),(R Z5566 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,(R Z7249 u28 28),Z1855,Z1855⟩,(R u121 Z2953 121),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4984,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z5848,Z1123,Z1123⟩,⟨Z2177,(R Z7562 u44 44),Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6822 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2497,(R Z7828 u44 44),Z2497,Z2497⟩,Z3644⟩,⟨⟨Z652,(R (R (R Z5400 u56 56) u90 90) u120 120),Z652,Z652⟩,⟨Z1724,Z6976,Z1724,Z1724⟩,(R Z2691 u56 56),(R Z4064 u91 91)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1919 u102 102),Z7314,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4502 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4650 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R (R Z5699 u56 56) u120 120),Z982,Z982⟩,⟨(R u7 Z1996 7),(R Z7398 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z268,(R (R Z5048 u56 56) u120 120),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z6727 u44 44) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z7625,Z2295,Z2295⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R Z5264 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R Z6876 u68 68),Z1554,Z1554⟩,(R (R Z2585 u54 54) u58 58),Z3750⟩,⟨⟨(R u7 Z714 7),(R (R Z5462 u91 91) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,(R Z7069 u80 80),Z1792,Z1792⟩,Z2764,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4724 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,(R Z5734 u102 102),Z1067,Z1067⟩,⟨(R Z2053 u56 56),(R Z7454 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6772 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7714 u44 44),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3531⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5316 u90 90) u91 91) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6898,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2647,Z3821⟩,⟨⟨(R Z780 u12 12),(R Z5521 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1830,Z7164,Z1830,Z1830⟩,(R u127 Z2865 127),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4945 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z7513,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z6806 u68 68),Z1358,Z1358⟩,⟨(R u127 Z2435 127),(R Z7768 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3609⟩,⟨⟨Z625,(R (R Z5366 u90 90) u102 102),Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z6934 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2666,Z3864⟩,⟨⟨(R u65 Z856 65),(R Z5587 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u68 68),Z7270,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u121 Z2961 121),(R Z4379 u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5007 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1127,(R (R (R Z5860 u56 56) u114 114) u120 120),Z1127,Z1127⟩,⟨(R Z2188 u110 110),(R Z7584 u44 44),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3413⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1484,(R Z6837 u68 68),Z1484,Z1484⟩,(R (R Z2504 u80 80) u110 110),Z3651⟩,⟨⟨Z657,(R (R (R Z5412 u56 56) u90 90) u120 120),Z657,Z657⟩,⟨Z1735,(R Z6994 u28 28),Z1735,Z1735⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4079 u102 102)⟩,⟨⟨Z938,(R (R Z5644 u56 56) u120 120),Z938,Z938⟩,⟨Z1923,Z7326,Z1923,Z1923⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4524 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z992 u28 28),(R (R Z5711 u102 102) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2012 71),(R Z7409 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3256 127)⟩,⟨⟨Z287,(R Z5069 u84 84),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z6739 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R Z7663 u44 44),Z2332,Z2332⟩,Z3501⟩,⟨⟨Z459,(R Z5278 u107 107),Z459,Z459⟩,⟨(R Z1578 u63 63),(R Z6886 u80 80),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2620,Z3763⟩,⟨⟨(R u7 Z722 7),(R (R Z5474 u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u107 107),Z7090,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2770 u125 125),(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4911 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,(R (R Z5741 u102 102) u114 114),Z1074,Z1074⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7469 u80 80),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3321⟩,⟨⟨(R u71 Z318 71),(R (R Z5121 u84 84) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7725,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3550⟩,⟨⟨(R u76 Z575 76),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1637,Z6911,Z1637,Z1637⟩,Z2652,Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5533 u102 102) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u44 44),Z7203,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2874 u120 120),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4956 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R Z5824 u114 114),Z1109,Z1109⟩,⟨(R u121 Z2128 121),(R Z7526 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨(R u7 Z335 7),(R Z5153 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z6810 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u107 107),Z7798,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3614⟩,⟨⟨Z632,(R Z5375 u90 90),Z632,Z632⟩,⟨(R u65 Z1700 65),Z6947,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2674,Z3881⟩,⟨⟨Z875,(R (R Z5599 u102 102) u107 107),Z875,Z875⟩,⟨Z1871,(R Z7283 u44 44),Z1871,Z1871⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5016,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),Z6030,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2210 u44 44),(R Z7590 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3425⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u125 125),(R (R (R Z6844 u28 28) u44 44) u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u57 Z2512 57),Z3665⟩,⟨⟨Z683,(R (R (R Z5428 u56 56) u91 91) u120 120),Z683,Z683⟩,⟨(R Z1760 u102 102),Z7017,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2719,Z4095⟩,⟨⟨Z956,(R Z5659 u102 102),Z956,Z956⟩,⟨(R u46 Z1935 46),Z7336,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3104,(R (R (R Z4544 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5715 u102 102),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z7416 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1187,(R (R Z6744 u44 44) u68 68),Z1187,Z1187⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7674 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3512⟩,⟨⟨(R u76 Z479 76),(R (R Z5289 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u127 Z1583 127),Z6890,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2635,Z3780⟩,⟨⟨(R u71 Z745 71),(R Z5484 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R Z7132 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2825,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5764,Z1079,Z1079⟩,⟨(R Z2081 u120 120),Z7490,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3325⟩,⟨⟨(R u71 Z322 71),(R (R Z5132 u84 84) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z6793 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,(R Z7745 u28 28),Z2402,Z2402⟩,Z3568⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R Z5346 u90 90) u114 114),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R Z1656 u80 80),Z6921,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2658,Z3839⟩,⟨⟨(R u65 Z840 65),(R Z5537 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1847,Z7220,Z1847,Z1847⟩,(R u57 Z2947 57),(R (R Z4327 u91 91) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4968 u102 102),Z88,Z88⟩,⟨Z1115,(R (R Z5835 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u46 Z2154 46),Z7547,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3378⟩,⟨⟨(R u7 Z339 7),(R (R Z5166 u84 84) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R (R Z6814 u44 44) u68 68),Z1447,Z1447⟩,⟨(R (R Z2479 u44 44) u64 64),Z7810,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3620⟩,⟨⟨Z646,(R Z5390 u90 90),Z646,Z646⟩,⟨Z1712,(R Z6961 u28 28),Z1712,Z1712⟩,Z2681,Z3947⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5603 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R Z7300 u80 80),Z1897,Z1897⟩,(R u57 Z3021 57),Z4475⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5032,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z6442,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2282,(R Z7594 u28 28),Z2282,Z2282⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),(R Z6856 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2548 121),Z3690⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5447 u91 91),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1764 u102 102) u114 114),Z7024,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5670,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),Z7342,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3119,(R (R Z4578 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R Z5693 u114 114),Z976,Z976⟩,⟨(R u7 Z1992 7),Z7378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5039 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z6719 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2287 76),(R Z7614 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3469⟩,⟨⟨(R u65 Z427 65),(R (R Z5255 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R Z6865 u44 44) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2581 u54 54) u58 58),Z3718⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5458 u91 91) u102 102) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z7056,Z1788,Z1788⟩,Z2757,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4712 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,(R (R (R Z5729 u56 56) u102 102) u120 120),Z1056,Z1056⟩,⟨Z2030,(R Z7439 u80 80),Z2030,Z2030⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z308 7),(R (R Z5092 u84 84) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,(R Z6759 u68 68),Z1210,Z1210⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7705,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3524⟩,⟨⟨Z506,(R Z5301 u114 114),Z506,Z506⟩,⟨(R Z1600 u91 91),Z6895,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2644,Z3803⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1824,Z7155,Z1824,Z1824⟩,(R (R Z2850 u56 56) u63 63),Z4227⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4939 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5775 u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),Z7499,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨(R u71 Z328 71),(R (R Z5141 u84 84) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6801 u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R (R Z7759 u28 28) u44 44),Z2429,Z2429⟩,Z3591⟩,⟨⟨Z609,(R (R (R Z5360 u56 56) u90 90) u120 120),Z609,Z609⟩,⟨(R u1 Z1668 1),Z6930,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2663,Z3861⟩,⟨⟨(R u65 Z851 65),(R (R Z5569 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R Z7250 u28 28),Z1856,Z1856⟩,(R u121 Z2955 121),(R (R (R Z4358 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4988 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5850 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z2183 u110 110),(R Z7568 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386⟩,⟨⟨(R u7 Z344 7),(R (R Z5179 u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1474,(R (R Z6825 u44 44) u68 68),Z1474,Z1474⟩,⟨(R Z2501 u110 110),(R Z7843 u44 44),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3645⟩,⟨⟨Z653,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z653,Z653⟩,⟨Z1726,Z6977,Z1726,Z1726⟩,Z2700,Z4068⟩,⟨⟨Z917,Z5633,Z917,Z917⟩,⟨(R Z1920 u102 102),Z7318,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z3046 121),(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4654,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z983,(R (R Z5705 u56 56) u120 120),Z983,Z983⟩,⟨(R u7 Z1997 7),(R Z7399 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z3246 127)⟩,⟨⟨Z269,(R Z5060 u84 84),Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z6731 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2300 46),(R Z7628 u44 44),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3475⟩,⟨⟨Z436,(R (R (R Z5265 u56 56) u102 102) u120 120),Z436,Z436⟩,⟨Z1555,(R (R Z6879 u44 44) u68 68),Z1555,Z1555⟩,(R (R Z2586 u54 54) u58 58),Z3753⟩,⟨⟨(R u7 Z716 7),(R (R Z5467 u91 91) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R Z7070 u80 80),Z1794,Z1794⟩,(R Z2766 u125 125),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4904 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1070,Z1070⟩,⟨(R Z2055 u56 56),(R Z7456 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3317⟩,⟨⟨(R u7 Z315 7),(R (R Z5109 u84 84) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6779 u68 68) u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7718,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3545⟩,⟨⟨(R Z518 u12 12),(R (R Z5317 u90 90) u91 91),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6899,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2648,Z3823⟩,⟨⟨Z782,Z5525,Z782,Z782⟩,⟨Z1831,Z7165,Z1831,Z1831⟩,(R u127 Z2866 127),(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4947 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z7517,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u71 Z332 71),(R (R Z5146 u84 84) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z6807 u68 68),Z1361,Z1361⟩,⟨(R u127 Z2437 127),Z7769,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3610⟩,⟨⟨Z628,(R (R (R Z5367 u90 90) u102 102) u114 114),Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z6937 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,Z3866⟩,⟨⟨Z859,Z5588,Z859,Z859⟩,⟨(R Z1867 u68 68),Z7273,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u121 Z2962 121),Z4383⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5008 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R Z5866 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2204,Z7586,Z2204,Z2204⟩,Z3415⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1485,(R (R Z6840 u28 28) u68 68),Z1485,Z1485⟩,(R (R Z2506 u80 80) u110 110),Z3656⟩,⟨⟨Z663,(R (R (R Z5415 u56 56) u90 90) u120 120),Z663,Z663⟩,⟨Z1740,(R Z6999 u28 28),Z1740,Z1740⟩,(R (R Z2716 u84 84) u114 114),(R Z4080 u102 102)⟩,⟨⟨Z940,(R (R Z5647 u56 56) u120 120),Z940,Z940⟩,⟨Z1925,Z7332,Z1925,Z1925⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4527 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4676 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z996 u28 28),(R Z5712 u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2013 71),(R Z7411 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z3257 127)⟩,⟨⟨Z290,(R (R (R Z5070 u56 56) u84 84) u120 120),Z290,Z290⟩,⟨(R u71 Z1174 71),(R Z6740 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,Z7668,Z2334,Z2334⟩,Z3503⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1579 u63 63),Z6887,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2623,Z3775⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,(R Z7097 u28 28),Z1814,Z1814⟩,(R Z2771 u125 125),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4914 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1075,Z1075⟩,⟨(R Z2078 u102 102),(R (R Z7470 u44 44) u80 80),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3322⟩,⟨⟨(R u71 Z319 71),(R (R Z5127 u84 84) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z6786 u68 68) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7726,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3563⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1643,Z6918,Z1643,Z1643⟩,Z2655,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5534 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1843 u44 44),Z7204,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u57 Z2939 57),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4957 u91 91) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1112,Z1112⟩,⟨(R Z2131 u107 107),(R Z7529 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3373⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1367,(R Z6811 u68 68),Z1367,Z1367⟩,⟨Z2454,(R Z7799 u44 44),Z2454,Z2454⟩,Z3615⟩,⟨⟨Z635,(R Z5377 u90 90),Z635,Z635⟩,⟨(R u65 Z1701 65),Z6950,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2675,(R Z3903 u84 84)⟩,⟨⟨Z877,(R Z5600 u102 102),Z877,Z877⟩,⟨Z1879,(R Z7294 u80 80),Z1879,Z1879⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,Z5017,Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z6322 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2279,(R Z7591 u28 28),Z2279,Z2279⟩,Z3427⟩,⟨⟨(R u1 Z395 1),(R Z5206 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1496 u125 125),(R (R Z6845 u28 28) u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2518 57),Z3668⟩,⟨⟨Z684,(R (R (R Z5440 u56 56) u91 91) u120 120),Z684,Z684⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z7018 u44 44),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z2735,Z4104⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5660 u56 56) u102 102) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,Z7337,Z1937,Z1937⟩,Z3106,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4698 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5723 u102 102) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z7418 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z297 u102 102),(R (R Z5081 u84 84) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1193,(R Z6745 u68 68),Z1193,Z1193⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7692 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩,⟨⟨(R u76 Z481 76),Z5294,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u127 Z1588 127),(R Z6891 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2637,Z3784⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,Z7145,Z1818,Z1818⟩,Z2838,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4919 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5765 u56 56) u120 120),Z1082,Z1082⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7491 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3326⟩,⟨⟨(R u71 Z324 71),(R Z5134 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z6795 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2408,(R Z7749 u28 28),Z2408,Z2408⟩,Z3572⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R Z1658 u80 80),(R Z6922 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2659,Z3854⟩,⟨⟨(R u65 Z843 65),(R Z5538 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,Z7225,Z1849,Z1849⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4971,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R (R Z5840 u56 56) u114 114) u120 120),Z1118,Z1118⟩,⟨Z2164,(R Z7548 u44 44),Z2164,Z2164⟩,Z3380⟩,⟨⟨(R u7 Z340 7),(R Z5168 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R Z6815 u68 68),Z1461,Z1461⟩,⟨Z2485,(R Z7813 u44 44),Z2485,Z2485⟩,Z3633⟩,⟨⟨Z647,(R (R (R Z5394 u56 56) u90 90) u120 120),Z647,Z647⟩,⟨Z1713,Z6965,Z1713,Z1713⟩,Z2682,Z3967⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5605 u56 56) u102 102) u120 120),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1908,(R Z7301 u80 80),Z1908,Z1908⟩,(R u57 Z3022 57),Z4483⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5033 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6562 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2283 76),(R Z7595 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3445⟩,⟨⟨(R u65 Z418 65),Z5231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z6858 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2550 121),Z3691⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5451 u56 56) u91 91) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1765,Z7026,Z1765,Z1765⟩,Z2748,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1984 7),Z7347,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3120,(R (R Z4579 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4639 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R (R (R Z5695 u56 56) u114 114) u120 120),Z977,Z977⟩,⟨(R u7 Z1993 7),(R Z7384 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z247,(R Z5043 u114 114),Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z6724 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2288 76),Z7616,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3470⟩,⟨⟨(R u65 Z428 65),(R Z5260 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1547 u90 90),(R Z6867 u68 68),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R (R Z2582 u54 54) u58 58),Z3722⟩,⟨⟨(R u7 Z710 7),(R (R Z5459 u91 91) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z7059,Z1790,Z1790⟩,Z2758,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4722 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,(R Z5730 u102 102),Z1058,Z1058⟩,⟨Z2041,(R (R Z7446 u28 28) u80 80),Z2041,Z2041⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R (R Z6760 u44 44) u68 68),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7708 u44 44),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3528⟩,⟨⟨Z509,(R (R Z5307 u56 56) u120 120),Z509,Z509⟩,⟨Z1606,Z6896,Z1606,Z1606⟩,Z2645,Z3805⟩,⟨⟨Z774,(R (R (R Z5500 u56 56) u91 91) u120 120),Z774,Z774⟩,⟨Z1825,Z7158,Z1825,Z1825⟩,(R Z2851 u63 63),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4941 u90 90) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5776 u56 56) u114 114) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z7503,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6802 u44 44) u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),(R Z7761 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3593⟩,⟨⟨Z620,(R (R Z5363 u90 90) u102 102),Z620,Z620⟩,⟨(R u1 Z1672 1),Z6931,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2664,Z3862⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z7255 u28 28),Z1858,Z1858⟩,(R u121 Z2956 121),(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4999 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R (R (R Z5854 u56 56) u114 114) u120 120),Z1125,Z1125⟩,⟨(R Z2185 u110 110),(R Z7578 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1475,(R (R Z6829 u28 28) u68 68),Z1475,Z1475⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7844 u44 44),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3647⟩,⟨⟨Z654,(R (R Z5406 u90 90) u114 114),Z654,Z654⟩,⟨Z1729,Z6981,Z1729,Z1729⟩,(R (R Z2713 u114 114) u120 120),Z4072⟩,⟨⟨Z919,(R (R Z5635 u56 56) u120 120),Z919,Z919⟩,⟨(R Z1921 u102 102),Z7320,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4515 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4662 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,(R Z5709 u102 102),Z986,Z986⟩,⟨(R u71 Z2007 71),(R Z7400 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3254 127)⟩,⟨⟨Z270,(R Z5061 u84 84),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z6733 u68 68) u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2302 46),Z7636,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3498⟩,⟨⟨Z440,Z5273,Z440,Z440⟩,⟨Z1558,Z6884,Z1558,Z1558⟩,Z2613,Z3756⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z7073 u80 80),Z1797,Z1797⟩,(R Z2767 u125 125),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4905 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R Z5736 u102 102),Z1072,Z1072⟩,⟨Z2061,(R Z7461 u80 80),Z2061,Z2061⟩,Z3318⟩,⟨⟨(R u7 Z316 7),(R Z5111 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z6780 u68 68) u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7723 u44 44),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3546⟩,⟨⟨Z519,(R (R (R Z5318 u90 90) u91 91) u107 107),Z519,Z519⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6900,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2649,Z3824⟩,⟨⟨(R Z783 u12 12),(R (R Z5529 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1834,(R Z7173 u80 80),Z1834,Z1834⟩,(R u127 Z2868 127),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5820 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z7518 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u71 Z333 71),(R Z5149 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R Z6808 u28 28) u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 Z2441 127),Z7777,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3611⟩,⟨⟨Z629,(R (R Z5368 u90 90) u102 102),Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z6939 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2669,Z3868⟩,⟨⟨Z864,Z5591,Z864,Z864⟩,⟨(R Z1869 u68 68),(R Z7274 u44 44),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u121 Z2963 121),Z4384⟩⟩,⟨⟨⟨Z164,(R (R (R Z5009 u56 56) u102 102) u120 120),Z164,Z164⟩,⟨Z1129,(R Z5958 u68 68),Z1129,Z1129⟩,⟨Z2207,(R Z7588 u28 28),Z2207,Z2207⟩,Z3417⟩,⟨⟨Z387,(R (R (R Z5190 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨Z1487,(R (R Z6841 u28 28) u68 68),Z1487,Z1487⟩,Z2507,Z3661⟩,⟨⟨(R u46 Z665 46),(R (R Z5420 u91 91) u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1753,(R Z7012 u44 44),Z1753,Z1753⟩,(R (R Z2717 u84 84) u120 120),Z4084⟩,⟨⟨Z942,(R (R Z5650 u56 56) u120 120),Z942,Z942⟩,⟨Z1928,Z7334,Z1928,Z1928⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z4542 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5713 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z7412 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z294,(R Z5071 u84 84),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z6741 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,(R Z7669 u44 44),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u76 Z470 76),Z5285,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1581,Z6888,Z1581,Z1581⟩,Z2632,Z3776⟩,⟨⟨(R u7 Z725 7),(R (R Z5476 u91 91) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1815 u107 107),Z7102,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z2807 126),(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4915 u84 84) u114 114),Z35,Z35⟩,⟨Z1076,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1076,Z1076⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z7479 u44 44) u80 80),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3323⟩,⟨⟨(R u71 Z320 71),(R Z5128 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z6789 u44 44) u68 68) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2370 46),(R Z7741 u28 28),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3564⟩,⟨⟨(R u76 Z582 76),(R (R Z5341 u90 90) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1650,Z6919,Z1650,Z1650⟩,Z2656,Z3835⟩,⟨⟨(R u1 Z823 1),(R Z5535 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z7210,Z1845,Z1845⟩,(R u57 Z2941 57),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4958 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R (R Z5829 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2136,(R Z7542 u44 44),Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R Z6812 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2463,Z7801,Z2463,Z2463⟩,Z3616⟩,⟨⟨Z641,(R (R (R Z5379 u56 56) u90 90) u120 120),Z641,Z641⟩,⟨(R u65 Z1703 65),Z6957,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2676,(R Z3931 u102 102)⟩,⟨⟨Z879,(R Z5601 u102 102),Z879,Z879⟩,⟨Z1893,(R Z7295 u80 80),Z1893,Z1893⟩,Z3018,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5030 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,(R Z7592 u28 28),Z2280,Z2280⟩,Z3428⟩,⟨⟨(R u1 Z396 1),(R (R Z5213 u91 91) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1497 u125 125),(R (R Z6846 u28 28) u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2544 121),Z3670⟩,⟨⟨Z695,(R (R Z5443 u91 91) u102 102),Z695,Z695⟩,⟨(R Z1762 u114 114),Z7020,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R Z966 u84 84),(R Z5661 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 Z1942 46),Z7338,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3117,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4699 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5725 u102 102),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z7427 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1203,(R Z6751 u68 68),Z1203,Z1203⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7693 u28 28) u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z484,(R (R Z5295 u56 56) u120 120),Z484,Z484⟩,⟨(R u127 Z1589 127),Z6892,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2640,Z3789⟩,⟨⟨(R u71 Z748 71),(R Z5489 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z7147,Z1819,Z1819⟩,(R (R Z2847 u56 56) u63 63),(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4926 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5766,Z1088,Z1088⟩,⟨Z2083,Z7492,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z6796 u28 28) u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2412,(R (R Z7750 u28 28) u44 44),Z2412,Z2412⟩,Z3574⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5352 u90 90) u102 102),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1659,Z6923,Z1659,Z1659⟩,Z2660,Z3858⟩,⟨⟨(R u65 Z845 65),Z5547,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1850,Z7241,Z1850,Z1850⟩,(R u121 Z2949 121),(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4980 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R (R Z5844 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2166,(R Z7557 u44 44),Z2166,Z2166⟩,Z3382⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6816 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2486,(R Z7823 u44 44),Z2486,Z2486⟩,Z3635⟩,⟨⟨Z649,(R (R Z5397 u90 90) u114 114),Z649,Z649⟩,⟨Z1714,Z6974,Z1714,Z1714⟩,Z2686,(R Z4052 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5611 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1911,Z7308,Z1911,Z1911⟩,(R u57 Z3033 57),(R Z4491 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5034,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z6622,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2284 76),(R Z7596 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R Z5241 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R (R Z6859 u44 44) u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2551 121),Z3692⟩,⟨⟨(R Z703 u110 110),(R (R Z5454 u91 91) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1770,Z7037,Z1770,Z1770⟩,Z2749,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨Z971,(R (R Z5684 u56 56) u120 120),Z971,Z971⟩,⟨(R u7 Z1986 7),(R Z7356 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3123,(R (R Z4580 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24947 ok24947)
