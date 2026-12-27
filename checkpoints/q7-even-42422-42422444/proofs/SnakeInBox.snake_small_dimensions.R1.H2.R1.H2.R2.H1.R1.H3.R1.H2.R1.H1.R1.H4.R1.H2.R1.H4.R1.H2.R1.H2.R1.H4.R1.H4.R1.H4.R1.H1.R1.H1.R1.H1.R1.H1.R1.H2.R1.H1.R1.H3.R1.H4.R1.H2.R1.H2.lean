import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s27293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119852807929867) (lf 57349) (lf 57349)) (node (lf 801734203301724323) (lf 981879282807144492) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1531287650685304900) (lf 6493929530858903093260) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3490077)) (node (node (lf 112711552966797) (lf 1035911484024504344) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 119852807929908) (lf 11879702695) (lf 11879702695)) (node (lf 193520556818464) (lf 6493929535256949604372) (lf 193520556818464) (lf 193520556818464)) (lf 3244369)) (node (node (lf 85772108734610) (lf 864776895194464284) (lf 85772108734610) (lf 85772108734610)) (node (lf 11585104749883086422042) (lf 9150503900445091135552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16040911055) (lf 7231844337501482516506) (lf 16040911055) (lf 16040911055)) (lf 3539327)) (node (node (lf 2214846487) (lf 918839882200645672) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 136347495612500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007675) (lf 909828290939273254) (lf 1007675) (lf 1007675)) (lf 112155286732811))) (node (node (node (lf 1335443) (lf 1144040757645852683) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 1035922479141011500) (lf 11745419427) (lf 11745419427)) (node (lf 52232909905995) (lf 6493974566855176880140) (lf 52232909905995) (lf 52232909905995)) (lf 3522857)) (node (node (lf 1433745) (lf 9150503878454858579992) (lf 1433745) (lf 1433745)) (node (lf 4362477609) (lf 105558888153146) (lf 4362477609) (lf 4362477609)) (node (lf 1605796) (lf 828752501322055700) (lf 1605796) (lf 1605796)) (lf 3490139)) (node (node (lf 14563877015) (lf 9371864809538799108124) (lf 14563877015) (lf 14563877015)) (node (lf 140200686117039) (lf 112155823800392) (lf 140200686117039) (lf 140200686117039)) (node (lf 1007735) (lf 7453277323980437848090) (lf 1007735) (lf 1007735)) (lf 85765396856843)) (node (node (lf 14966579351) (lf 1117004865827602472) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1117015860944044118) (lf 120410282221763) (lf 120410282221763)) (node (lf 1153061708850118878) (lf 909828291610361904) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 112159514787898))) (node (node (node (lf 13221601413) (lf 83568521183256) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 136347495383092) (lf 24741897609229) (lf 24741897609229)) (node (lf 999919527894007962) (lf 8781415867995595816972) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803)) (node (node (lf 10805715085) (lf 1035913683047612444) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 1008918473160097850) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 128108608413863) (lf 972885281584218132) (lf 128108608413863) (lf 128108608413863)) (lf 3285391)) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171361) (lf 136347495612488) (lf 106115557171361) (lf 106115557171361)) (node (lf 958517) (lf 972874287273082912) (lf 958517) (lf 958517)) (lf 3489988619)) (node (node (lf 123705863954589) (lf 1035951066443415592) (lf 123705863954589) (lf 123705863954589)) (node (lf 990904631520952460) (lf 909808496441638932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163)) (lf 981890277923356683))) (node (node (node (lf 614411) (lf 83567715975192) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 126450682888244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 105785658228184424664121374) (lf 7305766414088694906892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 14161207443) (lf 918820090991247388) (lf 14161207443) (lf 14161207443)) (node (lf 16577454231) (lf 1035951066443415610) (lf 16577454231) (lf 16577454231)) (node (lf 7047028777) (lf 972874286601994262) (lf 7047028777) (lf 7047028777)) (lf 3506553)) (node (node (lf 88521223397517) (lf 112155286732840) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1144026463994544204) (lf 13624729795) (lf 13624729795)) (node (lf 1693419988264583272) (lf 8781541979780278698016) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 918828887084204043)) (node (node (lf 8265006124671624773776) (lf 94562832302124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (node (lf 3326223) (lf 8781650087062056714310) (lf 3326223) (lf 3326223)) (lf 136348770959432)))) (node (node (node (node (lf 286731) (lf 139646433148939) (lf 286731) (lf 286731)) (node (lf 29139809902597) (lf 1144008871808401452) (lf 29139809902597) (lf 29139809902597)) (node (lf 47834326425623) (lf 8781325796003048243212) (lf 47834326425623) (lf 47834326425623)) (lf 3244321)) (node (node (lf 7527046286980976582794) (lf 864774696976515096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 139646433148980) (lf 12819226795) (lf 12819226795)) (node (lf 1153045214564942040) (lf 7231817312605183361044) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391829)) (node (node (lf 1237015) (lf 8265006121918684200988) (lf 1237015) (lf 1237015)) (node (lf 105565801250972) (lf 1008911876090396736) (lf 105565801250972) (lf 105565801250972)) (node (lf 140203773452495) (lf 7453223280784909303834) (lf 140203773452495) (lf 140203773452495)) (lf 83572212269080)) (node (node (lf 4228112411) (lf 1008911876090232872) (lf 4228112411) (lf 4228112411)) (node (lf 15436726471) (lf 1144034160575987796) (lf 15436726471) (lf 15436726471)) (node (lf 2105533) (lf 1071957877524906022) (lf 2105533) (lf 2105533)) (lf 123154631229492))) (node (node (node (lf 1089541) (lf 702645108243398680) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 9371927868729675431980) (lf 26940786663461) (lf 26940786663461)) (node (lf 12765696389844702937114) (lf 7305631306099873546252) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3309867)) (node (node (lf 1695883) (lf 1116976278525345816) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1144019866924613690) (lf 106114751766673) (lf 106114751766673)) (node (lf 61029942616103) (lf 7231916391796985692180) (lf 61029942616103) (lf 61029942616103)) (lf 3277151)) (node (node (lf 14563942553) (lf 1035913683047972892) (lf 14563942553) (lf 14563942553)) (node (lf 1144019871287591070) (lf 1035940071326974024) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1007715) (lf 7453340374375221149722) (lf 1007715) (lf 1007715)) (lf 864776894657298443)) (node (node (lf 53328528793625) (lf 126450682986536) (lf 53328528793625) (lf 53328528793625)) (node (lf 14698504387) (lf 1144050653250650198) (lf 14698504387) (lf 14698504387)) (node (lf 1148553160883421374) (lf 7231979457584931782704) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 119852807700491))) (node (node (node (lf 188423) (lf 1035911484024356888) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 105558753935412) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101305037) (lf 7305703363693911605260) (lf 15101305037) (lf 15101305037)) (lf 3522875)) (node (node (lf 11879587985) (lf 774704901707366428) (lf 11879587985) (lf 11879587985)) (node (lf 12819308723) (lf 119852807913530) (lf 12819308723) (lf 12819308723)) (node (lf 1108016365787996326) (lf 8560199058696801173524) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457393)) (node (node (lf 981871590655615114) (lf 94561490010152) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445602264933595545776) (lf 1117012562409111624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479)) (lf 4832165899)) (node (node (lf 106113677893785) (lf 1144040757645852712) (lf 106113677893785) (lf 106113677893785)) (node (lf 647239) (lf 909811794976522266) (lf 647239) (lf 647239)) (node (lf 3514795) (lf 999910180299456586) (lf 3514795) (lf 3514795)) (lf 1144019866924613643))) (node (node (node (lf 1663115) (lf 981868287690702872) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 112155958018100) (lf 1433647) (lf 1433647)) (node (lf 140202833862863) (lf 8191237151226128269324) (lf 140202833862863) (lf 140202833862863)) (lf 3162439)) (node (node (lf 1220629) (lf 1035913683047710748) (lf 1220629) (lf 1220629)) (node (lf 1107986675349635222) (lf 1144050653250650170) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16040681643) (lf 1044936278686892054) (lf 16040681643) (lf 16040681643)) (lf 3375485)) (node (node (lf 103914386186381) (lf 123151745187880) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1144026463994560588) (lf 1613893) (lf 1613893)) (node (lf 141303956299993) (lf 828753601907441700) (lf 141303956299993) (lf 141303956299993)) (lf 981879282806915083)) (node (node (lf 2617548835) (lf 981879282807029804) (lf 2617548835) (lf 2617548835)) (node (lf 630857) (lf 6272559594774731063308) (lf 630857) (lf 630857)) (lf 3227927) (lf 1008918473160097803)))) (node (node (node (node (lf 548899) (lf 1117012563684425818) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 9150503889449974857772) (lf 94569074278532) (lf 94569074278532)) (node (lf 12618104422856248672278) (lf 7010456379322219577356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211559)) (node (node (lf 90119) (lf 83568655663128) (lf 90119) (lf 90119)) (node (lf 16040583343) (lf 1035951066443415604) (lf 16040583343) (lf 16040583343)) (node (lf 1153045214564909216) (lf 6125039689778361270292) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3539285)) (node (node (lf 10268893331) (lf 85767678918684) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 981890277923536960) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449976881) (lf 6494019610548032061466) (lf 7449976881) (lf 7449976881)) (lf 864774695634010123)) (node (node (lf 10805829787) (lf 5637734440) (lf 10805829787) (lf 10805829787)) (node (lf 7047028805) (lf 1117019159478976596) (lf 7047028805) (lf 7047028805)) (node (lf 69826438225983) (lf 8781650069469870669862) (lf 69826438225983) (lf 69826438225983)) (lf 136348770959412))) (node (node (node (lf 2483200005) (lf 8486204919017992585240) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 105557411708980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 122610245066955) (lf 8781370831999322030092) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 927837191354318986) (lf 9150593950447406153752) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105564995960976) (lf 119852807815226) (lf 105564995960976) (lf 105564995960976)) (node (lf 65427854647335) (lf 855785094202769428) (lf 65427854647335) (lf 65427854647335)) (lf 3440993)) (node (node (lf 50031738724379) (lf 1008892084881113116) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 119852807913544) (lf 175926223028256) (lf 175926223028256)) (node (lf 679987) (lf 8560199061995336056858) (lf 679987) (lf 679987)) (lf 85771235803164)) (node (node (lf 53330676293661) (lf 123151745466408) (lf 53330676293661) (lf 53330676293661)) (node (lf 5167996941) (lf 9150621008329054142554) (lf 5167996941) (lf 5167996941)) (node (lf 17249018081) (lf 972886382974910512) (lf 17249018081) (lf 17249018081)) (lf 136348770959418))) (node (node (node (lf 10201727108) (lf 774702702684110872) (lf 10201727108) (lf 10201727108)) (node (lf 11068532859376786243596) (lf 1035933474257109044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332690034775) (lf 8560081960708442816524) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)) (node (node (lf 1812127763) (lf 774704903586414620) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 139646433132602) (lf 12416508055) (lf 12416508055)) (node (lf 1908841) (lf 6272586621870053474326) (lf 1908841) (lf 1908841)) (lf 3391859)) (node (node (lf 18143888236565) (lf 94563637493800) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 1144037459110920264) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114800375) (lf 7231979448788838760480) (lf 17114800375) (lf 17114800375)) (lf 126450682626059)) (node (node (lf 123708011454621) (lf 94562832252972) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989323) (lf 891809491497566256) (lf 6375989323) (lf 6375989323)) (node (lf 3244301) (lf 130856380727406) (lf 3244301) (lf 3244301)) (lf 5771952135))) (node (node (node (lf 81000833945388945089052676) (lf 1143997876691959832) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1117004865827602484) (lf 7449485359) (lf 7449485359)) (node (lf 1144037465621479630) (lf 8191246158425383026700) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342663)) (node (node (lf 46731190542357) (lf 85766739279900) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 981890277923422272) (lf 16711688377) (lf 16711688377)) (node (lf 893005) (lf 8781541974282720559126) (lf 893005) (lf 893005)) (lf 3473789)) (node (node (lf 6936696433977169445004) (lf 4832313384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13758931139) (lf 8486511192379956658252) (lf 13758931139) (lf 13758931139)) (node (lf 141303956054201) (lf 891813892295540772) (lf 141303956054201) (lf 141303956054201)) (lf 1116987273641295883)) (node (node (lf 6644097059) (lf 864785691287486508) (lf 6644097059) (lf 6644097059)) (node (lf 12396644405983100600336) (lf 7231790286609372577804) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3162395) (lf 1144026463994478603)))) (node (node (node (node (lf 1335429) (lf 1117015862219309152) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 1035922479140995116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15034163352) (lf 972862191302819852) (lf 15034163352) (lf 15034163352)) (lf 3375401)) (node (node (lf 647215) (lf 1116976278525247512) (lf 647215) (lf 647215)) (node (lf 4362477615) (lf 1144040757645852724) (lf 4362477615) (lf 4362477615)) (node (lf 1594330349826490402) (lf 7305631310497920057364) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3490135)) (node (node (lf 18143619768341) (lf 1116978477548503068) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070832476190) (lf 9150566950839874437184) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 892977) (lf 7305676349792728727578) (lf 892977) (lf 892977)) (lf 1143997876691730443)) (node (node (lf 10671579287) (lf 136347495497768) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500821782538) (lf 1035947767908483158) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 14093884496544365527102) (lf 118759605223466) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 4832313355))) (node (node (node (lf 1351813) (lf 83566776352792) (lf 1351813) (lf 1351813)) (node (lf 783720904639398026) (lf 5771837492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 999920078253867210) (lf 7010528436916257636364) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473717)) (node (node (lf 139277) (lf 85765799608348) (lf 139277) (lf 139277)) (node (lf 3557187619) (lf 139646433034298) (lf 3557187619) (lf 3557187619)) (node (lf 135805726957799) (lf 999900282278887444) (lf 135805726957799) (lf 135805726957799)) (lf 3309923)) (node (node (lf 85232590831888008332066826) (lf 8265123215508996046876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 139646433132616) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691)) (lf 1008892087766876188)) (node (node (lf 87046201075363972919820304) (lf 1008926169741606952) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713566560397) (lf 666609718516678668) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162371) (lf 909834889216999492) (lf 3162371) (lf 3162371)) (lf 918839882200645643))) (node (node (node (lf 1138699) (lf 8043555118842196099096) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 5637734452) (lf 103915460059277) (lf 103915460059277)) (node (lf 69825364451407) (lf 891813890684928012) (lf 69825364451407) (lf 69825364451407)) (lf 3440961)) (node (node (lf 12013707411) (lf 9371720694350722990108) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 136347495612474) (lf 12819259543) (lf 12819259543)) (node (lf 66527500754985) (lf 972868789043773462) (lf 66527500754985) (lf 66527500754985)) (lf 3408249)) (node (node (lf 10477894764999764770828) (lf 1144008871808172072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 981896874993287244) (lf 5033746499) (lf 5033746499)) (node (lf 2089207) (lf 8191237162221244547104) (lf 2089207) (lf 2089207)) (lf 94561490010123)) (node (node (lf 123708011454609) (lf 981879282806980652) (lf 123708011454609) (lf 123708011454609)) (node (lf 14966972619) (lf 14497022075) (lf 14966972619) (lf 14966972619)) (node (lf 3211535) (lf 8781541999571487998020) (lf 3211535) (lf 3211535)) (lf 123151745351691))) (node (node (node (lf 112710479126669) (lf 83568521330712) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 123151745450036) (lf 4228243495) (lf 4228243495)) (node (lf 1144037465621381278) (lf 1044953870201847820) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342667)) (node (node (lf 83418980732527781374738436) (lf 981870486714007580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 1144019866924679232) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523735143) (lf 6125039693076896153626) (lf 8523735143) (lf 8523735143)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 123151745237032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687899719) (lf 9372062994310682837068) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153058410315055288) (lf 828759099599880230) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 105557411659787)) (node (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 8191020978444014092300) (lf 6107619411) (lf 6107619411)) (lf 3293467) (lf 123154631229524))))) (node (node (node (node (node (lf 90117) (lf 123151745466379) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1008900880974020652) (lf 1351717) (lf 1351717)) (node (lf 1531287650685304852) (lf 7010438364923710062604) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 1116976278525132824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 123151745466420) (lf 12819243183) (lf 12819243183)) (node (lf 123710025212121) (lf 6125012668180596998164) (lf 123710025212121) (lf 123710025212121)) (lf 3260753)) (node (node (lf 83572884127876) (lf 864776895999770652) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953559213) (lf 9371864829330008408128) (lf 12953559213) (lf 12953559213)) (node (lf 16040911023) (lf 7305631313796454940698) (lf 16040911023) (lf 16040911023)) (lf 702645106632753163)) (node (node (lf 4228128799) (lf 105558753935400) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 139646433149012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007725) (lf 118759605190694) (lf 1007725) (lf 1007725)) (lf 5637570571))) (node (node (node (lf 1597587) (lf 1144050653250650119) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1116987273641639980) (lf 15503515811) (lf 15503515811)) (node (lf 52232909840411) (lf 828750301761896460) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 1695889) (lf 981868287690965016) (lf 1695889) (lf 1695889)) (node (lf 3288670225) (lf 981890277923356730) (lf 3288670225) (lf 3288670225)) (node (lf 15570862244) (lf 828753600833699860) (lf 15570862244) (lf 15570862244)) (lf 3539291)) (node (node (lf 12416393365) (lf 85767679016988) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117023) (lf 112155958018120) (lf 140200686117023) (lf 140200686117023)) (node (lf 974947) (lf 8191147086930162090010) (lf 974947) (lf 974947)) (lf 85765799510023)) (node (node (lf 14966841503) (lf 1144026463994478632) (lf 14966841503) (lf 14966841503)) (node (lf 13758980291) (lf 1144037459110920278) (lf 13758980291) (lf 13758980291)) (node (lf 1153061708850118846) (lf 118759605272624) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 5637619723))) (node (node (node (lf 11074183301) (lf 83568655400984) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 139646432919604) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101305051) (lf 828759097855049740) (lf 15101305051) (lf 15101305051)) (lf 3440955)) (node (node (lf 11879456909) (lf 1116978477548240924) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1117004865827602490) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135805726941351) (lf 8781532965983954173972) (lf 135805726941351) (lf 135805726941351)) (lf 3375473)) (node (node (lf 120407194820755) (lf 9371954881531346681884) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557105825) (lf 139646433149000) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023543) (lf 8560081971703559094304) (lf 2023543) (lf 2023543)) (lf 9328558120)) (node (node (lf 106113677910169) (lf 1117015860944044072) (lf 106113677910169) (lf 106113677910169)) (node (lf 120960037978252) (lf 118757188919316) (lf 120960037978252) (lf 120960037978252)) (node (lf 3326211) (lf 1044943977549987910) (lf 3326211) (lf 3326211)) (lf 1008911876090232843))) (node (node (node (lf 1155211) (lf 918817891967991832) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 136347495497780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123710025195727) (lf 7453340366678639755276) (lf 123710025195727) (lf 123710025195727)) (lf 3178821)) (node (node (lf 12013756563) (lf 85767678754844) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 1117015860944044090) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66527500509225) (lf 8781442895090918227990) (lf 66527500509225) (lf 66527500509225)) (lf 3539321)) (node (node (lf 103914654638235) (lf 5637570600) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1008918473160179788) (lf 14161600707) (lf 14161600707)) (node (lf 206716307161204) (lf 1044953871544025120) (lf 206716307161204) (lf 206716307161204)) (lf 94563637493771)) (node (node (lf 8265006124671624741008) (lf 918828887084318764) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 647241) (lf 5903624713299868942348) (lf 647241) (lf 647241)) (node (lf 3195157) (lf 8781695136252470034526) (lf 3195157) (lf 3195157)) (lf 112155823800331)))) (node (node (node (node (lf 548875) (lf 1008926169741606923) (lf 548875) (lf 548875)) (node (lf 10773096719422698307588) (lf 918828887621337132) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 52232641372183) (lf 6125012663782550487052) (lf 52232641372183) (lf 52232641372183)) (lf 3277089)) (node (node (lf 7527046286980775231620) (lf 9150449835259330035736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1008926169741606964) (lf 16040452267) (lf 16040452267)) (node (lf 1013431976714764448) (lf 7305604288900155785236) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597)) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 1035933474257272896) (lf 1564735) (lf 1564735)) (node (lf 140203773452463) (lf 6272640667264605274138) (lf 140203773452463) (lf 140203773452463)) (lf 83566776221703)) (node (node (lf 4228112407) (lf 1116998268757737512) (lf 4228112407) (lf 4228112407)) (node (lf 126457663250626) (lf 1035951066443415636) (lf 126457663250626) (lf 126457663250626)) (node (lf 1810621) (lf 972886382303821862) (lf 1810621) (lf 1810621)) (lf 126450682724363))) (node (node (node (lf 1409392645) (lf 702645108646051864) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331929636) (lf 9150593961442522431532) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12765696388194831515674) (lf 7453205258689818394636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391789)) (node (node (lf 1433759) (lf 981868287690981400) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 112155286896698) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 57731273252903) (lf 7305703368091958116372) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 14564139161) (lf 1116978477548601372) (lf 14564139161) (lf 14564139161)) (node (lf 1581121) (lf 1117004865827602504) (lf 1581121) (lf 1581121)) (node (lf 1007699) (lf 7453376403172240179226) (lf 1007699) (lf 1007699)) (lf 918820090991050763)) (node (node (lf 35736342732825) (lf 136347495596072) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 8486511200076538052698) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249067257) (lf 972881984928333872) (lf 17249067257) (lf 17249067257)) (lf 123154631229498))) (node (node (node (lf 319495) (lf 1116976278524985368) (lf 319495) (lf 319495)) (node (lf 90673421184014633310388236) (lf 105558888153140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101304989) (lf 7453277316283856453644) (lf 15101304989) (lf 15101304989)) (lf 3162431)) (node (node (lf 1204243) (lf 774704902646890524) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 123151745450042) (lf 12416606375) (lf 12416606375)) (node (lf 1071984270166769830) (lf 1044953870738718740) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3482023)) (node (node (lf 981870491076804746) (lf 94561892663336) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9445602264933595545760) (lf 1144034160575987784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523800679) (lf 909828290536620064) (lf 8523800679) (lf 8523800679)) (lf 5637472267)) (node (node (lf 123705863938201) (lf 1144050653250650152) (lf 123705863938201) (lf 123705863938201)) (node (lf 778319) (lf 909815093511405600) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 1044946176573243466) (lf 3383707) (lf 3383707)) (lf 112155286896651))) (node (node (node (lf 1155085) (lf 1008889885857579032) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 981896874993221684) (lf 3288719403) (lf 3288719403)) (node (lf 140202833862815) (lf 8781532961585907662860) (lf 140202833862815) (lf 140202833862815)) (lf 3211591)) (node (node (lf 29139004465171) (lf 1116978477548339228) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287171734) (lf 918839882200711232) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1949898) (lf 1071957876451164182) (lf 1949898) (lf 1949898)) (lf 3391869)) (node (node (lf 121506572230797) (lf 126450682724392) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734143692867) (lf 8265123241897275113548) (lf 46734143692867) (lf 46734143692867)) (node (lf 136905775456473) (lf 828755800930730020) (lf 136905775456473) (lf 136905775456473)) (lf 981879286095626284)) (node (node (lf 2885984291) (lf 1008900880973905964) (lf 2885984291) (lf 2885984291)) (node (lf 794701) (lf 6493920523659648335884) (lf 794701) (lf 794701)) (lf 3277079) (lf 1008918476045942860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144034160575987723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 94563772039212) (lf 1368103) (lf 1368103)) (node (lf 12618104419007622332438) (lf 7231817308207136849932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943)) (node (node (lf 253963) (lf 981868287690866712) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1117015860944044084) (lf 1450033) (lf 1450033)) (node (lf 1153045214430691488) (lf 828750302298767380) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3359063)) (node (node (lf 10671546515) (lf 981870486714122268) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956079) (lf 1035933474257289280) (lf 69823350956079) (lf 69823350956079)) (node (lf 909417) (lf 828755800259641370) (lf 909417) (lf 909417)) (lf 83572212432920)) (node (node (lf 10805829783) (lf 5771952168) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 1144040757645852756) (lf 1663051) (lf 1663051)) (node (lf 14093884496544902529118) (lf 828759099868315690) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 139646432870411))) (node (node (node (lf 4630683653) (lf 9150287705672744402968) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 4832313396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 122610245066907) (lf 828752500785184780) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 1187857) (lf 9150620972045170425880) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 123151745351738) (lf 105564995944592) (lf 105564995944592)) (node (lf 108203214782563847118798918) (lf 882806691967041556) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145)) (node (node (lf 50031738740763) (lf 1035913683047989276) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 123151745450056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 111830139851395718072385586) (lf 8781650062872800903194) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 981870486713761803)) (node (node (lf 53330676293657) (lf 126450683002920) (lf 53330676293657) (lf 53330676293657)) (node (lf 7315497029) (lf 9372063002007264231514) (lf 7315497029) (lf 7315497029)) (node (lf 17249018049) (lf 1071975470382039088) (lf 17249018049) (lf 17249018049)) (lf 139646432919563))) (node (node (node (lf 1179780) (lf 7084324427007554584600) (lf 1179780) (lf 1179780)) (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 69825498701915) (lf 8781442889593360089100) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 5570224147) (lf 8264916049926136627228) (lf 5570224147) (lf 5570224147)) (node (lf 16577405095) (lf 119852807929914) (lf 16577405095) (lf 16577405095)) (node (lf 8121032807) (lf 6493974572352735019030) (lf 8121032807) (lf 8121032807)) (lf 3473779)) (node (node (lf 18143888236557) (lf 94563771711528) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1117019159478976584) (lf 4765294659) (lf 4765294659)) (node (lf 16712130791) (lf 7305766425083811184672) (lf 16712130791) (lf 16712130791)) (lf 136347495235595)) (node (node (lf 106113677861009) (lf 918828887084269612) (lf 106113677861009) (lf 106113677861009)) (node (lf 6375989319) (lf 118759067918384) (lf 6375989319) (lf 6375989319)) (node (lf 3260685) (lf 1044957171689521246) (lf 3260685) (lf 3260685)) (lf 5771952139))) (node (node (node (lf 81000834017446539126980612) (lf 864774695634288664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1144026463994478644) (lf 3154468903) (lf 3154468903)) (node (lf 1008928926708908190) (lf 8781541968785162420236) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162443)) (node (node (lf 46732801155093) (lf 918820090991296540) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 1008911876090298432) (lf 16711622809) (lf 16711622809)) (node (lf 892973) (lf 972888580253368342) (lf 892973) (lf 892973)) (lf 3506557)) (node (node (lf 8117288054694580748428) (lf 112155286781992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758931077) (lf 9150593979034708475980) (lf 13758931077) (lf 13758931077)) (node (lf 136904835801273) (lf 118759605174308) (lf 136904835801273) (lf 136904835801273)) (lf 1144008871808172043)) (node (node (lf 3422904355) (lf 864785692092792876) (lf 3422904355) (lf 3422904355)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (lf 3195163) (lf 5772050443)))) (node (node (node (node (lf 1597573) (lf 1144037459110920203) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1116987273641623596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 136354476007576) (lf 8191048000041778364428) (lf 136354476007576) (lf 136354476007576)) (lf 3408169)) (node (node (lf 81605370723245044590002182) (lf 1143997876692123672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1144050653250650164) (lf 35737416605737) (lf 35737416605737)) (node (lf 15637979301) (lf 972865490374623252) (lf 15637979301) (lf 15637979301)) (lf 3359067)) (node (node (lf 153933775577108) (lf 1144000075715379228) (lf 153933775577108) (lf 153933775577108)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 860209) (lf 7453250302382673575962) (lf 860209) (lf 860209)) (lf 85764591550475)) (node (node (lf 12819095707) (lf 139646433034280) (lf 12819095707) (lf 12819095707)) (node (lf 12175256455500754599946) (lf 1117012562409111638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140204310388959) (lf 999900283755282474) (lf 140204310388959) (lf 140204310388959)) (lf 9328721978))) (node (node (node (lf 1613957) (lf 864774695634141208) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 119852807700532) (lf 1417261) (lf 1417261)) (node (lf 999920078253867162) (lf 7305676342096147333132) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506485)) (node (node (lf 3288604689) (lf 85766739132444) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 112155823800378) (lf 3557187603) (lf 3557187603)) (node (lf 131407277777095) (lf 1044936278552674324) (lf 131407277777095) (lf 131407277777095)) (lf 3359079)) (node (node (lf 85232590957989897410068490) (lf 9150566931048665137180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 119852807929928) (lf 106115691389089) (lf 106115691389089)) (node (lf 16510501042) (lf 7010555469509138186272) (lf 16510501042) (lf 16510501042)) (lf 1035913683047514123)) (node (node (lf 87046201075363972919787536) (lf 1035947767908483112) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120960038027460) (lf 666609718919331852) (lf 120960038027460) (lf 120960038027460)) (node (lf 3195139) (lf 118760410644548) (lf 3195139) (lf 3195139)) (lf 105558753935371))) (node (node (node (lf 106507) (lf 9150359763266782461976) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 5771952180) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825364418639) (lf 909828289194442764) (lf 69825364418639) (lf 69825364418639)) (lf 3473729)) (node (node (lf 14161191059) (lf 85765799706652) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 1008926169741606970) (lf 12013854871) (lf 12013854871)) (node (lf 57731273269289) (lf 828759098526138390) (lf 57731273269289) (lf 57731273269289)) (lf 3424633)) (node (node (lf 1279039888305635348) (lf 3892740136) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277955) (lf 1008918473160163404) (lf 13356277955) (lf 13356277955)) (node (lf 2023655) (lf 8781532972581023940640) (lf 2023655) (lf 2023655)) (lf 94561892663307)) (node (node (lf 7084274890716363292816) (lf 1008900880973856812) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16040714443) (lf 118760544362566) (lf 16040714443) (lf 16040714443)) (node (lf 3244303) (lf 972888583474593862) (lf 3244303) (lf 3244303)) (lf 123154631229512))) (node (node (node (lf 112711552868493) (lf 83568655548440) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 126450682986548) (lf 7449468967) (lf 7449468967)) (node (lf 1144036915530023070) (lf 1071975467966119948) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457357)) (node (node (lf 86321931657363) (lf 1008892084880883740) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104751532957909034) (lf 918839882737614912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523735119) (lf 6272613645666841002010) (lf 8523735119) (lf 8523735119)) (lf 3408255)) (node (node (lf 8117414157133615890572) (lf 136347495383080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687883331) (lf 119852807929940) (lf 56630687883331) (lf 56630687883331)) (node (lf 1121531562716496056) (lf 855785095410728998) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 105562444922932)) (node (node (lf 11476983971) (lf 918828887084433452) (lf 11476983971) (lf 11476983971)) (node (lf 14698569923) (lf 8559955859918876213260) (lf 14698569923) (lf 14698569923)) (lf 3375389) (lf 126450682986507))))) (node (node (node (node (node (lf 548871) (lf 126450683002891) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 1035922479140896812) (lf 29139809902627) (lf 29139809902627)) (node (lf 12544308434414017740820) (lf 7453160222693544607756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 1143997876692008984) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 126450683002932) (lf 16040468655) (lf 16040468655)) (node (lf 123710025212065) (lf 828747003763834900) (lf 123710025212065) (lf 123710025212065)) (lf 3342673)) (node (node (lf 85771907383428) (lf 864776896133988380) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 105558888316992) (lf 12953559197) (lf 12953559197)) (node (lf 17114718415) (lf 7453205266386399789082) (lf 17114718415) (lf 17114718415)) (lf 83565568262155)) (node (node (lf 6375612447) (lf 105558888153128) (lf 6375612447) (lf 6375612447)) (node (lf 13826056386) (lf 1008926169741606996) (lf 13826056386) (lf 13826056386)) (node (lf 208915397509228) (lf 999900283486847014) (lf 208915397509228) (lf 208915397509228)) (lf 5771788299))) (node (node (node (lf 1597603) (lf 702645107438092312) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 8265123224305089069100) (lf 15503581351) (lf 15503581351)) (node (lf 12765696389844703002698) (lf 7010483400919983849484) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195179)) (node (node (lf 1302667) (lf 1008889885857841176) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 1008911876090232890) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1892455) (lf 828759098391920660) (lf 1892455) (lf 1892455)) (lf 3162463)) (node (node (lf 14563877013) (lf 981870486714220572) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 981896874993221704) (lf 17114325167) (lf 17114325167)) (node (lf 974931) (lf 891813891624452122) (lf 974931) (lf 974931)) (lf 85765799510027)) (node (node (lf 1318945) (lf 119852807913512) (lf 1318945) (lf 1318945)) (node (lf 14698520779) (lf 1117019159478976598) (lf 14698520779) (lf 14698520779)) (node (lf 1153061708849987774) (lf 1044936280431722544) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 9328820282))) (node (node (node (lf 13221666949) (lf 981868287690604568) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 105557948629044) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832853197) (lf 7010555458514021908492) (lf 14832853197) (lf 14832853197)) (lf 3473723)) (node (node (lf 1319057) (lf 1144000075715117084) (lf 1319057) (lf 1319057)) (node (lf 11363716796102272647188) (lf 1144026463994478650) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 131407143297191) (lf 972886381095862292) (lf 131407143297191) (lf 131407143297191)) (lf 3408241)) (node (node (lf 711654513434574986) (lf 9150620974244193681436) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197630113) (lf 1008926169741606984) (lf 141300197630113) (lf 141300197630113)) (node (lf 8523817079) (lf 8781442900588476366880) (lf 8523817079) (lf 8523817079)) (lf 3892641803)) (node (node (lf 123708011454623) (lf 1144037459110920232) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695823) (lf 909809595953266710) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251)) (lf 1035933474257109003))) (node (node (node (lf 1269899) (lf 83568521281560) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 139646433034292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 140202833862875) (lf 8191210129628363997196) (lf 140202833862875) (lf 140202833862875)) (lf 3195205)) (node (node (lf 14161240211) (lf 981870486713958428) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270054) (lf 1144037459110920250) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16712016103) (lf 855785094336987158) (lf 16712016103) (lf 16712016103)) (lf 3187075)) (node (node (lf 121506840682651) (lf 5771788328) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 1035940071327055948) (lf 14161633475) (lf 14161633475)) (node (lf 206716307144808) (lf 1071975469308297248) (lf 206716307144808) (lf 206716307144808)) (lf 94567328809004)) (node (node (lf 8265006124671490523280) (lf 94563637608492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 794703) (lf 6051198665889813790732) (lf 794703) (lf 794703)) (lf 3162391) (lf 112155958018059)))) (node (node (node (node (lf 286739) (lf 1035947767908483083) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 918828887755554860) (lf 11611185315) (lf 11611185315)) (node (lf 65426780905495) (lf 6272586616372495335436) (lf 65426780905495) (lf 65426780905495)) (lf 3326241)) (node (node (lf 139275) (lf 918817891968155672) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 1117012562409111604) (lf 12819226791) (lf 12819226791)) (node (lf 9445746397716005191840) (lf 972862191839690772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473749)) (node (node (lf 84023517438318590189256710) (lf 918820090991411228) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 1116998268757901376) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144045712428351662) (lf 828753601236353050) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 83566776221707)) (node (node (lf 6375596055) (lf 1144019866924613672) (lf 6375596055) (lf 6375596055)) (node (lf 4899528773) (lf 1117015860944044116) (lf 4899528773) (lf 4899528773)) (node (lf 17181671612) (lf 8191246172719034187814) (lf 17181671612) (lf 17181671612)) (lf 126453166161972))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667527872548) (lf 9150620983040286703660) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 122610379350227) (lf 972865489837752332) (lf 122610379350227) (lf 122610379350227)) (lf 3440941)) (node (node (lf 1695903) (lf 1116976278525362200) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 5637734458) (lf 105564995961004) (lf 105564995961004)) (node (lf 56631493189671) (lf 972874286467776532) (lf 56631493189671) (lf 56631493189671)) (lf 3375457)) (node (node (lf 7969822190145161576596) (lf 1144000075715477532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356162593) (lf 1144026463994478664) (lf 35738356162593) (lf 35738356162593)) (node (lf 1007667) (lf 8560181047596826542106) (lf 1007667) (lf 1007667)) (lf 85767544340491)) (node (node (lf 53328528777241) (lf 139646433132584) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 17249067233) (lf 8560145030894435418160) (lf 17249067233) (lf 17249067233)) (lf 126450682773515))) (node (node (node (lf 581639) (lf 1143997876691861528) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 981890277923356724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832738461) (lf 972874285930905612) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 126450682986554) (lf 12819308711) (lf 12819308711)) (node (lf 1108013067185733798) (lf 8560289130689348747284) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3539313)) (node (node (lf 981871590588432522) (lf 864785690750451752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595480224) (lf 1035951066443415624) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523800663) (lf 118759605141536) (lf 8523800663) (lf 8523800663)) (lf 5771689995)) (node (node (lf 106113677893777) (lf 94561892728876) (lf 106113677893777) (lf 106113677893777)) (node (lf 909391) (lf 101166881873968) (lf 909391) (lf 909391)) (node (lf 3178765) (lf 122060287705182) (lf 3178765) (lf 3178765)) (lf 5637734411))) (node (node (node (lf 42334217805837) (lf 1035911484024455192) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1008918473160097844) (lf 3288719399) (lf 3288719399)) (node (lf 140202699612367) (lf 7453376395475658784780) (lf 140202699612367) (lf 140202699612367)) (lf 3227975)) (node (node (lf 46732801122323) (lf 1144000075715215388) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989973884518550) (lf 105558754000960) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1949866) (lf 8781532967083465801750) (lf 1949866) (lf 1949866)) (lf 3416479)) (node (node (lf 103914654638221) (lf 136347495333928) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 9150566957436944203852) (lf 46734412161093) (lf 46734412161093)) (node (lf 141303956185305) (lf 828759099465662500) (lf 141303956185305) (lf 141303956185305)) (lf 1008900880973791243)) (node (node (lf 2886000675) (lf 1035922479140782124) (lf 2886000675) (lf 2886000675)) (node (lf 794697) (lf 828743704692031500) (lf 794697) (lf 794697)) (lf 3326231) (lf 1035940071326973963)))) (node (node (node (node (lf 1138821) (lf 1035951066443415563) (lf 1138821) (lf 1138821)) (node (lf 56627600613411) (lf 981879282807242796) (lf 56627600613411) (lf 56627600613411)) (node (lf 136904298930329) (lf 7305604284502109274124) (lf 136904298930329) (lf 136904298930329)) (lf 3260711)) (node (node (lf 385035) (lf 1008889885857742872) (lf 385035) (lf 385035)) (node (lf 35737416622125) (lf 1144037459110920244) (lf 35737416622125) (lf 35737416622125)) (node (lf 6913024067) (lf 7010483405318030360596) (lf 6913024067) (lf 6913024067)) (lf 3408215)) (node (node (lf 86871620378770) (lf 1008892084880998428) (lf 86871620378770) (lf 86871620378770)) (node (lf 11732417495893935505438) (lf 1144019866924793920) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 909361) (lf 7010528444612839030810) (lf 909361) (lf 909361)) (lf 83568521052171)) (node (node (lf 12819112095) (lf 123151745351720) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 1144050653250650196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 14093884496544902529086) (lf 7453277332776530870314) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 139647305891892))) (node (node (node (lf 1155205) (lf 774702701744554008) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 112155286782004) (lf 11745468587) (lf 11745468587)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 2214731789) (lf 9372062965723380514840) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 126450682888250) (lf 1466419) (lf 1466419)) (node (lf 108203214782563847118798886) (lf 891813891221798932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795)) (node (node (lf 50031738707987) (lf 1116978477548617756) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926222913568) (lf 126450682986568) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023635) (lf 828753601639006240) (lf 2023635) (lf 2023635)) (lf 1008892084880637959)) (node (node (lf 87045020344130017658339344) (lf 136347495612456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5167947789) (lf 9150621011627589025888) (lf 5167947789) (lf 5167947789)) (node (lf 17248821441) (lf 909831590682116158) (lf 17248821441) (lf 17248821441)) (lf 105557948629003))) (node (node (node (lf 1245316) (lf 774702703623634968) (lf 1245316) (lf 1245316)) (node (lf 103915460059301) (lf 1144019866924613684) (lf 103915460059301) (lf 103915460059301)) (node (lf 69825498701911) (lf 855785093665898508) (lf 69825498701911) (lf 69825498701911)) (lf 3375425)) (node (node (lf 10134659219) (lf 8486276978811053899804) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 123151745466426) (lf 16577405079) (lf 16577405079)) (node (lf 7047274569) (lf 8560009908611962896406) (lf 7047274569) (lf 7047274569)) (lf 3252619)) (node (node (lf 15944730714125) (lf 1008900880973791272) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1144040757645852744) (lf 5033730115) (lf 5033730115)) (node (lf 2040055) (lf 7453340377673756033056) (lf 2040055) (lf 2040055)) (lf 139646432772107)) (node (node (lf 123705863905425) (lf 94563637559340) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449731143) (lf 1044931878425788464) (lf 7449731143) (lf 7449731143)) (node (lf 3326221) (lf 972886383914434622) (lf 3326221) (lf 3326221)) (lf 9328836680))) (node (node (node (lf 81000834017453136398098442) (lf 83567716024344) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 5772050484) (lf 4228243499) (lf 4228243499)) (node (lf 1144037465621479582) (lf 8191264172823892541452) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195211)) (node (node (lf 46732801187861) (lf 85767544586268) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184537) (lf 1035933474257174592) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315497005) (lf 1044953870872936470) (lf 7315497005) (lf 7315497005)) (lf 3539325)) (node (node (lf 8117414157133615939732) (lf 5637619752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 112163408068740) (lf 9371954907919625748556) (lf 112163408068740) (lf 112163408068740)) (node (lf 1153058410315186392) (lf 1044936279626416164) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 3892740107)) (node (node (lf 11208532131) (lf 864785692227010604) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 7453151215494289850380) (lf 5839167571) (lf 5839167571)) (lf 3244315) (lf 119852807913483)))) (node (node (node (node (lf 1204363) (lf 1117019159478976523) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 1144008871808499756) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16644776088) (lf 8781343810401557757964) (lf 16644776088) (lf 16644776088)) (lf 3424553)) (node (node (lf 1187979) (lf 8043699234030272217112) (lf 1187979) (lf 1187979)) (node (lf 3288703017) (lf 105557948629050) (lf 3288703017) (lf 3288703017)) (node (lf 1900740) (lf 8560009907512451268628) (lf 1900740) (lf 1900740)) (lf 3391835)) (node (node (lf 10268893333) (lf 8265060165114212745244) (lf 10268893333) (lf 10268893333)) (node (lf 12953575583) (lf 9150620994035402981440) (lf 12953575583) (lf 12953575583)) (node (lf 1657385143260479536) (lf 972870988335497242) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 774704900767711243)) (node (node (lf 14966579355) (lf 112155823800360) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 1144034160575987798) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204310388927) (lf 1044936280029069354) (lf 140204310388927) (lf 140204310388927)) (lf 112155286781959))) (node (node (node (lf 10000375941) (lf 83567715876888) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 123151745237044) (lf 26941055131685) (lf 26941055131685)) (node (lf 999920078253801626) (lf 7453250294686092181516) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869)) (node (node (lf 270353) (lf 85767544438812) (lf 270353) (lf 270353)) (node (lf 1466531) (lf 112155958018106) (lf 1466531) (lf 1466531)) (node (lf 131407277777063) (lf 1071957876316946452) (lf 131407277777063) (lf 131407277777063)) (lf 3424615)) (node (node (lf 87421711769747) (lf 9371927859933582409756) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691323553) (lf 123151745466440) (lf 106115691323553) (lf 106115691323553)) (node (lf 991349) (lf 7231916398394055458848) (lf 991349) (lf 991349)) (lf 1116978477548142599)) (node (node (lf 88521357631641) (lf 1117012562409111592) (lf 88521357631641) (lf 88521357631641)) (node (lf 112713499443340) (lf 101164466003980) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227907) (lf 1044942878038360132) (lf 3227907) (lf 3227907)) (lf 105562445086784))) (node (node (node (lf 221195) (lf 83566776451096) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 119852807815220) (lf 103915460010125) (lf 103915460010125)) (node (lf 69825364418591) (lf 118759604977676) (lf 69825364418591) (lf 69825364418591)) (lf 3506497)) (node (node (lf 10403111059) (lf 864776894657495068) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 1117012562409111610) (lf 12819161239) (lf 12819161239)) (node (lf 8121032777) (lf 7231916392896497319958) (lf 8121032777) (lf 8121032777)) (lf 3449251)) (node (node (lf 1279039888305635340) (lf 105557411659816) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 1035940071327039564) (lf 13624713411) (lf 13624713411)) (node (lf 2039929) (lf 972886381901168672) (lf 2039929) (lf 2039929)) (lf 864785690750451723)) (node (node (lf 8264866511433774596240) (lf 1116987273641361452) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14966972615) (lf 127557845344360) (lf 14966972615) (lf 14966972615)) (node (lf 3260687) (lf 1071975471858434118) (lf 3260687) (lf 3260687)) (lf 126450682888203))) (node (node (node (lf 95118293049477) (lf 981868287690752024) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 136347495596084) (lf 7449600047) (lf 7449600047)) (node (lf 1843297) (lf 8781650055176219508748) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 86321931657349) (lf 1116978477548388380) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909018) (lf 918839882871832640) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523735087) (lf 828750302701420570) (lf 8523735087) (lf 8523735087)) (lf 3441023)) (node (node (lf 1302559) (lf 139646432919592) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 123151745466452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1040507) (lf 882806693175001126) (lf 1040507) (lf 1040507)) (lf 4832264203)) (node (node (lf 12013854883) (lf 94563637723180) (lf 12013854883) (lf 12013854883)) (node (lf 14698569875) (lf 8781316788803793485836) (lf 14698569875) (lf 14698569875)) (lf 3391773) (lf 136347495596043))))) (node (node (node (node (node (lf 155659) (lf 136347495612423) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 1116987273641525292) (lf 29140078370853) (lf 29140078370853)) (node (lf 1531287650685190164) (lf 8191029985643268849676) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 864774696171208728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 136347495612468) (lf 11745452199) (lf 11745452199)) (node (lf 123710025179297) (lf 7010456383720266088468) (lf 123710025179297) (lf 123710025179297)) (lf 3375445)) (node (node (lf 85772108734596) (lf 8043645193033766928412) (lf 85772108734596) (lf 85772108734596)) (node (lf 12684992669) (lf 981890277923520576) (lf 12684992669) (lf 12684992669)) (node (lf 17114718383) (lf 972865490777276442) (lf 17114718383) (lf 17114718383)) (lf 774702701744422923)) (node (node (lf 2080595991) (lf 981890277923356712) (lf 2080595991) (lf 2080595991)) (node (lf 15436669122) (lf 1117012562409111636) (lf 15436669122) (lf 15436669122)) (node (lf 2105565) (lf 1044936279760633894) (lf 2105565) (lf 2105565)) (lf 119852807651339))) (node (node (node (lf 873787397950750852) (lf 6346382606463792283672) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126455515504802) (lf 9150566939844758159404) (lf 126455515504802) (lf 126455515504802)) (node (lf 12765696389844703002650) (lf 7231844329804901122060) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244331)) (node (node (lf 1433739) (lf 1035911484024717336) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1116998268757737530) (lf 106114751783085) (lf 106114751783085)) (node (lf 61029942616135) (lf 7010555462912068419604) (lf 61029942616135) (lf 61029942616135)) (lf 3244383)) (node (node (lf 12416458905) (lf 1008892084881096732) (lf 12416458905) (lf 12416458905)) (node (lf 17114325151) (lf 1008918473160097864) (lf 17114325151) (lf 17114325151)) (node (lf 974899) (lf 909828290133966874) (lf 974899) (lf 974899)) (lf 85771235573788)) (node (node (lf 35736342749213) (lf 123151745450024) (lf 35736342749213) (lf 35736342749213)) (node (lf 14698537163) (lf 1144040757645852758) (lf 14698537163) (lf 14698537163)) (node (lf 1153061708313116862) (lf 1071957878195994672) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 5771837451))) (node (node (node (lf 13221798021) (lf 1008889885857480728) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 918839882200645684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832853149) (lf 7231916387398939181068) (lf 14832853149) (lf 14832853149)) (lf 3506491)) (node (node (lf 1450129) (lf 774704901304713244) (lf 1450129) (lf 1450129)) (node (lf 1387172460461588500) (lf 5772050490) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108016365787996358) (lf 8781541973183208931348) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3441009)) (node (node (lf 8043492070650799079562) (lf 9372062967922403770396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7121298999747529801888) (lf 1035947767908483144) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121147495) (lf 855785095008075808) (lf 8121147495) (lf 8121147495)) (lf 105557411561483)) (node (node (lf 88521223381137) (lf 1117019159478976552) (lf 88521223381137) (lf 88521223381137)) (node (lf 647243) (lf 765696606900404250) (lf 647243) (lf 647243)) (node (lf 3482023) (lf 118760813297738) (lf 3482023) (lf 3482023)) (lf 1116998268757737483))) (node (node (node (lf 1400971) (lf 83568655499288) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 112155823800372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123710025195679) (lf 972885281047347212) (lf 123710025195679) (lf 123710025195679)) (lf 3227973)) (node (node (lf 7748434236364146507923) (lf 1008892084880834588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270038) (lf 1117019159478976570) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16644907238) (lf 891813891356016662) (lf 16644907238) (lf 16644907238)) (lf 3219847)) (node (node (lf 86322065875085) (lf 119852807651368) (lf 86322065875085) (lf 86322065875085)) (node (lf 945866985711370435) (lf 1117004865827684428) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 141303956300009) (lf 8781695102167609573408) (lf 141303956300009) (lf 141303956300009)) (lf 94563771711499)) (node (node (lf 1335331) (lf 94563771826220) (lf 1335331) (lf 1335331)) (node (lf 6510190665) (lf 6124985642184786214924) (lf 6510190665) (lf 6510190665)) (lf 3211543) (lf 981896874993221643)))) (node (node (node (node (lf 548883) (lf 1117012562409111563) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8043699245025388494892) (lf 11611185285) (lf 11611185285)) (node (lf 12618104422856248672326) (lf 828747003226963980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227941)) (node (node (lf 385041) (lf 83568521445400) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 1144034160575987764) (lf 16040452263) (lf 16040452263)) (node (lf 1153045214564941984) (lf 8559982885914686996500) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490133)) (node (node (lf 10256777031044682629126) (lf 85767544700956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356244511) (lf 1144019866924777536) (lf 35738356244511) (lf 35738356244511)) (node (lf 909421) (lf 7453232287984164061210) (lf 909421) (lf 909421)) (lf 83572212318232)) (node (node (lf 6375858207) (lf 112155286896680) (lf 6375858207) (lf 6375858207)) (node (lf 7047028807) (lf 1144037459110920276) (lf 7047028807) (lf 7047028807)) (node (lf 2089087) (lf 8560289140584953397286) (lf 2089087) (lf 2089087)) (lf 136347495333899))) (node (node (node (lf 4630618117) (lf 702645109585575960) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 122610379350219) (lf 8191075021639542636556) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 1695919) (lf 9150566928849641881624) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 5771952186) (lf 97318457409680) (lf 97318457409680)) (node (lf 61029808136231) (lf 8560081965106489327636) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)) (node (node (lf 1269787) (lf 981870486714236956) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 5772050504) (lf 175926223028272) (lf 175926223028272)) (node (lf 811059) (lf 972888580521803802) (lf 811059) (lf 811059)) (lf 85767678558219)) (node (node (lf 35736342732817) (lf 119852807929896) (lf 35736342732817) (lf 35736342732817)) (node (lf 5167996997) (lf 9371954915616207143002) (lf 5167996997) (lf 5167996997)) (node (lf 17249067201) (lf 972885283463266352) (lf 17249067201) (lf 17249067201)) (lf 136347495383051))) (node (node (node (lf 10268844165) (lf 774702702281457688) (lf 10268844165) (lf 10268844165)) (node (lf 11068532857727317475340) (lf 1008911876090232884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1826911) (lf 8191147079233580695564) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 1812111379) (lf 774704903452196892) (lf 1812111379) (lf 1812111379)) (node (lf 12819308695) (lf 136347495596090) (lf 12819308695) (lf 12819308695)) (node (lf 1108016365720617126) (lf 8781695095570539806740) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359091)) (node (node (lf 1286173) (lf 94562832187432) (lf 1286173) (lf 1286173)) (node (lf 9445602264933327044768) (lf 1117015860944044104) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7986798679) (lf 1044936279357980704) (lf 7986798679) (lf 7986798679)) (lf 123151745089547)) (node (node (lf 123705863938193) (lf 864785690750517292) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302214727) (lf 101166881923120) (lf 5302214727) (lf 5302214727)) (node (lf 3195149) (lf 127557845844072) (lf 3195149) (lf 3195149)) (lf 9328820296))) (node (node (node (lf 80999653353768227677749252) (lf 1116976278525083672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1035940071326974004) (lf 4228259887) (lf 4228259887)) (node (lf 140202699612319) (lf 972886380558991372) (lf 140202699612319) (lf 140202699612319)) (lf 3260743)) (node (node (lf 29139004497941) (lf 864776894657544220) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 105558888218688) (lf 12953526425) (lf 12953526425)) (node (lf 1654954) (lf 972886381230080022) (lf 1654954) (lf 1654954)) (lf 3441021)) (node (node (lf 121506840682637) (lf 139646432870440) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953832472922519257092) (lf 9371927886321861476428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141303956185273) (lf 8560081973902582349860) (lf 141303956185273) (lf 141303956185273)) (lf 1035922479140667403)) (node (node (lf 3422871587) (lf 1116987273641410604) (lf 3422871587) (lf 3422871587)) (node (lf 598033) (lf 7010429357724455305228) (lf 598033) (lf 598033)) (lf 3408153) (lf 1117004865827602443)))) (node (node (node (node (lf 1204357) (lf 1117015860944044043) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 1008900880974118956) (lf 56628003282983) (lf 56628003282983)) (node (lf 16644833497) (lf 7453178237092054122508) (lf 16644833497) (lf 16644833497)) (lf 3309863)) (node (node (lf 385055) (lf 1035911484024619032) (lf 385055) (lf 385055)) (node (lf 3288719401) (lf 1117019159478976564) (lf 3288719401) (lf 3288719401)) (node (lf 6913024035) (lf 7231844334202947633172) (lf 6913024035) (lf 6913024035)) (lf 3424599)) (node (node (lf 1253401) (lf 1035913683047874588) (lf 1253401) (lf 1253401)) (node (lf 11732696719620923834398) (lf 8265123235300205346880) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 893033) (lf 7231889373497756303386) (lf 893033) (lf 893033)) (lf 981868287690473483)) (node (node (lf 14966595743) (lf 126450682888232) (lf 14966595743) (lf 14966595743)) (node (lf 12175202411205714526218) (lf 1008926169741606998) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 14093884496544902398014) (lf 909828291207708714) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 105557411708939))) (node (node (node (lf 1220741) (lf 83566373699608) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 5637619764) (lf 11611234467) (lf 11611234467)) (node (lf 120410684874907) (lf 828755799320117260) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 3288473613) (lf 85765396955164) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 136347495497786) (lf 3959857203) (lf 3959857203)) (node (lf 108203214782563847118569510) (lf 118759605043220) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539297)) (node (node (lf 85231410240267290920763402) (lf 1144000075715493916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 136347495596104) (lf 106115691421873) (lf 106115691421873)) (node (lf 2023603) (lf 8191120068630932701216) (lf 2023603) (lf 2023603)) (lf 1008892084880637963)) (node (node (lf 87046200935750735069642768) (lf 139646433148968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12249124496039062568972) (lf 9372063008604333998182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1157564758855778496) (lf 118760007991358) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 105562444988480))) (node (node (node (lf 1245328) (lf 774702704428941336) (lf 1245328) (lf 1245328)) (node (lf 95119232770189) (lf 112155286896692) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825364451415) (lf 882806691430170636) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 126450683002938) (lf 12819259559) (lf 12819259559)) (node (lf 7047274537) (lf 828753600967917590) (lf 7047274537) (lf 7047274537)) (lf 3375481)) (node (node (lf 18143888187405) (lf 1116987273641295912) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644342851) (lf 1144050653250650184) (lf 6644342851) (lf 6644342851)) (node (lf 17114783975) (lf 972885282389524512) (lf 17114783975) (lf 17114783975)) (lf 139647305891880)) (node (node (lf 123708011454617) (lf 94563771777068) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893198023) (lf 14497022069) (lf 13893198023) (lf 13893198023)) (node (lf 3162383) (lf 1071975471321563198) (lf 3162383) (lf 3162383)) (lf 119852807815179))) (node (node (node (lf 95118293082253) (lf 918817891968040984) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 119852807913524) (lf 7449468971) (lf 7449468971)) (node (lf 9371954918371161129118) (lf 8781559983183671934988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244363)) (node (node (lf 46732801122309) (lf 85767678803996) (lf 46732801122309) (lf 46732801122309)) (node (lf 136352328261784) (lf 1116998268757803072) (lf 136352328261784) (lf 136352328261784)) (node (lf 1957999) (lf 1071975468637208598) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 8117414157133615939724) (lf 119852807700520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 1153058410315186360) (lf 828755801064947750) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 9328607284)) (node (node (lf 11476967587) (lf 8265006130714777223212) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 972858892767887372) (lf 6107603027) (lf 6107603027)) (lf 3277083) (lf 123151745449991)))) (node (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1008900880974135340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1794139) (lf 6125039685380314759180) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 1302673) (lf 8265060162915189489688) (lf 1302673) (lf 1302673)) (node (lf 4362477613) (lf 105558753935418) (lf 4362477613) (lf 4362477613)) (node (lf 1900708) (lf 8781370836397368541204) (lf 1900708) (lf 1900708)) (lf 3440987)) (node (node (lf 12416393367) (lf 9150503880653881835548) (lf 12416393367) (lf 12416393367)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 958547) (lf 8191120065332397817882) (lf 958547) (lf 958547)) (lf 774704907143184412)) (node (node (lf 12819095703) (lf 981896874993221672) (lf 12819095703) (lf 12819095703)) (node (lf 13893214411) (lf 1035951066443415638) (lf 13893214411) (lf 13893214411)) (node (lf 140203773386943) (lf 891813893100847152) (lf 140203773386943) (lf 140203773386943)) (lf 112155286781963))) (node (node (node (lf 11074117765) (lf 918817891967893528) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 126450682773556) (lf 26941055131661) (lf 26941055131661)) (node (lf 990912328639266970) (lf 8191120057635816423436) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 1187981) (lf 1008892084880736284) (lf 1187981) (lf 1187981)) (node (lf 1466515) (lf 981896874993221690) (lf 1466515) (lf 1466515)) (node (lf 135805324288199) (lf 7305793440084505690132) (lf 135805324288199) (lf 135805324288199)) (lf 3457383)) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744817) (lf 126450683002952) (lf 141300197744817) (lf 141300197744817)) (node (lf 958549) (lf 7305703374689027883040) (lf 958549) (lf 958549)) (lf 1116978477548142603)) (node (node (lf 106113677910173) (lf 1144034160575987752) (lf 106113677910173) (lf 106113677910173)) (node (lf 120960038027404) (lf 999876090942701580) (lf 120960038027404) (lf 120960038027404)) (node (lf 3293443) (lf 118760544862278) (lf 3293443) (lf 3293443)) (lf 105558888153099))) (node (node (node (lf 352267) (lf 864774695634239512) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 123151745351732) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 105784551419033653416149022) (lf 1044936278015803404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522881)) (node (node (lf 12013723795) (lf 85766739230748) (lf 12013723795) (lf 12013723795)) (node (lf 16577454247) (lf 1144034160575987770) (lf 16577454247) (lf 16577454247)) (node (lf 8121032745) (lf 7305703369191469744150) (lf 8121032745) (lf 8121032745)) (lf 3473785)) (node (node (lf 1279038238836817932) (lf 4832264232) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 1117004865827668044) (lf 14161584323) (lf 14161584323)) (node (lf 1693419988264583272) (lf 8191246169420499304480) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94562832187399)) (node (node (lf 8265006124671624773784) (lf 1144008871808237612) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16040714439) (lf 5534689831825006821388) (lf 16040714439) (lf 16040714439)) (node (lf 3293455) (lf 8560289158177139441734) (lf 3293455) (lf 3293455)) (lf 126453166161992))) (node (node (node (lf 112710479093893) (lf 1008889885857628184) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 139646433132596) (lf 11879702699) (lf 11879702699)) (node (lf 6510338081) (lf 8781695091172493295628) (lf 6510338081) (lf 6510338081)) (lf 3211601)) (node (node (lf 702645114753925252) (lf 1144000075715264540) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957843482) (lf 8265060184905422045248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114718439) (lf 7010483408616565243930) (lf 17114718439) (lf 17114718439)) (lf 3506559)) (node (node (lf 2214846491) (lf 105557948629032) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 126450683002964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007707) (lf 891813892429758502) (lf 1007707) (lf 1007707)) (lf 9328721972)) (node (node (lf 12013887651) (lf 94563771940908) (lf 12013887651) (lf 12013887651)) (node (lf 119860928987282) (lf 6272568601973985820684) (lf 119860928987282) (lf 119860928987282)) (lf 3440925) (lf 139646433132555))))))
set_option maxRecDepth 524288 in
private def p27293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10aa213c57f084d0c062c0830085ff160417f42fd8b020bf22b2c53d0ac9100629f84008b2b15f42ca45998afa166235ac6dd0d791a5e36e86968c3b1b7430e46738dda1b4a315c6ed0c5517f637685fc8b7b1b542de460f8daa183a2ebc6e50bad16e637285b88cc31b94339465f8cc2197a324c6610c9118f6330863c8c43198431046038cc2180a359c6b50d651a8635a86a08d331ad434c468f8d6a1a3a300c6b50c011aae36586be8cf71b2c33d45c38df2170a342c6f90d75194e329868489331aac24c46a98d821aa2305c6c10c1516ee37385ba8ccb1b9c33245858dea1612375c6f30b091b4e37585848d9f1bc42c246b98dde1612299c6d30a65170e367853289331ae424c40138b86004a2dfc5bf002516f62de80128b7716ec00945b98b72004a77bc2f9031209d418a4e8580963a1277ac0bf006a0142758c5411d613b6e2bf8eda8b2f15f42cb4e3580ce38d2714c0671c510eae03483aa8117018c045408780c6021a11cc067047137e60338df8810b018c042408380c6020a044c0630111051e0328146828b01940a2414b80ca052a70cc3611c31382e01c8e0a8c5f16b42c641738d9618ba0b8c1730b1605c2328c48703bd193635586508c27161c2c58348869f184c36a864c868f0d3c2c483468cf3194c33c4e278072389a2f8c6e50be1042e06681190215177604f80a308f5026e2ee809a824f00e40934e959d2a01ca6fdc2850561252e4a6894b06222562210c4211bf53b2e76581ba9de70d641cd4e8584e63a1233ac6e70ce93a4604d8e9102193abe0c4805d1d5d3bc61968900843b087404d4eef81460ac22f0c5e10135193e04d85dd0d82193c18a45d78bae026a743c2f90631086e743821a8da31bb436885329ddb0d6c1ba4e8f88fe200a10ece8f04393bae360864e8c2f004c04d86170b7518a635586289dd304540cf82e49dcf068408a4ee581e203bc51b46678daa199a771c1f704c519c632986709d2b3a5404d4ee1807e095c76fc1f7042117662ec809a9d833b0419a4edd81860aaa118c2f904613b6e1fc8451084d3b660cd8ed785060ca2764c0ab1d913b5675d8ed38456187c36f4ebb8a7a3aea768c29b06693b3e188832e9d9b1bec320c6ed0c813b2e2f486089d93027c1584ec781920ac22eac6850ca61752762c04302053b0e14082b09d831b6c32c45618ac23afe2c286d90dda1baa75ec6390c3f1b2c30f45c98b921a3a75dc5450ac13ae637d869d8dda1a7231fc63f0df2195475bc2a1065d396672c863e8db71b7436d45df8bbe026a75ac6990d6a1bfa344c6ed0d113ace2a082b70585397e72f863e8b2f153422a85969d630adc1604eaf81a23a92756c1f504213a8e2a082b71d451896119809b0c2e1892311c6e50c453aae01c80549d531b543094ea78092042a752c04901363a440874ea38582393c17e4ea18df218fa74fc541058239ac2b045cf8dce173a6fdc5330b0a37ec3674e9d8b96165a308c6111d371b9c3124e8f9d1e184a74cc1d106a13a5e0bf8153013601c474ac5d70dca17322edc5db01353a4e04d837f0bb619b636a866c8c6300e402942a580de0a942e786e70c613a36746809a8bd31b542f44e918bd23a3e36a85da9d1b177470f810a8bcb1b942f245f78d8217da2f9c6e70be519a637286688c2f1b9c2ec433d867a0ca230ac605036d052603281488bd717ac36086148bc7181c37385e28b83170430b4e8b817a06d2744c0c3055d3a1e30b809b0b82177a0a6c06502993a160f68218829b03740a64e83851a3a060fa82268d9314742e3c5c70d9139fe2a285951cfb37b42af4e7b86b60e1a73cc01b1cef009410846f78b2a172e37b85cb0dd31ba42c24e75818e0aba739c0650299393e727863e83fb07f429d45c98b921b82738c1ad090139be03c83c29cdb04c40ad4e3f9c7e18fa735c6d90c6b1bb431a45c58db6171432c832e9cd314fc1fa84029ccf153c1bc840e9ccb02bc23c4e638aaa16cc17885789cc3386c0134e5f8b96195272ec53f07ea1ac434584029cb706cc1984e598b9619541984e578542381a72ac1b10661394e2be85968c6f18dc19885c50cb1394637b8e4f8df218ca726c2c31c3b161470e86368ac714f42b14e4b8bfe1a2e36e868a8d371a6c37c85fa9c9315442d14e478d421ad43234e458d0e390e37c869a9c831a6c71fc6f90dad38f620786870d271be43494e3b8bfe38e636e86369c6f0c142c64e35851208e2719c445074a0eea718c6db0dba1ac2717c5ab0aed38b629f83f5080138ae00b802306e938a60fb82550471389e063805088eb0d8423a4e25813e028c239464b8dca192a711c5af1c430c0c2c64e1f8d8217aa70ec6dd0ddd386e0fc853a9c330f5c1c24e178aa211c270ac449077d384e0cb84729c23154c2bd4127818a049c02846a58dca1a920f2c4490785077e0f2809f03bd383e2a885789c1b0ac405581e09c17031c0294e09850a143223ac06907ae0eaa238c475015a11c2703c585065e1bac37686569c0b1134701c3070b1938061828dff889a16326fec4250b0a1a6c6fdc6f90dd137e60fd82389bef09246fac5850c5e1b2c3784df3889216326f8c0db01ca05d26f7c53d0a8a15f426684cf09a213dc2b085951bdb1b5c6f5c6f90ded37a62bf845107f210926f3c29f09e609222afc53d0abd37961f483ed16e5) (q (ReplayFast.packedGroup 6 0x1040454fc586920a4c28e4e1d8a8238727e1c5531f8316cc2bb4fbf8d7238e41604d9d9b3a317c11f8da49f7b03c47344fbb8616168a7dcc245186d185e1ac86169ec73d8c2404fb79bd616527dac063003a0054032810302f13ece22683be9f631b6427986729f5f13dc2ca4c85992632140a98bec9f4b110c7d2476b80d201941f983f7087e1daa7d6c63d0dc6158a7d5c4f70b451f163e285849c3b38747584fa98db23e9e31a8eb09f4714f47d14fa580d20194232843c9f473afc7d0c4df0abd3e7e268849e9f3b03cc1618f951f370fdc2014f9988063e5e1618f958c7a1a427c9c5af0b493e0636486ce99ff029c04e82b0992b01a403384ee990f16043394c25990e3e0464a81551849321e6438cfe9f230adc7264f8f88a6109a7c6c1c906953e2e03180650896072c0bb4f8981ea1dda7c3c0a7013a0aba7c2c5c70d9d3d0e7a186b89f071eb42004c87990e055c6084f8182a2054c5f74c2d82aa30b27bfc28703f6089a7bec1ff0a753dee0cd81449ef3152c2ca4f7781923dd60ca80b09ee703247b8c19701613dbe1ef83889edb07dc11c46f1818a1bc27b5c3f7084d3da61d883af17e13d9e14f8e069ecb14742e386de9d733ae421345f788460e522e9c5f70ba601c27b1c6b30dd53d86033828901613d7e0718e729d2301247484f5d808e009a7abc5ad0b413ce62ad853a83d709ac0f5823d04650d8605780a3044e006402942b387ae0d82156c2b301420ab2799ce390cb13cae226808102f53c8e6f585929043165c40ec4810d661bfa083c5b30b1904060838017020120561458e28901b0f8428647fb8b661fb617a85788fbb0f0477084ee86c30d841c547c58c06057a39dc7dd0e760fb440a478b80820ee43a8c35d06e91cee3ee87fb0e761d4440e85b10b1a3ccc79c805d00b63cac183878a8f5b1a3c375473b87da20543d684490886112c34f87ed101a1cec345836d07ee3c8c202476f87ea1a2420047518ede20843a886d90dae1a2434e8deb1eae1fb43e2880d0ff63d4c1f984011eb70da47194f5986220bfa7abc7510db61dbc410853d0afa3d5627886b89ea711142a283a5087213ac27b844f0b250d7e24f849d008e0d7c1ba4f518c8638e47594f499e92100a7a7c1d106953cee2228f3a9e9b144c2c94f4b88a610a27a4c68f0dc2158a7a3c05d00c23c7c7a2c3f70d3e3d0e34584029e8315142b14f3d85120ca23b7c76f0b5a20541f687dc8edf1dbc35186491e57017402f8f2a8383073c0e080b09e5b0a7c126476f8ede20543d687c5101a3cb479e87ec8f17191c3c5873b0c02201607a815e8ea31d442af854910091d4626f87509e7b0fa43ee4f2d8ede20542328f2d1e770e9421c4f2d874a1dbc40a846500b210f429a85a503361684148850501623c140e7848e8f8b01740308f2c8f5b017403084431e751dbe02e80611e661dbc3d686470d423cf23d6c76f1e661f1439d844d0f593cf627887ed088a3cee796880c9e5f0c2c19847c58ede3ccc2ac805d00c23cbc2d2844f0f8a17ec7218429101a11143d647c580ba016c0af878b01ea1fea3d6c4f10fd91dbe3d68f3b0e76017402f8f3d0ede388c3c587c5056e3c941808f3f9d4217ea79ec4f31e653cee799858d060e3ce6279876e9e6f1a842154f358b0a14842b14f3380ba017c3d685810f161504798c6e9056e3a841804f2f80ba017c18582ff0f593cb678f87fa9e571eb43c58f29856e0c02793cebf0ac53c9602e805b03620572791c0f50f153c862da858c9e3f0fdc2154f1d80c603040584f1b802e084278cc445087d14ce35585329de706d4779806e8cd7173c3354c4584e209f46224f178056012405a8f15021617962f285cc9e2b055c037464f84de0cb43274f13889605ea788c035010912460cc80dd0289122e248858709153c3e0378ef3036d3c360638f0b8076014a784c18b1d4d3c1e05c802f076a01ca782c1450292039421c4f03883e11ca780c5590b410d8e1b1853a868b1b941ba4343868a0d0c2c64eff87ee109277ec3cb0bad183e1838178826f0be40c48136841707ac119860f04153bee01183849df306dc0388ef38b9e181a379c3e10de53abe1ee838a9d470f741c44e9d86b60f741c246f38b3e1bca74bc2b705f53a561da80709cff0b0431a8657065d383e75086e89c1b0d6c1c246f98ae6107237ac40b021d18562eb86148de70a4428646f180720142377c35306fd1bb6068817f0ba217a475346e78b0a197c19846e586be14ea313c5ab1c1d183e30786268b97172c2c946dd806e0142152c26d045202dc01682450549035606a811485d715cc27342e385c614dc17542a580b60a9210dc05b1d29012e025821a843b012c10e46d58afa3a72369c0b51d2d08c602f82308d97018477946c184f23aba35fc0c91c19042e0c0810a8d7b160475146bb8afa39fa214c57f085110962bf8424826f017409b421980960862039c05b00e508ce02f82328273017409c413b80ba04ea1bfc04d06fd01be02d806e872f01841cb437d809a0df21c1c04d07050e060268380843f012c10f410f8092043a086c04902190e560308394873301841cc407180b601c203ac05b00e90b162a082c48587150416142c78a820b1a203c53f080d101629f8404880714fc20142c18a820b021cdc0610735164e2be859285f7160417d442b8afe) (ReplayFast.packedGroup 6 0x44f627b851ca2770de4811513988a6405a883c5ab220d30a66148564a26f0fe4212513588ae114c5d051338a7a3c9a5cec5450a922e72898c5470a922e9a2b0c53d0ac144be70c84caa25b155429d45c58b8a157a885c293221544ae1fc8b809cdf113473751298a7e19ca893c0f30805448631e9120a24b0fdc7c151239c72448629382c0a23f03cc869511d845e09927cbcf97080d446e80e8be6a23311542c9511787ea4332342c6850dad42e634c868f0a9a0fd422a90b8a22b080c24f4f838a7e3e0a888c53f22221baa889c0f3105d433e71c868b219e0b12888c68f2011443e7cb9008a21b0a4c703510b834a0cd2884c1b1035621aa883c5510b4144162a2857d21e9440e01f808aa2030d9429d50ffa04216121dbc06d076d43f607a90d2810b00fc04250fb83621b9a869cfd921a543e610182c0a1ef18ec31e868f0b0a14ac2025089a112101287ac5411e4d43ce22a8f629bbf377c75d4e419c823c7a63fc0f51e8d314e629851b18fd43c66148562a1df115c21250ed8606041a875c5ab21210a2614490e983360ca281bd0370669439e0978f28a1cb16c42c64ec19d82158a871c1bd0161438635090df8dfe164a86ec5af0b41393e7278e969f2316042a08f909c7f0c4475d8e3f1d2d39ae7598e6b1d75436e2ab84cea1b30d7424e506789ee419a7efc4d31fbd39467288594a1af13e426986baa1ab080c25050d38ac6434636c86350d12422a867c531080543367ca8402a197080c864c3690941431e6ef8564a17f139485f50c5a12a100a861c4e5093943063d68404a02f152c80b50bf8aa6131a65ec515197942f671c82c696f7114c22a8b7a985330a436c50bb87ee3f2a85ac3f71f96151485a50b988020e342074e4587ee3c7c7228400905b03d4079882ca16f3ccc19a4f4987ea3d2285ace410abd42ce05581e29c6338c42b250b19e52393c75850af8a320cd2856c5491511208622a831103622082855c0f51cd13d2607a8f48a15337ac7bc4f498a923d22853c373041e1282852ccb1197a164465c50a38a7a14fc53e4f7989f23de2850c3730785427e26984f91cf942762be86730db23aea84dc27f0561426607a9097880e42567ca82c6a12706cc41450918aa21692847c0d7020942367668594a117100c844c53105853cc62c08f308f8b14fc07a87c4a10f15f42a28f269d7f3afc2b2508588aa39f2841c5491e4d3fa62258fe89e1f02d4787502f817640ba77cc0b51df1408e2a590229d0f09d47434c2d8a9230b2039c02d00e53f4e2228fd29d2b02e474a4f7785063dda78ac02b1e2908c613a8230a1030f3c365505b878e416a83fc12920a9414e0ce9052a04f00ac8134de1889a3782801c0dd2005042e024810aa0d316bc8344ff1833a3fc2714c2891c51406e2d5901a9fdb00d47f64e498b5639226fcc2871bf141f602e805f1e5141ee1f09079851602c283bc5410b021b3a83ac0e9058d41ce36d855ea0e307447eb506f89ca15dc16684c8a0db37d4126506b8a92157a834c31f1fe5419e1858ff2a0cb14e41744ead80723ab223bc3e10346167c23b50638b5a1692683c043020930b61fa8412983330646168d06a0c3153c2a4854d176d417e2ad84c6932f134c26f8996a0bb031c1584ff181ca3fc2788c0bf1e2139f62a28e7d0b25416e1aa83af0729416625d8ffaa0af039421b8e72a0ab031402b4f019e020ca2829c3d9086a11da828c3a309d5413e0e483050b5e0d2a826c281044d412e6528e271941020e0208082a09300ec0285047818e015a822c05700aa028c00d8384a08711340bd50418b9a19841cb502f82ae40ba81fc3f3080140f61fb8400a077164c6f685629df300ac77c501d83d24072779c0b51de540e61ff853a9833055c0a88c18a06f1acc32e50358a6a14e4176503386b20e5a818c18d08160432817c24500dd40b60c68ea6a0570a7c19a416d82da1632814c445077d409e0ab80b500e140962d88df29df3055c77c4073848a01ca811c4f9096517262e48564a04318f4163501f8abe39ac161501d8452012a80dc5510ae9406611c84ee9f8313fc2d14fad9f5a3aca0f8c1f103de170a791c66f0cda387c2ed800702191b4e02e86d2985318d41634c15982a340c0aa8c28982b055c0a88c149c5f15142c94de3874a13aa6f0c0810785377e36c8635058118de31b8eb29b2315447174d8f87ea399a6c6c55505e23f022f5c65709530a8419a410f843e17ac08744a78952363c6c684a71b2112a66f18ddf095237826f1c4ab095e378a356cf230d59405e27c8592a02b0cbc809c65f0e013cae1838f2aa02318d4161500f888e1632806c0f32012402e7ca8eb2a01303cc734500789d2131a025c26d0095401607180d902e9400e0cc812102294006223817a9fff00ec02a4ffd8cce19da7fdc3df07153fe628084c69fef0ee47fac35d07553fce2ac85a29fe310cc7394fef813a0d7402280269fdb02fc0294feb8d1619627f4c30702ee3c4c06b8e729fcf149c29284eb09da0e4c11784251c8e0bea7f2c1c11fad3f8e34d815c9fc3155c2d04fdf8a8e157a7eec5b51c413f6e01b80549fb314942938f989faf112c2474f938ab20c7c7c94fd5832a3d8240ac4ef102a13aa7e9c3a507813f4624f849d008e1d427e7c23509d93f362c3839f077d3f2e22984249f930c1c04082629f8f))) (q (q (ReplayFast.packedGroup 6 0x29fa8b5c0811f6544d629c82e4a11b0c4484682fea1c713c4798c5411e6136de434845710cd35366db8da3065a353285dc31105f542b65be84571709040e02281028b330c4417d8ecd0b3142a656384571591401622590e49fd31a2433984011f7f13c455d4e4f81b2036c29d4dfb81ca14ea6d4c2bf05c92dd60e390e296bb11341e04b03888e10e257fc2f305c92aa675883111c9d12e67d48eba84b7096c24f820d093a011c277835d15520f6c03483070972111c8e9858d0b6e2bfc22385530a0614ec01380d9200a038c0bc843b032e3c7257fcaa909de096c24e849f008e083425c844706ba474c1ed80690a1a02ac0138141160512e61ae83db00d20c1c1d58ff7089a3f2414282b10192009c79580d702ed096e6fd84d1155213bc1ed84f7060e126c57f90c30a0612e42db858d088e11345ae83070b6e163422684ef088e0eac01183650a760e4c15a844d088e080c5ba825b0562027c0648e7302e203a416286330c7a390c37185652392471c895913508492dd61838fed04c52d7627b8b5d1fd236a418586bb23952d7614990ad23952bfe27783db0a1a083c1068aa909de0f6c03484f701560a141488aff088e0ea4013814107fa2c0e23c843a95ff3f2427783ab06ca13bc7e4849b040613441c98b030aaa14ec15a8da916ea2bfc1f58b71058218cc6f58e4316ba42ec8e74b5d957642d45ae4b7187da2baa57fc57d056a3efc57f8ac116e23ac418890a90c653efe2a084f11f7d2dd65ba83eb07da2cb285ac3111ef12dd65ba83e916a136a67f4908322ca28f44b48a7914da297c18882a106da36a2841ca4f148a0f9c5234fe9952a2da653283e714e52c0e1018b030a822da48e48fe91d622b8c1f58ac29fd315f4319863d1c8616142788b7316da42ec5af4b698a822da42968527056e157c36c8fe90ce639f42788abd08ae2afa7f4c97d23a22b125b4c2c10c7a1b8c8984b03a39645ac58191e30db20a8434e896912ce25bc85d89629607293c52a8a4d216a2922554c4ef23aa3f4427783db1bf64754107820d040613dc26891df0a1a0c1c22590e500d2475c5548b0307560d9479c82b51fd22da416086390c6a171c32b851d065e13c4561831116f13fa62a08b6905420b044de89a10c7a15fc6efc4f10b092da658083e915ed2aa60348aa916d22c0e1d4844b060e07040138b03028201dc0bb4b6987560d9479c82b5058218e431e85c70dc614742af8ebb09e215245b44b15838202c403b8fe895530c1c034829304c601dc55483a91607112c8f380b095530eac1b28f39056a2aa415082c10c7a1b8c2af8ebb0a9226da554cddf0a822c0c5548b1509e2160484151d7860e112c87291d714e20fa453151d7889601a4183856523c20a4c13180770162475c1d491e7827e119c01391e587fa10ea8f0d1e314aa291c2789148a15b47848f1855f1d7642b28f1c6df0dc6171c32f851d09e20cbc53983111469475e8f082a112ca259c8eb896ea3c329548ee8e7ca3bf0c1c22590e50a06139a8eeca4d08ae292a8e4cbb30afe47228edc4f10ac144c62af8ebb226147662a38ba6a2d7157c75d916aa3af115c73e51d581023f241d282850562027c0e78fe89bf70c1c132825f00ee37ea8e9c06907fa009a8e8c4f11f45473e1f691cd87d62c928e5ca7107d62a4a8e4cb9516f22c7c4e5853f09e23e061508f80a38f2eb41f58b6ca38b112c7ee51c39b4614546e851c18a962e928dfc489092611a40e051bd8a9215828ddc3f707ea2c428c7d18f0dd146e62a691b50b253ae62a6845707f23ae42c947ed8b6210543f6512b87ee44aa8dbc53d210546d675a8410a36714c421351b18c56195a2eac5d507e1448e89186b8a35f3e542024fb7a31e18ca361cfb70d8546b62a683f908ae3ae472951ab825e05d240ec81d1ca546a61798576a34f19cc32b902a8d5b1ab4240519ba3360cba89ec67306161b1489e8e48a34b0a2c72451a39e660b0a2f7c6350bdd46861ec8472a33f1144240519d893a011c1084ded8ac637b42ca519b8b8e196a8ccc5570b45465e27b830b1c91465615089f0a10f14f48435193853a14728c8c29f1f01463e7218426a31b15d417a8418a317115480b5171a2e201040bc518986da3e0a73bce7706e9461e24e8369207945868b0843ea30b152c59f5183853e14728bfc021004a0ffa887c0f3221d27de8bf89f7054225528bfc29f22fd460607982c6a2ff0a744c4517d814611e28bdc36d1c5945e60798f9aa2ef081c4de45b98b72198c1b75175889e16928b9c1b3066945c60ba81790182021a8b7c019004a0dd279ac5251f053c9e79a863d058214b42938f269f1f0fdc7c7516d89ce1272850c371094101fe226807f2141092614e8248a2d7151c54c516985360cba8b3c06300d20efa265c385099545961f583ed14ad458e1ec83db220d45861ec8478a2bf457c54784511511457e22a84531501457626e84df12bd3afe29e8ebea2b70f84709515980ca018c0bc4e4d8a8239328abc17502f203040f14f358dc63cd28aac4f7217d178e057847281f303e42f181b6a2a713742b2515189ca15ea8a7d0150b29453610382c0a297115c71751499eca3aea8a3c4cd099245161ef8384a287115c2c94e1b9c3608428a0c12f085543be1fc90ee8667069419950cda19a0b12892c57f224944fe33986570669) (ReplayFast.packedGroup 6 0xfc293ec26904d609b41388be917ce49f45fe52e3871a2fc401d92e197ee4b4402a52df87920fc492e8f690816412408f8bdea5bb14545f552db83f607d496d830304c94b6e0fd81f51d860982006c00d04314b6683f8bf6a5af146c5f552d5859a2fb2969cbf725a304ac5f652cf8a362fea08fc11f17d94b367a8924aa59704ac75552c9860e01dc0bd52c7a2d23ccc8a64c8598463212962c9ad062225d242bcb0d121603d45294827904e215c46780f3118d215e07780f113a9209e42b882701ea213a8f8c44723e1324e22683ba984b30949628c2319254b161968c2319494b0e0668e8c820b00f408252c1808a0412494c837108203d4412400f9d223c8c007837c906320c449480f311d14afe0718144849f13d412752bd8afa160455c51858a9a46128d4c55523514aee1828100a5730bcc17152b7818e4ad60958056a5330c4494c52b3836239b2958c0f51c9932361fb80f10805306660c8c8ca55f112c3175207889e3e4a054c0a9014a01a403292068f5b39a429f87aca347391c2154f6789e63d9a30bc2b723450f3e1e78616a27f0fe42134c918b0206c489f4c1f82aa307a60acc15192103fe09280fea527155c94952ad85620982231c02307f63c6493c8438873b0e74231843881d70aec07582c2a5573dfc27652a991620fac45052a7842612d2952c3ed14b519a621a8e1283df07a40f782c08cc719a433152a38192099a950c94101ea2e3294fc92b01e623aa94ec0f5117d4a6e27f84eca533160470352979c9e009a0cfc2e505d2067c8f081149f770cbc27b8fbaa52b14ec16b84cea52713fc263529189fe41a2947c57f0d7141be2d5906f1c914a3627b90689ee70f847b9528b89fe441a944c3e107b213aa919c55709fe13220dcc47f037138be2298e2ea36b15348da8e5281f303340c080f8a447162c131513586aa0e5c7fecffd06dd00d601a92229c7b38b41fa8e3c99fb14fc2a08864984744d467e8c22a26b055c6114c0b82ae05446054f898a6a44d2613c5af24661692609cc1302aa05446134c139826055c6804c9199222fca641cc8317cd1e967c487a4991b2fdc6468153193532266448153192d324664c81531915320e64181531921308e6118151181d33f60aa8cfc9c3700e470d42d3844e0b4c0fe5287860a05da942cf7d04714a0e0cd8f04a503107c93fc3d91fe949f60fd84bd044d49ee7be8e34a4f306740a2527780be01746064ecb830249d47658ea6a4eb04645f6527382a600b40385271860e4012901c91b122a114c48951578b62124a80ac4e5093d3b0e0638ec28327455c0c9817481bb03749014f799ef20a8480a526f850a3bbc704526d8886119421d526b844608427e2c30b0d8a3f12299c533096549a627b86baa4cf070c18e8346a4cb0ea421c526385de07241a34f4d8df63d32930c20304cd40be8178f4083bb07740ed8449068505be0c8814482db05bc0b6433d832a0cf292fc0c5092549761e7835906f91bd60c686f48bcb409c2f2810aa4a3494432b525ba22e3aca8bac30b22e94966182900ea493080c9245257861a0cba92ac66706dd494e2788e4ca4a31904925524f8a7a321a926c1311db5034e06980cd0805492e15b82fca4934324716507187ea103a2e1c581056e170a817c76f0db13a1e015902e83130624743410d823204325aec08116b902de2da907080e702dc0394f15816a3c52848c5ab2121479622391e4a48f15f4908523b8aaa16c4179923a9d1b0124746464f8306193a791c0491e4541be2a9906e821b060408650b7a16e3aca153c2a9054e02c2918c5ad088648c2922c1ab2469490e1858eb6a12315442d08291212149062ab850b0b4548fe1fc8131084d48f607a8eb2a47710542bc523988d6123a91bce6d1c7738ec75951db89a6476a91ac3f701e2100c7258e6c9ee70a147b9523386460c84058523188ca123a8d1d1a323ed48be0d88480a45b13b46fc84ce854b368c6b98c5d054a360a915c27f055d48a60328069087d489e08882e8a44b14d429b80e6a44702fc0435221862228ca8e0c54523813bce01581831de5130e261853a9e270c140e88f12a43f0fdc202448d889e123290ec55b0999486e79e8195033605da90cc20d093d42ce05090b2a42f064473951d982f605dc06b8ec4a0c341848ec4e518622394475842d585aa14ea90ac2b7241147d610391f4a427160452152118afe160456f520f847a3a5a906c22f1d2d482e18891f49f7316240bd4d93862245a26b5cd931f7235aa8fec06923f9482618882fca3cb05048f2520788f210f213fc27f050a13b2902c27f0471480e0cc8114a3ab127c8ea9201808e12728cec47f1a813a560178e9483f307e48ce51ff833639ca78dc0211e3547f61ae8026a13b14f484e410d819a04328fdc36507553ba677482e8a147150485151c1a0c247028fcc28d044d09de13b820aa3ef0c4419851f5a2d23ccc75851f3875213aa8f8c13f087547be29a9146a3db156c8e9853aa3d7081c85851e9840e08aa8f3c2071d61478e5868311159d478617491df81c214ea8ebc0a1013e0ca28eac4ef1dbe127a8e9c2bd23a5096e12d84eca3a70afc01350ad851e089a6f6c5451bd940ee2a2903a8a4b14942004b7b96f642b2766c3111ca63b3417f51cf827e06f40ba51cb87f2115c73351c9824a05c28e3cad11d62)) (q (ReplayFast.packedGroup 6 0xf245fb800b022e49d47ff8eab17e22f941c6800f0bb619b4028808f05d62f9a007c05f0e922fa41148be7097a3dfa005d2d917c605f45fa809917be004495a800b08162fe4007805d17c210d4739400fa5b22f8c04c8bdf25d6446c5f5927d0792060402485db0cda4b8c969883d00a23aac5f3822917c9002e96c8be301322f7c975911b17d649f45fb83c90302002c09d800e8017446c5f5927d01322f7c1e492d917c606049758bf700163c8c09dc38d17e24b447ff4137a2364b7208fc4c106c20e22073c3db050a4b7a04cc011256a047c08a408f87920e3437740518792015c7ff805501422fc400c838d06a6089c252837e803b0d6c82c401184622fcc1e492eb01322f7c008818125c9004604c8bdf011e032c0088bfd01ce3a3408b801700a90046028813b17ce08c45f9809917be012404780cb095e00442ed8e8d1d52045c28a821f17d607a47138be4802308c45f9813b17ce12bc27b813717f200445f0801d256a018439d8bf507b210d405890db0bb9014609d8be7026e2fe40088be104622fcc95a80af00a2017c0308be917ea0a2c21a8bfd08f612bc86d873a80a3028404c8bdf011e032c00b8e8d022e014209dc13717f206241438be900be023c1408beb25d202645ef8049051a2fbc0c585e10cf207c42ef864d015e4ad409d8be3065a062c23d858f062d07c60088be104622fcc20f843521022fd209dc189050e2fa402f808f05022fac974809917be01241468bef0316178433c80af026e2fe40088be104622fcc5fb84870276384c5fa841f210106260088be101ca008c00b801d004247b4113413b87b219a209bc13717ce04ec0088be101ca038c16f853a82772fbc1188bf3019602645ef86f50bda19c42f4813717ce06342058049011e4bac7528f5d070504de1188bf3026e2ff4257809917be0634205808f01964bac0038ea4826f02645ef818d04622fcc205808f01964bac75280e780be01845f484e917e900461188bf3079201740c48be701322f7c0c3801117d64ba407384a5203a2f945f692cb17ed00460088bfd003a4ad414292eb25be00445fe809917be061c02e823117e6012404783c507b60f842f08bf517f219c41ac840b25c60df2073c23117e60f245f580e717de4ba40088bfd01322f7c0c3805d04622fcc04780cb1d4a102c3798bf881cf039c974801117fa06245f3809917be061c02e823117e60124047801d256a0e042ec85df0d8204dc33a864d08162fa45fc8bf704f602c42748bf506b20e6c20f85dd08e6163c2438317065a2f8a073d2e900222ff40c48be701322f7c0c3823117e6023c06592b5015e0a441458bef17d20be410c813702760f4c20f8bf90a0e11ea008c23117e60f540c48be7095e02640978bdf030e0174024808f01962ee45dd82bf01ce0fcc97585df0bc23a9410e85c10ce2103428a821f002207a40f8837f0c320e3c11641898042062417092e9209a2faa170c38105c20a1c146828117d22fbc09b8bea85c30624170438184620f245f94189a5aa062219ec59f0bb90626975818917f612f41188bf317fa0f5404c812f244a2f7c0c3805d011e032c746811717ee0afc37c82e6826f08c45f9809917be01740c380cb011e3a945fb840b17f23a3408b80490bbe19342ec85f3026e0be477b814f0c9e0cac3288be283132fbc1188bf307920264118812f09a20cf497584a517be061c02e8bf30092023c0658023002e007495a85df0bc2026c32686711c3e1bd45fc83e1071e0dfc1ac8bf50312163c978847a867b4894263433981460e12118cefb07ba2fe404c8bdf078a063497580cb011e0f5c5fa806117ee3a3408b83df17fa2fb428986f917f508662fc864d0c5217d475481ed0462086414d8ef684f70f141ef83e107b62fcc5fc8bf508461b2a136c59b0a75026616a8bec811f09b45fe827b17e6023c04c80cb256a0afc19c84a5097a13fc28084c317f603841fe8bdf08f62fe437a85ed0ce20e3c1c04339811e09a4170c021044d09b613e826d17dd09ee04783c7011e008c13e84c517f909b696a808f97ce09b45f592b5003a09a496f8be704da2fac13c8bef04f62ff4047826901964ad41f08bf925e60cf419482bf17c60cac19c847f23c20b847658bdea5e709ec2828bfc8b3b167429d52f187fa47b2977c28501620ac41f08f9285ab0afc07082d4a5db0f7c95a8285192a4b7a175c4a509560bac5fd4f239e460df2975c0bd25c906262748188a56b2fdc04f92b517d94ba605d92e5a5b22f8a8efc2af17d50e062058380831306245f4438380162fa41c184a51efd13162628ffa878f4b545f7410f85b614ec37280e107fd00261e38355072d001e0038009021d037e06f91dea5bf031c05852b7830609bc2eb4f5d80be09d42ed46a98dca3d720bed2e3017a0d6402683c700c2446c5f5927d0d5219dc2ed817d030205fc5ef8be1078e0e6c20f814ca2372fdc95b8bec8d530f1c1ac866d06fe129492e80bd009a018493e911b17f2061423f840b0bae026c5ef8bf70cfa1aa409092df01ba145405080a317c22ff428684230b1e118288dd11b030205fc5ef8be1023e037288dd27d009a01841e380bd0bb219d42eb8bf725a20f1c0308eab17ca446c5f992e508fa3ffc02b8bf1013e028c973cf0320b5446e75184a50982446a972c3c70cfa3ffc5f88f69071a) (ReplayFast.packedGroup 6 0x8ce2be858115d107b60f682730465470611b84ec9e0f19ac783507b80ce41ea8d5c19b257d466e54a845715054466229845116853ea67d4855e9fcf0bb41778ee699ab06140c68cd49d7b00dc94b4e7f81f605c2729c17102f6111c8ff4c3b80be016c61d45439d7a08b2041c3bf01060eea199ce53060e24d4199854d128e153c4a285432232247c47e858909fe466c7f085a31276113c1858fe69ca70c1c729891886670c1c48c83331ca70fb44a04333860e24d449589190606242c47e858906660c2c18889470ab23fcc831844f09fe25141bc91c11c790cce183892b235624ec49a9119123e23ac47e83331cfe40f43438deb1d42394c74b8947045e4a6a73fc3070606242c47588fd056e0da42508ff7040639fa199c307125646ac49d89190606242c49a88fd0b02251419991c186d245b2199c37907ea162c2c4903d1f0638f4348844f0a32197c199848ea3570c1c88c891f233709648c1c3a51c29446e1018eb0a2330c1c495893511fa1604475854109e21bac347917b123143de27886e8a1bf156423290629ca715342ca8e5309ee115c6f1893aa10317d42675079825e4122100c23704014196273849ea0c306b491a45ef8afe160451d425d9c8e3d2a08dc1ad01de3acc2f7811a84b3096412e84a10f1613ba808c527202123960628630862f0c5c47244d98a8e13642af504d8d5e195c0d9904d1cb535ce6b98da30452360a17dc58909fe3fcc17d84eca09b45d42405049a4a20cc2814d0c9080140761ed83aa8dcf0694373501380c60982805c29106513fde15088c29f7323fc1634fb78262229e07a88a69f5f140c2754f6982623edc75948ff948623fc07a8ad09dcb38ac9604317862e228c07a88689c773b947b4885c82b704c40778e3b02b5076e06081da9f2b402c7cd4f8d9f1a4a7c07880ef14f93e36454883301ea21ba7bdc3110afa1ba436a8ea10a4e48227bac5811d7d3dce4e582a1163d351628d85131a893dc61888f789243248487e8b60914f38ec4534f699ed223d4079882a9ed303d407788789ecb09e413a8d769ebb24040d989149e9f05448fb4f43a1fa23ba793cf9505893c8e0a5843e9e430fe422b840e96d70fb41f48b6a9e1313cc8c14efd8a9a4462231c3a108c53bee05a927280130ebc00446dd824a1b721cec44307393bde17792669da7163c8e04e618aba3982314c5ad0c51066602d9276829b06640a64ecb857e4782754c5411e4d3a9629f90f69ce30fec8f74e618a8a4182718c447239d324e59d8b4b08aa2d125fec4eb09de0f7c83c4bfb8a7a150454642e1886a0b825fcc0431cc100362f48ea9001a3c2219fc19b1ec10cde19b833f0b192fde29a906497eb38c47384bf3884a0e4c6494bf18a8e476a5f7c16920512fb624b85b88c3316bc30c46718ce2023a2f0c3050bc106a60d4821a97d7088c100427b85e209ea5f4c54d06223b3c8098e528ddf16d43774be7889218ba5f2c131231d2f8e7b2855e97c303a48d5437d8a7e0df25efc4f321392eee288832e977313cc35c4b9d8a9a0fd4207869921bd2b4e2728d8c849313cc124440781ea101a453c0f502b520c627f84ea8e9313bc27586f985161432312c05f0c491bd606481e28de70adc16246ef8896124a365c2a11b491b062b6858c8d5b14fc7a146198c32169217dc30b05f5148e2918faf09d911de7d48f408343068423c41e98622165a04cc59f08ee026418283e11e4207a2334c57d2221026614881a3013119460c081b688ef111c22584768c9f03bc079890283bb03240ee46298aae11a428485a08c3316bc1a583491ee6168a2fcc6410d3a46cc17e414b828a052c0ce84388bef01ac11f8d6a8beb0d8c1c245f3906217cc07880f510d917ce45380ef14f5022606080888a4b14942b145e185de3e321e8c3d10bed00f60bb803d02e90f3e03083ce83c3027405281e0828f035c0a345dd86c60e1a2edc4cf099a13dc2688e7c8ba7114c35645c1a54a2a0a2cdc4ef04ca0f6c7fb44c788ce47c2262c02504720a2c82844c1805e02d40a985d3027112de278909c890f1504703440d89be3e841508ed286ff06ac07790b685f708bc17d4361973a0d842a485270a8616b42d1830b063e2b4c588837f05420cbc32b864105f60f1e11784ec87370c1c0ba436186c22e721c1d19b0a390e06278918886ff15244d7437d81e23d0a1b0c5490a8e13fc5cc4317862e24940778a76862f03c407988e485d701a41ec8f7085c306748d042df8a6a14e41734287a15a13b2140c379096d09ee2da83051e9d08c607a900b080d087627b84ec843318f4279858483e303ec79541e9834611e20ddc3a509dd06261488f7482fb161c7dc413b817a3bf2008c0110a1904de1cf84ea81cf3dec71a8e73088e4b2204cc59f065101460fa86a880230f6c277400f83fa089a005c00b094a026400780e717d5002e0058bfb00a200445f9800b17f604ec5f384ab25ae039e0088bf3026e2ff40058bfb192a4b645f192b5050a039c15880b117ea0cac97583c9071e0f841ac8bf906fe061423f866f0cda182c34081bb07e2045c8248f68827704dc5fe800b17f60a3c856809925b6146c8ef409980162fec028c0c725ad004609b8bfd25da2fac007d2cf001704dc5fe800b17e6416400d92e0801704dc5fe911b17d649f497592d917c602645ef81810092)))) (q (q (ReplayFast.packedGroup 6 0x30648074c258b0230cc6128ab698671604556852b0a42160c754856304061b643449028984b15fc2c08ab108864af4232852d1a0e105443a8aaf221e2ab260cc30713c1300690b817a97db110c2228b2696f715fc6fe48e58192426a06fc0df022912be6df8d83095e3742365c5b5060a3a62354c0f31f5904e61fa841081a3034409c4671883e0eaa09cc41f027119be07990888cd70c1c12f466389e23aa22f6c3691c59179627391148a4b0c1c0408266880f16b48cc43d5888e380a1b2c4ff21b50ce624a8bec85bb13ac277828b25090b6e1f683eb15550b4627f906e84e73a94161852d0a62430210dc1f5093d063678884490775061e0988f308247457c8cd8a8a823f110c1ff411d98be055c6a7410f9c3213aa04bc23d1865023e1ad8338809300e402980a30092047c706849c8093382c01c8053014601240508e81097a13dc0fa855b013e02744728eab1fda080c108849d04760da4047809724760bcc8d48d911b1a38442c38589024a4b24131900708f23c141178f3d077e10f41739247056a043c08e908304e615040c38a9f15f62c14583812309e20fe45f24187880e03d4793412396f62c3a08ec11d1962351c6728f1718a9047608e8cdb065a36941c78670823b353c28d8d38821f0bcc91d810f184a23c490185991235043e5228aed023a03d413940978072014c0508e810092382c25e849d0ab60da44728203012e043c1a282cb05ae0d1c0918aeb12fe2bdc54e84f109be3dd2091c2b50246061c53186cb12bd061e0c38ab71656062e2c084f11c39061e15a82c10c7618f434786e30a49048e52c8b371322137c863411d948a425c576410f812e00e40fa8053013a028474080491c1612f424e8eab0ab6023c108823b11ca3fb41b891d3004e3af48f692511e56039408e812b021e306445d84df12310476173812d067a105c70a844909d2123c2c48262812f025c01c81f500a602740508e81009212f424e8eab0ab6023c108823b11ca3fb409182cb02561aa429d834501ca3cac60c810f09c21374461410f99ea358c63c8f171995025e0fa803900a602847408049097a127404e855b011e025c472810f1a9e0e3c6a4410f8072084411d8fed021e0e3c6748f1718bd043e6738f1718b1025e01c805301423a0402484bd1d56025c092810f1975025e01c805301423a0402484bd012e373a087c38f1969025e1c78dbe811f0b6c928810e80933aac0478049024604946df4049811e3fb4755804918de04ac62c4049811e047404b803900a602847408eab0ab6045c05988e500b6012464c8d61019a0f347468187031606346818d530bda357a024c08f023a012401c8fed1d56014c0508e8120be126c04b8117016606041688cc7197e0f341da802f23b6086a168c18100b603342f28e8d079a3762047c03900a60284740905f0936047404b803900a602847408eab094a02cc70588e51fda0b4416e8365011e19bc70f83d50246049462e43d58016042c28a8c3086cb0b747f68eab18ce04ac62b42dd80723aac47280530166028474084a5012e04741e4855b022e016c16e8365024a04ac1ea8c97019a3a340c3818b031a34046a88d590bdb3fc494a43d58792060474680cd19650d961e481171aae060474680cd1982048c6dd42d185a204946d98d41189a36bc0c0805b071a0f52168c11705a2002c6108c470bda042a168c3c900b60b7469e8ca903024b0a08ec03900a602847408eab20be129470588e51fda0474168836519a6300467081251902126c0ab8cdd1d2a19ac04743658072014c0508e8120be047416884a51fda126c28a8c0919da0b761da802f071a0d4c047866306dd0b467558e0b05a204848e1411da3b63aac08e8cef0256339a08eceab022e382c4728fed05ba047416881211a9a33146378dd51aba055c77940979d56382c4728fed012e3ab411d8c4506ca0b740908dd504de36c2622c67104e231cc6ee8d611e2e049466346719b6234fc624812523dd0d96678827119bd025e75680970072014c0508e811d56417c252811711ca338c1b286711aca049464f849b019a356c2f68ea68ce33fb4755803900a608ec0508e81094a19c409181251ba119c624d8c451e2e042c63585ed8ce217b2622c00b19863c1c047436584e2338c01c805301423a0475581f50476156c70588e51fda311416b8ca7195a0d942754ca78072014c04e81f501423a0482f855b252a0b5c92880a31fda126c272841703ca47ec2754c4584e209f46228d3b1b563c5c0928ca699c73aac11d80971c16338c13e827119d60b740908daa99d700e402980a11d023aac82f81171c1623947f68ce119a630040928c8109ca00ac0ab841708fa3c3a671ce0b19d6338c1688da699d73aac1378cf7024204ac6754cf799ee0b746eb4c1780b6018460b436580d214ec1b28ebca35b10c41ec91fa9bb337641da8c728d97137c3654e93826246b2332c5e70cca0dba1eac35307a932b66268d411e2e32b21eac04d07aa3a4a939c3f9160d499e85692aa88f711ec2394cdb99ca0cb466d52518a7648961fe9224a46b072c225839aa44b0fec01351f185422fa28f7cf17195511ee23d85ad0b45478612b84eea3bf255c14f898aa3b708ec75640db81b63ce2244c493032e12228e7cfaf0e91341e2d684889213341c96084a084e748ec48483ed1201) (q (ReplayFast.packedGroup 6 0xde46e145c38a82170a790c54d1e41001e04a8006837302f40dc4f4d8a6e3d327f3c19b0291118e22284629c0316b47004c1780ba305a5f2c58117c9166e2cd84ec879f01341e740e78336039a2fbc2930bed001e0498006817702ec95b413b830a04ea0dcc185037138762c08e1c9fc7424c4734fe19b7a0e346e14fbb9c5a279a66fc53519bd3d3629c8f4d24d93dd60e081749e271b8c32f86df0b8e0a7c7dd8f0899f30a7c7674c83a4e62c1260fc1d108963c4c06b9286807b027c01e48c189a6137c4604c0b982a12ac6418c0b183e33e2042c08504bd3d5e07a8f969e9b11948d590629e9315142ca4f41825e01ac9434f338202002a793c52b08013c8e2218f228bc702ac2f14f0f8a92151c5424eaf9ff63abc2d04f0786e21272782c59f091d3b7627684ef0a0a0eaa4cbc2031d51036e06d89969d3315641728fe71f25272615381d906060d32307cfe705c908465ba817a81b7272426880db1fa220c206dcc9513923e7c76e804709a21564266822304220dc48f691d3004e036c0728e99089a02043074e9989be3a62266c4cd06b6451a75ec4df1e0d38de22585b51c6d384691284388023004427649c989be27247308f9f04063c1478384d1093a0da42b186d90c6a1a2464cc2c10a6210024e4c9c91d563e7a4e4cf9f0ab63254268849d008e38444e48e2b06ea0d6c26682cb00a1272626889c91f3e3af490c849d008e32541b891d3004e036c64c8e9989ba3a6275ec4d11d7938467cf84d1093a3af490c8f0f22ba384427884dd131d3c3e64a804706e2156c01380491abd384626e91051335272626f8e1113913c1e269896a9393398426989c9138226cc2be8d509e0b134c4d4499789ba265a779c47509d53846268849f093a3bcc1b88e109de7134424f855b0092451a76ec4d109393af624e80470ab6084473c821b228d3ab651e8311149d3a9e2c08ad09d4b066c8054e9992be3a3645d90fd1321021604282629cbb22447a4888e9ca73aac7ff84a29c3f07e424f4e11808e156c268837506b601242664e018ab20c9c23585a488ef3d04371865f0db219041888477241e3b3a6fec0f50d593776221858c810f0b7c007403d837e0c14223813f007a021c9434dd9837e0d2a6ebd29d134d375618290009b73027c8be476f8ede1bea6d9c325016136c623c819d087d36be47881b1156536ae00b807d1ca5369e7c983e120d11e6e177879a831307540c44d6387f23da2622c4431889358622b83f905ca0ba418581092369357e15f92269abb3ac47998ece9ab713c49474d57889e103a680c31f1a01354622a853d1aa1354e5ec90f49aa33d3428b86728def15f437b4d4d87ea03d48664d4788aa40ea08cc203223903e608c80f89a830fdc8d78eb29a7f11242494d3d9926114c22b8b3c9a77020422681768a4708bc29146ef83a21bba654c44d195134e628085030161341e2808ff907ae13aa267c4cf09d5340e7f1842a9a031564177861899ef0a844c94cf585420dfa678c5a7032a3c02677c55709fe16a262bccef07620ebc62b4cef9b720ed462d4c01980205e2676c5a522b6168a675ce73250d339e27b8ff299cb0e944184ce3a3a60ba2670cf2b22161492640c3071901064e06e819299bf14e48404cdd9996444a1bec3f506f933062258cc099b706c42544cd3a12a4022665c0f501e22182663c1ab06691b9e373848e9987119479d4cc18b5a46fa65fc0f524b5133e70c84ce8c6f06ac077863699633c1421e4cad865e08bc1498fc899530c1c0408b5d02f20e4c8a04107860a11340834ca78156027c1578ef6993f0c2c7b34c9983963caa640c08104c931e6098806d02bd31be278912498d70c0c1a8408b8a0a441a01fc08b1f8e00fc2504c6784fe3b7262ec44321c931661f58aea98ab11141d29283087931269129265004d311e0d88894988b11946834c3388ca3d5a612c4450b19306672e922e88db08bc10e4145a57a16042368a9d0afe2ac40a28ab30d6311947c9452989fe3f820a2c58108da2a742bf8ab10a5a1ac42228aaf14660514876810713c20c144788aad01ea39a4348863d18320b120a2c581257a11b454e85af0d6215fc5588ab70a520c8c0a2859f1bc514a62c0857f156228cc6f18529034a4af42c0846d153a16bc296858309ee13fc55a84d31fbe1b6436f86350b8e1474149834d060627848a689708d63160416d4145888a0e9479d843d1c020ff40a245298b0211b454e92bd1f2630cc2c0857f15624af455784651566113c2368a9d184a2adc29585210a5213dc27f859f156a120435886970d6a10440848d8d05e20b8c26892a69867160495e846d20d22a72612cc250b0215fc5588443088a0b6c5594c258b024af42368a9d0b5e163461284d109a6127c55a88151c324a4a612c5811466160461288f10a5a148480f80f51559309695e858108da2a742d7857f24b22ac23cdc31f209d11b62c08a330b022ab46198ab70a5a11b431a82c1058603d4478879b1833081c4b8479b8afe16045588447257a16ac60c858c88db16046128ab3257a30cc55b857f15621e6c32b86af188a113c236846f245e23c46238e4906160cbc2c08c2515664af46198ab70b560b6c14f8e0513c1311e28380b105b60e9403c8fb2988b16046128ab3257a30cc55b85ab0afe2ac4875830b06620cbc0d8829f11e2) (ReplayFast.packedGroup 6 0xafe64a8bfc82270afc0894b618a9a35425acc57f231d2c162258f74842345641084a75863e3a62506c3071b5524be19b8c48924302bc8e7482d829e38ea006c279001913060bf84c08c27321c51a440789fe101a308c50f1a8d131e29386c50c6a45321a2c12b1fc10cde0328069087901061858e591d2d00f6949803d094245bc7158831007647f201eca0d094200f4183900a807b036c01e856500821b6434484a106d2307c3098b61125e0fe42788b58808312847868a0d007a157426385b700820ad41ea803d01b6159436c86890c8212841b483370c222c1441684f121a229d44904041a526283401e80db0aca1b6425083690ab63ce41a283f30082099c1838b610c21131e9498a0d094245bc715803d013a3b9c29c8f23098e0c1c94382669dcf00f494980db0aca1b6450684a106d2156c79c834507e601041338307183e2d862b286e30cbe1b64344853d0b0610044978b050a9247ec7f484f105423b3c5b04a0da526128424f855b01b634f45068e1189fe48b2506c3690aca1b643448a0d183d375608481389b5347f470846118a7a3afc49b861099d70bdc15691c2983f14f45f5909d1d4e19ca5f5c53d126e1b642af85211e6924de3448f268a0713c45ad4337807a036c2508369080238b429883370a0629d449b90fd15112c162788afa925f2c14371865f0db2190431a892f170529d685d8311045e49a2497ca7512463d3c5634613a07a38b45408fd9125d140e47b8fd914710cde5258fd912090abe11182ec854b39ec25041d99c9e24220e9c2bd17d5040e6d48ee705c503260e8844b183e33aa01ec4a1256a1284715916f093e15740ec803d04fe03241578503018637549028fef09dd00f624f855d0942140c2ae9019082e0764182849f253e1574273803d088e053c2508e2b22de325419581d3020645c419b81cd02c234e42768df905490cde18284a102f60d1c0208e3520dd076694f84a11c5645bc80c849f0aba4a4c2ad86130a063bdc13f82af066e481404f84ed253612f47c481d905c93bde2508fff03a7156c64a8ef7256e074c69c84eb23e648b41d38384a56f128495b83468c27128494f8f0d094238ac8b78613256f38d401d906e838b071483452b58606402a4e4c5b5063e41a46d38e01139248aa80cd019255b0c0c953d00b0941406671b901909423254791c03b1e454a9618f85590c314a7e17792479ffe128280cc55d093e1284281c4e722de491c28085031fea4062779cef306c928362788a0ca1a3299c1f58a789fb303d47ec90d10abd274e27884f313a54a762c0897ca1eb113c7334f3b87c213aa0ecd2bf21e9070e0e181d31d0907160e281d91d093c661d28de3088a1d241f080ad196109b61d28de3037608dc01392251e323cec071826c9e4738ac8b78375244a3c8a94bc58b04cd4a4e814849ea51f3c2c062812ca0e714848394083874a378c28680829e4f3c9c3394a0d941613cc7168a0ca5070e4c9414ef389763bca943c07700fa457e69c915ea50713dc275527d8b02474293bc58d02f6072c2db42219efe499c1108010a4d349a42765275a58a260a939c5b51bb949964ba903d12ed491e27684eb047202bc7fa522789e613c44f141138ab2044a2cdc2370b35477e91391de8c23160441640a79ffe184204ec06700c6027405392ac9d0b325491546118b163bd41e14113864e044c17641ed9d0a18440f652278542489a123d1b1048d092e14e824aa48313cc86e522b8a0e14140584a0b89e613c450543218b5e0c849205227853a27e290bc3011e3e483e1179203872613ba217c55709fe20c42178e22a3f72674278855f0ac21b642c0852b0d1210044ba51ef874a205286ec29d17c510be21790dca3b713cc2788a109d830a8476051bf89f246462799190a37715fc2c0887ca36b1b942504d2d86f234b28d7c3730941466e1f683e91239466627784eb0a0e3db276ec55905ce3b9c2d24c899dba0d742774c1398263224005517d8292066c0ce85a48913122455f46e58dca40e28b0c3db1961457e276806723e6009a780c0ad1e01457606d8ebea26b0f843a44ead87da44d2661c3eb157531562328cc318aa3ab288cd11922ba06cc4a0515d91164464485515b86e2009a8a0c4f71bc5445688a88328877489421d43678a720d9a262c4c521b5143605080a30a19172e2be85caa23b13cc50e444180463c8a1c3c5391c3211041c350c789de0a2c2754de59bca431a88cc1ad03562c6a88ac8b10362222a889c5b10af1442e26e8ebe988f311c4435109897a13b2882c57f0b022b72791c3a91e4543d68b0843aa1b70e8c27750cd80c601a41de509ba1362652863cb2b07d62d3a44fc3ed07d2227a860ce191ede13aa84dc4551335425e6de83b518bd41be25091fd09dd37261cb8dc89a7b386425d84ea81930324915428b851608e225fc4bf0be9324e69e8c9322322d42220d06f0881424e7518f6f220d420e2728fc2a10347e4174506f9d460d9a342c6850abd122655e84511581076e24481daa0bf15646194f4fa42a3d3c759504f80ce018c132503b87d22b02814c55d09cd402e7f68f0d04cd320e8dd8c8297e711445f9500785423b3a800c29d13e93fee79588898a4a2394640482d95760fac565464f905a193c4444ead8a6a418a66ecead1529332e6658cdd11bd3f8e8848fe29ff3))) (q (q (ReplayFast.packedGroup 6 0x2cba284c201167e264c26b82d515de142483484f70faa463c4ff91e709e64b0431c41ad81de06b491b450984022d0c8c282d515de150459f84f90a12177c31f89ff09e61b1c2d98305201e324c2e546c785aa2bbc326c305200918fe2ef850924e20b5457785df0b6614241ea8201167e2d0c2a08c93202e1bec0838b2309e2321c55745df8a122d0c16a8aef04022cfc5a0909f089e177c4ff84e72432127424f91c5008e24bc64945df84022cfc2698bde8a132cbc4888201167e2d0c27c8541028a03d44c984d7257a27fc2848b4105aa2bbc07a8145155e0adc7ca92b1167613c49688b228a13080459f84d71cd62aba26cc2c30a62449a16ac201167e0b545a0854709a6157c36c863509ce127c1018eb1155d0b5667b899309b215041008b3f028a135c16a92bd13fd0b5616a8b430a122444557837f112248ec59e8b2f036203d485b4509a58a49c459183eb1679136627b8aaf09da08bc16a8b4304022cfc4c984bd061639245a084e709b2127c36c82031f4d12f631f8e9685ab2abc1009185056e0c4416a8e510b2a080c37d87010c82197c97690bb1d9e24441178293047a19ac4ff42d5840213e459f42018ab6350427b87d514b6451c26884bd09ca12ec4c98b41098e27fc28484f11646429c27f8b431d7637bc36c830b0c6a2abc758820309424a1c1b882ed05ca080416a80268a1335048a384d109ca2d0428486c70db63aec27f8b428a17150464345099a8213dc8a384d1132613945a08a5b098e27fc8f484bb097a156c3e987d10a3a0a8414b82a315de0c0c2848b431bde39f40c783cb0bbe193418a8eb104064a9a284cd4109ee296c8a384d1132613945a084c713fe0a845778303052614242858f93063e16bc1a681971e3a2abc9308e1ca3d318f43718564898f13cc92084c72325451e6a084ff14b62d0c24f89930406451c5a08ad315de3bf4557514781b612e4557511f8ab63c1c24e8373228e49ac24f4d4194b635044ff810f168213b4117855b01b6133c4c98213040e0a7412491e90c3a18b26a0c10f1682264c26f8aaf09da08d427591c114b6156c26782131a82080c75884b90c722d0c30f929104560a845774d4194b6043c5a087d5094200f41b4837323fa0d746f183b9026e47b45978b3b01ca350488f80f5112224445ba8e7e821f043c85f42af8a7214d415752ed8cbe18f43248f4ea5d72d5c57b8311156d48869108a44a373083c1068026a05b033481651b388aa2fa2261c84b10723ea441b42d3851e0b4c16584c286df0d4c1b74365a2120d927b6d2bd08da37da77ec2a11ab91dbe38081e88dfb13bc4908f6c8ccb0fd41c0448188a604c42c986fb0c821a748d98300881f0fd42a584551dfa1dbc8dc86fb0dfa1bfc34486970d6639a420784810066042c1bd8664a27337ac89c52e984523c346cf43bb9c3239ec1dd52e58b6a37ca971c2031c3943fe2a090fe9c5f1b6436b869d1bd638ba25dc4bb1edd4b861f5898ea5bf02fc1de4853853a0a844294eaf832a065c875436386c63aba96ec23504c92e7622b8b9c92a740044a9829f130940061509000a5b713fc2674eef815e3bba967c17b259e05e2880d10107554b661418e489ebb3d740d681ab15e5444e2aa9112a5af3a8c7b785a09daf156418f81031f25067e29a819e9acf32cc1c68cb49a8b3cf476b82628aef13942bb4d439a8a359c28a8d42a5ab20d414f883a91cb0994472826683e33c1c0f892d49827304c1c68c14a3f347e48568e48a5ab4864013820f093d466e8cd8914a5a7088c10051bd841a1282842c57d237a143c84252d1888a43b2967c1910de94b2e853826ca58b16ac7024bdd97ba15828eac3a523a93ad675a90169e8b13cc4ee4473886211ca77bc0f51e8a3bda959c0f51f36392c9594fef89e614fc8c886eb09ee1a647f74e839d063a041478e489f0b13cc26b84f91f094b062e39192a57b13cc7c2cf8523254ade29f854114b107d60fa9266a56b1554010929fa4ce3b2a94ec4f3104d44266fc910899c700e40908ce2801f089c8bf800ea50f0dc41b991d2a4d3095c1e0523987523cd4497522d972203d44a2522981ea26aa8fdca1b01ea235a18dc31b1d11473e2278be4a31f0c0c95251839dd23a0c74082e70156045276ec57d2539021e2aa808705c5064e01082bd1db9035606a81929e8318e431981731d4209447a0924aa2e304c454651598262492a89ac8a9171a06b449550f59b4e11cc7c950d188de3e4a6ecc305063a3762839c3110d8540662aa819f8a72067a809cc5500f2460a805c54d08ae172a5aec3a316b91b0e3618f089d4f15f4753476f8ede3bf27f4c54f09f23fa27f7d10707ea43d27f4c4550b953b6e0a88eda9f973fb41e1439d889248a41ce80b09f1f019c8094be18c6a19045f04f75846e320279ad13509d53c9e1d18026997b0204183844d111232042928f2b02ee08d411b80d705623ecc7f783c2925f111c8f2892e994b32f46524be19d662f849254f2382a23e3a77bc1311f1d3b9e8a086ba9d3304bc11783009c5f38bc9418fca9cb308bc2774e3b8db21b8c31a86410cbe3d3a6d9c5ad1b5738042ac922b0b423fcc2348db28cb314f432b865920e619ca0adc1ab02b5148e71f83110a4535462a48a4a9a8f15f435c49cd939a236c0368a3499a713dc2674c4981e6334a60fc5ad2471) (ReplayFast.packedGroup 6 0x2bfe82d8e95083e108c0a78fe71a1900761c780b307e20ec41d78c351afa030c6bc827100392b9e0028aa9817e30d2002c0050723031469a401d8a36362400e8d86800b016c6c283cb0722198409d80051c3236041d8839687230e3c05980a30cfa0fc41da8aa8871f360c051838f15ce361c1c88aa895cf0e3c25d86238c463622554ce0d1af9188e06385151af10e3e0598d7f018e02fc062804d07920e341c78d79186a34d46be8d8700b628b42e781eb1b1209c42ec817f030234348018cd683d7031c6bc804d0792031469a80bf186a28b42e686610c46173c55481eb206636020f5c0c71af2031469a80bf186a016c05984e91aee09ac0f585d91ad20604755812119ad07ae31181ea95530ec46c08a9789d235dc24d81eb1ad128b601d8073075a0ec43a88d8080e701cc8138d691946049475549c789d235da4a2c4f7021d22ce1d28f35087a2fbc2c646fd8dfa127a444c6571b25207e103920a8437139410d46fd874a1bf237ac179045e439a378c54d0a8a288a35ec55515fd19ae8b791bc8bf3065c37a45259c660dc49658308897b48948f6447b9c6606ec11b8f5306e6489210dc55521860dcc943853b24a2086c73843438aa615d20f8cccb111e243c0778a58839b3d8483d847a81f70c1c07d8f2b1a76035c0f840fb839a07c407d86f1068507c60f890a7192a46e47ba8026839b07c4183844d010205e40c88c95097a429c2c681bf039a16dc1368c011ebe03942ac853a897b325422683070b1a06fc04092af04b63f3411a81c0839b0c1c226808102f232540e680e501c644b21a1c1bf111107c61b88de0839b06fc8dc8888837f113404083070b1a325425e849f03e247641a181cd037e3f2411a8fcd016112f68538c95060e12f47958d3b01ae149464084a1046e456a292cc9509362d748dc44bd889a0d0c292849b1bc107c60e481f0878f48f43198e431d423c7c9078f28810b09fc042439f8a5614b47cc417782ee2b9a1a2c4d11e110be62c3830700ee4a8c964417782ee0d1417c830b152e15042c08e1d0b0a080c324920d0bf1090e12180e91d6618cc31a8ea10cae32b474b4243889a02041838f2b02f2069483c4177868a090c5db82f9064a0c2c54b8177163a22cc11784bd138d0d1617c830b1676251454b8a2d068a45645d842f985f20e7c1e38aa8873f090c5db82f91fe616b45da8177163a19ac54b82b70a8216041cf8e1d0b0a3934101865f01d2338435e439f84862edc17c8ff30b5a16242c385590b5219ac8e0881f09e22ddc85384eb20a20e7c6f191d3004e14ec7098df085f3090c5db866b0a0e0be45548b0509e222cc5bb84e922d52c16335830704862edc283850502ee2c7454b82b70a82160440f8e1d0b0a3cc472682030cbe04bc0748ce1160a2ddc1f58bb495532a5c15b8581128a0d14794813117622cbc516c66b04862edc40f84f116ee229e23192ca868b2a5c3218e39245a3aca17cc243176e141c0bb8b1d152e15042c0822f05f2229c4a28345176a43ec0d884f120922ddc09881bb17610d161218bb70ab22a5c86f9063174a2ec422783f902620d1421348a7952e22cc97185f98cd60c1c54b854102ee2c742c0910d04bd0be61178243176e141c3358a97103e0be42fc8307116638744538203176a09942d680771b5522ce335830704862edc2ac8177103e13c45bb90db19023f24853844d23a646e429d8ec71be1229e3358a971c3a080c64086bd87d62dda2fcc177163a090c5db8559152e25142fc8bb50362229c5c845f9928a090c5db8a970bf2418c5d88ba5089e0fe49168f688cd728b454b84f3167917e61218bb70616437a121c243152d165622981310bf1090e0bb8b1d0b02090c149866b1d622aa431e822f0d7a2ddc2ca8fc9116519ae1218177163a165433588b3853e28b2335c177163a0c443358e9704863a8410182930a82160429290f716ed19ae1018243052608bc11e8a2d0cd61652121c177163a0c44197865f0a8205dc58e83110b1e16041978d5d0cae190474b822f0b0a090c516825b0b291af654b85411bbd16560bb8b1d0622160454b8541128a4bb4380922d1d6618d432b8ecf0b0a3b4c288859484e714fc13943459c8e492a0bbc3450b0e2b9c5a188b3152e0adc2a081c9060a16044e38b5324c60c2c6498a2d02ee04bc35e82fd040619242928ddf16ed05de0ba817701d202049298b7699270adc103914d053a13cc7a04b5384fe0d142da8b4311662a5c0e48ae7174a2ed45c8925b07d603a45bb817d1e563a221a2c345176a0fb45a94345968622cc17781c9060a0d443778b53016e3a8c4e384e709c23c341a248b3952e2b9c15b8b911166443c5d24b3d967a38725a1cb4316ee13c45738b3b96762a5a5a1cae7152e2e944a28b4306d208c45c84b43928a1284719820317623ac409883f90c6642c47218b41845e480c2154b3f840e092259ec207138d2cee4a28581056e2cbe9588b909647325469c4aef9662297407a8912955f268453882071421296e527829f13b527fe20f8470932747ec4ee49119e6a10e2448d0a100791f5629e91231f451f4e79f88048fa30c142d78dfe8d8f154c8a846a989e6464a31fc585224215822efd0ab040114262a9857689b303cc82682d58c6a1a2426c420194b62abc1008b3f05aa2bbc28482f105de2d0444885470d52)) (q (ReplayFast.packedGroup 6 0x3e3479941c18d3e190c90b41578b5e13fc19085290aae055a0dcc44f125d06de1fb8e2e831b274c84e418588ae0fe48a592830849060681b922e82e344944344157a5364a246fc8cdf2509054e2548836828f0a8441b413b80660d5c2dd85bf0b7212642f38379205a104a088c0db0ac90436226830701021bd464041058a8e1a1425a408f81b6023a017ca79005e285c03789a70a8203fc584810505e622945658581021a0a8431b8e07124e13c41218b5a821b04440868b8a822301bc2aa8acb01fe2c241888b8f0b560c2c7e0410d80de155456580ff16120c445c785ab0616168c27b810505e622940178a17134e0a8426b837f124e38145ad84f102171b2483b4105959604145c7806f01fe2c244d38efd0622080c7bc9015171504160178a17020a2d6c07d8927134e03fc584806f054215543fb85ab0aee2e2c5998acb16fa424c1bc8d9f0d7e35241f1810b0a1e3714283905c821706bc0d382b70b02150472b8e1d1c9a0c3410281510c4a3cc2082c3e9166503fe59980ff07d22d6a07fc7f9005e285c03782f1231e2e3c5698b8b09f22b2c96880fb170a249c0988eb916f903668d4841881a33ffc05dceab094101be53c8b8d01b601bc5848acb017613dc0658b8f09fe2e2c2a3855f0db218d4067c5e51d61032e1888dec81772e340378b09159602ec5c78a790ab2032c01e850325c5032e275839309da08bc0178a170ff203ec6f19051214e249c5c291d3026214ec79483f3234502ee06d8acb0622026684e808f9bda3aec371865f177501be5658b8d01b601bc5c585470abe1b6431a9065223629e2037c02f142e0c0c5c680db0ff201bc2788b5b252203ec8538b8f124e29e475d84b91cd61b5c10180e901de37ac2508891114a11ec2cd802705de044420b928e80df160406d85610a922df2035c4f30a82081c7b6402f959613cc53c8e1d040e269a015c29f053a2572004c1c1000b1194619829120c500066c180051a6a00040044005800a3fb461a401d9b6211c2002c0991946055c0378099194601ac00e8d7d1d2a17442f4802b071a35fc6c18e19077a001444f8129024234d40858cd6805735f474a85cd0cc20ed404c8ca3005601ac6c1808f1afe001470c8419040236041de812920b62c9c486845102e200bc6c2408f9d2a174433383b506dd01d60669030800b00141ad8e19070a02b400082be800b360c0008005001304a402b40059b0634d470c800919ae048400240099afa36041d780bd08fa0264651801d03023be461a818d029e1944004860680df0004785402f87ba0b840ce92e71b0100b6623882e803b045c002c05700032aa40378d85018a34d40c2847f07960e3c059805b003a0fc433f867d0d06173c3058005037206dc0388117000200b409d8d691c4e35e414a8074800b023c65180c51a6a001404f814f02a600ba00ec3b5003a35f2047c06f1b0a031469a847f07960e3c059802b02ae01cc6be801d0baa01c200ec00501460eb41d88ff51b01001620f8005011e343400e8c3502a60e4200ec01d083e023c6868005029e030469a815119460364082408f800a053c00e809f257d00161c880bf186a01bc6c283cb003a0e3c059847f030a00146bd82d919ae01cc6be808f08be1a9c2f4810d1946026607f8d82811f01bc6c280a3081638346bf4073876a175474a400580de361405f8c35000a06e41968afe800b01bc6c2818508fe016c1e5838f0166181430686a50ca611841f88591076236246c084e91eca00142eb804d1afd01be03980c51a6a007405f8c3500de054c0ab8d0d1946038c484406f80de35f405f8c35018e35e4039801d018a34d405d8e950b9a17c428a8d89011e0b648d5833d19ae0344686408f818e01cc062838f019d01ce0378d7d018a34d41c780c7017e35e461a83b51cde14546c480991af60d1c1968aea80df00740628d3501760e3c05980c7017e00ec6bc8c3500b6360c74e8d7f009a0f24065807301fe328c015808f00de17341ac85d71af609c404c8d8881ff04947ed4073818a34d401d80bf186a360c06580c71af200741c780cf05b246ac66b8d0d00e61bb451640cf9af234d46bd83471de1032e0a7815302ae34348478ca28177060c0c08d7b05b2335a047c01d0a6e14e4050823b047e4a146bb4073822e3ffa00ec01d1b0500be0a38d0c803b00741358d7f017e30d40f58d7d018e35e4047804d07920ed40398d7b005e0cf2039c0c51a6a031c6bc805b01761734039402f805e0ed41a983c9009a0e3c20f80cb1a1a10d46c08ffd20b5032e01783b5018a34d40638d790da6130413780cb019e35ec6518099006e03fa0f5c0c71af209ac6bf85151b12146c0f58d86872b49542e8435986160cb405d83470f6909ae57f801d01460d6425f8ea2803b09ac00e43598a36361a135cd8508fe0e4200ecd85003a35fc05f8c350722188c02d804d07960e3c059818504d604ec2ec867d1d360fc41d883b5018e36046be8d790a362a5c6c3426b8c460f2c1c780c71af209ac6bb8ae70d0219fc336867509d236041ac83b124ba0f441ca840b1a1a107c0a68cd695cf0e3c05983f1076213a46c049c7883e3fd2047c5151b11002633a8008803b3614573801d1b02031c6bc827104d6271c6c4401d8796007433f86750b9e023c57fc0c71af1023e1378d7b017e30d457f808f1af9) (ReplayFast.packedGroup 6 0xda45f5802e89830da454a802f205e2a0a25fc4ff20a1123606d848d0abd12ee05c84bb01b62a5475d86d71bd61b6434e878909e229b407d90a708f6239c5458131097e414427b81231cf912fe8f683f30246109a25dc0db152a3aec25d86d8837f02e4181855f0dae37ac36c8689152212fc54a9017249e13c453681bf1e32048a25fc7890b5e12fc68084f1014e29b43e88c25005e239c6468a8a897f02e42c085471f4625a225dd24f0171030e1bc8a828107030c3c4821b088a12ec2d992d124b2020a25dca4f0f12086c5488a95094733747bc8968818716ac4b484450b1a1e2410d8a91005e2a0c2a784a3149e0c146c682f121a241a47c992d108c6416452f844f13b60de414e8e3d1b3e0da497780c31fa5128e017832b0f12086c54185ab12d22a4426b84450b1a149452f849907aa3fbc4ed44998b0202e2246c54915051196270896884db118c13641f38afe16143248f7b24123d6422c81f30c4911862a084f30dd5117e0dd91d509363b847e943cb89ce461a1e3c85325a90f0e4549125115d0e1e77a8fff07850a962a18eb083970a741038543229905be887852d2221054e101803c817300bc55981cb01722b8c26e8a3d1fb223ec75484f109e62b0407d89ea8173072c017838712f202e44f5829d02a621fc116861b0c6a460451e4153817227ac2798979053a0e1c0e5802f0a7e054c15682f3179e3db205cc0b909ca394c05c901509ca154c4bc838702de2a9417982a1079502e60e5802f078e2a9451e82a501722b54074843587ea4312152c3c7154a0c0c2d982f11cc60a94149907f06a10a960178a3d10fe03cc55981cb20960a9408043c792f20e1c0e58ab305420f1c43f822d0c3e196c66382a511f50f1e0e5802f15660bcc21a83e9158203ec47d8a3d01ea0f1c650443585e610d43d5849b03ea15546af91b915660fa43188ac107464b7a21ac97905420e1c0e58e5305e635d41e5ce0b1b490e1e55984e112f1072e51e81cb12f22acc10389eb054b03ec81d41cb947a23ec101838715c6072c559901515c2136c4bc41cb91f6080c1c38ae3202a0a940e58e52854b080c47d838715c600bc07a83cb202a10d42b98ae115662b541bc82a5198910d65708ab3196e2b5420c8379017232d425d83891dde32921e5c8fb070e0f1c571415382a6398a1e3c9090aaa393a0e5c1cb06d2128a0e5c2f303950e1e01780db1fb228f218ec2a1045907ee07a802e83972b845598dbd15aa39ec7fc416f8ff6054e6c68ab30ad602e47278909020e40ea05ccad515660bd40178a3d21062b841bc854f01720c7c0a9844f1b723a8c71e8cb506da03d456088fb00fe014a0a9c0b9063e2b9418e85550b662b5455982f5005e28f48418ae106f2054c8608dc108ae496456d415395aa2acc570837911f603d465a8cb91cf6177422b92bf070e2b6a05ccad515660bd40178a3d21062b841bc85b30bc246a447d80f5196a424c25d8ea3214a2b92004c4f909a64522002c00508ca16b42944005a46238047d28559017200247a690df000a3c747bb81cb02a61ac40fd849102de00841c741fb8b5a38047a690df0ab21ac493683fd01be0bdc1c78ee9230607ec13083091bb90e3e17b90808173141482f4073817201ca0e5d0df20be11947008fa50886072c8b0818886ef425420241538ab2001462290df20be119470086b11f4a110c20a85052456404c0048f771e3a3d34658853b09d20ff48728fd10ae63ba474082610611051e0778940814f029c0a38ad306fe051c43080a702e233f443791530db6054c434857f1772213c7118449078d054e0b88ce506fd051e67e8153014e05c40a3885d0b0221b41bb8709106e4af4427918f05e2029a0a9c0a7251a05c20a3c86d10de3f7c36d817106fe218405387d1078e029c0b8837f0892315471191bb0795029e0b8837f10be029c437886122a60e3c36b86e30d26197c432815310da051c19a81a51fc611242d68867083a12346c74147828e217a0a9c17106fe217c053886f071e219443091530dc6197c36c869d0d1220a44188ce5072621a478f8f9b02a2054a053c861014e0f1a1f8c2ad17a1029e1bf80a720490f46150929882e305c41bfc86307d221821bbc4d7106d05c643888670a9a05c4437837f0abe1b6434488651c5a0da41bb84491f950e3e1c7883682e30ddc43085b1089205c443683cd10ce21c44348db71d6a472a1e6c8b31e310f2e5dc884e86ef21ac1f6886082e321840b8886306ee0b44438437789e2219443383f50afa46220b8c861078e219c384821b05a221a4438845709ca218443388650e1205c41bb88631e0e0b648f643778a9a45ec1b686871c7a37ac1bb91550b2505c6272886710ca0f2c1af84e50e1212741b4821b02e10f2e27284f306be213c22490ed106e217c8f8885c868713941a143c787da21aa1dece6f1b650ebe1789069252216ac18f83919dae064c856438f8aba03ec427837f10c20fb443585650dbe171c35484f7083a1bbc675437f89ba21821b7d2ed0b090d6e4ee8a1b132609ca1acca33146e28d48bd8a3886af03d4139433d85b239da190c7a50e4d0b66900849e857f005c029429589360d9c8dc427182620f1a137c9ef145e0c444fc426b8a9a11541fa857d0a7e43cc3d686eb0b961b540c180bd0d320f3413e92c3082108fe1018d4c83d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa40068d8a8bbb376c2058cf28baf220c43d85cb0dae37ac36c869d08ca061444245d589be09da2e5c465110a3aec44144f59e463e6a232c8830a7a21ec2a48465000a16b443e80db0ab2157c36d8d5b10ee112427a882b1c061f444288f1310e513d644180a710f6152406d855f0db21a24855887888cb220c05c887b0a92029c43c841b21fa20ac23284f501f6214427982f71aa513d643b848d807a080c3314465a1fa20ac3e883eb10ed00b6053802d1132119427884f3111a215407d8e5d105d1196016848d11310a4e71c86db0582149c7d0402d805a16cc053887505261194710885504ee130e1038e1c88cb00b417887130b164a9444d88750526029c70e8d8d09a2139413b8897044213e4000822902150a4e05384f109e6223442a80fb25a213d4417402d805a029c149887508ca226a149c887005a215414f80a7028a0b4413b889709ae01aa016c0a7028a0a4c2d58875056e130c016888d09e20fac726889524e207c2016c58d17ce03ec222802d105e224c7db888e898721d40538713060e20bc26184f1111a149427ac88f04e2224a261c307105e029c43a82b7028a4ac44474293898609da12fc541090e38742c2829304061924906825e8987029c443889b0986080c77e88748987405444b8f7110e911de1498ece878f112c70142778baa11dc17b84f5109614f442183450b961b6c13b8005108a356c41f80a709ba152441c84c31f5a080c20e80e912523fec1e3427784ee11de27a80a70baa212c1a284dd1c6e20947ec884084ef213441d80a70baa212c1a284dd1086152441c84c31f5a11dc71f80cb108203dc13b45d58bba20fc27a85d7109a0014422857f0ba917762eb884d0bba0b4442445dd89ea175c4268005108a0d1422484a50776210442184d506f22f9c2bf85510b62029c2ee883b1fde20d493889291f2a20e22eec845060a4aec4128929107245f40988c8a8baf175c41f84f508920d14421854d0afa16c4420853f07ea177426884e510920eec1bc84f9014e179c41a84f31bfa402c412884524b217822f3c4f524e204044948cc50ae632d22f0c83b20e620e22eec4f50b62127c10185dd21860da427a80a7223e426493888248bbb210c1a284f50892163c424837909f20f345ce88448baf15f42eac843108219941a244f5868a0fb442343c7855a0f1c6d1401d87c200720bec8e502f90ede27a83b688830fec22045cb89ba41aa2dfc19b1ebd140628081368b7714fc49b459b866e36a22bbcef3246514de2798f2c8a3703d41fb81311ed245d496644bb89e6442a1a2c95f040225c41a2853710790d1628d89950402257c4b885410976132c1a2899b213615342bb897f062246cc28c86d48aef16cc18282f503920d440638f0d0a8718c425043458a36265425d834512fe1f4497043458a36265425d8345089a4b821a2c4cb0b56257c2a084bb028a380c4a78f6709e60c2c3398e490d8a46a427b83448a37257c28d883d12e2080429bd00d132112ee4af84bb1175146e91d84cb894626640a9895f1332128c4c781450996140e27884db8a7a18fa251c99912be128c07d8e8c8997036c4cc44bb92e2080465f8990894726644a7849989e612360a2915c88cb2154443881f107910c62798e1c87e313cc2788a0701f62caa0dfcb4f16ae2adc48c882115ed030e2a08bb9040e42f204cc40f0401020e04c8a930106030c0df8a91252212ea0dfc0db0106030c2528547037d0266061808301324b440838a8b11ce0fc454a80b9026210c454884f91d722a0a218cad301050fc604180c30f1207e6178918e813307e45364083813229b427880b901062a4c29e8c870db21232041c3f101060b4454843f199ba02e42c0809914da13c4527802f0a7e395c4b4409992d202642708a5e813302640418a91018603ec473883119ca0b441c98a8b01722a4c098802f1c82123204cca9501062a443c48cdd01322a4c1f8821b15150fc654a8cdd017210c427b8465149e030c4b482a1229e149c1f8920888cb11945274431949e13b46f180b9045e2a2c21884658c82195c75b89688863030c17f83f1826203ec47340998132293a041c083152a128c52743cb856a14ea041c1f914da020c54980c301f612943c4802f1fbe1b6434490a704da0f2c5454083818607e453680fb11ce02e452f8a4f094a15442d58083151645f4098802f07e20bcc54192d706f234921f8d245014d07e61f48a5e8187297c0618a4f03f22a444ed84d5086207e45488a8306f2126454985ab0aa24b5c26a8a5b149e276c01783f11fdd10c654a854b09f2337436140c392d2297c24c8a9305e207e424c8a9301863dfc93382210aaa13bc0fe8f93086245fa061c001099611940fc84a11cf62a4406192e8899707e40fa849915260bc473c849915261e242aa8e6319c63aaa232c4651e1a1282232c9db053a126454982f11ad907e60fc849905a22a4a0fcca5f08ca276c26d8a4f053e126454984e5152a15f42a9878912d2341c24f849d055a3c6c0fc8e7917aa014426584f72579136e24c8a9305e212648418a928933276c27984988983379c2368f088933130454884d30a8e12642b044c193b613cc26d8a950982151406d855b0942080c4b4829d1daa43741098cd289b74a6c11789db09e614f49488a5b09b6080c24c8df689b7036c4ed84f30942) (q (ReplayFast.packedGroup 6 0xc443cf425d80ba017c3dc879709e23cc43bc4077800601f404087e909e2111c40d80770afa1f0c02c805d00be02e47ac86490e0242d439d83a9097a017402f8237178e161203bc7c300ba01845e4843d089e3dec05c40038c1a000c09f807700fa13ac277823720f624ba001c60d070216ac0b08167010208ec0a7805d00c2017c0a6800307d61ee43f880f98f3e1f9c12e8f588007023400180910126025402e80610f861fa440d880b017213c40f9853f17962f1407c8bc08c1b0e042d5860d04ae096a306c07d01021d44250438182d6380a05dd27105ea02ec3bc87590eea0e043c140bba476112c30680bb0ef21d643ba83818b0214fc02d805f0a6e13cc6fa40bb8b6219dc0798f470cc21ea43d38799000a0fd43d9857d070202ec3cf467780b6017c38887070e1a19d683e86638c8a05cc29b460d80ba017c3b187a32162081c3a543ef8a6e46c481542f585ea18341f74623889243b2306ce63082a18343c187150c9a1cb407786610f45183673184150c1a188c71b87208c47398c20a860d0c46193438146239cc6105430680f30cc21934392460d82be17fc71c868b0c1a03d4845460d814e3ef43c2415f80ba016c402815f01e2029a1f7c78f07de188c39f43ef9c6e0bd61f7860d05ea1ebc030805d07de183417a880f0ffa3c7c351864920fa1e3a32dc0f31e8d0bd617a865b0cc61e0c32886a30c9219b683e87a28ccf106473146639e8e198c05380f10e42199c08387808ccf018402e8e4506da1df2331c06100ba3c7c35186490d3e1a2c8bc907d0e19196e32d88008cc33d4483e465b85ea1c5c3c387f5201a1ea217ac05d00b60bd43c388010fae1fd432d87a920fa190c323868b0c0245ec40287e70fa21cca32dc7f50fae200440990b90c8e194e83e87a885eb0bd42d986510d461924329907d0cb5194e328869f0d2e1e143be86530f05196e328869f0d2e1e8c3d387990ca711446c785090e75194602e80611e3e37a43f9460d87de202c40183f900ba018421580830d46192483e80b887df183431f85b307de1ecc2be86510f461dd402e805b0f8a4964392465189e613c43ad92d10f3d0fbe2d983ef24b2194c32880828ca7017402d805f20fa191c30088050e6e0fac79884f30ca50fbe01783eb0b660fbc3f146518f261e1492c81bf0e4118fe3c7863f0e7e017402f865101f61fbc87187ae8ca31e3c3b8875300ba017c10390b10f5d18fe3c786238ffa017402d88050bf63a8483e87ae8c1b017402d860d0c7e1e3c3d7907d0c8e1804311873f100a1ff231fc63f07da1df231fc6510c46196c02e805b0c7e41f415b86430c8e38e43008805229a1d2a31fc05d00b61e8c07a88051c9618fa32dc72520fa0adc3218e39229a1c6a329c72b25a21c72328c5af00b2496432881f90e39194602e805b0ca6057c32885fe8ca703d41f687cc8ca31a2c71c8059058614c420181f90ec518fe3d186259cd21e9a306c059102e18340fc876c8c1b020c31187370c1a017402d802f01ea201486785fe8c4716bc92c460d840e1d3a305c4451c45181e0538eb303b9116e22d80828c0b45c452045f19dc6099a2f0c025046e17822f3c0691e4d1786276901d09dd177688c91148baf1614726863d056e0b1c4bd820713dd0e1e22483868bab20b446d45cb8afa3e122cbc57d0dee19cc7e2459583f624fa2c9c4f907da103e1f5840e82df13cc0b744b3902a419222ec55920c5116e75980b888270a1496c43cd868a0a748ca42159d6202e20dfc3eb021f0fb410a83cd06220a040a784550a9a163c23e84130df6462c2c984f708b606fc0878af488b713dc6f184ed09d608bc70c845b0262493435186491e52298c85f8a6088b72d245698b46882708541e68311050218d434e924d0826142c91e84f315da2cc459b92d113f9104e34e924d042a0f34140858f082648821e6c28108aa15342c785970df61bfc31a86410b2a1acc917881d07da0f34522841394c629742d983ef888a4b4405d43cda4960544759421590420f340a78b71042a154c272847d0b6646347e143cd850211f46f242818afa2d848424215842a0fb4594918b0df618d452b923d164108561f6890c810b13b4008850d01090776016804b02770fb405c40bb8dfa13941e6404b814e034c442857d01760da443c804b10a211843478e2d10f5012e05d887906d20034053802d01a622140259271105621ec41683f51c5a0ddc3468f9704061aac297901522762202069ccfd03ce02e4002800d0b56154401680d309e213cc43b885108922f9c9388fdd05a2430443d882b22fa21cc13b8881105a0a8412c810106f230546558eaf03b9034e01681e7017200148dd88790d721a2c34b86b501a621dc8bd887a81a7079c05c800510fa0fdc8dd800d0b561544025870d0e160eb443d8e2d0f5a0da4861888106f2399c2a78413089e034c2d084f704ee0a04259821502750e6676d919e83cf0fb4016404b84ee1384016400d91061754016800d0b9621dc43d86d90d1245ec43c400d805a0fb405c888310f6172c36b86931bd61b7c2e38465110a1c3c38683ad0892175c43e8de31dce0e940dd8f5309ee24841fd8e7d10f210748a2844f08b6117421e80dd0bba0e6433b847b10a208e46fc800d09e61aa40f38c2d19b214741bc83ef0095003643d840b0b961b7c2e388511bf2) (ReplayFast.packedGroup 6 0x39405c84550f4d039601180030086000c01180930182114c06e87c1074a0fac3dc40dd80ba017c17f864502e6016c29b40c180ba016c02f87c90ee603043d940938046000c04980d708aa010a06bc7730f66017402f80d58f2647ac3aa40c18cc60bfa03bc05b00be1f243b987b30cea1e4a01ac045000613a46fc8077018200d4897873b0566129a01ac16902d61634274856d0ade00d477a40c1800613a403b805b18fa14541568c4e80ef030403b8003008a0ab400180230086016c06a847f0a2a144c6108c5102ca058c36040d580b6145462640c180ee000c2748045004605a40b5858d0086319c23f80c0806b05840b3812d006a378c0a640c182c203042b68d42818314548ce4077808a000c011804300ee13a402d847f18f630c40b281630322163482b856d0ad23df49028c5280ef000c011804309d205a40b581610b1a319c23f8d430ada3592022c04509d2000c02e805b00ee306c6998c670a2a348a05fc0230006010a03bc0030046010c23f83eb017e01dc3e487b908a6378c3e040bf8ec21dcc6f184530ed101de02d805f07dd011602e805f1a3e01dc0228d1c80ef008c00180430332017402f847f02da33ea022c05d00be15c4689404380ba016c02f87c3103602e43b686631eb1008e0119163008601148759107212213a41938059016202fc0cc40458086008c001805d00be01140cc80771a260bcc06a8cfb018242cc17540d580be017468a805d00be0ab4688832d0eba0a743a340958eba1e5c040c77909e63cc203bc023000601142cf84ec808b458c2a884e91c92068c239927a8087008c2a88003008613a48838e491fe249ea021c023008a0b842a8805b00be43ac0cd9057186e0b2429d40238b56000c011804309d6018402e805f1a36000c03b8e3503fe37e468784ff1a4e34bc39d85ab0aa2017403083630ae634ac2558d3080ef000c01185ab00ba018402f8e4900ee346c6948df90516343c0fb816d18ce34246828d2104520cb43a340778006008c022c5ab008705a40b5858c8047154460b802321d63fc416e40238b56154402d806100be30f460b8e3524f607fc7f88c752516316c1b182cf18da0ab4602840b189640043a640038006011404a8023182e010c875910723fe16fc072859c8087010c0018023182e016c030805f187a01dc63191d7067d01de030802300b6000c03b8c77008a025406a8c7480ef000c02d80610046305c7528c63008601140a68c05012a31d4049840b18da3834861805b00c2017c37c8c3c808701140018023012a022c02d8061015e305c0a68c0518ea43a4631804307be035c636404380c2016c63a80d518ed008e0228023015e02b48b183db065201dc7af90572259008e04a80450006010c0cc80810046154496290eb0b7e4402011c3070332037402d805f1d4a30e407c8fc91d92008a07cc05f00b606640a68bff187e11d461d80d78816024a011ce730046035c7638f2b0755037614282628103000c0cc8095060e441c0408ed904c5020602d800300be310404a9107187e011406a8c388087155404a804509d2441c0218f3d00ee3d7c82b853a80ef025488380450006017402d8c1b183a03546084043812a13a48838003060e017402d8077089a486c0218c1b183a05e4608859101d20202021c30720a247040018059032204f48218027008632f203bc095220e0114001805b08ea3fd41d59101004603740a691ff01fa024c0ce8bbf180e31c4634840901f201dc3e140f980c203e43f8881307662dea0cec09300b60354639840b181103f602d8c6518c2300c20588031012114c40040dd812a441c022800300ba016c60d8c1d01aa30441648c0e81ab1644049881b08a2204a04ac0450006017402d805f012a06740d18c17181a13a47248470812b011400191a11c2e305c7af8ff10a7502063d986610f25011607d8307008a16ac8074045888e000c183805d00b6017c12e8081008a303490d83811821020602e805f0fd2206c05c802f09e215f47ac853f1c1d01de40d8311017101160408db90146028422381410006016404a8b03075201dc06a8237004e03740218045094103761d48059088e380c8dc82f881ab0c1c13282631d8a4b3a03bcb030752111c183821101fa24bc2f882372382382403b8264812b0c1c001813f1a8a111c02c806100b6017c29a8539086e30f46318c75046e4894049809501aa03f4108409580c2016c602840b0bea31b2049c7bf10120c443d34081860e000c09f8d4500b2018402d80930032020429c8433086e31d45fe84eb18da2c8c04a80dd03c63014615840b1d1d025693386bc810301640018447012604fc183808101fa025427684eb046a0e9c1084095964624441d384e91c12098a049c141027e0c1c04980270be208dc8e0827f16460042049c141027e00948af92388103050409f844700060c1c0f1817b1d8a099c96e82b080ef154c5fc4003860e01dc2d5900f00ee000c04083070126095c953409380ba017c2778c8908ea345c68c838d0fb20fac3e54091a0fa1e4a046c79720fa1de203bc081047602340488093012a0174030805f00ee183407c87c30fd2202c05c84f11eb207cc323851f1e6d03e602e806100be0fac07c87b88c1b206c1f587f080ef01dc040825d00ba017c1f587f10f3e3d64324870103d21f921c0c3eb0fe2))) (q (q (ReplayFast.packedGroup 6 0x12841b483c280db029c1888081048601b2040c31100b622bc053883302623e34966406d90b647d4425405fa56214c46fe405b80b622d423280a71152017c92d88ac80bf016c45a8f8d00be03ec42d8581014e15041d28de32332018627b8f9f2321017e02d88b5000a4aa202ec0e90219016e006884b0622029c15b92c710b6016c450824310663adc32b8635247a22a202dc4f1014e15041e840598a7e1612025c4d12321011653888eb00da2772011c33b03bd000e0018023006b1b6408840238046190400185630a921e1483e87a68047190404686d71bd6008c01a86410006016402280fb214e0184025826d08f61e4a022c78120fa1e7a01ac641008a016c04980348047000c1d68023007a1904315820301020112011c3ad00ba080c011405d807a000a011c0910d3a190401a805900ba017c011820f041a48943ba8f590f260c042ac83ca8123000c06d8635058214b4281408d8cda1e0a040c05b00be093a01ac003006a0442025c6410bfa017402d907d0095018634e864100ba0184011808d20fa0202046c69d0c821e8c83e802281033c7c3d4402380ba0184011404b900a1c92022c75920fa1d6a01ac0450db218ac02d805f00961d0404080350eb1020636c800301b61a7402c805d00c20c0c04087930b5e3e4c4e48d01089e020c053842917ea1e1c1ea872081031b6436b8deb0d3a000c02c805d00c2020404183eb1e961e0423d878681030c0c00180db0b6a37cc25b878080971b64320907d0c561d14040875b09e6081c02540818c8241f42fe805d00b6020439288050f45020607d8e370f3e01de1f580b88097016c02f824a808b011436c86410119011600180db0abe15243df403589e60a7412640238f0e3c7c3c140079cbe3b3a001c023000e000c17a805d00c2016c01a87870ef21c84041878307ee06c46814035806a008c00382f5008a03d463f86610f5101163fa802f0f76194434d8f24806b001c001805d00c21ccc3968f1f0d46192483e87248047017403080350bf6390c7508023000e194c3c34035800e000c02e805b006a01143998787100a1fd201ac00305ea017402d8729006a1de2022c00300ba016c022804b02ba057c0d5871480971c84396865b0e05011691d863e80473c7c21583f90fe5001e00380230f26008c31f800305ea0014390877901063c940d886010cba3cbc0254023808a008c00387b2808b008c00280b9008a008c17a87970f463c9407a85ff0d161892022c02300061c92011c00300461c84396907d0c861a2c001805d00be42c4924872e8047008c02e805b00ee00140418045005d01de003805d00b61ffc03b86470c0220143c94077800e0242011c007004618fc02e805f1e4a17ec750907d05fe0c2c3c9804b9e4a180c35b90eb0087113c917402380060bd402e805b00861ca2003c00305ea008c00387290f2e06fc3df40458fa641f2003c05d00be008c0038f250bf63a847ac858f0c7e000c02c83eb0f3e086c78c40078006008c39280070e5e19243b7402380060bd402e805b00461ca43cb80438ef241f43238601006b20143dd40238c7e000c02e805b00461c9405c87752476012c0d580ef02b2180432e84a90e89008e001805d00b6017c7ac86470c02008c01a8737100a00ba01ac05d00be3d643248701216a1cec31f8003006a1cbc2a68945211900d602e805f1eb2191c30083110c7e016c31b880524761c52011c05d00be1e143be854d07d242348a08780800f000c17a805d00be1c947ac87288007000c3d782f500061f1c3c78541000e1dc402e805f0b0241f433090b10c823a8407482030cae338487b87ee800f000c02e805f0f1e1ebc85882070ea5000e17a80bb0086001c011800300ba017c01a804505e601dc7ac83110c82195c19791f701020a6c3b681b30e0d02063a78e5b0e0901de02e805f01aa1dca022c05d00c2017c6938d97051236d41888076806b155400380230006018402d805f01721d6c01a830b008a020462d8d9702c237e46a582e5065a07fc9028da08103016c02f82f303ba1dd43a281b30536081c1238ed0808b0174030805f182e346c77087750e8a081c684403580ba018402f80451a3634a46938f3d032a0bcc01a8d04808b018402f80451db20a246ca829b0e890116030805b18c636d40b082f31aaa00d60d981dc800f008c01a844f0006010c00380c08087000c3ae879700ba017c04040078086017402f800701723d6432088890e9d001e0218003000e37e4011803507b2025432b86fb008a364c0f4874c808b1d1414d916922e60c2c022870c812b016c049c05f0c5614da021c003000e37e4011803507b21f243b987b30086195c32080908087010c185881b0eaa0a6c8b98719008b068495c404380ba017c17f86410cae45a43aa40078046000c06b800300ba017c04a8023006a414c00180bf000e1d6c02e805f1a260bcc0ee874503660a6c67d85f91a21001e227805d00be3b34188854b0a9a34540d18329051a344c68582cf000e334201ac0230006010c011800300ee017c01a8093008a016c61f81611a6e03743cb81b30e1a0bcc6cd40dd8006008c049805f0182017406e854d1d9a020206ec7bf0046000c04980c106220372060c05d00be1d743ad87731d9a15343b340938046000c04980c101ca1db422a876681cb000c01180930182) (ReplayFast.packedGroup 6 0x6d62508373223e156c22292510a76088c69e83a519ca23fc2ed8def089e0c2c21e8491055d066e88f8e791e36126c71980fd02221b6431a82c1056a0ffc79c4199a2ca020a07ec19901fa157420b819b036a156c25f883125b60e9416682cb19de3ce471282bf07fd06d608886db17b214f435c84ff0a1e37420cec2370375066e0cc80db010617041f6908514c903f60ce8199010600f408886d90d3a1b6c29e8c95253613fc418819b03ee0e4c6f481b50b021ae407e89d314d606548f984bc836b0fac51a419d8332020c08886d90d12036c0da908503370fac53441998332044436c8689033606d40cd819d13a6421a0cec19d0332066c0d1c1110db21a7436b8deb034606a20daca8914fe29cc8bd8a648353044436c80db0a7a19cc84e9210834713c45348a6b030a29ca0cec19b03320444371865f08863f740ce877b0eee1e548038742833b00f410681950332156c08886d90d1219049289225056a474c1ac84431fba11041d4825b1d3210fa0cdc19902221b5c6f586d90d1211240cd81a3192a0e9423d819c8347066c0cc81110db21a2464a845f094222441b4837323da0fcc20089d514b23a9c25d419b8332066c0d181a90afa06d422b89d9097629720dac57d13ae12ec10041a994ca029c4ef857f0975068e22481110db21a7434480fb1fba068c5448a7f12de029c4768a55033a15247348ec10726054478f41a382221b8c32f91dd0342115c4b282a11d9e28e20d0c1110dc6197c4b382a11d9e28ea0ceca8914fe38b41b487dd0941066e0cc81110dae1a4c36c868903362a2453f8a650a9241c41c68e2c833711242ad81110db21a7436d80db0a7a15f473e84f7192a13ac82884cf07260894111819b032a3f748f683f30d7210942888a81149a2fa451d419b81b639f427b823909d9066631485ad000a156c08886d90d3a1a2494d840709fe14a44188199089e0e4c5f38e291c32128494a836907e610042128a76833313fc275857705ae44020cac20f214e00f206ac0db098e0a4c27b862d01a9064e279855d04760fb44cb929302ae05141e680db09e6265c01e806b094500ae279853d0056020c08886d907da0514339402b8056036c2ac84f30a7a16b40c98f130cb2158c197852106163eac8c84193800a14f4526857f1f6235442b1419189b614842968e9e8007000c9614179800616e20b5c00304d505a6001861482cf000c19c40138006004a04dc0030135059600185bc81ab03542764163923603bc7598ab882c311a40e6415f9d42390c0988b411e510566511800309e60a7c24385410b0a197c81581830d9e05cc23086a1100e08040ac919107d202f41f184f704fa2d9c2ec84ed09d6378c2e7822f07262e6c6f3906d1df63c7c5c04159840213844da414d8afa199209ec36d1ead04b691d80d0821b40344bb40f9814e15443f683af014d02fe178831f017d037691d81f9194e43d2062c0a7018a037452e810d01f603e2086c10d239a2d12086c0b314ba0d8408640e58abe1b6431a8eb101c9043655884cb056e137c7d0901f0db203a431a86410582080c01e810d15dd047605080a31629040e278913281fb13c48db40f996622bbc86940e591f243f456440dd814e02cc5a440d7821a397c67040d5845e2cfa062c0c5014d03362d69066818b280452e80b3169213cc0a284cb040e1f52059c0b314ba2cc40a285ab068a0a8406291a9247613441008b4507d62c940358a01258a2bbc92d8ab0818b297459888930402403455840bf8b5615442d2819323f2040a059c5ab0aa22bc405987ed15a60c7c83482f1072102ce57882011cc62cc452e84191562496c3cd8aee814f2d2c4df80a71766138c2b286d90c6a02fc547803d17123f6449e80fb016628a2060c22b1d6207bc13c8319069e087a05fc203137e029c5d984e30aca1b6431a8a8f1d622b7a05dc4e1039502ce8f38ade814f029c1f68baf07d20e1c5b740a787da48ec5d74095847e128203ac0f305a901ce27981b1234d00de6b585f7048235b2014c075208a00dc0628d4f018e36940598fed18be370c02683c900ea01547558fdb1ffe00a46ba8cbb1b7a425c7f08245023a00b41a28073052e06a203acdcf006e013c0628d4f018e3fb462f8121024a33a465d8f171b4a317c11d82451b3a3b7c6ba403780063fb462f805700a618c408b80371aea32ec0538dd3012a370c1e980750ba218246e78121025233a466a8d4f023a033420580b51d0e3c540da8e911b4a08ec1958269055502566e78053006e32ec785801b00ae3fb4094811d012a0e12053c0571fda014c01b80a7197602ec08e40a780a6006c05f80a7070a370a05fc3dd014e370a05dc1291b9d01d608b85e91b9e048403a8ce8814f3c2c6de835300a600a47f68c5f076a3a541c68394812b0f146de8c5f07ae372c84b835520823a52049c41b196d024688b845a811b48a44b6408184064a4a036c369243d016e05381dd00da080c02d8f8d0de618ec34788a91cd222b2036c4a106d2016c41980a703ba0adc7ab88a880b7016c4458e3703ce22c202dc00d00b601b445088af1152020410184a106d231ba040c06d1142062c053406d810220cc0ee805b115e029c195806d0bba3edc454406d83ba01b445a80810ab220cc02d88af014e16b428d88a8810303ec42d84f303ba016c0538e1d0406)) (q (ReplayFast.packedGroup 6 0x3aa078c37f11c203c4533421f8b06160475485d48433055c2f9929d0a8e134c8148bdc81a7388c10c81570be64a742a384d31fbe158436c85810a561a24069882d11ea449c46d421981b604045e18e23042a084c1018ebf1852274a10ac2130b5e47bc6124213893e157401984e684230cdc21d42098256338a0ffc215010507de7588fb883e7493406241ef806a07bc07d878d12d63af42b286d70dc637ac32f81f30c1611ec54c41f391d2336c52841ef8a7a29bc2788c87147d07a61fc815e817702ec5b283e9040102ee54280bb01f624cc5bf80f515ae3e541188f5b173102ee51089b3150a081c10080bb16260a6c270813d845a186c310862b0d9a130205dc9b303e62a140f78201027a02ec510413d83d208045bf81f3150a49c43118933027a2d920f7c1e903de2e9c0f98a850a8215f40fb8a21043245320fbcb7f060607dc5b28b9f07ce08020fbca8503d216cc6128107173224cc1388ad683e72a1415b8ad683d32a140bb8b7f03d2288408890fd0db224cc31a80fb007a080c7588ad683df398c0f78b9f017f105405f41e989e63aa410389b283a70bcc6af408183ce2c3404080331615066e1019014810329242528a9f03362c3408886d90c6a0204758419b83a613e40cd8b0e83a7074c58681e795da04b40f141d383a62a7c58780db149212e410184a52525074e3de8a4903a613c42798afb13e603ec853890304da2a7c583819b161a044436b8c8302bd074e0cd8b0d0a8e066c58681e70a5e044436c86351492129487c92928337066c4c181cd03a5079e06d810517c6044436c86351492260c1148eb1153d074e5248a9f056e2bb40e99271017627ca0e9c005160e2a7c2a885ab15da292448181010c9e45f491b81a51fda3ffc8228c12839b48ec0cd41a789e6130a0cdc02f07da2bb2087ce4d0a621ab207ec52705823c3a065c1a713d2279c1b48bf280ff01fc4e940c1a35e00f2019c0fd021e00cc07d819b0b02044436c86351d6206bc10184a106e60da4448911f089a156c36b8deb0d12190436d853d0d7207345098765250e34f488491ed099e384427b911d2296032c50a80c113e5073620083f30ed647b20d7c55d040e12ec251419b81fa00cc08780fb02221b64344819b040612841b481a7040e25d427985ba834f3eec4f2419b81fa00cc08780fb02221b6431a82c10a5a066c55684bb13c9066e08886d90c6a03f43448033021e03ec16082b50a62156c2008369094239e478d845f2071043e07e855b02221b5c6f586d90d3a1a2431a80db007a080c758810f15562aec55e8e691c5a03b407b836b007a080c7588abd0f421e741608191056a0ae49138013032a083433c853b244a2afc0f38ac5009215da087c48d01f900ce07e81110db218d406d8033007a080c75880eb058214b4293810281d72aec7ec88f2806703f408886d90d3a1b5c6f586930dc6197c01982030942066c31a8373192a22440e980eb021e069c15b8eb30b02190436d853d1772321c0f481af13063d3c0e689ac83d31124250928706e6127c2ad81bb253a0bbc8f6910901823b2c8da41bb88923f720d7c2b702221b6432081cd02221b5c6f581af13e62c3c8f6847b07e6057c58341af8db218d475986e30cbe190436b84a91e9e054479491ed045e0fcc0dd815f1711069e2248975158e081c104820513ca3f7454f8eb709520c2c0d781a7080e2b44189847b159242a479083cf226d043e0cd802f021e06d61f68aac821f04440cd81d3005e1b8c32f86e10d66043c195922f1caa336c227830b19de49d2087c1110db2066c29e8c8709e600bc08789f314264a44308911c821f03f401982031122044436c84a1033618d41b98c9503a63acc0179287075a1b5c8f683f303d206d408781ef87da08020dac55b0dc21acc36c869d17060e640da80a683d3057c948826d160d074e07e80330406224408884a103360dcc64a86e30cbe1b5c6f580db11ea248c45e890f0a92081c46791ed07e6170c0e981e387da00ba0e9c4491fba240c75b85230616101c496419b8066080c250837306d2224407e81110db21a2406d8fd90335073617d8be68337100471683f30e6247b2060c55b24a20ff411181d3045e3a5c79483a5061604bc307843c806703f408886d90c6a3ac42ad819b032a0b0415a81cd041a0b1c190925105720aec29383ad0dae37ac34e80db01ca078c01980c11fb223c439188f711720dac009867903ce23fc96d92910426103447741e788ae452c27d8397226d03060cd81110db218d407e82c1056a156c75882c70a4e06540e6820d0642494428085f501b6039425286e30cbe1b8435986df0c3e1a7447a80c112e9078e0cd81110db218d407e82c1056a156c75882c70a4e06540e6820d0642494428085f501b6039429884a50dc6197c37086b30dbe187c34e868924ca100447a80c1958e0e6401784491fba2a7c75b82a11d8210340c180c10426115c2ed41cd8336065407e81110db218d4758855b0dc6197c37086b30d3a1a24250836905820b1c0e68531056a149c8da9265080214ec47a8ac7159203841cc802f08923f7454f8eb7081a0c2c1099034839b044436c86351d62156c16082c7056a0c840dad2d324a1066e07e81110db218d4758868901b60b0416382b50a4e066c2508369039a0c840da41cd81ca40f40c884f313c9) (ReplayFast.packedGroup 6 0x1004487802f04da07ca075c035068a0a8426b8145256e03c42788aab01d603f452b40eb868a195c92180ea81fb18d43448eb1040612841b48b211c5a0802075c03521d6113c0a285ab068a135c15092b7094a03ac07884f10cae1a543358b2123f203f401692b9021208042a7813881fb0a846639173121a0f1c59340f1a27a381a075c145006a02fc4fd89d109e244f424340bf9ece465c8c8402b806a129473180bf006a1544015830505e20c7c07080fc805700d401580e1992a07e206ac14501c100ae95b834509ae051401589d1251a4af2015c035068a135c0a2802b04020354070c29d00d503564f08cbf119501ce52292211ef100d601a849900e5032e354846d0491030610380d480e701cc01a81110db21a2431a80332526139c101849d05823ac41b4853108022ab2039c03513a200a45328033006a04440398a4506061b5c6f58a61040213e48c5914b010649cc52e4073865600d408886e30cbe488475b84ca806b298c060807312320fc401a8af7028a032c1838ab704be4bac9578de48197281c065807312320fc470e8ab68183030455b40cb840e132a060c073123203ec0708a0680e72adc039803515ee4bac1a28eb70cae18d40654073956e01cc5a78005018101ce0a7803515ee15043f0814500e6281c07583eb114e2caa075cab701832d241388b36806b298c01a89190182281c59b80f509e63e4455b40e1834e132a060cab701822d3c5318035123215040a28b37247a38e47aa81bb1655030606080e116ae2adc2d78a63006a24643058b490ab2146c59b40e1806a246410081bf156d032e91e8b36806b2adc1a28a631c6e00d45a780fb01830fac5954035834e281a015c1e3006a0d1452c87cf005500d60da802e8057069c0fc89fc805300d408886e30cbe1b6431a802900664a4c101802b1d620304065802f11ea336c4ba40cb80664a4c101802b02221b6431a80350582149c29882c700523aa4758869d0d12036c64a80f701ea07fc0c984f111921004075819504da039447b845101c1030601580332526080c05280350102044436c86351d6202947a1402b80660444371865f0db21a7464a803500520294041802b018206540658a3114a223742c085470206291c1368a4d249a292a065c03502221b8c32f802901061b6429e80cb12b622dc0d890af190d032e08880332526080c36f861f01b60c72060c949139e336c463407f81063a5c05c403582221b643448559006a03ec64a84c501e201fc06084a123a60da481f853a80ff00d407d84c5192a044436c863501b6080c8cc83a50322032c15a91d3058201fa065c035014a044436c80db0052080c07d9199074a064427980f10c6a07fc36f85c70d3a1a24315814f0ab214ec1f98403080203a41b480cb1d6227645f98146819713cc07d80ca81e300a401781110db214f40da85810ce613cc1f689fc81a7141409b403580521564069803d023a080c08886d90c6a14f4095803501e2184a095cc95014a044436c8635040607fc36f861f01b6083c106812b12c20c74523412b82221b6434e86890c6a434c75882c101ee14c415a840124a22afc24480e0823b044436c8635005200f410183eb03fd03860ab8efe81a7044436c863501a616042968a3702a60b02069c1110db218d429e867301a63efc0a98eb081a713c453340298052034c18380e108963e2c7da40e19c02001408e8db281a7044436c8029000a157429e80d30bde19cc03c89d281a700a42ae803500f338040028559192a36cc05081cf00f239bc6609287083a034c37240df9fca3f5c1ed816d1f6500a62d680a50052037c1848df281bf037c01e802902221b6406d8203000a274c0c840df805200d601a803d040614f431a82c101e214b433940298b5a00142ac80db02221b6407080290b4a113c06f803d04061a740c884f111c228d4534923f14d500a6052800501b6044436c80e1007a080c371865f061600a40d280df03220cc42788a4681bf00f410186351d6203ac27881908053038478880e1007a080c002855d0bc202942d6855922fa044436c86351c02036c01981d90052037c17b838f190a0ad4160819109e22382014c32501b602942ae916d0b5a00140e1849b0b3e122c095802881c316b400280a50aba15642248c951b660284051807b03ca38541ae80331be64194943800f04aa46e429d8ecb09da038417b82ed03123c120c8c53d0ce606442f741c389d649fc7fa8f010b4d055e1f28eac828f238c5258ca90982275a04bc147010500de6b58037012e310a089d069038a044c0e18666822707146f280a582ae029464a89c881a739fc7af8dfa814b055c1819291014a00f42d7831f0ab2034c2ae8ced069a094c644916c814b3e4c18f85590b5e055c18180d30aba00cc87a8ced0bc602941a6800f20ca094c08990db2371055e2ae815720d2141c8328f1b1d0229d42738e1e842b020c2c780c50a362452109c5a507c2168a07ec5af06923e1c30c40d3842a034c177879b01fa32548c740fd82221b6431a803301b600f4101853d220603f407891330322321c4e68bbc81e3274c758922681a716bc92c80050aba106c1098203000a085406980f101b604442ac8f930db2113c21686350a76116c30382b517ea0b141f588e081e3084c10182150432087c21785f30a8e134c5f880f11f52)))) (q (q (q (ReplayFast.packedGroup 6 0xb4023800300a201d459a8b5501e600140398b4680eb007401a85b10a11014601a82f1068a007491d802d008e16c4001805115ea2ad467a89170896380c0d38a0480a3080401a801d247600b402390152186080c1b482d1167203cc1fa8376808f00d40018a61008e0b445324047808e291401a800315a62982023c3450542080452c8035003a48ec016804711be3ef47f58cc6808f00d400e82010a9a0cac0018a610aa61dfc519922117d2453c227845709ee297462e91e5060e405427290c31c3e0144264401d803a000c0158a61166a2d1c023802d01e601ce7ca8ab4808f000c0158a61068a027400e800300562d1c59a8a61169a011c0398b55156a000c77b891701f60fac5944073806a000c5a68b4714c21f7c06e8af5156a0fac9598f951652245c07480d6808f00d4179801d000600ac5a38b3514c22d343ef80471b22037424d8af5156a0fac9598b291bc2245a023c203068a00d4179802b008e00ac0018b55041a083c01a8b4d003a2d1c3ef8555040207d486092b51ac20a541f585e71651011e0018b55006a29846c68af50542357455a402b806a1554861901509ca0124266401d806a00742d5802b09ca03641a1402b803a00d42d5802b07aa0d140018b4d14c22cd4070891715ea2ad407a81b1054242da015c035068a000c0158ad3013a2982015c035003a16ac95b8003028a011c17991a90a1200aa023d2b7003a106401a85ab0006051480d83430057134457a80bf14090076023801d005600d422380a921864054272821b067900760158035003a011c183900f0ade00d486180fb05b23bb41af90bf05a64872023c02b006a0074179802d05e2051408081df03e23d74023901509ca080c64e851721fd011e015803501061dfc1f5821b14ad00ae01a801d05e600b41a282f100062d345308b3515ea06cc03a85ea803b000c01a8145003a16cc569925914c22cd455a8345122e0adc0d392b1140a13c4015401d806a01cc861901509ca142402385870152086c8b78eed1c560d7c7e890bf003a166a039c00316aa2d345308b3515ea0d140398917010e03cc04c80fb013b28140d38ab48133000c59484f102d60802043c00314c205140618a0501f62ca4278810e80e7000c5aa80f50362185c55a402ba5a22ca2001c073000612940158035028a29942a08087165a13c41f5858516a218f4938923b02c600b2043cab901f63c6448d80c504e22ce2039c02b013a13c41a2808700e603ec5758f71155501ce04e8345010e000c03984f10132080406a80b31ef1035601a8af3153a48ec15b802d221e079a059c03506220a8405c88f1247600b45568cc700ea195a04cc0b301323de2059ca9d01d6240204cc47d094a0c446d78aab09523c6432a91391561021e015809d09e202640438a5701e206ec0414087813200d401590ed013a13c40598bed010e06ec4868b25155609c45904087810e02e448a827101fd02ce04c802b006a027427880b325a224340758aaa8167026400180b301aa2ac4075891281ab13e42a584530ba6405c37d86350d121a7406a8aad09ea23c206acc95094a00d47598eb103e2080c2aa822103a6128494391b4816702640158303013a13c427c854b00061294042890d05b62c941178480813300d42d9802b013a13c427c83c7020e2c9c04c8b20813b00d404e80b301aa03c4083916481e328cc46f80eb837e0802059c0b301ab150404e8fe9040102ce0398344813b027427c802b006a0d1426b80b324e201cc01a81450a8219cc362851d24760a843278f91153902ce1a284d7013a13e457982a10106042c05c409d806a00ac1a284d7060616cc27c854b256e0bc42cb4087964e11145a2402b806a00ac1958087053e02741a282ad09ae172c5e68bd50ae62f4a04ec02b010e0a7c0018145068a135c0358a64810f00ac001834514123de418889e080233dfc147801080574adc04389d1000600ac5324087810e0d1426b80d513fa027401689fd040240344f0409d806a000c50484f91cc61054100840f1405021e52289f100062be42a0802b8b960d12001c14500560d1426b8003148a021c1e6806b13e1021e0158003148a00d42d585510b1e2a740438af3000a49c406289010a362bb2043c02b000600d454e8087005a29143db85ab07d62bac9628901035a03f40594087948a00d491d81cd15e6080492d80f5120203ec62c4003806a16ac1a2802b0aa203ac04e86570d2a021c9628eb709520c2c0c190eb089e02f4078802d247636bc100830d0a9e000c0d8802f042a1f6c07ec5251849000e46f8915121e0f9492d83f500061042078c2a1198e237c47882b70402443c4874087813a1a5432b8035068a135c0a28eb7256e0c2c05f8e4921d6141c22780d1094a00d417989fd0402021c2a78dd4813b03ac1d68035068a0a8426b802b094a051431a8689013a0ab495b80bf13a21d7c07882f313fa08048498d9f1cd2153c1fa837b080203dc076816702f20ae436840f193a200b44fe866f01e60da486a82c6813b1a74075802b006a4b1404e877f1466237c85380fd2476020c100924d01e103f68538035258a237c519877f0bfa00b40d581f11cda03c61368a5c813b00d49628689013a23c42ef8aac813b429c01a92c50d3a1a2431a85510b1e3ac47598203094202741b4928703e214ec91d83f30402) (ReplayFast.packedGroup 6 0x44436c863501723ac4101803d01f606bc4aa40fd93522b348038b9281f323b4521924d151101ce00b83a5244a01cc70a807b073903c621c802a81df16b47f940eb861e0cc40bf82fc81cb0a6492b40e18a7a19cc84e921281bb0db400140d9959e3e4453e40c78a821ba2003c00724290016002841501a102c66fc901924f50016313800505e63ffa045c5411f0100162508627000a154478d8e79024e386c08f9156800b001491d8eaa800b001406380050826022c73182b081170014045858b0906413c88380b1015a4bba058c58b209e104c2a88c271d9202c2045c4131c460ac2002c55101b20984070800501163e3c06c92970aa20984070800520c603747ea8c1e800b0014235816081c3036494b85b124be105492340dd81623d848d240d981b2112c2248f1081b3036420a8ef481b316c41e3923b0b62398c0ed84928193292c06c80c91209036652580d901f627d406e82071309037655080d901f610c44fa40d980a22bf2064c0d90192020206cc0f5010101767588eb30406017206bc0050055032600180c909e22bf45508271046203567ad802a819309cc087836906da15fc57e80c59c6600aa061c08311d629049268a86818303cc05fd01121e102ce69e90c0814f172481e409d888a00aa03acf1909ce461c015407388ce050c108406f874e3cea023c35f1fa22442015c02b00e6011c18285b31bfe0bc46ec806f16d6000a037c6cb04f60324938831a808f01bc0018075008d01be037800300e6029c91d809c814f01bc001802b1ffe128424e820309a2259c150822d0c36188431586cd0982276407d83e914d501e626a800280df01cc03c806f2476000c05383e9070e283a053c06f00e649c401540958622097a037c07900de0254001406f80de000a04ac02b01f62daa03cc09500f2000c05384e107da26e2053c0a70afa150464f80b3014e0a7c11d832b055a02fc6d640b3814e01cc26884e5000602cc05fc311027502ce279829f07060fb427c8baa80f301cc04a80a70afa08ec2a0832b055a02cc26884e500f246fc4dd40b380e648ec0598277040e3bf40ee40b380e648ec279829f016626bc33489a48167000c10384e11d5635ba04ac09500e616ac11d85550a820cac1568075137202cc13b84d9134902ce14f85ab23520bcc26880b2812b163c04a80c481672f3c05f409589c201e6103829f027901d60968072805b0c440168e3e80e700ac03a807302221b6431a80fb007a080c03c8095149a3ac4551407980e6044436c8635005603ec01e820300f2259c758897680f301cc01580fb016629ac0d08078816701cc01e820302221b6431a82c11d6214b429391d1157d01d603981110db218d4059807513b23ac44f440b380e602cc04a8073149a03044c340b382221b7c2e386d90c56036c03a84c0812b00ac71b8095000601bc03980a50006029c26e8bde812b01cc01580fb007a080c05280a71c6e025405984b900ee2afa059c02b01f6066204ac02b00e603ec01e820309be267c4b3818b12ed01e61f480c480e701cc0288b6c80e7000c01580fb144e01cc56e80791c6e2a348bb8a8d16320a7c6ae407380e6031403cc3ed175901ce0538079005501461f48002805700ac0398add00562a3449d80511d6618ec5cd868f1cd22e1a015c0950056044401480a701520c4447c40958056044404a8029014e38ec56490fd012900ae08886d90d1202540158907010242ac58840a98afa14f436c86d70dc619cc6f5865f17763d2204ac02b149a00a405381a9011e0c4451d4073825a021c04180b912720adc5cb802f04620da404a406f87da2892023c3ed162d00ae054804700e600ac08880a5014e15f436d8bfb17722762023c04700e600ac05280a70afa044436d8bfb037601bc7aa8a6a80df01cc0158047037600f410180a5014e151406d80e4808f011c039802b02221b6431a8083127202e491e806e808f011c054c07300560294053854501b6039403ac20300664192023c0730056029402380a680e701cc0018075013b0fb4041407580e601d40438939017232fc5cb4099a22e48f2043c3ed000501d600183ed01fd01ce07c858f000648ec178807300ea05c40ee88a3115605340d3889d0376216203ac10100ea0c5c07780f3124901d68228fff1acd01ce13b89af12ce04344d2402b80e62a3456e82b7220a00ac49d8b87256213c40dd8b6c80e72eb45468add005624ec03980a7037e2e6a039c3031022340408d805a8057289c5468073014e031456e82b725222a3401581cb137901ce4de8a2709e62fec6a38e39151a479c56e405181ea2e1a023c281150100d62be91d0805b151435d8e6b0972171427e8031047a082a005c1d9001500ae26a84dd02ed007609281291fda3212001c01d00a238dc0238073003a00d40288e63082a00b4100800303e23acc31d868f00562cd47de891680e7007401a80511cc6105403981f1005a08040238003156a23c45568fbd0d2201d48104073803a38dc028c073005a01441004073806a48ec00e405180a201cc0238aad00ea3122028c073010e0d14028804700ea3bf2043c03500e6154c00e85b10132105404385748133011c039802d00ea3ac431d868f04024024576408780e6139401a4075833600d2039c003166a011c00e8035247600b455a900d0401014601a801d2476)) (q (ReplayFast.packedGroup 6 0x16a0f5c05d035e13c407d814683cf00ac09184f1035e051c0ee80fb010601740dd812703cb0c44749816280e711241d28f1908c63ebc03941dd835e048c07d81dc83c7021c04141dd80ba076e0df816283a7081c08e419d81ea054a039c19d00e6009a04ac095017d073e2ca80828233190431a8eb102323a5a0a0c1410055002600492a081b3002406c40c38012030a04bc009012d0116004804482b300240ac408d8012023202dc00900b5073600485d68397002430241c5801207aa0e1c00906b506e6004826e836f00244c94177801205da0dac009155d06be0048f44835b00248fd41ab801244d20d4c0091bc9068e00491da83430024119419b8012477a0ccc0091fed06560048f72832700247c6419180120cca0c7c00910ad063600491e283170024895418980121e420c2c0090e7905fe004881882f30024411417180122e020b6c00915b1059e0048ba082c70024543416180122a9a0abc0091635054e0048b5e829b00245084147801229c20a2c00916cd04f60048b00827700245b941398012230a09bc009123d04b600489408257002446b41278012294a091c0091481047e0048a7c823b00244e1411b8012272a088c009143504360048a2a821300244fc4107801228ba082c009163d040e0048b7881ff002457440fd80122ea207cc009172903860048ac281b700244f740d580122b3a067c0090f61032e0048a9a8183002448540bf801223f205bc00912f502a60048946814f00244d040a58012288a04dc0091369023e00489dc80eb00244ab405d801223aa026c00912d9011e004898a807b002449a4035801226aa019c009125500b635c86e91c723a8402e402981e63e42006c0490411002602380090052003453f81110dae37ac0198a7b146e00d407d8a67213e42d41f5844f010202dc0414009809a003401a804701f600f41018033005a036c25c8acd00ea02e471b8fbf0012020203ac04d01b6003401a804701f600f410184b9198501be1e3802e809b0034023803501f600f41018029006600b426f91310db218d48e3400d806a011c07d803d040600a408886d90c6a00340ff804d1d6201bc1f58ac4809b011c08886d90c6a00d407d803d040600340ff86d71bd600a4019804d00ea2da402381110db218d401a80fb007a080c00681ff041a06540db909f037200aa026c3eb0099003608886d71bd61b6406d8047006a03ec01480331c6e023c08886d90c6a00d402380fb007a080c04d80c10019026e08886d90c6a00d402380fb007a080c71b802904b6095c22583070aba41d493b406f82221b640238635006a03ec01e820303fe02fc07480c1001a08340ca8307005206dc0158e31125e01bc23c4075808e00d471b802900662a6404181b703de00aa004c2a10011011e019855d008e139c16c404780664a4c0148edf09da14343184035806600a4023803d040601d40168e610136230489886d90c6a3ac40fb803511e5026e01480331cc2011c03a802d005200f4101853d1f420a4c36c86351d6207dc163857d01ea3d5455d404780661574273802d0006138c03a80470066127424f8369040600a404d81bb1e3244c401586d90dc6029c31a865f01023ac48e380fd2152427a04dc029093e080c016800309c600cc89886d90c6a0fb40ff4075805200cc0168f0f013601d4521927d14e501d604d8075008e0c0c01481a324e6020c0198f0f02221b5c6f5802d0afa02948e88a68814b462c1f58a6e8137011c03a802902221b6434e80331e3206ec0158123010603e40db909f14f501d6014855d02221b5c6f586d90d12036c019808f1e3200ac04d807514fd026e36b8deb0db21a740c280c914720c44054408f809a13c4070404d94de29cc51a90b5148d011e0148047014a023c01684df006644c436b8deb0dbe171c36c869d0c564a4c78c82030056032c0c289d6808f02940478047065600b426f803322621b7c2e386ab0c3e1b6431a862b25263c64101802b0972032c160852f13da137c86b909f09f2408c0c78459020a013410b83151dd6026c151822c814b023c2a2857d005a137c01991310dbe171c36c862b007a080c05284b9019647444f140a5805a023c26f818c811f00b426f803322621b7c2e386d90c6a18ac94982030196023a023c02d09be00cc89886df0b8e1b6431a862b2526080c0658047011f23644ef82c701ea2872023c02d09be00cc89886d90c561b7c2e392930406032c31a908709e2011c4e988cd058e03d45054047805a137c01991310db218ac36f85c72526080c0658f190aba00cc015802d09be44c436b8deb09ce12741b480a7143227cc85a89e4801b15740068eb106fd00b600183ed02221b6436b86890d3a37ac01980291dba00b44b1896512d625bc5f88e2d030a03544b0402d82221b6431a80470066157401680cf117100b601681110db218d434482c71d66080c4ba90c9211100b60148edd02221b6431a8047011e14f436d8bb901b603d47aa8975135a25444ce802d03760202047c083117e07ec22d4047814a38dc04780fb060e0294225862f02221b6c06d853d008e00ac6ad8961134626040168972808f023c052803301f60c1c225862f0aba139c023408f80523b7429e81110db61ae4279894d12b2252c04740a581b6020c0528989017200a401689c4814b02944e2857d0106) (ReplayFast.packedGroup 6 0x70612082390346003c11482b709e2091471c81c1025e0e6c0748232848b09040d18307001e08a415b83f704723acc75880e9040605d4250812f06d2070434584008483003c11482b709e2054c7ce879b00b508ce92d8144844b0adc2c092b101ea496c2788144842713c409d41db813a388a07ecf03042627fa058c0f901fa02c473441d582a603d409b4189810e0432077c265077213ba06fc3ad09ee13ac27685ad0ab203bc2d091ad24f501ce0f185ad0312075422790a30ab216842d2829101be01ca0eac1e301ae062c2ac90a3098a07541c990c705ba00840fd41d581ae003c5bd40cd80da07540368239044603342c082b704664ac411240cd80da01de03b80e080db090406681db0472088c0368243817e03d406a406da14615fc35c868b0b0a18f41638203094201b406a424183b615fc85182390446013409382150316023c022844f053e41b49078b7a819b428c0ed82390446033402e8127042a08fe0c591ce819b076c2bf90a30472088c2c5823f01823874101849f09a209040958f67019a4642120ce1d0406127c268825f061603bc27b808b027108fe0ed857f214608e4374818b02bd08e6111822b001e08a411c81db09e204dc11ec27102a508e60078233044a48f431a865709e204ec66d80a6846704b41f58136845b3bfc2148131006508ae278813c845313c40704225805e0fac0a94223889611340d4421f81ba44920acc159019106ee0f381f1005505660ac816282bb028c7814085827a0a84053407982ee139c03c8084829346e483240858376471404685b5010a035c2ac821f02ba16942d083230292088c1ed90d90ce10576042821f1c4602342da848508d611a4181815d192a0a9a0aec34d0b3e057210fc559238a0762042c1bb0606471404685b51c42127404281db043e1be427480ad07c205247728223999233342118c8e843f06ec7e884ea843347140ebd0a3009906de09580db1ac602920cec4f301b5055627981068163032c07a80a8811b38dc058821721460864028808d03760674026408d843238dc0588217011a06dc279829d044603d41038155043e09420aac0b1042e014410c822301ea054c22481711c6e02340db829d09e607fc85181d70b6a0554247844f044a1a7c6a3913f01ae03e2112c2070c3a08b2111c0b1042e047c0b183f500a2051c0e58e37036e13cc7c1844906d23f2a10fc62d1c72479c06a421b8b6a076c7104219816238dc10b8033007a0fd410f80d7015215f410c821b026d086605882171c6e017404681bb0431087e71b80b1042e017404681ff043e04dc0dd81b7053a081c15280be843f15fc019803d07ea086e27880dd1f05086605f81a7036d02360468138842f105473140b1a0aa411c71b81930b6a0bc42aa834718d602c44138fed1d5600da0e2c11f0222081c01a415d995e1454667408983ea0274863802b01e2008493c4073842e085409385b50396013402e800f0112112424781d700b601cc08f4089808a051c047805d023e03742da808903ae123c0ed903d0d1a1a4433d8603076e05742118c2f1f8e3562044c1c5032604047e38089192d085e10b8051028d085e10a8127034a16d4224848e842b013404781e303963d9c0f1830b08ba032c1888122839715f42bf80d70195030e32b902b011d013602e800f0476010c0918581041e051c06181270d72321c35a8657039601342c090f71d4216b406b8529026205dc2ac845d0b420c2c27b8eb705fa0bfc0f6852f0a4e01e425a41cb8086083c0a3805d0246160487b8e43089e0fac04180d7026244fc0b1404d809a020a061c20f0186051c02180d70395084628281f309d5030e02181891392048c2c0800f0dd2390c061420f82461604021805d001e1ba4721820f1c46027408f8131240e3daa107c123001e083c02e8c870cae020c093804d83620132107c0430246160402e800f089216b406b81bb024e058c1fc8be5089e117418586e680070e34001420987c6000a100c379000507fe270800283f7107c1ff4149883e05220fbc41f1ce500ae21f802a83eb0e9401541f3874e00aa09fc13f005507c61d4802a83df0e840154143828600aa0f5c46f0055079e1fd802a83cb0ff401541dd888e00aa0edc443005506be2ab8e10809b12a4026407386fa058a021c0730246032c00790a30086110c7ee81ae8087010c0eac14703970fac0414073a14600ac065857d001e1bac350807309ee13ac1c990ef02c506be09383d1009901ce015800f2146402c0b1404381f6017406581230086076c041404381f6062409190a700ba032c0dd8073024e0794015400f831207ac0a781af09e2051c853800f019607740f380730105003e0c481eb029e13c40a381af214e09b4015811f07ee072c02184ff001e10ac061839309662f9a007c1630ab207ac0a781d9023e010c27f817709e2051c0d78189214e09b40e5802b0a0e1a7c34e868b0d5e3ef402d81ef010638045f384491b66052412c83bb03aa000c273800f181634b20f7c16303de049c0f581b1233d010e0f7812709e2051c09181eb1bc613b40f381cb045e032c0f886a30d3a192435782ff0616156407785a90086020a0f8c4f1028e07ac6f184eb0726072c015842b07f2058a0f7c4f1028e06bc0c48123214e07ac0a783030376020c0ee80cb04da00ac08f90611a02))) (q (q (ReplayFast.packedGroup 6 0x82a03fc02d00ea018407c808119f20442016c061214601d4003802d008501d603080fb02c2036c14f8123034202dc035c1ff00d501860a7806102c203ec06a90a30b1e001c06d80750afe07d406984c510620e2c03f817680eb0a7c09183ad0ce63d9c32b902b008201b2038c0bd010e08240b4406d83061b3c0b990ff1bee094407b8275016a01c418c864b0b99018603080fb00e5018603080071c39018600390a3005a022403685890406160485180751ece0c2c0308ff280eb428c00385810ce6195c0368589005a01d40cd8eb703fe0c2c673810a80db001c85185810ce6195c0168223255e022c0c48f9101d2080c81581a502ea05ec0978f31045e01b4277408ba146001c016808981be0422016c581005902160fa83be80ff15fc06b816d082e08045ed407b840e04e203cc43524b6036c020c207016d00ae853809d03ea00ac27584ef00f2009c0f280e3028603c429d907b0ab236e2007ceb104860b1a003c08709e6160c00380410346043408884c51c6e003c03d80d302b20e140d785e51c6e003c03d84f301b6068c64a8eb10c761a3c2f683bc80f713cc08480db02aa01ec320865703363b3a03dc4f30372036c74b8155045e087427981b90212066c378914e80db0ee4250404189e203ec0208213020608a48e2813d04b60c44117806d1d2e003a036c13d0c8201fa003cc95000e01ec181800f00da003c03d800709e2054c1098137043609c4070406da5ca01b4017407b800e13cc086808d09e6036c007811102560264052400789e6160c003812b0222003c0d6815907ea100c348863d247a0672022c54f0b1e13e43a4839303ea43bc22b90e0800f003c64a8045010a001c03d806d825a02e4036827101390216278810302a608a409b813d247a18d403fc657010a3b3a03dcc9500de001c224807b017e03040c880a9056e022403f84eb09de13dc117859908ae00f2044c2030332357203fc31109421e2c08c82670cae11da03ed1bd041a08dc077407b992a01b407f807d09de08741c980f50112432c03d407d992a01b407a83f700fa0e4c044820309420da4202807f0d0d0226163863300ff390c877816c80fb325403684eb09ee01ec1b49269094101ee07a83f7080a1a1c3488deb0c7a0b0c0b68527228501e61b89269214101be22490a703ea13ac2778237005601bc0a581e7004d01be22481e5028603c470a807b20f501b6853923d04e218cc0fa8ea109de08bc11b8f29025e00ae0dd802b03ca009a003c0f9010200cc06a818d056e00d41508eb7000e195c098864103ea396485d40458016156402280d7089218bc0c5819100de020406a803502be18cc32a8eb100da3ada037c0d70b5a146c07a8161016e3e6c348865f0c7a3adc163806d8616080c2039064808b002c64a802f02ce0024096804501720fd431d82710d1e07d4202883106d2012c0f281e702910116004845a8047008c02d804500da002c07d807700de160c0ac40778fa2002a037c02902d901b6011816d00b60114079800b056e3e547598f970c760da4347912707e6012e04e81f5094202248f083c0808b05c4011c05b0a82002c022804b005e008c07d87d101aa0444040858109e606cc8d34023808a012c005841b0ab2064c08081ab0126326c0ef8023068216bc7c9858d032e03f404e404b808a016c80680870171011682a800b0b5a107469f403f8256069c09c400b801611f40d4400b807e020c022804100ee3e44074804b02fe002c066821100da01f409f805b005200ba036c03f00ee020c02080091f21012e03b803f01061504022813b0016160487b804b02ce0fe4066815f03221632025c00b008a00fc03b858102ae020c2a0813b21ee3a840208f9101d23874101804b02ee162412f830b0ab2047403b85810082135c04584f7094213ac94085a8809701dc04182b70082155c27f84ed045e08d403f8301030e0c2c0978191025a33bc2d182230736065c9448f1d02f900fe2d6800b078e075c0058045007e064403b80d70b0201040c5815f018d01160058045252201e2022c00b008a16bc64a8113060601dc0b38da7063e3e4c680834d089e016c153900d03d601bc1fc812d012e3da2022c2190105002e025800b015e01dc02080d7011a3acc31c86330c7605cc72186011c6e3e4c2278045036e31e409c803d053a081c89b83b104a1011609b81e90289002e041808d1c6e0114005404b8096020c01f830900da139c05983648097012c057c10d03a601dc0208e1c80db035c2d6849f093a46644e380af08d214146788fd6809701dc036804b01bf069c023404b808201b42a080770b02387410181b5093e037c025406d80ee16040208109029a037c70e8203093e13440458074807f16b4036858c8017156401f800a80ef03540208077043e038203bc0d700ed010611484f1008101f6183807c827f071c0de8b751d0a3f3a020c04101ae084c0d1800f192a054c0e08239045602140ee805b044a03a407a81d5032201f40e381bd1d0a13ac7e781f316e901f61cd92c902f6050409f8e8500fa13ac8e081f1004d08960a98233001d077607981b3216d07060a980410346003c711822503ba04da020c00f09e2010409b823d045101062788153048208ac0d1800f04520adc7ce855900b607040d281c7037a3a1427584ed1f9e08bc17580410b51) (ReplayFast.packedGroup 6 0x3c4a94079801e33fa03bc00f1ddd01d6363800680e747e400340718a12001a037d093000d01b600781e080d7003c82e4061a572001a02fc00f1d850176007926e80b7405400340598c4e001a028c00f23ad013688380068097003c79e40479b22001a022ce49000d010e20a8006808316ac003403f8ace001a01ec00f065100d600782b0806715ec00340318af2001a017c2f3000d00b6741800680571554003401ba226001a009c013010e2712009c01300a2268a009c96f002609dc4d689b7003605bc4ac401b801e001c009827712de1d5c4c69271118a01bc0ad897c802748ec003400f800e0bc40038e63001e004c04684188027003c0168101007a3ffc02b80551966028c00d8003071632d2007c007001e085c0098087006a02440174013800e003c10b80871361003e0098087000e003c0158217007a00cc2a0802f0172116c7ca82310c760374347840307ea02ec5d18b630b9602748768a1e8057001c10b802d010e00bc04889308027001c10b803d005a004c04381ce8027001c0208e63007e36342b5830303fe085c01e8033005a003c2a085b3010e00bc4a18735126202e439c80ed01ee15f401884f907ea080415b85970a6613c424b8495123a004c110807d214e00ac02286791abe179c4ff8457078a3722020c007042e003c07a8040807f001c10b803d006600b4007804301ea00fc2a08087127e172c4a14043800e085c020c087005d00fe0038217007a00cc01688cf11aa2344469859311b100f68418006806b02340168dd7001d00ce0438007000a00b401a8931000e00b401a8005001e00cc841893f0e724304100803d1ae2081c0fc88d2807b001c0168005017200d4007802f210624fc100854f07ea0adc10182c10c661a4c6ab8f92806b001c002802f001e03d405c923d0c761a3c20183f507e608c41b485b30aa200b428d80dd00962d8a019c007000a02e4007802d005e22fc07a923d0c761a3c20183f5136100c62a5854d017500b6003802d03a20724333402d800e0c142d98351005a0aa41a58e630dba2834029402d800e16cc182834b06a20a0c73a40239fda4722007c007001e001c1788007004604047318419011a3ffc65990450053000c65a4023800e398c3268418801f085c0f1400b800e154c27284cd218500260558e64800f00240b180090016032c2be8007023e00b43d6808d03c5002e007800900e6002a007c00900860024016800b1c46428c226820e801300b4007800901b60c0c0678029048600c46808022801f002406a800902da08ec0048029048601e2004c541000e160415b800f0b0a18f41618029005a0234004400f8052001c00781931f21003e00781170a82001c01485810dd61a3c15b8035006605ac958803c806b00a40584033806606fc0b8400f805216042a080070dd2390c01a844f005a002c01f81db045a045c2c2863d0dd61a3c195818b17ca109c0198185007a04cc09a8e691c5a3d8c74580f706aa18240b2800f040a04e201fc029007e00a42a080070b02161431e82b7001e4ac40e240359f2600b2014c02d00ee00b40148035000e387410192ac806b00c4074802d0052471405c80d501e6016c0e48f2b07d60382018c00701b206840874029806200a4083811b034e03fa014c02d011a068401a802901b60a740354029806a001c0d38111021a00a40b580a4806b001c01a811d016e00a40b5809a806306848518007039900b60188041005a063c0608081000e011c082857d00bd011e005835706d203243d6857f018900c601680410a82001c02680310342161431e800e8063001c01680410062080c02384a106d20d5c03d81c2808f0134020802d000e068402380a903220252026c02d008e01342c080be809b00b4023804100160eb42c780310a82001c2c2865f009a04ac14f8f67205601ec2a085850c7a3ac4036404d808e00b4005819117ce021c0964047808200c400380f5021e03d41cf4031805a010401980d50b0200c407c8047054200d2023c5810a82001c2438c91061600bc22e823f01ad010608f802d00ba049c29f802d000e013410a808f089e0a7c023805902c60fd402080612252072c0c0808280c300b429f804d0185016629f804d011e001c065857d2252195c67c8122808f14fc0168215089e001c0b180471832020a023c1cb0f5901060d8808302a22d6406b4031810200b4019800721460dbc08f402d805a002c018800701f2010408380ff0196069c08d4041832a03fc0658f9101d2041418382230342016432f8335034a01040ba403180a2011c018802d0016088c0a9814701c2053418883071c0616dc03081a517c2195c75b80a680c30c448248617025e03a4079923500b5011e018802d0016001c040810902c2049c014805b024e3e4407482231c0616dc91a8041825e3cc4117825a806300c409380df02c100c601880070afa00b414f84870622063407080dd000e15f414f8487062201042be84610d1e150400385850c7a3262018c123023e33e432f857d000e0162016c061034201d4851802d0062049c065808f06223d9a018c075056e00b485180610342053c003850b0dd2195c750807f005200c40828179020e03ac81580e500e100c603a800700c2142c32b8e1d0342428c3748ea11f2200c415b802d0112069c67c80468113042407290bb07a2)) (q (ReplayFast.packedGroup 4 0xac016800d05d20d9c0f782e100460042009c00700060004090800b00263fb40028125001204a400b8327005600645fb82e9057a150c027802709420d9c70d83a309d207c491181f72592004200cc02d0941005e0008003000e00ac00b812100c20b7c0fe8072802f001c27f80448007001c0028002801300a46594007801200040218eab00b6001a005c02100564a7a004c00900b60124005401380be01ac14180608023308c03e400980060004090802b001201841738f7f057a0a1a004c00900a23c2c25040098002000c01c812100a6012402882e2800f015c02a80a1013e006400b8227022a00f417140038832000600d807500b200046e68db9001201fc01a91c28003000403b83891b7e000c7868dba8003470c02c80010176020c00984551381000604080011ede36fa000c0331b9e020402c805d1b4600440008031010a00fc2c384ad09620224025807b08aa001a025c00100b201746d1844f17b22f5c11d81ed1b321be427480ad1b8e012c7c482e50a3203c415a842081130164041c0110a1a0174041408580b20044286805d0026020e3188d7280230164008408181024aac2574031805600c2040c38900ee470a019c4d1006501fe004880c806700ac019407d810e466a007c1fb013a0212003c00f13ed0016002800680f7) (ReplayFast.packedGroup 3 0x802f01a1000600380410056000c038800b000201cc01281fd22de3fb4007400181a2001c00280090002000c023916f008201c4005849b1e160484092812900760b8c83780e70046007403e40098002000c004802b250e0ba429d8121033d0026004806300ce01940018007008e00140159167093601e4226922303b200dc0368c850e3d002600f801506ea000e00380050006018c03490cd18ae021c3f54003800e0104001807100dd000e003804100e2001c00b8327000a004c02684a10c6205740038013009a3fb400080050006049400481290242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27293 : (runProg 6 (evenMask 217) (s27293,get4 s27293 0) p27293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h56 h64 h68 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4591 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z859 u113 113),(R Z5250 u100 100),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6906,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3456⟩,⟨⟨Z293,(R Z4821 u93 93),Z293,Z293⟩,⟨(R u71 Z1161 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7042,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4979 u100 100),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1472 u30 30),Z5606,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u117 Z2863 117),Z7299,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3886⟩,⟨⟨(R u7 Z710 7),(R Z5116 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,(R (R Z5759 u106 106) u107 107),Z1790,Z1790⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z5280 u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2306,Z6935,Z2306,Z2306⟩,Z3515⟩,⟨⟨(R u71 Z321 71),Z4857,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1200 56),(R (R Z5512 u93 93) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7085 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3739⟩,⟨⟨(R u68 Z581 68),Z5011,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1588,(R (R Z5653 u100 100) u106 106),Z1588,Z1588⟩,⟨(R u57 Z2938 57),Z7347,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5146 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R Z5800 u107 107),Z1902,Z1902⟩,⟨(R Z3258 u125 125),(R Z7691 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4758 u84 84) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5338 u90 90) u93 93),Z1082,Z1082⟩,⟨(R Z2347 u125 125),Z6981,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591⟩,⟨⟨(R u71 Z362 71),(R Z4916 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5535 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2649,(R Z7148 u44 44),Z2649,Z2649⟩,Z3823⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨Z1644,(R (R Z5678 u100 100) u107 107),Z1644,Z1644⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7440 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z788,(R Z5173 u84 84),Z788,Z788⟩,⟨(R Z1975 u118 118),Z6145,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4787 u90 90) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5358 u90 90) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2425,Z7002,Z2425,Z2425⟩,Z3620⟩,⟨⟨(R u65 Z428 65),(R Z4941 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1386 91),(R Z5567 u93 93),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u56 Z2685 56),(R Z7244 u44 44),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3863⟩,⟨⟨Z680,(R (R Z5077 u84 84) u90 90),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z5716 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7473,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4211⟩,⟨⟨Z808,(R (R Z5223 u93 93) u100 100),Z808,Z808⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3390,Z7831,Z3390,Z3390⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4619 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z878,(R Z5257 u100 100),Z878,Z878⟩,⟨Z2204,Z6916,Z2204,Z2204⟩,Z3471⟩,⟨⟨Z297,(R Z4828 u106 106),Z297,Z297⟩,⟨(R u71 Z1169 71),(R (R Z5389 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2501 u104 104),Z7060,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3708⟩,⟨⟨Z493,Z4984,Z493,Z493⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5610 u106 106),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2868,Z7314,Z2868,Z2868⟩,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5120 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5767 u106 106),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R u126 Z3203 126),(R Z7596 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4735 u90 90),Z35,Z35⟩,⟨Z971,Z5291,Z971,Z971⟩,⟨(R Z2319 u46 46),Z6939,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3524⟩,⟨⟨(R u71 Z326 71),(R Z4866 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5520 u93 93),Z1222,Z1222⟩,⟨Z2620,Z7120,Z2620,Z2620⟩,Z3754⟩,⟨⟨(R u68 Z590 68),(R Z5016 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1603 u93 93),(R Z5658 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2942 57),Z7364,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4071⟩,⟨⟨Z765,(R (R Z5152 u84 84) u106 106),Z765,Z765⟩,⟨(R u117 Z1914 117),(R Z5816 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z3263 u125 125),Z7697,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5342 u90 90) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u126 Z2388 126),Z6985,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3596⟩,⟨⟨(R u71 Z368 71),(R Z4923 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1368 91),(R (R Z5543 u93 93) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2661 u113 113),Z7161,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3829⟩,⟨⟨(R Z649 u93 93),(R (R Z5057 u84 84) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1654,(R Z5685 u100 100),Z1654,Z1654⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨Z796,(R Z5186 u84 84),Z796,Z796⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6269,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3337,(R Z7756 u28 28),Z3337,Z3337⟩,Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4791 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5364 u90 90) u107 107),Z1129,Z1129⟩,⟨Z2435,Z7013,Z2435,Z2435⟩,Z3642⟩,⟨⟨Z440,(R Z4947 u90 90),Z440,Z440⟩,⟨(R u91 Z1391 91),(R Z5586 u93 93),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u117 Z2761 117),(R Z7255 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3873⟩,⟨⟨Z686,(R (R Z5081 u84 84) u90 90),Z686,Z686⟩,⟨Z1712,(R Z5724 u107 107),Z1712,Z1712⟩,⟨Z3103,(R Z7491 u28 28),Z3103,Z3103⟩,Z4223⟩,⟨⟨(R u1 Z814 1),(R Z5227 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6889,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3425,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5266,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2212 u44 44),Z6923,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3500⟩,⟨⟨(R u7 Z307 7),(R (R Z4840 u100 100) u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1175 71),(R Z5398 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2505 u104 104),Z7069,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3715⟩,⟨⟨(R u91 Z522 91),(R (R Z4993 u100 100) u107 107),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1557,(R Z5617 u107 107),Z1557,Z1557⟩,⟨(R u56 Z2882 56),Z7332,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3999⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 Z1830 40),(R Z5781 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z3231,Z7631,Z3231,Z3231⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4746,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5327 u90 90) u93 93),Z1044,Z1044⟩,⟨Z2332,Z6945,Z2332,Z2332⟩,Z3546⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4887,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5524 u93 93) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2633,(R Z7128 u28 28),Z2633,Z2633⟩,Z3760⟩,⟨⟨Z609,(R Z5022 u107 107),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5664 u100 100) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z7386,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4088 u107 107)⟩,⟨⟨Z774,(R (R Z5158 u84 84) u107 107),Z774,Z774⟩,⟨(R u40 Z1928 40),Z5830,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3302 126),(R Z7714 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R Z4770 u93 93),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R Z1102 u30 30),(R Z5347 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2402,Z6990,Z2402,Z2402⟩,Z3611⟩,⟨⟨(R u1 Z398 1),(R Z4928 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),(R (R Z5550 u93 93) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2666,Z7176,Z2666,Z2666⟩,Z3835⟩,⟨⟨Z653,(R (R Z5063 u84 84) u106 106),Z653,Z653⟩,⟨Z1658,(R Z5692 u100 100),Z1658,Z1658⟩,⟨(R u121 Z3045 121),Z7453,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4171 u84 84)⟩,⟨⟨Z800,(R (R Z5196 u90 90) u100 100),Z800,Z800⟩,⟨(R u7 Z1992 7),Z6507,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3375,(R (R Z7765 u28 28) u44 44),Z3375,Z3375⟩,(R (R Z4477 u100 100) u107 107)⟩⟩,⟨⟨⟨Z269,(R Z4798 u90 90),Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z5371 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2448 u107 107),Z7019,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3651⟩,⟨⟨Z453,(R (R Z4967 u93 93) u100 100),Z453,Z453⟩,⟨(R u91 Z1427 91),(R Z5590 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7277,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3877⟩,⟨⟨Z699,(R (R (R Z5103 u84 84) u93 93) u100 100),Z699,Z699⟩,⟨(R u114 Z1744 114),Z5733,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z3116,(R Z7524 u28 28),Z3116,Z3116⟩,Z4247⟩,⟨⟨(R u1 Z827 1),(R Z5235 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z2052 40),Z6893,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3441,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),(R Z5272 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z6928 u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,Z3508⟩,⟨⟨(R u7 Z316 7),(R Z4847 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1191 56),(R Z5411 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2530 u50 50) u53 53),Z7075,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3722⟩,⟨⟨Z547,(R Z5000 u100 100),Z547,Z547⟩,⟨(R Z1579 u27 27),Z5630,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7336,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,Z4047⟩,⟨⟨(R u71 Z742 71),(R (R Z5136 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1895 u53 53),(R Z5791 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z3235 u64 64),(R (R Z7648 u28 28) u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4375 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4754 u84 84) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u93 93),(R (R (R Z5331 u90 90) u93 93) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2342 u125 125),Z6973,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3568⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4907 u84 84) u93 93),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u57 Z1244 57),(R (R Z5531 u93 93) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2644,(R Z7134 u28 28),Z2644,Z2644⟩,Z3773⟩,⟨⟨Z621,Z5029,Z621,Z621⟩,⟨Z1637,(R (R Z5671 u100 100) u106 106),Z1637,Z1637⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4096⟩,⟨⟨Z782,(R Z5165 u84 84),Z782,Z782⟩,⟨Z1957,Z6029,Z1957,Z1957⟩,⟨Z3317,(R Z7742 u28 28),Z3317,Z3317⟩,Z4427⟩⟩,⟨⟨⟨Z194,Z4776,Z194,Z194⟩,⟨Z1110,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1110,Z1110⟩,⟨Z2415,(R Z6994 u28 28),Z2415,Z2415⟩,Z3616⟩,⟨⟨(R u65 Z421 65),Z4936,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),(R (R Z5557 u93 93) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2675,(R Z7223 u44 44),Z2675,Z2675⟩,Z3859⟩,⟨⟨(R Z673 u30 30),(R Z5072 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1672 1),(R Z5709 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7465,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4191 u90 90)⟩,⟨⟨Z804,(R Z5200 u90 90),Z804,Z804⟩,⟨(R u71 Z2018 71),(R (R Z6555 u28 28) u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3384,Z7802,Z3384,Z3384⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z4816 u93 93) u106 106),Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5375 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2452 u107 107),(R Z7032 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3670⟩,⟨⟨Z462,(R Z4971 u93 93),Z462,Z462⟩,⟨Z1461,(R Z5597 u100 100),Z1461,Z1461⟩,⟨(R u56 Z2830 56),Z7294,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3881⟩,⟨⟨Z703,(R (R Z5108 u84 84) u93 93),Z703,Z703⟩,⟨Z1773,Z5752,Z1773,Z1773⟩,⟨(R Z3120 u122 122),(R Z7578 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),Z6898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3447,(R Z4564 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4595 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5251 u100 100),Z864,Z864⟩,⟨(R (R Z2159 u44 44) u46 46),Z6908,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3458⟩,⟨⟨Z294,(R Z4824 u93 93),Z294,Z294⟩,⟨(R u71 Z1163 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2481,Z7055,Z2481,Z2481⟩,Z3692⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4981 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u126 Z1541 126),Z5607,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u117 Z2864 117),Z7300,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3975⟩,⟨⟨(R u7 Z713 7),(R (R Z5117 u84 84) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R (R Z5760 u106 106) u107 107),Z1791,Z1791⟩,⟨(R u62 Z3181 62),(R (R Z7593 u28 28) u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z5283 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2310,(R Z6936 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u71 Z322 71),(R Z4860 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1201 56),(R Z5513 u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7097 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3741⟩,⟨⟨(R u68 Z586 68),(R (R Z5012 u106 106) u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1589,(R (R Z5654 u100 100) u107 107),Z1589,Z1589⟩,⟨(R u57 Z2939 57),Z7350,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4065 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5147 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1903 117),(R Z5801 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z3259 u125 125),(R (R Z7693 u28 28) u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩,(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4759 u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R (R Z5339 u90 90) u93 93),Z1083,Z1083⟩,⟨(R u126 Z2377 126),(R Z6982 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3593⟩,⟨⟨(R u71 Z363 71),(R Z4919 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5540 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2657,Z7151,Z2657,Z2657⟩,Z3826⟩,⟨⟨Z638,Z5041,Z638,Z638⟩,⟨Z1646,(R (R Z5679 u100 100) u107 107),Z1646,Z1646⟩,⟨Z3018,Z7442,Z3018,Z3018⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z790,(R Z5176 u84 84),Z790,Z790⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6155 u44 44),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3327,(R Z7752 u28 28),Z3327,Z3327⟩,Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4788 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5361 u90 90) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2429,Z7003,Z2429,Z2429⟩,Z3632⟩,⟨⟨(R u65 Z430 65),(R (R Z4943 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1388 91),(R Z5570 u93 93),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2686,Z7247,Z2686,Z2686⟩,Z3864⟩,⟨⟨Z681,(R (R (R Z5078 u84 84) u90 90) u106 106),Z681,Z681⟩,⟨(R u65 Z1700 65),(R Z5718 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7484 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4215 u106 106)⟩,⟨⟨Z809,(R Z5224 u93 93),Z809,Z809⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6886,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3413,Z7852,Z3413,Z3413⟩,(R Z4515 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4623,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u50 50),(R Z5258 u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z2207,Z6919,Z2207,Z2207⟩,Z3472⟩,⟨⟨Z298,Z4836,Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5390 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2502 u104 104),Z7061,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3710⟩,⟨⟨(R Z514 u27 27),Z4989,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1553,(R Z5612 u106 106),Z1553,Z1553⟩,⟨Z2869,Z7320,Z2869,Z2869⟩,(R Z3993 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z5125 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5769 u106 106),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7614 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4737 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z992 u28 28),Z5296,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2320 u46 46),Z6940,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3528⟩,⟨⟨(R u71 Z330 71),(R Z4868 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R Z5521 u93 93) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2623,Z7121,Z2623,Z2623⟩,Z3756⟩,⟨⟨(R u68 Z592 68),(R Z5019 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1606,(R Z5661 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2943 57),Z7377,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4079⟩,⟨⟨Z770,(R (R Z5155 u84 84) u106 106),Z770,Z770⟩,⟨Z1919,Z5818,Z1919,Z1919⟩,⟨(R u126 Z3291 126),(R Z7701 u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4766 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1099,(R (R Z5343 u90 90) u107 107),Z1099,Z1099⟩,⟨(R u126 Z2390 126),Z6986,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3606⟩,⟨⟨Z387,(R Z4925 u100 100),Z387,Z387⟩,⟨(R u91 Z1369 91),(R (R Z5544 u93 93) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2662 u113 113),(R Z7168 u44 44),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3830⟩,⟨⟨(R Z650 u93 93),(R (R Z5059 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1655,(R Z5686 u100 100),Z1655,Z1655⟩,⟨(R u57 Z3029 57),(R Z7447 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨Z797,(R Z5192 u84 84),Z797,Z797⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6325,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3341,(R Z7757 u28 28),Z3341,Z3341⟩,(R Z4471 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4792 u90 90),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5365 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2437,Z7015,Z2437,Z2437⟩,Z3644⟩,⟨⟨Z446,(R Z4950 u90 90),Z446,Z446⟩,⟨(R u91 Z1392 91),(R Z5587 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7256 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3874⟩,⟨⟨Z687,(R (R Z5083 u84 84) u90 90),Z687,Z687⟩,⟨Z1714,Z5725,Z1714,Z1714⟩,⟨Z3105,(R Z7502 u28 28),Z3105,Z3105⟩,Z4224⟩,⟨⟨(R u1 Z817 1),(R Z5228 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6890,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3427,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5268 u106 106) u107 107),Z917,Z917⟩,⟨(R Z2213 u44 44),Z6924,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501⟩,⟨⟨(R u7 Z308 7),(R Z4841 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5401 u90 90),Z1182,Z1182⟩,⟨(R Z2506 u104 104),(R Z7072 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3716⟩,⟨⟨(R u91 Z531 91),(R Z4994 u100 100),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1562,(R Z5620 u107 107),Z1562,Z1562⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z7333 u28 28),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,(R Z4004 u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R Z5782 u106 106),Z1871,Z1871⟩,⟨(R Z3232 u64 64),(R Z7633 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5328 u90 90) u93 93) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2334,(R Z6949 u28 28),Z2334,Z2334⟩,Z3563⟩,⟨⟨Z334,Z4896,Z334,Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5525 u93 93) u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2634,(R Z7129 u28 28),Z2634,Z2634⟩,Z3762⟩,⟨⟨Z615,(R Z5024 u107 107),Z615,Z615⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5665 u100 100) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2948 57),Z7396,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4091⟩,⟨⟨Z777,(R (R Z5160 u84 84) u107 107),Z777,Z777⟩,⟨(R u40 Z1936 40),Z5837,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u126 Z3303 126),(R Z7729 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),Z4771,(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨Z2404,Z6991,Z2404,Z2404⟩,Z3613⟩,⟨⟨(R u1 Z402 1),Z4930,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1376 91),(R (R Z5551 u93 93) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u56 Z2671 56),Z7191,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3839⟩,⟨⟨Z654,(R (R Z5064 u84 84) u107 107),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5700 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3046 121),Z7454,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4183 u84 84)⟩,⟨⟨Z801,(R Z5197 u90 90),Z801,Z801⟩,⟨(R u7 Z1995 7),(R Z6517 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3376,(R Z7766 u28 28),Z3376,Z3376⟩,(R (R Z4479 u100 100) u107 107)⟩⟩,⟨⟨⟨Z270,(R Z4813 u93 93),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5372 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2449 u107 107),Z7021,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3661⟩,⟨⟨Z456,(R Z4968 u93 93),Z456,Z456⟩,⟨(R u91 Z1430 91),(R Z5591 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7279 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3878⟩,⟨⟨Z700,(R (R Z5104 u84 84) u93 93),Z700,Z700⟩,⟨(R u114 Z1757 114),Z5736,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z3117,(R (R Z7527 u28 28) u44 44),Z3117,Z3117⟩,Z4251⟩,⟨⟨(R u1 Z828 1),(R Z5237 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,Z3443,(R (R Z4555 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5275 u106 106),Z940,Z940⟩,⟨(R (R Z2291 u106 106) u107 107),Z6929,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3509⟩,⟨⟨(R u7 Z317 7),(R Z4848 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5417 u90 90),Z1193,Z1193⟩,⟨(R u114 Z2602 114),(R Z7078 u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3733⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5001 u100 100),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u91 Z1584 91),Z5636,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z7337,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z5137 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1897 u53 53),(R Z5794 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3254,(R Z7649 u28 28),Z3254,Z3254⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4755 u84 84),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5332 u90 90) u93 93),Z1076,Z1076⟩,⟨(R Z2344 u125 125),Z6975,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3569⟩,⟨⟨(R u7 Z342 7),(R (R Z4909 u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R (R Z5532 u93 93) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2645,(R Z7135 u28 28),Z2645,Z2645⟩,Z3784⟩,⟨⟨Z625,Z5034,Z625,Z625⟩,⟨Z1638,(R (R Z5672 u100 100) u107 107),Z1638,Z1638⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7435,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,Z4103⟩,⟨⟨Z783,(R Z5167 u84 84),Z783,Z783⟩,⟨(R (R Z1971 u104 104) u118 118),Z6031,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3319,(R (R Z7744 u28 28) u44 44),Z3319,Z3319⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1114,Z1114⟩,⟨Z2418,(R Z6995 u28 28),Z2418,Z2418⟩,Z3617⟩,⟨⟨(R u65 Z422 65),(R (R Z4938 u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),(R Z5559 u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2676,(R Z7238 u28 28),Z2676,Z2676⟩,Z3860⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5710 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7467,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4199 u93 93)⟩,⟨⟨Z805,(R Z5201 u90 90),Z805,Z805⟩,⟨(R u71 Z2019 71),(R Z6639 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3385,(R Z7819 u44 44),Z3385,Z3385⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z4817 u93 93) u107 107),Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R Z5377 u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2453 u107 107),(R Z7033 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3675⟩,⟨⟨Z467,(R Z4972 u93 93),Z467,Z467⟩,⟨(R Z1469 u30 30),(R Z5598 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u56 Z2833 56),Z7295,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3882⟩,⟨⟨Z704,(R (R Z5113 u84 84) u93 93),Z704,Z704⟩,⟨Z1779,(R (R Z5753 u106 106) u107 107),Z1779,Z1779⟩,⟨(R Z3121 u122 122),(R Z7588 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4264 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5247 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2126 121),Z6899,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3451,(R Z4571 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4603 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,(R Z5253 u100 100),Z866,Z866⟩,⟨(R Z2161 u46 46),Z6911,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469⟩,⟨⟨Z295,(R Z4825 u93 93),Z295,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2484,(R Z7058 u28 28),Z2484,Z2484⟩,Z3696⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4982 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R (R Z5608 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u117 Z2865 117),Z7301,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z3979 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5118 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z5761 u106 106),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7594 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4733 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),Z5285,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2316 u46 46),Z6937,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3519⟩,⟨⟨(R u71 Z324 71),(R Z4861 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R Z5514 u93 93),Z1203,Z1203⟩,⟨Z2613,(R Z7118 u28 28),Z2613,Z2613⟩,Z3750⟩,⟨⟨(R u68 Z587 68),(R Z5013 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1597 91),(R Z5655 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2940 57),(R Z7355 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4067 u93 93)⟩,⟨⟨Z758,(R (R Z5149 u84 84) u106 106),Z758,Z758⟩,⟨(R u117 Z1905 117),(R Z5809 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z3260 u125 125),(R Z7695 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩,(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4760 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5340 u90 90) u100 100),Z1088,Z1088⟩,⟨(R u126 Z2382 126),Z6983,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3594⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4920 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1312 u28 28),(R Z5541 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2658,(R Z7154 u44 44),Z2658,Z2658⟩,Z3827⟩,⟨⟨(R Z646 u93 93),Z5049,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1652,(R Z5680 u100 100),Z1652,Z1652⟩,⟨(R u57 Z3019 57),Z7443,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z794,(R Z5177 u84 84),Z794,Z794⟩,⟨Z1977,Z6209,Z1977,Z1977⟩,⟨Z3333,(R Z7753 u28 28),Z3333,Z3333⟩,Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4789 u90 90) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5362 u90 90) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2430,Z7006,Z2430,Z2430⟩,Z3633⟩,⟨⟨(R u65 Z431 65),(R Z4944 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1389 91),(R Z5571 u93 93),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u114 Z2694 114),(R Z7248 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3866⟩,⟨⟨Z682,(R (R (R Z5079 u84 84) u90 90) u107 107),Z682,Z682⟩,⟨(R u65 Z1703 65),(R Z5720 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7485 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4216 u106 106)⟩,⟨⟨Z810,(R (R Z5225 u93 93) u106 106),Z810,Z810⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6887,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3422,(R Z4519 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4631,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z897 114),(R Z5259 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2209,Z6920,Z2209,Z2209⟩,Z3475⟩,⟨⟨(R u7 Z302 7),(R Z4838 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5395 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2503,(R Z7064 u44 44),Z2503,Z2503⟩,Z3712⟩,⟨⟨Z515,(R Z4991 u100 100),Z515,Z515⟩,⟨Z1555,(R Z5615 u106 106),Z1555,Z1555⟩,⟨(R Z2876 u120 120),(R Z7322 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z3995 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5126 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1819 40),(R Z5772 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7615,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z996 u4 4) u28 28),Z5305,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2322,(R Z6942 u44 44),Z2322,Z2322⟩,Z3530⟩,⟨⟨(R u71 Z331 71),(R Z4874 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5522 u93 93) u100 100) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2629,(R Z7124 u44 44),Z2629,Z2629⟩,Z3758⟩,⟨⟨Z595,(R Z5020 u106 106),Z595,Z595⟩,⟨Z1614,(R Z5662 u100 100),Z1614,Z1614⟩,⟨(R u57 Z2944 57),Z7381,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4083 u106 106)⟩,⟨⟨Z771,(R (R Z5156 u84 84) u106 106),Z771,Z771⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R u126 Z3293 126),Z7703,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4767 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5344 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u126 Z2394 126),(R Z6988 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),(R (R Z5546 u93 93) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2663 u113 113),Z7170,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3832⟩,⟨⟨(R Z651 u93 93),(R Z5060 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1656,(R Z5688 u100 100),Z1656,Z1656⟩,⟨(R u57 Z3030 57),(R (R Z7449 u28 28) u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨Z798,(R (R Z5194 u90 90) u93 93),Z798,Z798⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6493 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3372,(R (R Z7763 u28 28) u44 44),Z3372,Z3372⟩,(R (R Z4475 u100 100) u106 106)⟩⟩,⟨⟨⟨Z267,(R Z4794 u90 90),Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5366 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2441,Z7016,Z2441,Z2441⟩,Z3645⟩,⟨⟨Z450,(R Z4951 u90 90),Z450,Z450⟩,⟨(R u91 Z1393 91),(R (R Z5588 u100 100) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7271,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3875⟩,⟨⟨Z692,(R (R Z5086 u84 84) u90 90),Z692,Z692⟩,⟨Z1723,Z5730,Z1723,Z1723⟩,⟨Z3114,(R Z7512 u28 28),Z3114,Z3114⟩,Z4227⟩,⟨⟨(R u1 Z823 1),(R Z5230 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6891 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3430,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4655,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R Z5269 u106 106),Z921,Z921⟩,⟨Z2287,Z6925,Z2287,Z2287⟩,Z3503⟩,⟨⟨(R u7 Z309 7),(R Z4842 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1184,(R Z5402 u90 90),Z1184,Z1184⟩,⟨(R u57 Z2521 57),Z7073,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3718⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4995 u100 100),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R Z1574 u27 27),(R Z5624 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7334,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R Z4011 u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z5131 u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z5788 u106 106),Z1893,Z1893⟩,⟨(R Z3233 u64 64),Z7637,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4751 u84 84),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5329 u90 90) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3564⟩,⟨⟨(R u7 Z336 7),Z4903,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R (R Z5527 u93 93) u100 100),Z1235,Z1235⟩,⟨Z2635,(R Z7130 u28 28),Z2635,Z2635⟩,Z3763⟩,⟨⟨Z618,(R Z5027 u107 107),Z618,Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5667 u100 100) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2956 121),(R Z7413 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4093⟩,⟨⟨Z779,(R (R Z5163 u84 84) u107 107),Z779,Z779⟩,⟨(R u40 Z1937 40),Z5845,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3306 126),(R Z7735 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R Z4772 u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z191 u67 67) 68) u84 84) u100 100)⟩,⟨Z1107,(R Z5351 u90 90),Z1107,Z1107⟩,⟨Z2407,(R Z6992 u28 28),Z2407,Z2407⟩,Z3614⟩,⟨⟨(R u65 Z415 65),Z4932,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1377 91),(R (R Z5552 u93 93) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u56 Z2672 56),Z7200,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3854⟩,⟨⟨Z657,(R Z5066 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5701 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7455,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4187 u84 84)⟩,⟨⟨Z802,(R (R Z5198 u90 90) u106 106),Z802,Z802⟩,⟨(R u7 Z1996 7),Z6525,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3380,(R Z7778 u44 44),Z3380,Z3380⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨Z271,(R (R Z4814 u93 93) u100 100),Z271,Z271⟩,⟨(R u7 Z1143 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2450 u107 107),Z7024,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3663⟩,⟨⟨Z459,(R (R Z4969 u93 93) u106 106),Z459,Z459⟩,⟨Z1439,(R Z5593 u100 100),Z1439,Z1439⟩,⟨(R u62 Z2792 62),(R Z7288 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3879⟩,⟨⟨Z701,(R (R (R Z5105 u84 84) u93 93) u106 106),Z701,Z701⟩,⟨(R (R Z1760 u100 100) u106 106),Z5737,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z3118 u122 122),(R Z7529 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5238 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3445,(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4703,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R Z5276 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z6931,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,Z3510⟩,⟨⟨(R u71 Z318 71),Z4851,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1195 56),(R (R Z5509 u93 93) u100 100),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7080,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3735⟩,⟨⟨(R u68 Z574 68),Z5005,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1585 91),Z5645,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7339 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z4055⟩,⟨⟨(R u71 Z746 71),(R (R Z5138 u84 84) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z5795 u107 107),Z1899,Z1899⟩,⟨Z3255,(R Z7650 u28 28),Z3255,Z3255⟩,(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4756 u84 84) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5333 u90 90) u93 93),Z1077,Z1077⟩,⟨(R Z2345 u125 125),Z6976,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4911 u84 84) u106 106),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5533 u93 93) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2646,(R Z7136 u28 28),Z2646,Z2646⟩,Z3787⟩,⟨⟨Z626,Z5035,Z626,Z626⟩,⟨Z1640,(R (R Z5673 u100 100) u107 107),Z1640,Z1640⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7436,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4113⟩,⟨⟨Z785,(R Z5170 u84 84),Z785,Z785⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6063 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3321,(R Z7746 u28 28),Z3321,Z3321⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4785 u90 90) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5355 u90 90) u100 100),Z1119,Z1119⟩,⟨Z2420,(R (R Z6997 u28 28) u44 44),Z2420,Z2420⟩,Z3618⟩,⟨⟨(R u65 Z424 65),(R Z4939 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),(R Z5564 u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u56 Z2683 56),Z7240,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3861⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5075 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5712 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3071,(R Z7470 u44 44),Z3071,Z3071⟩,Z4203⟩,⟨⟨Z806,(R Z5206 u90 90),Z806,Z806⟩,⟨(R u71 Z2021 71),(R Z6695 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3386,(R Z7829 u44 44),Z3386,Z3386⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z290,(R Z4818 u93 93),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5380 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2454,Z7035,Z2454,Z2454⟩,Z3689⟩,⟨⟨Z477,(R Z4977 u93 93),Z477,Z477⟩,⟨(R Z1470 u30 30),(R Z5599 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u56 Z2834 56),(R Z7297 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3883⟩,⟨⟨Z705,(R (R Z5114 u84 84) u93 93),Z705,Z705⟩,⟨Z1787,(R (R Z5754 u106 106) u107 107),Z1787,Z1787⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R Z5248 u100 100) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2128 121),Z6900,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3452,(R Z4583 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4613 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,(R Z5256 u100 100),Z875,Z875⟩,⟨(R (R Z2162 u44 44) u46 46),Z6914,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3470⟩,⟨⟨Z296,(R Z4826 u100 100),Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2487,Z7059,Z2487,Z2487⟩,Z3707⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4983,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R Z5609 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u117 Z2866 117),(R Z7303 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3983⟩,⟨⟨(R u7 Z716 7),(R Z5119 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5766 u106 106),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u126 Z3202 126),(R Z7595 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4734,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z966 u67 67) u84 84),Z5290,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2318 u46 46),Z6938,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3521⟩,⟨⟨(R u71 Z325 71),(R Z4863 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5519 u93 93),Z1210,Z1210⟩,⟨Z2619,Z7119,Z2619,Z2619⟩,Z3753⟩,⟨⟨(R u68 Z589 68),(R Z5014 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1598 91),(R Z5656 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2941 57),(R Z7356 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4068 u93 93)⟩,⟨⟨Z761,(R (R Z5150 u84 84) u106 106),Z761,Z761⟩,⟨(R u117 Z1911 117),(R Z5810 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z3261 u125 125),(R Z7696 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4761 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R Z5341 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u126 Z2384 126),Z6984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3595⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4921 u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5542 u93 93) u106 106) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2660 u113 113),Z7157,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3828⟩,⟨⟨Z647,Z5056,Z647,Z647⟩,⟨Z1653,(R Z5682 u100 100),Z1653,Z1653⟩,⟨(R u57 Z3020 57),(R Z7444 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4139 u84 84)⟩,⟨⟨Z795,(R Z5185 u84 84),Z795,Z795⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6245,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3335,(R (R Z7755 u28 28) u44 44),Z3335,Z3335⟩,Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4790 u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5363 u90 90) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2431,(R Z7012 u44 44),Z2431,Z2431⟩,Z3635⟩,⟨⟨Z436,(R Z4945 u90 90),Z436,Z436⟩,⟨(R u91 Z1390 91),(R Z5579 u93 93),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7250 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3868⟩,⟨⟨Z683,(R (R Z5080 u84 84) u90 90),Z683,Z683⟩,⟨(R Z1706 u113 113),(R Z5723 u107 107),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z3102,Z7488,Z3102,Z3102⟩,(R Z4219 u107 107)⟩,⟨⟨Z811,(R (R Z5226 u93 93) u107 107),Z811,Z811⟩,⟨(R u40 Z2041 40),Z6888,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3424,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4643,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z909 114),Z5260,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z2210 u44 44),(R Z6922 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3491⟩,⟨⟨(R u7 Z305 7),(R (R Z4839 u100 100) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R Z5396 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2504 u104 104),Z7066,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3713⟩,⟨⟨(R Z519 u27 27),(R (R Z4992 u100 100) u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1556,(R Z5616 u106 106),Z1556,Z1556⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7326,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z5127 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 Z1824 40),(R Z5773 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z3211,Z7630,Z3211,Z3211⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4739 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨Z2323,Z6943,Z2323,Z2323⟩,Z3531⟩,⟨⟨(R u71 Z332 71),Z4881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2632,Z7126,Z2632,Z2632⟩,Z3759⟩,⟨⟨Z599,(R Z5021 u107 107),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5663 u100 100) u106 106) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2946 57),(R Z7384 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4087 u107 107)⟩,⟨⟨Z772,(R (R Z5157 u84 84) u107 107),Z772,Z772⟩,⟨(R u40 Z1925 40),Z5822,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3294 126),(R Z7708 u44 44),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4768 u90 90),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1101 u30 30),(R Z5345 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2401,Z6989,Z2401,Z2401⟩,Z3610⟩,⟨⟨(R u1 Z392 1),(R Z4927 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1373 91),(R (R Z5549 u93 93) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2665 u113 113),Z7172,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3833⟩,⟨⟨Z652,(R (R Z5061 u84 84) u100 100),Z652,Z652⟩,⟨Z1657,(R Z5691 u100 100),Z1657,Z1657⟩,⟨(R u57 Z3032 57),(R Z7451 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4163 u84 84)⟩,⟨⟨Z799,(R Z5195 u90 90),Z799,Z799⟩,⟨(R u7 Z1990 7),(R Z6495 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3373,(R (R Z7764 u28 28) u44 44),Z3373,Z3373⟩,(R (R Z4476 u100 100) u106 106)⟩⟩,⟨⟨⟨Z268,(R Z4797 u90 90),Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5368 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2443,(R Z7018 u44 44),Z2443,Z2443⟩,Z3647⟩,⟨⟨Z452,(R Z4966 u93 93),Z452,Z452⟩,⟨(R u91 Z1426 91),(R (R Z5589 u100 100) u107 107),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7274 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3876⟩,⟨⟨Z693,(R (R Z5087 u84 84) u90 90),Z693,Z693⟩,⟨(R Z1735 u50 50),Z5731,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z3115,Z7520,Z3115,Z3115⟩,Z4235⟩,⟨⟨(R u1 Z825 1),(R Z5233 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6892,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3433,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5270 u106 106),Z924,Z924⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6926,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3505⟩,⟨⟨(R u7 Z314 7),(R Z4844 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1189 56),(R Z5410 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2522 57),Z7074,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3719⟩,⟨⟨Z546,(R Z4997 u100 100),Z546,Z546⟩,⟨(R Z1578 u27 27),Z5625,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u56 (R u40 Z2890 40) 56),Z7335,(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,Z4019⟩,⟨⟨(R u71 Z740 71),(R (R Z5133 u84 84) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u53 53),(R Z5789 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z3234 u64 64),(R Z7646 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4752 u84 84) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2339,(R Z6972 u28 28),Z2339,Z2339⟩,Z3566⟩,⟨⟨(R u7 Z337 7),(R (R Z4905 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5530 u93 93) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2638,(R (R Z7133 u28 28) u44 44),Z2638,Z2638⟩,Z3764⟩,⟨⟨Z620,(R Z5028 u107 107),Z620,Z620⟩,⟨Z1634,(R (R Z5670 u100 100) u106 106),Z1634,Z1634⟩,⟨(R u121 Z2957 121),Z7431,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4095⟩,⟨⟨Z780,(R (R Z5164 u84 84) u107 107),Z780,Z780⟩,⟨(R Z1949 u46 46),Z5868,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3315 u120 120),(R (R Z7737 u28 28) u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R Z4774 u106 106),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z192 u67 67) 68) u84 84) u100 100)⟩,⟨Z1108,(R (R Z5352 u90 90) u100 100),Z1108,Z1108⟩,⟨Z2413,(R Z6993 u28 28),Z2413,Z2413⟩,Z3615⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),(R (R Z5554 u93 93) u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u56 Z2673 56),(R Z7217 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3858⟩,⟨⟨Z663,(R Z5071 u84 84),Z663,Z663⟩,⟨(R u1 Z1669 1),(R Z5707 u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z3055 121),(R Z7464 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4188 u84 84)⟩,⟨⟨Z803,(R (R Z5199 u90 90) u107 107),Z803,Z803⟩,⟨(R u71 Z2016 71),(R (R Z6553 u28 28) u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3382,(R Z7793 u44 44),Z3382,Z3382⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4815 u93 93),Z287,Z287⟩,⟨(R u7 Z1145 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2451,Z7026,Z2451,Z2451⟩,Z3665⟩,⟨⟨Z460,(R (R Z4970 u93 93) u107 107),Z460,Z460⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5596 u100 100),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2825,(R Z7289 u44 44),Z2825,Z2825⟩,Z3880⟩,⟨⟨Z702,(R (R Z5107 u84 84) u93 93),Z702,Z702⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R Z3119 u122 122),(R Z7568 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u65 Z843 65),Z5240,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z6897 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3446,(R Z4561 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z5278 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2295,Z6933,Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u71 Z320 71),Z4852,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),(R (R Z5511 u93 93) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7081,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3737⟩,⟨⟨(R u68 Z580 68),Z5010,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1586 91),Z5652,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2936 57),Z7340,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4056⟩,⟨⟨(R u71 Z748 71),(R Z5140 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1900 117),(R Z5797 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3257,(R Z7690 u28 28),Z3257,Z3257⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4757 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5335 u90 90) u93 93),Z1079,Z1079⟩,⟨(R Z2346 u125 125),Z6979,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4914 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5534 u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2647,Z7145,Z2647,Z2647⟩,Z3789⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨Z1641,(R (R Z5675 u100 100) u107 107),Z1641,Z1641⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7437,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4115⟩,⟨⟨Z787,(R Z5171 u84 84),Z787,Z787⟩,⟨(R (R Z1974 u104 104) u118 118),Z6089,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3325,(R (R Z7750 u28 28) u44 44),Z3325,Z3325⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4786 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5356 u90 90) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2423,(R Z6999 u28 28),Z2423,Z2423⟩,Z3619⟩,⟨⟨(R u65 Z427 65),(R (R Z4940 u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1385 91),(R Z5565 u93 93),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u56 Z2684 56),Z7241,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3862⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5715 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7471,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4205 u100 100)⟩,⟨⟨Z807,(R Z5207 u90 90),Z807,Z807⟩,⟨(R u71 Z2022 71),Z6884,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3388,Z7830,Z3388,Z3388⟩,(R Z4496 u100 100)⟩⟩,⟨⟨⟨Z291,(R Z4819 u93 93),Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5381 u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2463 40),Z7036,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3690⟩,⟨⟨(R Z488 u106 106),(R Z4978 u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1471 u30 30),Z5601,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u117 Z2862 117),Z7298,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3885⟩,⟨⟨(R u7 Z707 7),(R (R Z5115 u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R (R Z5756 u106 106) u107 107),Z1788,Z1788⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5249 u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6905,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3454,(R Z4587 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27293 ok27293)
