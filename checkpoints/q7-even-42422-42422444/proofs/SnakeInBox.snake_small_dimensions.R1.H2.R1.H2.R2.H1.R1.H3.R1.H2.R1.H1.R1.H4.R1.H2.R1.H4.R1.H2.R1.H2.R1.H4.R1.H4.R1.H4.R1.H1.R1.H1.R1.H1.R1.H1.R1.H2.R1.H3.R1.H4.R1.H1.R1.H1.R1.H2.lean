import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s22928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102260621656092) (lf 57349) (lf 57349)) (node (lf 12819226791) (lf 1116994970223067194) (lf 12819226791) (lf 12819226791)) (node (lf 128108608659657) (lf 7010528450110397169700) (lf 128108608659657) (lf 128108608659657)) (lf 9328558108)) (node (node (lf 1433739) (lf 1026920777309929512) (lf 1433739) (lf 1433739)) (node (lf 12953559213) (lf 9150621013826612281444) (lf 12953559213) (lf 12953559213)) (node (lf 8121147447) (lf 104465953390654) (lf 8121147447) (lf 8121147447)) (lf 864785695515344940)) (node (node (lf 4228112411) (lf 8486367059599694495788) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035271) (lf 747672309497905160) (lf 128107132035271) (lf 128107132035271)) (lf 3260711) (lf 1053942377691824182)) (node (node (lf 26940786647049) (lf 125351037190196) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432137) (lf 1044931879968833548) (lf 14027432137) (lf 14027432137)) (lf 3359067) (lf 136348502523990))) (node (node (node (lf 4630618117) (lf 1026930672914726940) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 105559156768832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130307900137643) (lf 891802892078989348) (lf 130307900137643) (lf 130307900137643)) (lf 128649974218763)) (node (node (lf 3288604689) (lf 1053947873035026472) (lf 3288604689) (lf 3288604689)) (node (lf 12819292335) (lf 909823889604427824) (lf 12819292335) (lf 12819292335)) (node (lf 1941693) (lf 1071965570347876420) (lf 1941693) (lf 1941693)) (lf 100064618266676)) (node (node (lf 1297071879269629968) (lf 1035922479141044268) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1053955576194228362) (lf 8781442887394336833544) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 3260721) (lf 1053944574500093963)) (node (node (lf 6862972516324592599178) (lf 9150422830154240180278) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12765696389844770185290) (lf 6494001593950499291158) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3424615) (lf 1117018061242564708))) (node (node (node (lf 109960827576454) (lf 1035953265466703900) (lf 109960827576454) (lf 109960827576454)) (node (lf 65425170161687) (lf 1035937872303800392) (lf 65425170161687) (lf 65425170161687)) (node (lf 7449960527) (lf 101166210547750) (lf 7449960527) (lf 7449960527)) (lf 102258474024971)) (node (node (lf 10256632915856606773254) (lf 126450683035688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194305052832) (lf 5903633718300100444168) (lf 869299194305052832) (lf 869299194305052832)) (lf 3260681) (lf 6040223755)) (node (node (lf 24741763391523) (lf 900822184887795764) (lf 24741763391523) (lf 24741763391523)) (node (lf 114362968260748) (lf 7453376393276635529224) (lf 114362968260748) (lf 114362968260748)) (lf 3277119) (lf 1035933476472012864)) (node (node (lf 130304007577771) (lf 1026920777310191670) (lf 130304007577771) (lf 130304007577771)) (node (lf 14899871904) (lf 891795195497594902) (lf 14899871904) (lf 14899871904)) (lf 3482023) (lf 136347495235612))) (node (node (node (lf 81000834017453136398098442) (lf 1116987273641295912) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 202317522141232) (lf 909820589123387434) (lf 202317522141232) (lf 202317522141232)) (lf 125351036780555)) (node (node (lf 50031738724379) (lf 1116987273641361452) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486189767) (lf 6493974564656153624584) (lf 127007486189767) (lf 127007486189767)) (lf 3277079) (lf 864791193073483830)) (node (node (lf 125355869642914) (lf 918844280247222324) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966989007) (lf 6051225687487578062860) (lf 14966989007) (lf 14966989007)) (lf 3195211) (lf 112159246467148)) (node (node (lf 3288719399) (lf 8486367067296275890234) (lf 3288719399) (lf 3288719399)) (node (lf 129757943210148) (lf 828753601639006240) (lf 129757943210148) (lf 129757943210148)) (lf 3391869) (lf 6040223772)))) (node (node (node (node (lf 548871) (lf 1116994970222805020) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 9150639005135377612858) (lf 1450033) (lf 1450033)) (node (lf 136355080093924) (lf 828759099465662500) (lf 136355080093924) (lf 136355080093924)) (lf 102263909990428)) (node (node (lf 1433759) (lf 900822184887795752) (lf 1433759) (lf 1433759)) (node (lf 35738356211759) (lf 792710508485935116) (lf 35738356211759) (lf 35738356211759)) (node (lf 2039929) (lf 108863999901766) (lf 2039929) (lf 2039929)) (lf 900814492802809900)) (node (node (lf 6375858207) (lf 900814489246040108) (lf 6375858207) (lf 6375858207)) (node (lf 114362699792520) (lf 1044926382142177288) (lf 114362699792520) (lf 114362699792520)) (lf 3457321) (lf 864793387331960843)) (node (node (lf 1400875) (lf 1035953265466703924) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 891789697939456012) (lf 941365585509941392) (lf 941365585509941392)) (lf 3490139) (lf 126453166162010))) (node (node (node (lf 188423) (lf 112155958018076) (lf 188423) (lf 188423)) (node (lf 105564995944592) (lf 1116998268757917760) (lf 105564995944592) (lf 105564995944592)) (node (lf 1071986469458493610) (lf 828759099599880230) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 136348770959388)) (node (node (lf 11879456909) (lf 109957203165224) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 127556637384774) (lf 35738356162593) (lf 35738356162593)) (node (lf 1949886) (lf 122052099637316) (lf 1949886) (lf 1949886)) (lf 102263909990452)) (node (node (lf 1581217) (lf 9150611975841031946284) (lf 1581217) (lf 1581217)) (node (lf 44535388921869) (lf 101164197281800) (lf 44535388921869) (lf 44535388921869)) (lf 3473717) (lf 1116994971498381370)) (node (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 12765696389844702937114) (lf 792716002353086486) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359083) (lf 1117021358502264843))) (node (node (node (lf 352267) (lf 1117021358502264860) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 1035937872303833160) (lf 105015777091735) (lf 105015777091735)) (node (lf 13503516619794991923246) (lf 891803990382641190) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105562444922920)) (node (node (lf 100066162565254) (lf 1117018059967332392) (lf 100066162565254) (lf 100066162565254)) (node (lf 5033730115) (lf 828744803935240200) (lf 5033730115) (lf 5033730115)) (lf 3195149) (lf 125351036878859)) (node (node (lf 24741763391493) (lf 1026922976333217844) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436465227) (lf 1044943974328483848) (lf 5436465227) (lf 5436465227)) (lf 3440961) (lf 918844284475113544)) (node (node (lf 103915728511141) (lf 1035927976699183158) (lf 103915728511141) (lf 103915728511141)) (node (lf 6778806307) (lf 6272631660065350516762) (lf 6778806307) (lf 6778806307)) (lf 3424627) (lf 900814488306286620))) (node (node (node (lf 918828891648401546) (lf 109955995041832) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11585104749883086422042) (lf 128649974726742) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007735) (lf 936849889374634032) (lf 1007735) (lf 1007735)) (lf 128651921014824)) (node (node (lf 102265185853578) (lf 819749696221659180) (lf 102265185853578) (lf 102265185853578)) (node (lf 126457663250566) (lf 720650713075810312) (lf 126457663250566) (lf 126457663250566)) (lf 3277083) (lf 918834388870463542)) (node (node (lf 88858040197222780681601030) (lf 1035937872303685684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 828747003226963980) (lf 16040714443) (lf 16040714443)) (lf 3539277) (lf 1026932874555457612)) (node (node (lf 4228243499) (lf 8412616119798322495546) (lf 4228243499) (lf 4228243499)) (node (lf 13208400242012121219142) (lf 891800691847757856) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506557) (lf 136347495333916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559156588572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362477613) (lf 8412616123096857378880) (lf 4362477613) (lf 4362477613)) (node (lf 1925227) (lf 7453277329477995986980) (lf 1925227) (lf 1925227)) (lf 112159514787868)) (node (node (lf 1187857) (lf 1053944574500093992) (lf 1187857) (lf 1187857)) (node (lf 106115691405471) (lf 792723702222815268) (lf 106115691405471) (lf 106115691405471)) (node (lf 206716307144792) (lf 122058139484248) (lf 206716307144792) (lf 206716307144792)) (lf 94564040146955)) (node (node (lf 14966595743) (lf 918828887755554860) (lf 14966595743) (lf 14966595743)) (node (lf 127557309112456) (lf 7305676339897124077576) (lf 127557309112456) (lf 127557309112456)) (lf 3260715) (lf 102260353220619)) (node (node (lf 90068884532267569981440010) (lf 1117019159478976564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641372183) (lf 828747003898052630) (lf 52232641372183) (lf 52232641372183)) (lf 3514795) (lf 136348770959450))) (node (node (node (lf 1237127) (lf 6040502300) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 1116998268757950528) (lf 3959873587) (lf 3959873587)) (node (lf 15906726093) (lf 792724799788285990) (lf 15906726093) (lf 15906726093)) (lf 94567328481320)) (node (node (lf 14026940553) (lf 1026932871938015272) (lf 14026940553) (lf 14026940553)) (node (lf 106115691421881) (lf 6051162634893771505672) (lf 106115691421881) (lf 106115691421881)) (node (lf 3195139) (lf 936857580050448454) (lf 3195139) (lf 3195139)) (lf 109955995041803)) (node (node (lf 2885984291) (lf 864791188308672564) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 855758701897170952) (lf 44535388872717) (lf 44535388872717)) (lf 3424567) (lf 105562176667712)) (node (node (lf 26941055082509) (lf 8412616117599299239990) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3506539) (lf 102258474024988))) (node (node (node (lf 1400971) (lf 864785690750451752) (lf 1400971) (lf 1400971)) (node (lf 101167352037526) (lf 9150639012831959007304) (lf 101167352037526) (lf 101167352037526)) (node (lf 16040943791) (lf 127554489614374) (lf 16040943791) (lf 16040943791)) (lf 112159514787880)) (node (node (lf 12416376969) (lf 837764092583641132) (lf 12416376969) (lf 12416376969)) (node (lf 11953832472922519257092) (lf 5903651732698609958920) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 3162383) (lf 128651921014836)) (node (node (lf 55528088969221) (lf 900825483422728244) (lf 55528088969221) (lf 55528088969221)) (node (lf 5302214727) (lf 1044949471886704648) (lf 5302214727) (lf 5302214727)) (lf 3178821) (lf 109957203165195)) (node (node (lf 6936768500368374268044) (lf 9150611981338590085174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1603345245797105732) (lf 7305703371390492999706) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408249) (lf 1035922479140667420))) (node (node (node (lf 647215) (lf 125351036878888) (lf 647215) (lf 647215)) (node (lf 105015911211163) (lf 1053968763756265558) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007667) (lf 891809487940780080) (lf 1007667) (lf 1007667)) (lf 136348770959400)) (node (node (lf 10478164982626875817996) (lf 837764094731173932) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 40136939708425) (lf 7010501413119470108680) (lf 40136939708425) (lf 40136939708425)) (lf 3522845) (lf 100064886997046)) (node (node (lf 127005875298467) (lf 112156226453556) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 738667310608580620) (lf 1712209) (lf 1712209)) (lf 3342673) (lf 1117004865827602443)) (node (node (lf 7449600047) (lf 8412634134196832010298) (lf 7449600047) (lf 7449600047)) (node (lf 131407277777095) (lf 6494001601647080685604) (lf 131407277777095) (lf 131407277777095)) (lf 9060024348) (lf 100061329932316)))) (node (node (node (node (lf 872488965) (lf 1116998268757737500) (lf 872488965) (lf 872488965)) (node (lf 4362477585) (lf 918839882871832640) (lf 4362477585) (lf 4362477585)) (node (lf 13355992209000575352874) (lf 909828290805055524) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 125353386082332)) (node (node (lf 5435957261) (lf 105558888153128) (lf 5435957261) (lf 5435957261)) (node (lf 12953575583) (lf 101166479269930) (lf 12953575583) (lf 12953575583)) (node (lf 1007723) (lf 909835981346619460) (lf 1007723) (lf 1007723)) (lf 1035922479140667403)) (node (node (lf 14966841503) (lf 94564040491052) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 7305703361494888349704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3440941) (lf 1026922976333217803)) (node (node (lf 129205167038635) (lf 837769592020877366) (lf 129205167038635) (lf 129205167038635)) (node (lf 189121973370952) (lf 6125057705276382412822) (lf 189121973370952) (lf 189121973370952)) (lf 3457381) (lf 1053967666459263076))) (node (node (node (lf 9740061023700435124228) (lf 125351037190172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 169332575739940) (lf 918844281186779208) (lf 169332575739940) (lf 169332575739940)) (node (lf 15906480301) (lf 101166210383910) (lf 15906480301) (lf 15906480301)) (lf 9328558120)) (node (node (lf 7674638256168252833928) (lf 125351037157416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115557171361) (lf 630578719186059272) (lf 106115557171361) (lf 106115557171361)) (node (lf 3383707) (lf 127557308186704) (lf 3383707) (lf 3383707)) (lf 5771788299)) (node (node (lf 11476967587) (lf 1026920777309929524) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323595) (lf 74772696825864) (lf 130306155323595) (lf 130306155323595)) (lf 3473723) (lf 105559156588555)) (node (node (lf 1351106279510458380) (lf 8412634131997808754742) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966988961) (lf 999900282413105174) (lf 14966988961) (lf 14966988961)) (lf 3375473) (lf 5771690012))) (node (node (node (lf 42334217805837) (lf 94564040146984) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 1035940071327088716) (lf 16711622839) (lf 16711622839)) (node (lf 7449747505) (lf 909828291207708714) (lf 7449747505) (lf 7449747505)) (lf 6040125451)) (node (node (lf 12416458889) (lf 94563771777068) (lf 12416458889) (lf 12416458889)) (node (lf 56630687899719) (lf 693629115311538184) (lf 56630687899719) (lf 56630687899719)) (lf 3293455) (lf 136348502523956)) (node (node (lf 88253503491431971867082756) (lf 1026926274868150324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731143) (lf 6051207673089068548108) (lf 7449731143) (lf 7449731143)) (lf 3211591) (lf 1035937874518523976)) (node (node (lf 8707709974640019669132) (lf 7379562422871689527354) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15839592677) (lf 6125057710773940551712) (lf 15839592677) (lf 15839592677)) (lf 3539321) (lf 105557411659804))) (node (node (node (lf 1302673) (lf 900819985864507432) (lf 1302673) (lf 1302673)) (node (lf 103366643761306) (lf 1117018059967332442) (lf 103366643761306) (lf 103366643761306)) (node (lf 958565) (lf 8781541988576371720240) (lf 958565) (lf 958565)) (lf 819749693805658123)) (node (node (lf 2214846487) (lf 7527136367765052981292) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852101) (lf 1044925282630533128) (lf 48933703852101) (lf 48933703852101)) (lf 3309861) (lf 1035927978913873974)) (node (node (lf 1035927981531652230) (lf 6040502324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396576851988690042896) (lf 765688908372852748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3178841) (lf 125353386082390)) (node (node (lf 16040468655) (lf 1035930175722405946) (lf 16040468655) (lf 16040468655)) (node (lf 130857454854310) (lf 747687704002871332) (lf 130857454854310) (lf 130857454854310)) (lf 94567328481308) (lf 1053942375476805660))))) (node (node (node (node (node (lf 90117) (lf 1026922976333217820) (lf 90117) (lf 90117)) (node (lf 16040452263) (lf 8634103149472806371386) (lf 16040452263) (lf 16040452263)) (node (lf 136904835915977) (lf 7305676355290286866468) (lf 136904835915977) (lf 136904835915977)) (lf 100064618266652)) (node (node (lf 1302663) (lf 1035927976698888232) (lf 1302663) (lf 1302663)) (node (lf 105565801365676) (lf 9150639028225121796196) (lf 105565801365676) (lf 105565801365676)) (node (lf 7986798679) (lf 108863999754308) (lf 7986798679) (lf 7986798679)) (lf 864785690750451723)) (node (node (lf 6375596059) (lf 8633941012189639344172) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614601) (lf 7305658325498614562824) (lf 114912455614601) (lf 114912455614601)) (lf 3309863) (lf 1116992772206690358)) (node (node (lf 1333091880732508196) (lf 126450683035700) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724066449) (lf 7453340366678639755276) (lf 114912724066449) (lf 114912724066449)) (lf 3391835) (lf 125351037190155))) (node (node (node (lf 4630814725) (lf 1035937872303685660) (lf 4630814725) (lf 4630814725)) (node (lf 105564995961004) (lf 1026926274868330560) (lf 105564995961004) (lf 105564995961004)) (node (lf 131407411765419) (lf 1044943976207532068) (lf 131407411765419) (lf 131407411765419)) (lf 128652189450268)) (node (node (lf 5436088337) (lf 1116998268757737512) (lf 5436088337) (lf 5436088337)) (node (lf 12819292319) (lf 96765278355504) (lf 12819292319) (lf 12819292319)) (node (lf 1933500) (lf 111056580591684) (lf 1933500) (lf 1933500)) (lf 100059182432267)) (node (node (lf 1319071) (lf 1053936877918961708) (lf 1319071) (lf 1319071)) (node (lf 128656686538890) (lf 101164197117960) (lf 128656686538890) (lf 128656686538890)) (lf 3375413) (lf 1053944576715079738)) (node (node (lf 8633859947400709554314) (lf 7379562420672666271798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12765696389844770185242) (lf 828753600967917590) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3457383) (lf 1053968763756265483))) (node (node (node (lf 1138699) (lf 1053967664244621340) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 1053952271081717832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7449960495) (lf 999900283486847014) (lf 7449960495) (lf 7449960495)) (lf 102263909990440)) (node (node (lf 10256777031044682629126) (lf 128649974726696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 869299194036617376) (lf 6051207670890045292552) (lf 869299194036617376) (lf 869299194036617376)) (lf 3293449) (lf 9328869428)) (node (node (lf 55528088969251) (lf 918836583665713204) (lf 55528088969251) (lf 55528088969251)) (node (lf 1062963875027697804) (lf 7674737322161552801800) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3350935) (lf 1035933474257109003)) (node (node (lf 103915460059301) (lf 1035927976699150390) (lf 103915460059301) (lf 103915460059301)) (node (lf 1704096) (lf 6125039693076896153626) (lf 1704096) (lf 1704096)) (lf 3539313) (lf 94561490010140))) (node (node (node (lf 112711552868493) (lf 100059182432296) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751532957909034) (lf 9150639015030982262860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 202317522141232) (lf 855785096081817648) (lf 202317522141232) (lf 202317522141232)) (lf 125353654517800)) (node (node (lf 85231410240267290920763402) (lf 7084369473998944649260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 113263121064070) (lf 720650711733633032) (lf 113263121064070) (lf 113263121064070)) (lf 3293463) (lf 864791188308672523)) (node (node (lf 15302230181) (lf 109956934729780) (lf 15302230181) (lf 15302230181)) (node (lf 16040730831) (lf 6125012663782550487052) (lf 16040730831) (lf 16040730831)) (lf 3375437) (lf 112159514902604)) (node (node (lf 4228259887) (lf 9150449853951027707962) (lf 4228259887) (lf 4228259887)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 3416479) (lf 125351036878876)))) (node (node (node (node (lf 155659) (lf 900825483422728220) (lf 155659) (lf 155659)) (node (lf 26941189365801) (lf 7527172407557188288576) (lf 26941189365801) (lf 26941189365801)) (node (lf 128108541542600) (lf 7010555471708161441828) (lf 128108541542600) (lf 128108541542600)) (lf 105562176487452)) (node (node (lf 1695903) (lf 102260353220648) (lf 1695903) (lf 1695903)) (node (lf 35738356211743) (lf 101165137092630) (lf 35738356211743) (lf 35738356211743)) (node (lf 1693419988264583256) (lf 999907981276201030) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 918828887084204043)) (node (node (lf 10805829787) (lf 900814489514475564) (lf 10805829787) (lf 10805829787)) (node (lf 1044949476249747592) (lf 8781397851398063046664) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3522857) (lf 900822189384204346)) (node (node (lf 58827831877675) (lf 1053967664244621364) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 5903651740395191353366) (lf 52232775721031) (lf 52232775721031)) (lf 3539291) (lf 128649974726667))) (node (node (node (lf 319495) (lf 1026932871938015260) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 1026926274868363328) (lf 3691421747) (lf 3691421747)) (node (lf 129758144315562) (lf 792724798446108710) (lf 129758144315562) (lf 129758144315562)) (lf 94560953106439)) (node (node (lf 14026940557) (lf 1026930672914726952) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028272) (lf 936859781019861066) (lf 175926223028272) (lf 175926223028272)) (node (lf 1818814) (lf 15569977412) (lf 1818814) (lf 1818814)) (lf 105562176487476)) (node (node (lf 12953329809) (lf 9150620983040286703660) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 127555697967112) (lf 51132458688581) (lf 51132458688581)) (lf 3506485) (lf 900825487650652224)) (node (node (lf 26941055131685) (lf 8633941017687197483062) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241869901) (lf 7305703369191469744150) (lf 6241869901) (lf 6241869901)) (lf 3391851) (lf 1117021359777448042))) (node (node (node (lf 614411) (lf 94561490010152) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 1053952271081750600) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040943847) (lf 91265371242534) (lf 16040943847) (lf 16040943847)) (lf 109960223064104)) (node (node (lf 1319063) (lf 1117019159478976552) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 675614715459846152) (lf 5033746499) (lf 5033746499)) (lf 3244301) (lf 125353654517812)) (node (node (lf 55528357437477) (lf 1035930175722176564) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465223) (lf 8781541966586139164680) (lf 5436465223) (lf 5436465223)) (lf 3473729) (lf 109960223178824)) (node (node (lf 130304007577765) (lf 1053942375477100598) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181492323) (lf 6493992588950267789338) (lf 7181492323) (lf 7181492323)) (lf 3473779) (lf 918828887084204060))) (node (node (node (lf 112161729912970) (lf 112155286732840) (lf 112161729912970) (lf 112161729912970)) (node (lf 94905178124557991190806554) (lf 136347495645270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 974947) (lf 127555698294832) (lf 974947) (lf 974947)) (lf 128652189450280)) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 6272631650169745866760) (lf 1646665) (lf 1646665)) (lf 3375389) (lf 100064618528822)) (node (node (lf 88859811084653856798556166) (lf 1053952271081603124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 7453178237092054122508) (lf 14966972615) (lf 14966972615)) (lf 3178833) (lf 1053954472051294284)) (node (node (lf 7449468971) (lf 8633977048683239768122) (lf 7449468971) (lf 7449468971)) (node (lf 13208400242012121219110) (lf 87966836359200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539325) (lf 837769590141796380)))) (node (node (node (node (lf 1335431) (lf 1026926274868150300) (lf 1335431) (lf 1335431)) (node (lf 3288702993) (lf 8486403099391829803072) (lf 3288702993) (lf 3288702993)) (node (lf 61030076604459) (lf 7674638258362913259556) (lf 61030076604459) (lf 61030076604459)) (lf 9060433948)) (node (node (lf 1140957193) (lf 1116994970222805032) (lf 1140957193) (lf 1140957193)) (node (lf 12953575611) (lf 792723702625468452) (lf 12953575611) (lf 12953575611)) (node (lf 2040040) (lf 891817184522174526) (lf 2040040) (lf 2040040)) (lf 94567328858156)) (node (node (lf 10671579287) (lf 918828888023990316) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 765686709349597192) (lf 1663051) (lf 1663051)) (lf 3309867) (lf 102263910219834)) (node (node (lf 129204361732267) (lf 1117021358502264884) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104422856315822150) (lf 7010456384819777716246) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3375461) (lf 1035953267681312868))) (node (node (node (lf 1368199) (lf 125351037157404) (lf 1368199) (lf 1368199)) (node (lf 3691405331) (lf 9150611986836148224064) (lf 3691405331) (lf 3691405331)) (node (lf 15906726061) (lf 1044931881713664038) (lf 15906726061) (lf 15906726061)) (lf 3489988615)) (node (node (lf 11879587985) (lf 1053954470104891432) (lf 11879587985) (lf 11879587985)) (node (lf 106115691389105) (lf 6124949611188743929864) (lf 106115691389105) (lf 106115691389105)) (node (lf 3318163) (lf 1044949476047454278) (lf 3318163) (lf 3318163)) (lf 112159246352436)) (node (node (lf 2886000675) (lf 900819985864507444) (lf 2886000675) (lf 2886000675)) (node (lf 12249052440094493458500) (lf 891787497708224520) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3359035) (lf 105558888153099)) (node (node (lf 11068262641749675245580) (lf 8633977046484216512566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1576312102422429726) (lf 891813891356016662) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3539307) (lf 105557411561500))) (node (node (node (lf 1663115) (lf 900814488306286632) (lf 1663115) (lf 1663115)) (node (lf 104465886920854) (lf 112156226535500) (lf 104465886920854) (lf 104465886920854)) (node (lf 16040911055) (lf 7453277332776530870314) (lf 16040911055) (lf 16040911055)) (lf 9060401192)) (node (node (lf 1319049) (lf 864785690750517292) (lf 1319049) (lf 1319049)) (node (lf 97926681079912863791333380) (lf 6125012661583527231496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3211535) (lf 128649974415371)) (node (node (lf 29140078338053) (lf 918839882200645684) (lf 29140078338053) (lf 29140078338053)) (node (lf 6375989323) (lf 999873890375893000) (lf 6375989323) (lf 6375989323)) (lf 3195205) (lf 109960491647048)) (node (node (lf 8707709976289488486564) (lf 8634112154473037873206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1603345245797105700) (lf 891797393312874522) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3424633) (lf 1116987273641295900))) (node (node (node (lf 81605370723245044590002182) (lf 128649974415400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 104466222637226) (lf 1117019159478976598) (lf 104466222637226) (lf 104466222637226)) (node (lf 811059) (lf 96762929381424) (lf 811059) (lf 811059)) (lf 94567060111404)) (node (node (lf 10478164982626875817996) (lf 8412553061706957799468) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933703852103) (lf 738665110243147784) (lf 48933703852103) (lf 48933703852103)) (lf 3178785) (lf 1026920779659116598)) (node (node (lf 127005875364007) (lf 1026932871938015284) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465229) (lf 828753600296828940) (lf 5436465229) (lf 5436465229)) (lf 3359063) (lf 1117004867103031372)) (node (node (lf 11879702699) (lf 9150503897146556252218) (lf 11879702699) (lf 11879702699)) (node (lf 131407277777063) (lf 828753601907441700) (lf 131407277777063) (lf 131407277777063)) (lf 9328459804) (lf 100061598367772)))) (node (node (node (node (lf 2483101701) (lf 918844280247222300) (lf 2483101701) (lf 2483101701)) (node (lf 91880723694654925561987088) (lf 918839883140268096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13355992207350703931434) (lf 127555698196516) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 125351036682251)) (node (node (lf 2214731785) (lf 105559156588584) (lf 2214731785) (lf 2214731785)) (node (lf 12819325111) (lf 101166881873968) (lf 12819325111) (lf 12819325111)) (node (lf 1007707) (lf 936857579513495620) (lf 1007707) (lf 1007707)) (lf 1053936877918584843)) (node (node (lf 1318945) (lf 1026915279752052780) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 7674638242969750470664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3457325) (lf 1026922978950807610)) (node (node (lf 102816082649251) (lf 837769592289312822) (lf 102816082649251) (lf 102816082649251)) (node (lf 189124053770312) (lf 6272631657866327261206) (lf 189124053770312) (lf 189124053770312)) (lf 3539301) (lf 1117018059967332359))) (node (node (node (lf 9740205138888510980100) (lf 126450683035676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 1067481769849749676) (lf 891813892429758502) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 100064618266664)) (node (node (lf 1812127763) (lf 126450683002920) (lf 1812127763) (lf 1812127763)) (node (lf 106115288670369) (lf 7305541231908302716936) (lf 106115288670369) (lf 106115288670369)) (node (lf 3178761) (lf 130857453863000) (lf 3178761) (lf 3178761)) (lf 9328836660)) (node (node (lf 11476983971) (lf 1053942375476805684) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 999873890375729160) (lf 114912724082829) (lf 114912724082829)) (lf 3506491) (lf 1026926277217255488)) (node (node (lf 1351104630041640972) (lf 8633995060882726027318) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1818832) (lf 7305766419586253045782) (lf 1818832) (lf 1818832)) (lf 3408241) (lf 6040125468))) (node (node (node (lf 80999653353768227677749252) (lf 1026915279751708712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688377) (lf 1053954470105006156) (lf 16711688377) (lf 16711688377)) (node (lf 24696963152) (lf 891806189405896746) (lf 24696963152) (lf 24696963152)) (lf 9328869416)) (node (node (lf 101165808402568) (lf 94564040212524) (lf 101165808402568) (lf 101165808402568)) (node (lf 98530627489893313900199942) (lf 6051252706886319079432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3326223) (lf 136347495333899)) (node (node (lf 125905692565667) (lf 1035933474257109044) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 6272568601973985820684) (lf 7449862223) (lf 7449862223)) (lf 3227975) (lf 1053952273296474184)) (node (node (lf 8707709976289488437388) (lf 864793388808405050) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129757943210148) (lf 6493992592248802672672) (lf 129757943210148) (lf 129757943210148)) (lf 3187075) (lf 109955995041820))) (node (node (node (lf 1433745) (lf 918834384642424872) (lf 1433745) (lf 1433745)) (node (lf 104466155389082) (lf 1053968763756265562) (lf 104466155389082) (lf 104466155389082)) (node (lf 958517) (lf 1044949474571059248) (lf 958517) (lf 958517)) (lf 819749699509993516)) (node (node (lf 4228128799) (lf 864785692227010604) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 6272640657369000624136) (lf 44535120437257) (lf 44535120437257)) (lf 3162407) (lf 1053942375476805639)) (node (node (lf 26940786663461) (lf 125351037157428) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858317001) (lf 828759097855049740) (lf 114912858317001) (lf 114912858317001)) (lf 3277145) (lf 126452897726550)) (node (node (lf 11745452199) (lf 1116994970223034426) (lf 11745452199) (lf 11745452199)) (node (lf 127558852591782) (lf 1044926384021225508) (lf 127558852591782) (lf 127558852591782)) (lf 3489890311) (lf 1116992771199516700))))) (node (node (node (node (node (lf 155653) (lf 1035930175722176540) (lf 155653) (lf 155653)) (node (lf 16040583343) (lf 9150611983537613340730) (lf 16040583343) (lf 16040583343)) (node (lf 136904835899593) (lf 765702102512386084) (lf 136904835899593) (lf 136904835899593)) (lf 100064886702108)) (node (node (lf 1433735) (lf 1053942375476805672) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (node (lf 7986798647) (lf 12348751940) (lf 7986798647) (lf 7986798647)) (lf 900814492534374444)) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 128106595147913) (lf 7453232278088559411208) (lf 128106595147913) (lf 128106595147913)) (lf 3408169) (lf 1116992772475125814)) (node (node (lf 1333091880732508168) (lf 128649974726708) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027432081) (lf 891789696731480076) (lf 14027432081) (lf 14027432081)) (lf 3440987) (lf 125353654517850))) (node (node (node (lf 1105927) (lf 1053952271081603100) (lf 1105927) (lf 1105927)) (node (lf 97318457409680) (lf 1035933474257289280) (lf 97318457409680) (lf 97318457409680)) (node (lf 130857723322570) (lf 1071984265669754916) (lf 130857723322570) (lf 130857723322570)) (lf 136348502523932)) (node (node (lf 9731940489) (lf 918844280247222312) (lf 9731940489) (lf 9731940489)) (node (lf 7084410014100092207262) (lf 127555160989744) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040845503) (lf 114355115524164) (lf 16040845503) (lf 16040845503)) (lf 100064886702132)) (node (node (lf 12953329823) (lf 1116987273641672748) (lf 12953329823) (lf 12953329823)) (node (lf 1679437) (lf 891813890416492552) (lf 1679437) (lf 1679437)) (lf 3391797) (lf 1116994971229945914)) (node (node (lf 8633913991695816810634) (lf 864791189785149494) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 104576584825608357357895706) (lf 6494019608349008805910) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506535) (lf 1117019160754192486))) (node (node (node (lf 106507) (lf 1117018059967332380) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1117002666804428872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7449927759) (lf 127555698212902) (lf 7449927759) (lf 7449927759)) (lf 105562176487464)) (node (node (lf 10256777044239291965446) (lf 136347495645224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 869298094524989600) (lf 6124994647185017716744) (lf 869298094524989600) (lf 869298094524989600)) (lf 3326217) (lf 125351036878855)) (node (node (lf 55528894275619) (lf 102260353220660) (lf 55528894275619) (lf 55528894275619)) (node (lf 129756131049612) (lf 891787498916200456) (lf 129756131049612) (lf 129756131049612)) (lf 3375425) (lf 1053947873035026443)) (node (node (lf 103915460059277) (lf 1053942375477067830) (lf 103915460059277) (lf 103915460059277)) (node (lf 6913040483) (lf 7010483408616565243930) (lf 6913040483) (lf 6913040483)) (lf 3359091) (lf 819749693805658140))) (node (node (node (lf 94567664820362) (lf 102258474123304) (lf 94567664820362) (lf 94567664820362)) (node (lf 11585104751532957909018) (lf 125351037190230) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 24696717360) (lf 101166881472560) (lf 24696717360) (lf 24696717360)) (lf 126452897726504)) (node (node (lf 85232590957989897410068490) (lf 7379517379178834346028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126457260597382) (lf 7305631303900850290696) (lf 126457260597382) (lf 126457260597382)) (lf 3326231) (lf 900819990092513334)) (node (node (lf 1368103) (lf 109957203165236) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 6272586616372495335436) (lf 13893198023) (lf 13893198023)) (lf 3457357) (lf 1026932874287022156)) (node (node (lf 7449485359) (lf 900822185827434554) (lf 7449485359) (lf 7449485359)) (node (lf 56631493189671) (lf 7305703374689027883040) (lf 56631493189671) (lf 56631493189671)) (lf 3441021) (lf 126450682724380)))) (node (node (node (node (lf 286739) (lf 918839882200645660) (lf 286739) (lf 286739)) (node (lf 35737416605737) (lf 900825484362317888) (lf 35737416605737) (lf 35737416605737)) (node (lf 136355080093896) (lf 792723698934480932) (lf 136355080093896) (lf 136355080093896)) (lf 105557411463179)) (node (node (lf 1695919) (lf 102260621656104) (lf 1695919) (lf 1695919)) (node (lf 11732412989545260630046) (lf 765696606900404250) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 206716307161204) (lf 127556637884486) (lf 206716307161204) (lf 206716307161204)) (lf 94563771711499)) (node (node (lf 10805829783) (lf 8633977040986658373676) (lf 10805829783) (lf 10805829783)) (node (lf 127556839325832) (lf 6494019600652427411464) (lf 127556839325832) (lf 127556839325832)) (lf 3162411) (lf 918836583665713163)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 6051225692985136201750) (lf 52232775720983) (lf 52232775720983)) (lf 3318163) (lf 128652189450330))) (node (node (node (lf 581639) (lf 1053954470104891420) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 1035933474257322048) (lf 3959857203) (lf 3959857203)) (node (lf 130857655943338) (lf 7305703377987562766374) (lf 130857655943338) (lf 130857655943338)) (lf 94567060045864)) (node (node (lf 10805715081) (lf 1117002666804314152) (lf 10805715081) (lf 10805715081)) (node (lf 175926223028256) (lf 5682227753418909384712) (lf 175926223028256) (lf 175926223028256)) (node (lf 15973728446) (lf 130849266401348) (lf 15973728446) (lf 15973728446)) (lf 105557411659787)) (node (node (lf 1335331) (lf 9150638997438796218412) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 855758700554993672) (lf 42336231399437) (lf 42336231399437)) (lf 3522869) (lf 900825487919087680)) (node (node (lf 26941055131661) (lf 900819986804178998) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241869853) (lf 1044931880639922198) (lf 6241869853) (lf 6241869853)) (lf 3441003) (lf 94560953106460))) (node (node (node (lf 1155211) (lf 819749693805658152) (lf 1155211) (lf 1155211)) (node (lf 104465954168998) (lf 1117002666804461640) (lf 104465954168998) (lf 104465954168998)) (node (lf 131407411994831) (lf 7453376409769309945894) (lf 131407411994831) (lf 131407411994831)) (lf 112159246352424)) (node (node (lf 1237129) (lf 1117021358502264872) (lf 1237129) (lf 1237129)) (node (lf 6644359235) (lf 7305586267904576503816) (lf 6644359235) (lf 6644359235)) (lf 3293453) (lf 126450682724363)) (node (node (lf 29139809902597) (lf 1053944574500094004) (lf 29139809902597) (lf 29139809902597)) (node (lf 6376005711) (lf 909801897425715208) (lf 6376005711) (lf 6376005711)) (lf 3522881) (lf 109960491614280)) (node (node (lf 103915460010125) (lf 1116992771199811638) (lf 103915460010125) (lf 103915460010125)) (node (lf 1876069) (lf 828753601236353050) (lf 1876069) (lf 1876069)) (lf 3252619) (lf 94564040146972))) (node (node (node (lf 253963) (lf 5771788328) (lf 253963) (lf 253963)) (node (lf 105016045559979) (lf 1035953265466703958) (lf 105016045559979) (lf 105016045559979)) (node (lf 974899) (lf 1071957878195994672) (lf 974899) (lf 974899)) (lf 136348502523944)) (node (node (lf 51129505521691) (lf 8633895976193365557292) (lf 51129505521691) (lf 51129505521691)) (node (lf 44535120453701) (lf 6493992579054663139336) (lf 44535120453701) (lf 44535120453701)) (lf 3473693) (lf 100061329932299)) (node (node (lf 88859811120682653817520134) (lf 1117002666804314164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 6493992581253686394892) (lf 16040714439) (lf 16040714439)) (lf 3211601) (lf 1053954470104891403)) (node (node (lf 4228243495) (lf 9150485882748046737466) (lf 4228243495) (lf 4228243495)) (node (lf 13208400238163494748198) (lf 891800693055733792) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3383707) (lf 900819985864507420)))) (node (node (node (node (lf 1335435) (lf 1035933474257109020) (lf 1335435) (lf 1335435)) (node (lf 4362477609) (lf 8633977051981774651456) (lf 4362477609) (lf 4362477609)) (node (lf 13355992209000575549514) (lf 792723700276658212) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 6040027147)) (node (node (lf 2214731789) (lf 900825483422728232) (lf 2214731789) (lf 2214731789)) (node (lf 12953575607) (lf 127554355683364) (lf 12953575607) (lf 12953575607)) (node (lf 16712007864) (lf 104459510775870) (lf 16712007864) (lf 16712007864)) (lf 1026915279751708679)) (node (node (lf 12819095707) (lf 8412634126500250615852) (lf 12819095707) (lf 12819095707)) (node (lf 50033081294923) (lf 828759097586614280) (lf 50033081294923) (lf 50033081294923)) (lf 3375405) (lf 102260621656075)) (node (node (lf 102815948431523) (lf 7084387493895012302902) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104422856248573974) (lf 6125039690877872898070) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3391845) (lf 1035953265466703883))) (node (node (node (lf 1630343) (lf 126450683002908) (lf 1630343) (lf 1630343)) (node (lf 1387172460461703204) (lf 9150620994035402981440) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15906676941) (lf 8781442903887011250214) (lf 15906676941) (lf 15906676941)) (lf 9060122664)) (node (node (lf 14027071633) (lf 1117004865827602472) (lf 14027071633) (lf 14027071633)) (node (lf 106115691389089) (lf 6272523563778688778248) (lf 106115691389089) (lf 106115691389089)) (node (lf 3449251) (lf 127556637098054) (lf 3449251) (lf 3449251)) (lf 112155286732811)) (node (node (lf 3422871587) (lf 100061329932340) (lf 3422871587) (lf 3422871587)) (node (lf 12249052440094493458444) (lf 909801896486141960) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3391803) (lf 105562445103168)) (node (node (lf 1351106279510458404) (lf 9150485880549023481910) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1827023) (lf 936849887629803542) (lf 1827023) (lf 1827023)) (lf 3285391) (lf 109955994943516))) (node (node (node (lf 1155085) (lf 918828887084204072) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 1035940071327055948) (lf 12953526455) (lf 12953526455)) (node (lf 16040911023) (lf 792726998811541546) (lf 16040911023) (lf 16040911023)) (lf 5771689995)) (node (node (lf 1515681) (lf 900814488306352172) (lf 1515681) (lf 1515681)) (node (lf 11953940559313576148996) (lf 693629113969360904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3244303) (lf 128652189450292)) (node (node (lf 55528894341157) (lf 105558888153140) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 127552476348424) (lf 7449731147) (lf 7449731147)) (lf 3227973) (lf 1026930675263766600)) (node (node (lf 8707655931444491223180) (lf 9150620988537844842550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1603345245796859940) (lf 84668301475866) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3449251) (lf 100059182432284))) (node (node (node (lf 1187979) (lf 136347495333928) (lf 1187979) (lf 1187979)) (node (lf 104466222637210) (lf 1035953265466703962) (lf 104466222637210) (lf 104466222637210)) (node (lf 13651140118578578866226) (lf 891809489148756016) (lf 13651140118578578866226) (lf 13651140118578578866226)) (lf 94561490010123)) (node (node (lf 1279072873654468620) (lf 9150422824656682041388) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535120453641) (lf 7305649318299359805448) (lf 44535120453641) (lf 44535120453641)) (lf 3244321) (lf 1026920777309929483)) (node (node (lf 819750800901554310) (lf 1035940071326974004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436448841) (lf 747674509863337996) (lf 5436448841) (lf 5436448841)) (lf 3408215) (lf 9060434006)) (node (node (lf 11879702695) (lf 102260621885498) (lf 11879702695) (lf 11879702695)) (node (lf 128108608413863) (lf 7010510435711887654948) (lf 128108608413863) (lf 128108608413863)) (lf 94567060045852) (lf 1026920777309929500)))) (node (node (node (node (lf 4630585349) (lf 109956934729756) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783085) (lf 8412634137495366893632) (lf 106114751783085) (lf 106114751783085)) (node (lf 131407546245323) (lf 891802890871013412) (lf 131407546245323) (lf 131407546245323)) (lf 125353654517788)) (node (node (lf 3288473609) (lf 1026926274868150312) (lf 3288473609) (lf 3288473609)) (node (lf 12819325103) (lf 101166881923120) (lf 12819325103) (lf 12819325103)) (node (lf 1007675) (lf 108857557303364) (lf 1007675) (lf 1007675)) (lf 1116987273641295883)) (node (node (lf 35736342732817) (lf 1035922479141011500) (lf 35736342732817) (lf 35736342732817)) (node (lf 129206509478091) (lf 792708307113869320) (lf 129206509478091) (lf 129206509478091)) (lf 3506477) (lf 1035930175722176523)) (node (node (lf 129204361715875) (lf 8412553067204515938358) (lf 129204361715875) (lf 129204361715875)) (node (lf 51133398212635) (lf 6493992586751244533782) (lf 51133398212635) (lf 51133398212635)) (lf 3359079) (lf 1117018060974129252))) (node (node (node (lf 79791760605864921497911300) (lf 128649974726684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638307680279) (lf 109957203279944) (lf 34638307680279) (lf 34638307680279)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999)) (lf 100064886702120)) (node (node (lf 1237015) (lf 136347495612456) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 630578720528236552) (lf 869299194305118384) (lf 869299194305118384)) (lf 3211529) (lf 6040223751)) (node (node (lf 93469629776035) (lf 1116992771199516724) (lf 93469629776035) (lf 93469629776035)) (node (lf 130306155323533) (lf 127552476184584) (lf 130306155323533) (lf 130306155323533)) (lf 3522875) (lf 1026926274868150283)) (node (node (lf 1351106279510409228) (lf 9150503894947532996662) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14899871904) (lf 891795194289618966) (lf 14899871904) (lf 14899871904)) (lf 3441009) (lf 125351036780572))) (node (node (node (lf 81000833945388945089052676) (lf 1035922479140667432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136352328261814) (lf 1117004865827717196) (lf 136352328261814) (lf 136352328261814)) (node (lf 24696963120) (lf 93464394498090) (lf 24696963120) (lf 24696963120)) (lf 125351036780551)) (node (node (lf 1269787) (lf 1026915279751774252) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 6125039683181291503624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162391) (lf 136348770959412)) (node (node (lf 11544076450) (lf 1053947873035026484) (lf 11544076450) (lf 11544076450)) (node (lf 14027448523) (lf 6493929530858903093260) (lf 14027448523) (lf 14027448523)) (lf 3342663) (lf 1117002667811340360)) (node (node (lf 1433647) (lf 864793389076840506) (lf 1433647) (lf 1433647)) (node (lf 15571132580) (lf 1044925284241145888) (lf 15571132580) (lf 15571132580)) (lf 3219847) (lf 112155286732828))) (node (node (node (lf 1695889) (lf 100061329932328) (lf 1695889) (lf 1695889)) (node (lf 12953559227) (lf 1117019159478976602) (lf 12953559227) (lf 12953559227)) (node (lf 8121147495) (lf 127555160703024) (lf 8121147495) (lf 8121147495)) (lf 837764092583575563)) (node (node (lf 6375612447) (lf 864785692495446060) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 6494001586253917896712) (lf 48933166948361) (lf 48933166948361)) (lf 3211559) (lf 1053942377423388726)) (node (node (lf 22542605918217) (lf 126450683002932) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 7305703363693911605260) (lf 14027448525) (lf 14027448525)) (lf 3293529) (lf 126453166162006)) (node (node (lf 12819226795) (lf 1026922976333479994) (lf 12819226795) (lf 12819226795)) (node (lf 130857387475110) (lf 6494019616045590200356) (lf 130857387475110) (lf 130857387475110)) (lf 9060122652) (lf 900822184887795740))))) (node (node (node (node (node (lf 286725) (lf 1053944574500093980) (lf 286725) (lf 286725)) (node (lf 8781505959783715651750) (lf 9150620990736868098106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117020816129425608) (lf 1044928583044513828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102258473926667)) (node (node (lf 1695879) (lf 1116992771199516712) (lf 1695879) (lf 1695879)) (node (lf 35738356244535) (lf 792710508083281932) (lf 35738356244535) (lf 35738356244535)) (node (lf 7986667575) (lf 936857586492899398) (lf 7986667575) (lf 7986667575)) (lf 900814488306286603)) (node (node (lf 6375596055) (lf 7527172396562072010796) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035209) (lf 747672310840082440) (lf 128107132035209) (lf 128107132035209)) (lf 3424553) (lf 864793392096739386)) (node (node (lf 1333091880732491784) (lf 136347495645236) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027399313) (lf 76971720081420) (lf 14027399313) (lf 14027399313)) (lf 3473755) (lf 126450683035659))) (node (node (node (lf 73735) (lf 1117002666804314140) (lf 73735) (lf 73735)) (node (lf 105564995960976) (lf 1053947873035206720) (lf 105564995960976) (lf 105564995960976)) (node (lf 130857723322538) (lf 828755801064947750) (lf 130857723322538) (lf 130857723322538)) (lf 136347495137291)) (node (node (lf 10805715085) (lf 109956934729768) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 15570763899) (lf 1581121) (lf 1581121)) (node (lf 1949918) (lf 127557308121156) (lf 1949918) (lf 1949918)) (lf 102258474123275)) (node (node (lf 1319057) (lf 8486529189186280128556) (lf 1319057) (lf 1319057)) (node (lf 44535388921925) (lf 936849886690279432) (lf 44535388921925) (lf 44535388921925)) (lf 3424565) (lf 1116994970222805003)) (node (node (lf 8633913991695749628042) (lf 864791190053584950) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765696388745191309338) (lf 828759098526138390) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3539303) (lf 1117021359509012586))) (node (node (node (lf 221195) (lf 1117019159478976540) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 1026930672914874440) (lf 105015777091751) (lf 105015777091751)) (node (lf 7449927727) (lf 1071957877524906022) (lf 7449927727) (lf 7449927727)) (lf 105557411561483)) (node (node (lf 12282224791) (lf 1035953265466703912) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 6493929528659879837704) (lf 4765294659) (lf 4765294659)) (lf 3178765) (lf 125353386082356)) (node (node (lf 29140078370853) (lf 102260621656116) (lf 29140078370853) (lf 29140078370853)) (node (lf 129756332400780) (lf 8191246156226359771144) (lf 129756332400780) (lf 129756332400780)) (lf 3408193) (lf 1116998269764829248)) (node (node (lf 130303739125901) (lf 1026920777310224438) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181475939) (lf 6125057707475405668378) (lf 7181475939) (lf 7181475939)) (lf 3391859) (lf 837764092583575580))) (node (node (node (lf 112159850864778) (lf 105557411659816) (lf 112159850864778) (lf 112159850864778)) (node (lf 11585104751532957843482) (lf 126450683035734) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 958563) (lf 891813893100847152) (lf 958563) (lf 958563)) (lf 126450682626059)) (node (node (lf 10604470410) (lf 819749695953223724) (lf 10604470410) (lf 10604470410)) (node (lf 1035941177416278150) (lf 7453205256490795139080) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3244315) (lf 918834388602028086)) (node (node (lf 56628540153895) (lf 1026930672914726964) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 6493947545257412608012) (lf 14966972619) (lf 14966972619)) (lf 3490125) (lf 1026932871938015243)) (node (node (lf 3154468903) (lf 900822186095870010) (lf 3154468903) (lf 3154468903)) (node (lf 61029808136231) (lf 1044931881311010848) (lf 61029808136231) (lf 61029808136231)) (lf 3473789) (lf 128649974415388)))) (node (node (node (node (lf 548883) (lf 105558888153116) (lf 548883) (lf 548883)) (node (lf 3288703017) (lf 900825484630753344) (lf 3288703017) (lf 3288703017)) (node (lf 136355080077512) (lf 7305703376888051138596) (lf 136355080077512) (lf 136355080077512)) (lf 109960491499548)) (node (node (lf 7600842271574581133446) (lf 1026922976333217832) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691405495) (lf 101165405528090) (lf 106115691405495) (lf 106115691405495)) (node (lf 1693419988264583256) (lf 114361558040656) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94567328825388)) (node (node (lf 12819112095) (lf 9150485875051465343020) (lf 12819112095) (lf 12819112095)) (node (lf 1044949476249747592) (lf 765686708007419912) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3195179) (lf 918836587893719098)) (node (node (lf 90068884532267570048622602) (lf 1053968763756265524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48934106488855) (lf 6125012669280108625942) (lf 48934106488855) (lf 48934106488855)) (lf 3342687) (lf 136347495645195))) (node (node (node (lf 1122439) (lf 1117004865827602460) (lf 1122439) (lf 1122439)) (node (lf 3557187603) (lf 1053947873035239488) (lf 3557187603) (lf 3557187603)) (node (lf 15906726117) (lf 7674638259462424887334) (lf 15906726117) (lf 15906726117)) (lf 94560953106443)) (node (node (lf 11879456905) (lf 112156226453544) (lf 11879456905) (lf 11879456905)) (node (lf 175926222913568) (lf 5903588682303826657288) (lf 175926222913568) (lf 175926222913568)) (node (lf 15973728446) (lf 909835982286176326) (lf 15973728446) (lf 15973728446)) (lf 109960223064116)) (node (node (lf 2617548835) (lf 837769590141796404) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140421) (lf 7305766411889671651336) (lf 51132727140421) (lf 51132727140421)) (lf 3359031) (lf 918839882200645643)) (node (node (lf 24741897609229) (lf 900819987072614454) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755165) (lf 8781442895090918227990) (lf 6241755165) (lf 6241755165)) (lf 3457387) (lf 3489988636))) (node (node (node (lf 1269899) (lf 837764092583575592) (lf 1269899) (lf 1269899)) (node (lf 104465954168982) (lf 9150611991234194735176) (lf 104465954168982) (lf 104465954168982)) (node (lf 16040943823) (lf 891803991590617126) (lf 16040943823) (lf 16040943823)) (lf 112155286634507)) (node (node (lf 1515671) (lf 819749693805723692) (lf 1515671) (lf 1515671)) (node (lf 55530505183301) (lf 675614716802023432) (lf 55530505183301) (lf 55530505183301)) (lf 3326221) (lf 128649974415367)) (node (node (lf 55528894308389) (lf 1116994970222805044) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 936823495189987336) (lf 7449747535) (lf 7449747535)) (lf 3547567) (lf 109957203165191)) (node (node (lf 130303739076749) (lf 8486529194683838267446) (lf 130303739076749) (lf 130303739076749)) (node (lf 55531981545509) (lf 828755800259641370) (lf 55531981545509) (lf 55531981545509)) (lf 3375481) (lf 1026915279751708700))) (node (node (node (lf 385035) (lf 6040223784) (lf 385035) (lf 385035)) (node (lf 105016045559963) (lf 1053967664244621398) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007715) (lf 1044939578966261808) (lf 1007715) (lf 1007715)) (lf 136347495235595)) (node (node (lf 51129505521677) (lf 9150404810258172526636) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964805) (lf 828752500516749320) (lf 48933166964805) (lf 48933166964805)) (lf 3490077) (lf 100064618561590)) (node (node (lf 88859811120685952352403462) (lf 112155958018100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 828752500785184780) (lf 16040845519) (lf 16040845519)) (lf 3244369) (lf 1053954472319729740)) (node (node (lf 7449468967) (lf 918836584605384762) (lf 7449468967) (lf 7449468967)) (node (lf 13208400242012120989734) (lf 6272640672762163413028) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 9328836615) (lf 918834384642424860)))) (node (node (node (node (lf 10872766598) (lf 1053947873035026460) (lf 10872766598) (lf 10872766598)) (node (lf 3288670225) (lf 9150485886046581620800) (lf 3288670225) (lf 3288670225)) (node (lf 13355992209000575549482) (lf 1044931881579446308) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 9328869404)) (node (node (lf 3288473613) (lf 918839882200645672) (lf 3288473613) (lf 3288473613)) (node (lf 12953575599) (lf 792724802137096230) (lf 12953575599) (lf 12953575599)) (node (lf 2039992) (lf 891817185730150462) (lf 2039992) (lf 2039992)) (lf 1026915279751708683)) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 792708305771692040) (lf 58829979623499) (lf 58829979623499)) (lf 3391789) (lf 102263910252602)) (node (node (lf 129204227498147) (lf 7379535399074901999670) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882121) (lf 7010483406417541988374) (lf 66526426882121) (lf 66526426882121)) (lf 3424613) (lf 1053967664244621323))) (node (node (node (lf 1122313) (lf 128649974693916) (lf 1122313) (lf 1122313)) (node (lf 169332575739954) (lf 9150639008433912496192) (lf 169332575739954) (lf 169332575739954)) (node (lf 15906676909) (lf 855785095410728998) (lf 15906676909) (lf 15906676909)) (lf 3489988619)) (node (node (lf 14027202705) (lf 6040502312) (lf 14027202705) (lf 14027202705)) (node (lf 106115557171377) (lf 6493884492663606050824) (lf 106115557171377) (lf 106115557171377)) (node (lf 3482023) (lf 1071965570348023878) (lf 3482023) (lf 3482023)) (lf 9060401204)) (node (node (lf 11208532131) (lf 100061598367796) (lf 11208532131) (lf 11208532131)) (node (lf 12249052438445024641036) (lf 936823494653018120) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3440955) (lf 105562176700480)) (node (node (lf 11068262641749675245580) (lf 918834385582129206) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1826975) (lf 101165136805910) (lf 1826975) (lf 1826975)) (lf 3342703) (lf 112155286634524))) (node (node (node (lf 24740957888517) (lf 94563771711528) (lf 24740957888517) (lf 24740957888517)) (node (lf 136902151184567) (lf 1026932871938129996) (lf 136902151184567) (lf 136902151184567)) (node (lf 1076488969238724782) (lf 1044931881982099498) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9060433960)) (node (node (lf 1515657) (lf 918828887084269612) (lf 1515657) (lf 1515657)) (node (lf 11953940561512800755716) (lf 7305604282303086018568) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 3260687) (lf 136347495333895)) (node (node (lf 55528894275589) (lf 105559156588596) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 1071931485487562760) (lf 6375989319) (lf 6375989319)) (lf 3162439) (lf 1026930675532202056)) (node (node (lf 8707709976289488486540) (lf 9150639002936354357302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130307766132901) (lf 891797394520850458) (lf 130307766132901) (lf 130307766132901)) (lf 3473785) (lf 102258474123292))) (node (node (node (lf 1187975) (lf 864791188308672552) (lf 1187975) (lf 1187975)) (node (lf 855787295844155546) (lf 1053967664244621402) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 991349) (lf 1044943977012838448) (lf 991349) (lf 991349)) (lf 819749699241558060)) (node (node (lf 2214846491) (lf 7379562415175108132908) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 738665111585325064) (lf 48933166964745) (lf 48933166964745)) (lf 3277089) (lf 1026920779927552054)) (node (node (lf 1035923583015338118) (lf 1117004865827602484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448785) (lf 7453250294686092181516) (lf 5436448785) (lf 5436448785)) (lf 3490135) (lf 9328869462)) (node (node (lf 12819243183) (lf 1026922976333447226) (lf 12819243183) (lf 12819243183)) (node (lf 130857454854342) (lf 7305658340891777351716) (lf 130857454854342) (lf 130857454854342)) (lf 94560953008139) (lf 1035927976698888220)))) (node (node (node (node (lf 2483134469) (lf 109957203165212) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 131407546245291) (lf 90165859614756) (lf 131407546245291) (lf 131407546245291)) (lf 126450682527755)) (node (node (lf 5435957257) (lf 1035933474257109032) (lf 5435957257) (lf 5435957257)) (node (lf 12819325087) (lf 891809491497566256) (lf 12819325087) (lf 12819325087)) (node (lf 208915397509212) (lf 127556636950596) (lf 208915397509212) (lf 208915397509212)) (lf 1116987274916986924)) (node (node (lf 1297054836638056464) (lf 1026915279752085548) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 113263389532298) (lf 1044931879700398088) (lf 113263389532298) (lf 113263389532298)) (lf 3522861) (lf 1053944576446644282)) (node (node (lf 129205167022243) (lf 8633913996089433210934) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232909840411) (lf 1044925283570057238) (lf 52232909840411) (lf 52232909840411)) (lf 3408231) (lf 1117018059967332363))) (node (node (node (lf 13490069641) (lf 136347495645212) (lf 13490069641) (lf 13490069641)) (node (lf 34638307581975) (lf 1026930672914841672) (lf 34638307581975) (lf 34638307581975)) (node (lf 7449960551) (lf 936849888703545382) (lf 7449960551) (lf 7449960551)) (lf 102263641554984)) (node (node (lf 47832447049751) (lf 125351037190184) (lf 47832447049751) (lf 47832447049751)) (node (lf 869299194305118368) (lf 5682272789415183171592) (lf 869299194305118368) (lf 869299194305118368)) (lf 3227913) (lf 9060433972)) (node (node (lf 1351717) (lf 864793387331960884) (lf 1351717) (lf 1351717)) (node (lf 129756332400842) (lf 1071931485487398920) (lf 129756332400842) (lf 129756332400842)) (lf 3244351) (lf 1026926277485690944)) (node (node (lf 97318390292621) (lf 100061598629942) (lf 97318390292621) (lf 97318390292621)) (node (lf 1818784) (lf 82469278220310) (lf 1818784) (lf 1818784)) (lf 3457393) (lf 128649974317084))) (node (node (node (lf 81000834017446539126980612) (lf 1053936877918584872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 202317522141232) (lf 891806190613872682) (lf 202317522141232) (lf 202317522141232)) (lf 125353386082344)) (node (node (lf 50029859676187) (lf 1035922479140732972) (lf 50029859676187) (lf 50029859676187)) (node (lf 98531217821735768226848774) (lf 6272613635771236352008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3227927) (lf 837769595577647158)) (node (node (lf 15302172834) (lf 1116998268757737524) (lf 15302172834) (lf 15302172834)) (node (lf 14027448519) (lf 7453160222693544607756) (lf 14027448519) (lf 14027448519)) (lf 3162443) (lf 1117002668079775816)) (node (node (lf 3288719403) (lf 8412580091001303466042) (lf 3288719403) (lf 3288719403)) (node (lf 15839568036) (lf 6494001599448057430048) (lf 15839568036) (lf 15839568036)) (lf 3375485) (lf 5771788316))) (node (node (node (lf 1302667) (lf 100061598367784) (lf 1302667) (lf 1302667)) (node (lf 12685107373) (lf 1117021358502264922) (lf 12685107373) (lf 12685107373)) (node (lf 8121147479) (lf 891817192172601406) (lf 8121147479) (lf 8121147479)) (lf 837764098019508268)) (node (node (lf 2080595991) (lf 8412580083304722071596) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 828753600028393480) (lf 48933703852041) (lf 48933703852041)) (lf 3227943) (lf 1053942375476805643)) (node (node (lf 26940786663433) (lf 128649974693940) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448521) (lf 792710506137124876) (lf 14027448521) (lf 14027448521)) (lf 3342681) (lf 128652189450326)) (node (node (lf 16040452267) (lf 1053944574500356154) (lf 16040452267) (lf 16040452267)) (node (lf 136904835916005) (lf 828755800930730020) (lf 136904835916005) (lf 136904835916005)) (lf 3489890315) (lf 918836583665713180))))))
set_option maxRecDepth 524288 in
private def p22928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17060f38d328b6f127469d45b585fe33d201ec027007900e601380388077009c01d44198932106220dc4990835105e24c8416882b126420a43a989360ea21d2c49b07490e8624d83a082d300ac0b4405f808a017a0c6c04903190b7601682dc80b7011402d431b80960c6a16dc02d05b50b7e01682de82db00ac0b6416f805605ba061c0290185031601480c4818300a4060431980960c6202ec04500b901860228060846f11ec11b423988f608e211ac47b0469123623b848c84c7127413143a789360e9a1d1c49b074509ae24e826a84d312741344267893a099a132c49d04c9124623b8490831f01240c743d588f20f521e8c47907a10f4e23c83d28b4317542e445978baa1682298c5d50a61141e2ea85068b2317542cb455f8bc6178228bc5e30a2d13462ed84d08a9f176c2af454d8a9e153229ec54f0a7914b62a7852c8a3f153c28f450b8a9e142a278c54f09e116262c885888aef16442bb45678b22159a277c59109dd16be2e085ae8b4717042d145658b8215922ccc5c10b3116a62f685c48b3b17b42d4458f8bda16722a1c5430b6d16362a1858e8aff150c2bf45718a8615c227cc58d09f115ee2da857a89ef16d427b45538bba154a24fc5eb093d179e2f4849e8bc3178424f45e58bce127a2e5c5e5093d11d62e584748b8b171423a4d1b8056346a694c0bb005234a2682c47b1a9133f60288d0499d7014467e4ce1806a338218fc053063d01ae026806a82eb00cc0ba4177806605da0bcc03302f1069e02881a6834301440d041a380a2068a0d2c051034933560288cd4819300c40644067809a019a034c04d00d1039e02780e685cb00d417242e7806a0b9a66bc0b119d514fe21a84a28a3714a4288c5c10a3513a621c81d289bf0a0466440e5808e0392174c03505d1064626f853e81cb03940c8851109d1173605a838889ff13fc2e6853e821b0434047450f8a1e064226bc05119ad0106017804080e7135c03940e38056038a6b1c0b706c2023a263c4c700bd35762ab84ba9ab335640904d1b83ce346a2b0c5dd0ac107ce02881f3011d0c86029832089e713cc0904d2f80e634bc061432380a60c8a698c2fb06f1349603e808d0449001e11f80069a43006402f45c780fa089a2a0c02705ea0b7226dc4db00e5136603c80890449090625f856e847b090411e8cd889a31344039416b89b205aa258c4b100e5140e2f185c708e9139e013817d003600e2006c09b02fe0784003c02709ce16342818169001a001c69044e7804e130c2718d308963135c2da854081c702ec07f804904c208fc0718d5d09be139a008c01100e6349425845558b9a15522aec5430ab9131e26380729ac304e40ae44d389a601ca6afc1371a3d132e25f84ca9abb02ec06045138112144a6adc20d055d14d62f185349ab3137c27a45118b6a1442289c079044d133e2b88543099d1336289858d0999355e09483c29aab174c2a44d53891a354624f85d10bc617826a7c5290a13170428445838bc6160a2a2c3ff07b514ce29985ed0a8a353610a82aa8ba717542e94d4b88f608b411b44b9897214ca6a4c22d0469351e05384dc9a8b0d8c0474d43814a13726a0c13702b9019603c807f00c934ee23d822d1a7534fe0c6850f80e63494287450d8bb6143269ec4f5097f173425f4d3b846a34341324d398bda14ca69bc47b046a345424644c98bba132266cc475093e33642e24d33809200ac0998d33031a13f627e8d358bba143a420c0f701d601cc02e84c789a2176c26347d18fa21f940aa884089ab1354039455b8b9a156a699c13302d534c601c8005018134b6696807289bf173426f4d2f89be173426a4d2d89ae138406044dd809a01920a6c5db09b905260a48151029a2372695c0290036026c01c8d1980e6346425d4d1f840200cc123817489f7347c27d4d2981fe0302693c5db09f5155e2ed85569a4b17742694d2389e6047a690c0c10072137468fc5db097534760288d1c99db014c67644b38966140a2d5c5e30b55136628180730966136268ec1fd0349346e09981689a33176c26845bf88ba12de25b85be8bbf177c24f4d1786e20cfa074c04f01d1343668685328807100c2494d158ba214962f18524896b174c25a85490555344e10482aa8727120c16c8392897312e42a24d118a8a14be2f6852e9a1f085466f45278a4e0ab425a85489a1b17b42914d0b846e33c624f8cf10a4d0fb60b382d9048611cc1f645c98b9211d229dc5890b2214ea2c0c5ed0b0134261d184750b0a17542e445738bda15ca683c5d50a4d34160fd81a29a072e1c0d88c729a0304e413c4cff84ea09e4028813903fa068a67ec1390386068267dc05306ca0c8a67cc27f04f133de14084a299eb0bcc5a442e3806a0b8a270c5b509c133ce24f859719e317542f24cef806a0d941714ced86ce0c8a675c02f060e0102674c02f015e0102673c0b30576089a672c3790aae176c2b54ce380a60d9418f4ce186be0c0c1714cdf893e0aac2f085e30a8d33761d5849b062e336e1d0849f0b0233662f685de99af07fc0d24cd582760682669c49b062e1062668c477091a0f4c667c5d10b2b178c2ca4ccd836a332e24f851b0b82179a664c4390945331e24d83ab062e0e9a662c37f070e023a661c259092d123e23b8481091d33061088464997f08440da4cbd82ce060a245c4770915) (ReplayFast.packedGroup 6 0x5d42fc867b046212046fb804f01c22e445e6823f0c01098612d870504c22d845e4867b0bf2120424e8aad0d252f265e4820905662f2c24e86051bd60eb43784deb88ee157c605c5bb08ba2fd621e84a897972f241048dfb0902127423b8bcb087210cc5fa8d5318030ebc1d6876297eb120424e861d0c22188c24683c70ba2175c2ca84b707a21194197876897970a040268051002a057c0ec4bc98502075e026805103ae074421b8dee971b0f4c5b3c5990a512d8612d87050dbe1824240871709362ab61d68768951b08ac11b426184b61c1413086df0c86120435481470d4b08ac69b463d9a0e3412300cbf504c9098609482608be733c4682426184b61c1413086050be6180424081471bc23412130c63d056e37dc12d87050d4a06a400a815d056e0ac4040817501ae1bc432d82610d851a960d4801502ba014c02883ad01c22e343528d7f151a051c0aa8662951b18e40a586ca8d4b1274546876f0d492a3611681470cd61e660c58a8c8c7b096c382863d09451dbe240876988ee354a328c3c707a518f606b8015035205740408175009a013c32886050c7a1bc407087690dd201645568b608ed318f4040801502ea06a403a843508621bdc1128bca8ca3035c00a81a902ba120411887990ed21dbc5b386110ca21d8c070814b17192d9e0268b670c2e196c02c820f02962db25b3c49d08ee2d8e1d58d528edf06a46f24769802a06a40ae807501ae020411282310f32014c0268051009e0b04142876f1afe1da430e86630f0a0164070820f16cd1dbe026804f1802062c311866b0ede2f2402c8b8d155b2d8c0be8aac980308c4240826317eb14dc5f7c5d309191e660d48477010201d421a8431044a0b041428bf5179618743c28bef0f312fd623b85f30cb619ac5f7c3ad1bb92f2e028814b171a2f240c58bfd15d605fc5f74bc99bd6188a578c317082909860288147171a2f241308bf515e205fc6054bc998022e6c11f8bee978f0c5c1d047058e5237dc382862901c21e425c6c04d00a2013c5b08bc9035a2f2a382c705178e19c436e81470b6d1c165e38705010200540278dfd02ea19c45c681470db937f60d48df9802a05725e3c7050102005434f82811bf205d433886dd178e057c6fdc43719ed2f1e0268051009e076421b87a1029e2e365e3823f171937e6140804d00a219c436e85b7027e053c0ec84370f4137de03f80c89a53179425b845a951b1274028804f04d22a346944df588f216fe2df85e49be717942cc83d09be3020403a82269bdf00540af4ded9b42105a230c5e5096e11826f5c0e10f1937a624e855e9bbb12746ee4de18a5a37826f3c22d1a15132e00c803b099617126f2c08100ea08926f1c4b70bc937862ec848c9bbf07ec09d81769bbb062c2ef8d3904c5376e09b8176899b00842664dd980960d4c2684aaf812e0284557415982fa04bc0ac4c13813a027c6094dd7822a09c40744dd58166374e087808e85770aec1114dd1816604440474dcf86da0b9a6e6c1390341333e667848c9b9736fc047804f04f137261088cde9b8f11746e2c4b70bad370e2168431063d37061cf83189b7f01440fe808e9b7b10c42134d2f805234ba6ddc36505cd08a60c48272844708a403d82229b73341c2a44db7851e09ca6dac3c507a536ce0ff8cea9b63096c24b4daf886e128a6d6c47b0bc9158e2b183369b4b179425b84648f47145c2dd4795815601a23a1c22b0a5a08d238ec045009236aa366c5df0b3a106234cc59d0a29199e29b8d071a95158e2ce85628c3f187c2c5853d0b0e16bc288871d0f4636343ca86cd086e199c34c471d8c3e161c2c5853d0a221b3433384330d311b3602380450092128c36686990372084438e87428d9b011c024827f0d99199e30f85870a22011402481b9041e199a6aac04b009210623c3cd550559187e6d2861f0f0d36ae10881b88c3f0eb430f4da98872369e13f84a29b4b367c3c34da38ad2147c0dd4da18b5e17926cfc04700960e9a6cec199084d366e13e84a29b3306641394d978aca161a38ec27d0d9b1c743668d95845a09a26c9c1390345363602580491b1936462e985ac9b1f35442454d8d878e106a6c5c04b06aa13426c4c04d014e023a6c3c4a1067d11d62d184749b0b0d1c1904d5d812e0cb4010805e85bb007417882dd1aba00ea6c1cc7318ea0bf46384c7385e20bdc6394d8188720d126bfc42f085535f605b82248a1f01240f482610a1d35ee0fb82b31aed35e61af82e682d304bc27384fb02d135de05b82269aeb0d342684d738076132c02e4d119a220aaa6b8c44f094d08860fc8220821b00c40864d6f816e0e226b6c119054935ae0fb81191ac50dae1b582e89ad30dac1734d6786d60b8a6b2c22d04c53526198805c899b028407581ad099934ee00c80389a670d7c1714d31846a14942a382aa9a570fc417441cf839e07342514d299a72177a691c431085534862a9832505a533d62688d228bd317a41524841802605722f6c3d702c117ae25f803c8bd3081425345c1858e0b72109c2130b8107561af82e883a3075425081d08bc715ac1bc45e18862128a266c05b099a06322eec49f0a9a0ab2081c10309a114062b385e689c3346c28084e11a51131e02284c682d700ac0b545db812a21022eac0f91a55172604f8d30801b03e40064541869615022e2c0451a41)) (q (ReplayFast.packedGroup 6 0x131c01282f705e20214041803300621a041df8beb190a2efc6258c73013603e4006817f03c2001c11d8c9505620a94252826f04da32b45ea8c5d06b20f9c023813302d51a061dc80d519210cf60aa823906732d9c1ea4025964e0bdc17882eb010e021403b80330062009400984a319522efc6258c7307720ce404e81e117d60e2465180f9064a10e4218833d06a2068c5c3868118b92c9e17b82f509cf2cec64744c781c600d426384e705fe2cec64344e7806a2cec64444c781c600d42638b2707722fb404d8033189e32240428013193a00745a384e7007230840bf815d02be360c21b8e0b09452d1e018803517820ee45f680f9013600cc6278087010a020c01284bb098213dc08f8121054e35dc63a81e10552325c25280e7196e2f5c6c580eb195e2e2419d831e898f2c9c1dc8031005e131c06d416982fa05a2263c0e305fa2c9c1dc82eb010e021403b803507122fa42638d831aee13d615b8cc90449131e01a8031177a03e404d8033189201dc0438389001a05fc11d823f1926131c15382b10242128c27a833d097e34ec5c244c7806a00cc62481e100ee021c1c48325010a020c0128013054a129465084c709460ce421c8431067a32640d18b8506aa316c340c0191c09131e01a827f04da131c3408c5b035a2e12593c0351c0e322a071c0e3164e2cee06a83c2964f00d40178b2516520bcc59340e3967600c401783b901b60bac043807701c60e22567cb4905de2cf2316c2ef1631038e0718b3a898f01dc26e40e381c60c941dc82eb010a01dc01a8031005e00940098bcb168a2b3c5748af7167203e40118b550c5a128c19c843908620cf45a6822503462af41a88b1d1c1202545a384c68c5b00bc57b8033160e021404184a11bfe382c58e817b04b6191410882a90c5a2cc413f825905492f2e07183b905d6021401a802f17962b9457a8b4917fe37fc2518d351632382e15b8d769a6b00cc01a802f16060214041817b04b609643228211055218b469a8b2e97ff00bc01a8af500662c0c0428077002610e4218833d044a068c55d8b19168e05ec3164bcb85d6021403b8033006200bc1778b0115962b8c5798b3d025e0e3c07c8bcb09460ce421a8439067a2cd420582251572012c1a883e3162e02540bd8b6e979700bc57984a11bfe00bc0198b01010a01dc12d8653044e05ec58b40e38772021c0418033006200bc0098bcb02ba073c2518d81038609fc0748323084e12942258e0b01c6094c1778b0117fe2b2a071c033006200bc5678b0715d22af456c8b1301c62cc2705c035006600c40178acd16062b9455d8ad716222cbc071c0eb01c5076e14081da9c1300cc01781e103be2bea340c681042a18b25a9cde115192d1e0d681b115d52cee01a802f16a62cec5a34e0781aa0efa702c1ad098d380e042807704490ce6043807706720e22700c46d046d32ce65982ff19692f3e2d485ce96132f3c5844b3b85de2cea6ffc3df081d176e02385da9bfb07b40034df78a4a08e25e1c0f9178537ae2e88db78a4a08d26d9c14f1a09354e0aa83d497ff0e3c5ff4d31845634c269ac27f0549348e10a82ae97330e3c5cc42dd858e0b725fbcbf7030230b2684c2150dc11e4e37981670f25318e0bd817d163931666da8c1996ce08d2168c2c705a13006142825297ff1dec37581670ca52f3e0bd8b1e9797004c21a843902c12f2601980310536094a5d3c17f02fa30225c8c03500660fea5b7c1e102d52da613f82748bd70de42f5856e89a7079c0b74217814a0102109c02d07ce012c2098133042e084c0b54217841e063469a821709a52a66095838507812a3e2f285af08291e662d785868ee709f46db471b8ba216541e84717875a126c11880e11a11075618681d506211c3e1e383d08dbf0a5425546a988da123233fcd7f1b661092321c43f079610522f9c47b0be5182657f8c3905e230ea302c05300a210cc21545f98b2216f222fc0e505020984029804d00a21aa42fc81d103b2082421c8433086e190c38787230e360f1c0a783d318322dbc5ff85950652104c2dd845e8bf31b7c304805300a217e438d8d7f0e461264302876f0e5117e600a83cd02bd03962fc86050e52098436f84811bee19fc142848d0c12120423b8051009e17442e7852f0abe126c238849915322a2c547824303ce04cc07f80bb01c919fe2fc82610dbe19fc6fb808100ea00543b986428c1318241d687168ee7083c0ba8225174e30a411f8c628bf3098424b85f88c0b098424b45f98c0a17e4130869f0c521dcc3c8869f0c5208c407083ad16c61e643d54b6380a601446914773809a013c3b980590f2203845b446f188020f62374c4850796336233dc2850951188e1ba845a8c2f0f1423c8cd88c230b2c008460584c21bc430280e10c2e19ea2fcc2610bf2184430286f101c2185e029804d00a2013c5e78b69031601643808d230dd118466fb82610bf2184430b86230d86014c0268b63068a30025b1c477093a379a311c4770102005402783ad01c208c424e8b91093e14f4132823f02ea2f3230bc129094209840408075044a0b12308c6171792120423b849d04c2188c5b186108c4711dc24e805300a2013c2188623031612345e78c590ba20e742af4bc98c2e014c0268b6107560d143084b6189021c1623b849d1aa518061c083c28bf3098404080150d26) (q (ReplayFast.packedGroup 6 0x382609f82349c0f053c6da4e05853612aa700c365064137f667983d29bd708ac6f54a8f89320f1c5474de780fa0c8a6eacd4b046e08ac4ce4dc388e6106a6d1c32306ba0d1a6d0c47708f226326cfc0070eb91cae003872a9aef37fc1f04d4988ee11ec36c4d358a7609a268ac0b1008133f61c1808e99d70dc422d4ce79a1a359266cc49d08f6379a66accd508ce106c3cc83a699ab177c659c581074d32a621e867a97ff11f45ff86429947044c0734c9f827e0f7a648cdeb0921149e2938a8c991f0a4c2554c8b8abe172c2e88d071c021232608c3ff07ed2e1e1ff83d896d70f1c20e4b3b9a0e08e2557c523046925366fb85d08f2f36e415747839a0e16123b6c0c901b51d9e6ca8d0d1a091cbe16c83e88e1b04e41ef46d388e608da357c0070d5d1b3609d81fb034d19fe24e8499129917ae04f85ea8427077c10944cd83be1332287c1010a1d13d62198b8682d7007c27a40e381c605aa2e2c4a10cfd056600d81588b0f02646a4456583ee375218cc3490631140604e8aae8843024c2e24419885e109219bc1fd16750cd60fd8cd4836f011c0248d9481e70dbc0ff808e81e306dc07884210832011c02583b101e60e943c540f388320cdc023804b008a161c2c5856509e20cd41b883c3023603ca210c0f1036e140424d842f0866011402486910f0605546d184208a0306dc23d8501036e03c4210c04b008a0cdc19a83710866011c02483c30222351c0738b6b08422d92310c11701cd16c608d85b08c3711ec24e85e48ad3082416040f1836e106419b8047009601141dd83bf06e2046c19a856909e203c4079c0f30c4103c60258045066e0dc419a85690a3e13c40238049086610bc078861b0bee193e0aa81ba883f107c34b842f0d35107e21b84330f2d106619b841f08f6012c024864f1b1a106421e84a70d9a0ec466e87828d9b129c1d8843719ba1a4224ac3ff092a0fe4100824707ba1a2e09b81748c9f126423d8da0883f126423d804b00921b3402580450092332c0dc84590bca159419a433788f6012c0228049083e10bc21b84350eda1a2c24c8da10832106c21e847309520cdc2b1cccb03710cde14282110e5e377419b441f883e11ec02280490ece10e421886970f2e12642b181b904221cf46d08499008e012c0248419083610f423985df1a7212a413482930e31158e24c8cca883f158c20f843308721db46c683c70b5a164420e864e8ac70124022815503761464683851f08f608d4238849e883f1a2c218869b1b1a0f1c2d685910c5e10760a783d2866f0a4c38641b7836e107420f83370d62012c0228437086610e436486d30d6a0b3c2b18d8c883f107c35a83af0bfd107e20f81b68b630dc41e1441f8872107633a820f0c6d0cde0db804b008a012436085b10d6a0eac20e85870aca0cd422c83370b5e107a19bc6c10b621ad41d5849b08f20cdc2f3441d8d8216c435a83ab1b3d0cde36085b10d6a0eac02580450ace162419b841d066916c63608047009610d421883810d921b4c1dd8d8d076216c42c483a8883f1b24669842f0da51076023804b065e322a0dbc637083e1b6c0db86d3086610bc2188c8f0cea1b2435a8519029616446da83d5083a187a0dbcc110b66147c64881b70c3d324660885ab0b7610fc22e4c8b874e1b020dbcc110b5a164420f86db036e19d421b84390d921ad41e383d1083b0b3c20186b0836f107c36d8637008a012420e81b7092a052c1ff86c89823107c36d804b0c86363430f86c907fe10dc24a841d0ce9107e31b80470096012420f8c11191610f45fe86a3090212342e885170a6a323c369841b08e612a4142829304d61a9a647c04500923242645c04b008a0124645845d083219d42dd86d30a2e10bc6474c91886610bc33a8c8f8d92052c0db4c118b5a174c608848d09021a8a20fc41f0da6323c2d685d3091a11fc35c4c8f809601140248d8d08361b242358437091a323c33a441d80960114024841d0db606e428c85150ba61674246846b0835323e2e885170371314e14984a8982316ac2dd845d087a2ff614a84a8883b0114024825b0d5a06e420e85110a9619ec155441f8c6e012c0248433085e088c33a86c902c6052c5fe8421182110760258045009210f46458675037214542ce84190da6107c20e822318a5322e21b84330d921b4c6c685ab0b761172643c14b1b69320e2ca850498eb0c7c6bf4bff9b22122a5fbc42f07b501c603882de97d3370c21345b588ca371424844d38266134a006c00d16a216d45aa400d801a32ca5e5c5f908b90c66164832706312efe1f88dce8f9f04ec67e468197ee05fc34047ad8f5a2efc3e1814f0f9d2efe0a3814b0fc51eb63d687bd02aa1eba5c3c19903a51c6e23e83c50e352d361158cd88e371c6c2464b499aa212425a3c4b509212cee1368cea964f041c1c880c2964b08441574b23820a37f2340c17d181d13d60d8805e898f14b411c426f898e09bc59244c785ee131a273c47f091500962468d15046d001e01a802f000e00945928b29098f0bbc5914025806a0094644826f85fa320a012c2f105ee3212003c025000d05ae64f82fd1969038e17882f7195500961d88e06801b0bdc17a8cb8800f021407184c705ea0bdc003800d191e339c1e1400d85d60bc417b8087010a01dc6428d7709ea0e22003c0e3098e0bdc17a84e701c6) (ReplayFast.packedGroup 6 0x8b41324bb9806208fc5dc4b4d9a7a00ea041c0831b3603a24e9c49d045a16a24e5c231050e090a4e2c27f1b3126ee01a80331db926ce2198d9c89eb10d41ef416b84fe13d204bc09702d526ae23d8da0933f11ec5a646e989321ba2442c0291a591fe617d801d00751e5e3cb8d4a8e0311e42af46fd843e087404744b18756172a173c4a7040a12aa06fc0df1d3212c41b882e713561fe4254843d127622144e58e4f08f6085423185bb0dfa26ec1d5855e8dfb1fe44cf89d7095210f4258837105ce26ac2498885042a118c2de85970b7614944e284ab12760edc06f87010dfa18041be89b308aa274c205848305b210d41f484731c120f7a6b1c4550951267e25882e71356271423f8371110a0854476cdc509191fe617389ab050a221425883710df7085474082aa862b03841d142e7938a0b9c442825b13ae0c544d9893b09621c0437e847f072e122c2e885250a6a1bec14282931de20acc4cf80ab1dce34144768d65027e06240e846fb85ce221449d825b13ae11fc18a89b3072e122c2e885250df612c41b880df058208242da46fb84fa0a044cf8ee711d90c56173825b13ae2214258837101be1c0437e83871de2271423f848d0bae12dc2328209041e0b0414088ec85cf12c41b880df0e021bf424b89d708ee0c5472a899f093a0b9c4d9837f0df60b0c10487f91dee3692173c49713ae27141cb82eb01be0c5425887010dfa358c4e982d91dde0b9c2068cb49ddf037c74cc3b5077d358e6b186fb076a3bba6b1c4a909560b0c22a83b71ac51bee14c8ef101621db218ac49713ae0c542de85d3091a11fc4e24315935612c41b8831508c912c606f83c2862b085444240df81be12ac08784a7040a1c0437e8127011e0d8c1dd4219875a157a06fc0df025226aa06fc9cb1c9e0ec43fc83ad02361bfc37d893b08f6179c74c855f1df61624476854707460e8421c82ad055e038406f89bb03c60a3410c831509613bee1d685e71d32162447683a31b4e03844cf4ef982563bc23c3c78709193bde1d689ca9deb0af4779c1f91ba13bc614c8297011d3bbe1b184a69cab09f472a4eed884e0cd41fe4eeb809a014c1a24ee381c62d5276fc0a500d1315660084b4980b21bc18b886a974f062c0da4b7f828e2e9a5bcc04f00a209e25b8cb7118aa2dfc0d78c1496e32dc40d581b116f12dc65b881ad1809161e01085868bb70ca42ed4db99dc623820bbc20102ed2e9e7308db91a092bbe76f8aef174e2fca774c14703053b9e0a38d049dc7253c0c589929dbf3b8c76f4ee5840605da771c18102f62bfa595cb2b18d63b860bf8c449dbf30a45d38b149dbb0ffc1fd4edb84b2093276cc2151daf0dd46d24ed59bee16ea769c2150b7d3b464af821510e93b3e2198cf69d9b07e42544b8d82aa2e32765cced06853b2623f874a9d8f0abc08d83c29d8b24ac0aa89909d870a6c2544ec188fe12d2397c43f0e5d340e6818c1e9cef39dc2ef4eb1878e11e47584ebf853a3934139437d870a0df404747998f32331a75ec4810919392e24c83ab1c9538d671a83d29c4712041e38e229c5f0a6c7174ebb88fe12044df4eb98a2e151a75bc189087a105a6cbce770a450cce6cb83329c5f38bc1264bcb842a2f2c3284eb58b3616542a685bb05563ace654845c9d63055411585a90b261942716c14f1c591c360aa870c8b4308ac24385a09d5f05547434ead878a140a755c21508b93aa61e3841696cf053c5b34ea7828e231a679c49919e53a06740846496cf38445b386509d4b055460ccc190ca13a8e23d81551d43172c68385911d3f08d423983d29d3b08446608e9b9d020aaa2fcc5f908c93a661088e979b92302e2af828518153a5624d849914ed3a4e1e58485087e3a460b383ea9d1f12a4746c36f095533f61b4832286f70dec67e4e8b8f321052744c14f1d0f08ac62c4e85841e118a741c40509253a0625b854a9cff085447b4d178626345a6e2cdc508c939f6108820f113539ee107845c9cf308442df44618422118273bc581074539d610a88589ce7084422e4e7187d616e62c785b89cdf0a4c13a4e6d8bae168c1f54e1987623862735c147118939a61158d0a9cb339641d04e67842212d2732c20f0369398e11584810485398610682aa9cbf126c24c89849cbb120423f89349cb711dc5a44e598762323a72bc04f00a209da0b4c1ed02d1342e23d8d0a9cab0a4c15f4e538936126453f4e51893612645174e4f893612644e54da39b460d12726c1ff0951392e2ef8e498b02331a723c37506650a3e1478cce9c8b051c11a4e4387f60fe4720c36d05c538fe21a86f09c7b0a6c13a4e3b853609ca71cc1471c2138de2af8547055d36de66885d108e636da71ac46d183138ce4a684909c6305540a788609c5f1f3c1394e2d82aa21626c7c4771b1d2e365c682389c5725cc1d787e29c5311ec3a14e27841a337a386cd071c21068e38681a2999f095412644b5896a1232387cccf0e1d38960a78d3090a305540a7885099e733cc3874e218a5a3882711c14b19a1388623682348da71b4c20a4d919b22105270fc58f0b9d387611584850b51386e0b382d91859344e1428d129bd72d9c11c448f9bd6123a70cc4a7087a105270bc47d0919385609483be9c270554708c22b0469131e263849e8e871d0c24f4e0f86d2023a706c27d051e09d2705c0ab00cd)))) (q (q (ReplayFast.packedGroup 6 0x21cc3f38f9d1326121c6d8849312ba061410a843d0952397c4c28285075a0aac2a385490a62165c1f783ff07da263a1f7c7011315061636889850fce0eb472f88731f3a264c1d8895d092608540c2898f07fe37d44c54185842a059c1f785a70b4a165c28585770b7a06141c982ff08c50fbe24382d907dd3e8e661893a9f43330c0644f9f875a038473b4f9d930a25fc23f8e5f08ee12342e8855f075a1f9a7cdc43d1b8d3e662468f978bae176425b854d1f2733042d88b249b8f371c2464f0585da3e4a36ac3c509091b4625586d50da23c141df83bb094e35d61b18d749f2b0a842544f93878a0fa27b3c0631d9532c67b38cb09f23385c69fc9d30b9d332e02c83af199606f25cdc44b084a10b4219833496b7012469f41af973606bc5ad4f8f833e04f27c6c2931f17112c2544deb9bd636d27c4c14f1bd610727c3c21518d51e6618b879908292e965d284aa9f0b0a4c5d28c8e9f0710bc1ef4f81829e3a827bfc28504c5140e24e82310a053df62cb84849d4311ec7504f7b82aa16542928e9e9ef3053c42b4f7787e6393a7bac3b508a6129a5d2c2bf057a3bcc2544b9b80aa06bc5cd81b1174937061008d6c8bd317a42554bdf86ba0c7a1a9c3531b811846025861097b3172c23783d08217042c0734ae1814e019a56dcadb17b22b840be8bde97b306040bd8adc95b72f6c56d817f17b13dbe219819904fe0762643c98110de236c64389829e3f11bc66842638312098a3bac77508fe12042368477095226fc142829b052a27d45108f6f042a0aac2a3853504ca3c7c41880ed0f2e25e2641cc830ca13db61d785ca8eeb3db43ba8f709d373a6c22e4f7382560f0a3bac47f0eea29a23bbc0e704f51dd622a843d08fe120423484771ee60dc4694845b0b763dd44df87750eee0a8c1be8831075e294a7bac4ab076e1dd43bb837d14a63cec4184f7388a6115423f83bb076e1dd43bb8f29011d3dc623f847d14cd3dbe23f88b69edb11fc23e844b14cd383e02980330406383a7b5c4a105793da61c083469dcb3b942134f6785ea0bec5a24f6588720e22199c3ab062e0ccc5e34f63845a055411a4f618a3608d27afc43f08b53d7621b83de9eb710f474c4f5999e238e27abc433033210aa6e9c33f068a02ac26e4109869a04242684d75840a374a59cc0a31ae913e618e84310849130e00e82fb167105b627c84c2807b05b400d803c8b830d2c17685c09bb303f46ec4d45816e3512784c4231e113d5667684ae9ea72da43e7827a9ea307e4047822706de1b7a7a7c34f03e213527a6c3f106c935160fc8d449e97026c01d457f89ca15fc1cc4efb88460fe2652c09d1df50b7e272855d05bd2d965f48322821b02cc08644fb86920b2418d403d89f600f25a7c04903d2135259cc09f00790bd65a78b3905ea32925a7c2ed05e22d3a5aec4991e952d6613f8b64835f2d640d781ab16b92d665ac81ad17393d2e24d849d13fd3d2607c838f0189132e04984ca99f322b40a7896c96ef0db417442db801e0b6a5b2ccf9022a09ca091c123077d1c8e4338851113919ae23b8cde809f062c029804d00a2013c02c8b7716ca0c5c07087228cc719ac79b86629e8f11dc71b4e8b862e3a2c1d04a8f88f22a3a7a2c05300a210b27a1c28104fa0392308c3510c213d0621a8eea961b01440278cf8956b01340288ab1956a2c3455881ab156d2c360d681af15d901fe040807f01ca0a92585c051009e0a6c13d441395f6104c585411f81d6047a575c051009e09de13e8276956b2ad457581b116193cfe11381d09e7b126423d83170b4216b420a4f3b89323ce61d7855e9e6f01440298d7e9e6b066413f816b1e67076405480669e63056c27a4f2f863a109209ac12f026a08d20b6c12f02fa05b2352c4810d493cb623982348aa3155c2a847f9813e1fe23c3c4810f0d3cae1c38f29824e0f0a793c22d1e4b062c1344e918866109a242c4851d213c8e6a78ee89cab0a4c74784ab095209f472a4ef5845612140b38e4507d6163e2c785229cab3bd472a4f218896109a4cfc499078e267a78fc49d19bd3c760a586509e3732a41554f1982aa36da1fbc44b07ed3c5e0a78db69e2b10d41ec4f1388962ff20edc43703b50f6e21b83da892b12542544f1186ea1192779c36f1de517e62fc83d49e1f112c1fc4b099e1e2c2457c4f0f9e1e05fc0be8c169e1f2fec0c08c329e1b009c014802d15992b0607f80f7158135ae2538d6b09510f8621a83e09e1703ec05184da9d1b3a3422b4f0983fe069a4e5c48502ce272a783cef109553c161dd80b5077d3c0e464887502aa2182780c1470296263277fceff1272051c4754eff829e052c4674efb80363bea290c4f70a41016e00c805a818702ec0614efd8912103a5c9c0fb17253bee0c080389def0e3c1cc4eef803200ea6acc48108fe26b263fc23104c907ee07c8d59018105d661d823f18fd04ee09d81fb02e90d961b282e886070c0c0204edd85e60de274cc42f084d393e10181789c6b0eb418a4db79b6e11ac71a4db79b6e123223ac47507d12d2623b83af169114ee29d83a28c63014402681d10c61382605683c29ae70d4416582da865b0bf41968d72867702ac19d80669a5b34b42a343ef82ce0fba6e2c14f18b1368621b86f09b3b0c4c2124d99800e1d2a69ec423064134b629a8d2c8e3f127424c871e9a5b) (q (ReplayFast.packedGroup 6 0xbc11f825904a20e2c1ed840906190f962048b0887b708fc305803300620f6c10a85fd0a4a151c1f245fd8bfa184c0ba823f04b21b641168bc90e49184e0ba823f04b217f411b86d88bfb0f6c1c5823f0c1600cc01885fd042a184c2ec854d07c9184e246847f0ef5150623e85408bfb182c1ed82151c2e17642a6823f006600c41f2cc0105550f6e128838b02ea08fc12c866d0c6a199423e848d0ba214941ed813f1a0a2f2431f43db88fa12342eb84b7006a00bc7c183090d5619a21c5c251071610045c8438b82ea08fc1c582590c160f6c3ce865f042a12d423f877887b7182c1ed821507b605d411f838b04b2182c1f286d9029e0aac2a385f18b2a1494796841c87cb182c1ed838b1e2e3b0435b43db82ea08fc31a82590cda35245e48df50c7e19a41ed847f0ca50f6e1e38d3f09190e2e11f803300623002128c175047e0964003860b006a00cc6cf864b04a20ff410a843d1d92371a128c175047e0964003864b0d5e09442068007029e1d540a38685027e0f6a128c60b02ea08fc35782591b3e001c325821504a208d429685d91d921232128c033006211b462a423f8716001c128875d000e1b9435780070c96182c009874b047e04fc0af8e11137614a43ac8509042a32f211fc0070c96182c0428077006a00cc0188227042a08fc0a7875513760f943ac423f806600c45ce8d31047e2fc22a0c43f1b8d12c624d84b08a4f0ebc1d5861287170e2c01a802f06190e2e1c58175080a09721c5c38b0a821802290c22b16850e2e0ba802f04ba100c1c580350a4e0c241b884790c1617c410a85210c9a18d432b83af0456126c68545f188ca16ec2928a8d0bfa1acc35f83af09363692293c08500ee089c01986190a4e1b1c3b2865f0f2608ac1d78a971a15150606a81748a4f182c10a865e8a4308542f843e582ce2e84616838f18610e2e1c5825d02e90e2e20186f90d4218ec3058d091d061bcc0a782cd878a3ad41e942518a4205d6019803104a20b340ba86b70dd60e2a0bac02f0062036c166803307ca149c0ba82510d4105d608d860b02ea0a143c345278bfa11fc0188a8b155a1afa1f2c2cd08fe0e2e019803104a22d4c30184770dde123424d83ad1aa10b3639882eb092e00d40198031005e036c08d8d490db21e0439b87030456121c54685230a4e0a140ba8a8b17662b245d18bb707160e6c5dc85a90af20ee41f282cd0aae15045da45278c16125c29387028e631cc439bc03100660942398c0070dca125c6cf848116a61aba0bac731006a00cc0ba823f071e3102398c0310e622ec41c78c808e6300d4019803102ea2eea316cb170c5a2c72395c37111d91c1e2408dc68c8b0f14736460b8c161912355c3711ebd182e35587470e6211fc24685d10e6e126c23b82190c151b861d68de88d571cc43958e830e76100c3a084830e6e126c35583c508f210742c985a91c3a08b43708bc90e0d37d601a80331bb3112c1fe4db383022c1a6cbc27d0526395c7c246eb88fe12043754d75889612522dcce930aa316e422e42df8662008417682c70b82154416940c5871e0b7c0624bc586ce0c7a5e1c27f04e5133e1a4832906f2133c02f4b9788fe1da25cac4391ed12e4e07c80c0971f218410888a285bf0d6416f4b8b801e0b52568c3c302220eea560c3ab079610fc745461189560efc30883ba86d3128414d8e3b1d6e12a20f3cf5706d226ca05cc1270171063609981e7031903fe56080f701fe2e52560cbc3171d2afe5608ad101f22afa082c433032e109a080c10101fe03e40828bc482032e2c07b8101172d2e2e5c98b8a9a9f0da469e40f380a203ca081c047020534ee1c680c28bc70d240518dd90bc534b62548ef30955135602481df09a934466a7818699ab066474c479981c21e6240ccd8316391e5e09f8d048c5318a44178281103209fc40487e90f82085466a821506e20f0c08d879699ab127423d8da5075620fa314c62919aa2112686c2a11ac533ce17183fc99ab1fa413f8809045a1f040a78db30a52148c2cc8d3918b2107466a88468c5318943148f31002d33563f4827f101208b41e3898b109132c60cb813c993b126c24e8946993711e46f449cb850e34444e54c8b88f233ca63fc4a1068d30665468d0d0fcd2f1e14382151c492d0e2408024966f11dc6454993889610924c7c0ad0081262e22584a91efe3a42156cd2d055926161b4831e8bbb046c2ee497f809a07424b5c0e11b2e352a4aec53b18fd1486244825c8437028410d8521024124ee0498d3a90e703b415647e7850e31fa368c22d029e3062367c44b17d1047e07b811e8c2302d46ba45a781f203122d2c3ab178d13ee19384fa844302dc11045a181263bba2bbc42f07b1044e08980e88aeb126c66a43ef88f61682109c35904250fb613e8e6e85eb11dc23d8986823f025408f40c381fe030a02dc1ad00b50bce0ff84231b2508f611e82f505ee0bcc1778b36847b08f41f682fd05f22d0a1f6cc9b05fe2cca11eccb1193908ce21a8381067d05e61008178830b177c69c8c7e82a307bc0b7414382e204f208ec97f1f3a264c0c2896b0806263c2418493080a262c1e2847910e61f9c36883b10d9e330c6d8893b12ba085475a8e5f130a36d41d6814302a20fbc68785df047a38dc30b857505120a2c2c0811d04660e5430883a0830b3e744c98fa312fe) (ReplayFast.packedGroup 6 0x1d7c14a825503421b944f682811ec6243a127c2bf0d66021c23c85e5096e1b6414a8bfd04aa10f422e82090586032c12746e584aa192a355ce8d09511a162c9859d1d510afe15f86851422021c4a88f8111291a1640583ad141d0afe15f849308161a143558cc30dce0eb433688a912ca08545b3814f0dca292a373c7db0fda1ed410a8b67029e2094372cd310d6f112c33d46ab8d6e2082342c2bf1986021c34284790dce127c2f2852d096e1aac54688688d5708547598d0e8d0b021c4b388ab08f619a610a8c0b1a1d0afe3348685057e1aac1d68a4d0d4225946d483da8d5726ac15f8669010e172c68380870bca12dc24f854d0dca2c2c14d8f931c0a12a41da843d1a521aac1db837104fe3afc375cf29011d1aae355890e8dcb1b644da8a4512da384c243890f1b4e267c2198a508db3021c6ac8768857f1a1415f86b7875a291a15fca4f010e0afc3b446858d0a19a2357c215114d1a16043882710421f6c40e881f1e3211fc3e486850ed119a63348a1110161abc2498cc313461adc20546af8cd2285c4058087141a1abc50746b788f227643968611141a283c1d88487075a03844ae8717050a0f1c254844b142919a635b8cc30db21b9433486eb075a19b44b28bc711511bae23c80870bbe34e437382870fce343c07088a88dcf021c4998f8110f119a60438941111219a47c046e593d21d5c4d88a470c220a1c1d680e10762257236cc7fd10421f6c3f68bc70f691ade35986b70db20eb452689651e2e22a236cc479010e1b644f6875f149a3e7c1d886108db311e404385df1a721da4236847f0eea27940708f9f0d8f099435fc3b1050a12aa35bc7fd104e207423f848d0ba214946a587da8d67021c4108a4f147e291c357c47f15591aae04384790abe16ec2a3876908fe3e4c48446a1875a0ebc51c46859b5219de1d5881a8ce7209c3ed8f170f6919b63f683ad135d19a63fe83ad13cd0fde17183f68ccb08b4752407f852a01fc309465f876e115c25646538ca621a232bc3b70c31194e0aa88528c23184425340f39c1a188436f4005800a03ca308c0050c2119360028d2c8c9700145d2463f800a351231dc0051ea118d60028f068c4b00146b54619800a1bf2309c0051de1180e0028ef88bfb0014779437d800a0df21bdc00506f507ce00281f28beb00146e845ed800a36fa2eec0051b95159600285648ad300146c4408f800a023a2a8c0051989005e00280168a9716ac2cf43c18bba0f02298ccef07f9149e0028f751e0d12160a783c504563874557443b88623c821edcf1912150afe23f8a3e857310f454742b187ee3c3c6718b9a84b7038402c80f484af0c7c5e28d70848b112c21642438b7639ca0fdc47108d200920e0c21110a506be22589b2817f10cc6d34087893612645258087020202fc1da8d7082030a7422884a8817f126c0e08a4d017e126c24c8a4b0896292421e8cc30936040450789af115211bc10a8551090902fe002849b0ea6129c25483b7011e024424d8087053626bc1428a3d0202283c0d7849b0202283c3a8874f093211c423482ab0a92152c29884b7048a090c22e8465017e07bc1a784db1152150c0b384488383126c0808a0f0932292c0438469091a17642a681c1087a12a414282ab042226cc48541c188d2126c0808a0f1b8e06be10a88a882030014043849908d2126c13e829315d604041db83b5149606bc52684a9087a11440478dc7025615a20d7c00509361264525808705262bac2378e551f1a12a412b8965149210f445489af1dea271448541a1800a365a0bac1891eb504066478087893612744f340858896129a041c3ad1ced01de21a8346806b126c66d4033848e04ea018c005009a005a002c00502ea096c1ed402f87961cba003c129057d0016002866d02ea0f6c31a82550c762d4c240863a800b00146cf80051b32001423f817507b6095400386af16a61b92009ce5d1b8d00160ba800504aa1cdc002c0350c0600d400280130e0605d414086a11e2e128c21b86f280270f6c12a8174800b021403b8033005e08944208aef006600bc0428077044a210404384dd006a05d417580310026128c6cd808305720ac40d08adb020207040ba82a7006200bc55881af013607ec0908005169907060ba82550ced069e24d8768810f05d4094808500ee0894009808702ba069c26e803502ea095430086770dce083c0a3805916d9021e043812902e9069e019802f00262bbc2f68b2a810f12840428077044a00d40ba82c102ea0a54350403582ea021c1ed81290bfa180418f803505620a4c25281a70832128c38f843707860dc40e085271cd21b6421d848111d9149e29383ad0ec110ee1078672838318942fa8481041e23b20d3c03502ea0a4c1ed82b1056604a4300808500ee00cc017801302be2c242048df5034e128c21d806703a100d60e08035095107060e0808702ea04a4300831f010a004c16084a1050221040d0842b07be1c7c30c86130f4d18662408ebd0ed2174429385950eca1acc5b5876a806b05d41ed82091c060adc01a860b8866128a01ac43d010a00d40198e8d0c1610041fd460b8c161c1c309c6d916ce1e720e0c175025209f41608e03178605d413e81c10945182e38387a68bfb38540ba43db82ea00c4017812901b50e2e21784a284a305f45d0423f887e39ca0bac175006a))) (q (ReplayFast.packedGroup 6 0x126c24e88f08cbf083c6e342998112022c14c865e97bf0e045ef419388963a4404284a9032635b25fcc37d06852f6617384569793211c1d78a608aeb0c5c2ba4bc7885610942288dcc95c32b8470583c29787127424c8a089777135c68e84a897730a94355411581d2045408b84aa976f11fc23e8a6c96db11ac5b64bb59ebe345c5ff4bb38ba6172c24d849d13ba3e5c4784b2b96560cfa5d8c44b010a37042544ba588ee399c2348dc8973709e459880e6972b0ebc02c8562866b36f419a83f8966309cc08a8278960b10c45824b2d965a2cbc5984b2d99262cb417b8c94965f0bf41778b2e9723084466541d39e66074a5bbc38108620d1a5b6c4791bf92cc659882f1192d2d5624d849d14012d4624d849d13f90b861708be8967b0f0c1df80b706c20e22583c059037921060718ee285f3210458382fd05f22d42583cb3d05fe329a582c33f1b760032420ccab19720bec5aa475b82763ddc74c47499e82005a137c26f10811c2e58182ef16011a266778e41085905b65aa8b0518a105660b681588c1f183c6318af702fe3052307cc311b662fe2027c75b0e921c2c344860f009e1d4a567cacf160d2c160bf8c7c959f312c1788c4e8827104c582412181360482071c0e3159d2ca617e82f71b06060460e495d997631f422c8cb89083257464242b59eea0dfc1e18ad1056a2102556c1f908ad29467ba837f0c96180c1e1495d96520bc464448299c3e12323eeca53075a20a21a0ca5119920d023e6c7dd075e25723e5c7cb075e0eac3e647cb8f960eb44894a4f949e0ebc1d58800949f27bc1d687fe943711fc3ba83ad075620a2408c81114360eb4406480393e20ebc40146a19ab608340a386a0948f18741d687848bbb11f423f8a2480cb177403280de926b04fc0dd4065948e17742448065126a1fbe3b087ef07561fca523ca47126a177441e4a478bba293c52385d10b2a2ab43284a4f926a1774527847f0fe20eb43ba4a4f949e10e41e38cd1027e3bac00b8da300c610e409184a30c2207141da813d011e080410184a8949f24d42ee8a4f08fe1d843f84a4f88ee12342e98a4e926b177424c876908fe2cdc49a4b659a0a266a5acc13f1b6d2ab677f8aac948f123423f8a471cb9177624085dd16a604724e7c48d0ba2174c2ca89ce83b3014402681d8963b04fc3524a8b8a5e173a408c3af075620421a0c3810c02351c0698b1d06811db621a8e3f04660e047b483651a860c222eec5dd091214843b68065886a2d3412e80651b451db6240848d0ba2126423b87690eda1f763ee83ab0fc11db679d895c8bbb120424685d3093211dc5ac876d090212342e885ab0b9e126423b8d8d0a4216a411885dd15921dbc54583ad11b6388c4374a8b890212342ec854d0bae12dc3e185fb164a39cc1088a8b198117763eb85dd128d2d6629087e30b960eb44c04ac984fe2de45648016969b3d045a1cf31002d2ce61d7876e96570d941844b1d99f60c2256dc27f159116a624c83c70b511db6240848d0ba2149424c8477151a1f642af83ad12ad01960328d471a861db2564c19504f22ac65ac80e687c310d46ff83e0955f053c7084aad9102213478c886295170aac051844308820a2c67a4a5b841e23ea52cc16712b5295e24c8e5a90a32144391814b11a529461c08d8719da0eea527c7610fde12c43f94a4793823c644734a39887e3c147af432d81260cb250ec47b1e7501fe149807e80b7024c02d4a1188d23c7a1b3c36716c9259e051896693a711ec4e94a03893a3e7a4f4c4991bd9273e23c8bd8865b008419649bb89323ac20bec0fd167100f60be803c93630eac745499f88663cd24b5c47b1c39259e1a58edc8be712742f9402f890600ba4aec3ad12e120f63fa83ad138d1f1e3e383ad11e117761d6876e853f0a7c14e85dc905b257441e83ab105925761d683af14b522ce14986aa915721ac448c3ab10dd21f6240887c8ebf1d7c3aec3af0eb921060958d63011d20ae22a83f8904304a4300481b8fda1edc3fec3ab0f751fb61d787c9875a22ba293c7bd075e22c21bfc37f070e184c29383b71ac615423dfc47f090227023d3c48108fa273a3cec49d093222423c0c47d0f010c36700830c8f2728741d788128f0f22cc1d787be8f0311fc24089c28ef7062c07087668ef3241c1d5890a8ed70fb43108c8e8ecb03847934761875e0eb44db475f90720eac415475d875a295a3acc47f08fa25f23abcb7706d6129a3aace991afe113c18f4751886e128c0e68b948e9f1864095828105811bae37583b50c211d2e35584a90406094a0fac1f51af90dbe1b783ba8e8f0eb41d78a588e83377c77242a385460edc255473b87560f1c74546ef893a1bba39bcd1501b51cc6716886e8e5f0384725472d8542023a392c5511ee6023a38fcf751a1a1baa38bc6df06de2ff2383c3ad12d51bae09185510dd51c0e1088f468dfb0edc2a846f982e20fea379c45508a6023a372c2950dc91bbe24c8a028d4303bc0de46778d4219dc40f46e78f920eb4485452f8a5e398a076c0ed0f0d1ace6f485d08a6314c42124673875a062c18b80e11a6a0e9a091c3b702450afe1e2847d08ee3e42127c2bf1b62093c35982bf0ce60eb43508a4d12ca137c1ed46d9852a2ff412a863f0585093e15f86b3010e11e424f852d049e1b644da896d045633e411a46d992da) (q (ReplayFast.packedGroup 6 0x11fc4a289790fe2392a359c6b31e2e1c140fd86b38f9a1acc21984770f0e12743b4849f08da11fc29e87591e4206243f882688f0f32743b4847f12891ace359879d1e2e1e1c24e87cd1e2e213c1ee479d8f3a3c643e581fa8f3b004c23b8bb3091a11fc43647878fae23441d78ba5050a1d3e7c58f970eb21232359c0130d663c5c3ec893f075e12743b4847f12a91ace0098c6303f6219a311c6b31e2e1f3435983dd1e2e004c032804f091209743a784810ede123424d8aa70812188c0c9c1af03251d3e0098065009e3bfc4cf892f093a3312359c6b310f612045a9886a8d671acc382c3af0ff91ace0fd889110c61dbc24d886e8caf11dc4e7846b08d237ca311c9571f2e236a267cf190f96069c48944ad933e0472242c4330c4507ee0fd8b368107126c041421d80ea1d3a0e9c295199d068623d84848027013c26780130dbe0ec45fe8717052a068415184ad03a608743598b5d0cae11dc23f87750f72280c44544cf899e004c36f83b117fa1c5c14a81a10546087438241d3850210cc68a805103a51c1678b86b388ee32743e6876908fe1dd44a28a030fbd133e00981a1009e12b636f83b10e2e2ff414a82a30ebe08745a884770ed211fc3ba89f7140620ca10ecb0d0ee61d3c00240138342013c10e84cf002612b4767879d10fa195e24687690b9e293c3c383c713a512b614981f315d612b4104887d1f35004e431886b0f5e18e424083af091a174464d8865052607cc2568209087a004a267c52711021acc2408705111d08762678f170342087472e8ecf0cfe200a10ec1a1052607cc4e2821d18a63a341498aeb0cad133e02781a1099e1acc3df8a1a895b0a0425683b5076e186465d46b383e60824629843d0f7e371a32bcf750cae323a267c477127225cc71584811d7a17442c18de9129207cc10489811b8e10f472c89b3062e04720d0c6b3034203cc26788f31e321f2c42b8bff172d23ce0d086b301e63c5c267c7cd193a0f74427886d08fe133a427c14b172e2362359c1a10c061acc4798f190f96213c5b0884c8d67180c359886510c621ac3d7849d167123ce78b81a08d67180c0d08e5d0d66052c50888038f9a1da2359c477119e234446b87c31d7a0ebc35944cf8f9a069c43741a1809e11dc0d084cf10062ff436f843d076203cc479888f0f7a280c45f48f38ebe3a5423b88f3152a1da2401c04f099e068430186ef0ebe200c3b7888090071bbc401876f1dfe17ca401c803133b1dbc4ce460387da07cc26c80e683e70a4c13e8cba8343013c0d081f3111e149c24e876908fe22e20f9c1a1009e133c24484770c060a545fe86df1f1610f41d88b510ebe102447981f3152b17cc3ba8a030f5923ce479820f0b7d180e02784cf034212240728a9519023dd40428f8b076e180c1588c0b081d2a5602787a7143712342e885251ba907ce38288f3028e2a543b441a1809e0a4c3af8f8b01e61e9c0d081a7117d06861498f8b01e6122402781f30341133e715897b130211fc0d343e593a6173a1eeca1116da1da2159c46d0b7614947224277841e06f20f9c0d703e60acc0bc83e483e738546ab8361025209f416080b709b207cc073827683b70814160404f9eba013a0d2c8111f2e1f2a027ccdb03b60f747c18b71143606945ae8143002e013c2678397166e1aea5b8ccdb07ba3e0c50d8b5d034a345c1118e5b0f9601ac5b84a1b83b60f7c250881f9c0a188471e44cf99f2286c40f848c8133026426746238c46391c21e8d9c99b73e0c0ed82a303fe2d7468b84771eba2ecc246846d08fe11f450d8d0b12f92ece2e88bb30a4a1f346a58a4e903f11dc2e98cdb0962207a68ec47f08fa1df20ffc29b09521aac0ff8776895f10945e284ae9a371a045818af49a2f076c14a8d171eba0f747c18d1b1a4a2ab42544d1b9a2e0f7c25083dd1f06076c16080cb0e95345e7ae8d1703b612246f28d7709421b9226bc295058506963e781a509ae02346794d179a2e076c14a8f6b07bd345e12a81da858704a412a82c29a2b0a545fe871705461d3c6494d0f852a192a684c1891d31331672e8768997704a416043dd88020f7252bca570239294623887688fe325e407087de83b732ec70a8d5702520dc41b081db070e0f742008f5d07be1e0425088ed041201fc16041db997638546ab8361071202dc05581db197638541d88a510ed62d743f8848d0ba21494662876894a332ec2448bf7085e10346cd8a5099f31f741cb8676903f207c1cb883099b7174c2e8847709623cec525839714d10aa61db808e8437078c154821a998b1fbc54687cc997b11a45f74cbb9f0601925c4c1b1171132e610a854098c70ebc3d9430b801a0c2c1274b8f98c62e3a655c04d0c1e2dc43184ca780a2013403a80811e7d09160428bc50489325e2258e9889fb3cdc64942078542081a0c6cd1b09fa0632581c681160605ec58c4c63842a318a64ac1b51d723982342c6850ca1324e228844f011d2946217844b132629446778eec991308c47924c858316377465489e899030a5c6b1454b862e152a631c20f120931561898d7e98a3314441f83ab105d31461d783ad14b9313e0c9806490fb11fc43e47f188ee11fc2408ebb13323e7c3f845bf88ee16fa528ce990832100409d8efa856b0ad45284c4b87961e622a5c6430a963a4a605c55107853006070883497ff) (ReplayFast.packedGroup 6 0x28f6484866b0896290c4f288a71367083c4d94a1b947a286c2498a449437286c484866b087a356432f88a6947b286c484866b087a0ffc4538a451ab2197a50dc9ad14220ffc5228ebd0ba2149450d813f1c22258a50dca1107fe1fac5224a11886e0f624e7c14f1cca146468385911c8a11cc20e466b914e19ac5068bfd139e0ff46b384a6939f26b44b18165049e12542548a45050a2a2c75e466b842a021c1278495148a12a41428a3d0cd60eb440e4195832a005a4d9c147174e146c773497f84021122427c84f113a083c47f48d1981e0bdc60a43bb9eea0a8c686808e838b0e041e183410bc22ddc1dd8ad11b0e0a0c05381cf038a005c1b38e0f19611c8e1f3835916dd16362c6872312b2051c47f47879eee2342329c7870ca524fe0268053068524be53e89cd02ce2312489c15b002d24461e38cc70b0a16441e84681827e17ca263c47b098d163e749858f1519155e1988ce50b810a9603d807905490cbe09f87ea85af0cbc16b435786920c9c2e442db829a155c1c8835705b62c9a139c01d00761fe404d8be284a30944139868102f62c0c1c78ac48d032bd41c78ac284e71a040c0817f1731043e087811109550946139838f173a09445634841895612a41db8c9285f30be4699884091f323e442b8211113123e610a8a5a91e72c4c62f82f118b923a61068c9491af112c29848d1895237042534891965209cc43ec2ef162d171e04685c690f72fac5f682f115d121960588e0883ef07dc25442739606303a045c08b177105e60bc8e4f0951022e04583b704e5218e6f0823890a330ec1ab8c42909f0854108885a90070d9400b427397b2129a0bbcddf02ee09ca1b2c43702b60f7a0ffc2a303fd0cfe1b28d79067d1ff61d68a7888eb0f2c23a47f7879626c23f5c4f5009d1f5e694845b08de11a473847d1896e39ea3a0cde31cf504de09b87408f9311ec43847c78812305a3e2c2a302521b646ab47b784fe38f23cec3af1dad1e4e111840f182d1e1e0a7814b11a91d3e1d88a028e630a046874725823a053c392472d8e6238b40a588da8e4b04740aa885e8d7b0b3c64546038bf609fc75f829b0d5517ee14d89c48b1b0f3442841cb8872072c0d24543842e01040588346889302341028cf2876701444bf4393887a2fa218ecdbd053f067c00b428b82c6004a144c43119263cba118cf2102763c3a076c0ed0a420a7a076c29f090208c424685d90a9a175c25b86eb00ca10c4076831d05120eb44ab8da71f26236a144c481091a17642a685cf0ae6175c25b85d108220c9423c83dd0abe04fc24d819912ae1b0435e88db1cce39cc6608b2505120a2c1a780a31e1615c42c6854306f20ecc224839312f10c76076829f090208c424685d90a9a175c25b86eb00ca10c43ec85ff0bf6369c3e18e671ce63304592828905160d3c0518cf481db08c414f831d090212342e88535193a1da41d6894712ae0a1c07687e6863b0a7c24082310fb21f5c24682870ba2399c3e18c4f0e590a7e11886031e32019437587250e9e36dc09f819911d20eb40fd4199886209fc0cc8f6f00c601341398b31053e324c18e84288e9f08c437580650862369c3e247258c0608c4392874f0f0e0eb44cd8c4f057e27223c3c1fb0c051d3e11887eb189e0afc3fb472584621bac03284310ccb0a0c25146038e4a24dc24d8cc4866b112c19a4503833e2e6a118c6eb09be180c2818231078e126423c8665090208ac5e7848c8ccb140c11881fb1e3219941d688e88a07180c1188e5d091a17441e3849908f21da4392874f075a140c4a3474f878e11e428187d68e4b1f541d689368ccb1f1433287ea84631bac26f82310e4a3c6478b885e8e4b1bac2188d9b0bc23d0c78c8bff079a1c943c08db70ed21d3c15f87c68e9f1f441d689208463047437584311b3617847a187251cba123411885d08e4b02142258c8113263dd41db8eed0e4a33ba118cc9d1cba1da423c872d075a251c49b823113051cb664e84790fae1f543f2823184623ab2387c4311b351bae375870596b20692375c1a5027e1ace3e683dc834b0694027875f0d650e4e1cb83928d67013c0d283cf03f625ca1e7c1a5009e1d7c1e786eb172e1aca375c1a5009e3a52359c1a5009e11dc53784990bbe1da42ce846b0e090f3e0d2804f0ebe013c0d286b307ca1bac23f848d0ed2126c5a883cf1f2e247a375c1fb12f51ace009804f034a069e511847f0f26069c515467f88fe009232bc44507d5188e375807b099f0a8c64984a709520ed439643e588ee151c2a48cbd0abd06960d2862307ca19fc2678f1905460a6c0fd87cb01ce2da2267c11d0932195a1f2c1a50c46004c33f899f07ca133c46b829b0e9d19fe0d2867f1e2e1edc3e481fa8cff250c24e865792de1f345cb44cf9e32244423f84ce87cb254c78c88f8879f2714689816a8657052c0dd41a587ca188c14d83cf075606941d58775095220b433f848d087a0f1c1958d90834b004c4cf8775034a12321e7c1fb079d154624d849914d10f3e32b83dd079e11dc2a8811d09321da42ef859d0e09154602786230cae0b3c12783e516160a6c15184ab076a3e2c254810118160ba46498551015a0c2233fc82d0eea1c3a1f2c6b30cfe1e1c1d58a4f0eea20b424683c707c91e1e0fd867e8e0b11dc3ba83171c32337233fc6b3023a19fc3e684770ed2))))) (q (q (q (ReplayFast.packedGroup 6 0xd3402e8091020613142b88379064a338a075c0eb1799040e02e85a080bf016c61f834d00ba017c2b7856d097e15840818c29015202bc1968b728207016c61f81e303be30dc6138c3906320e7c6eb8bcc80bf017402d8c3f01220de41938c388003016c61f8c4300022dcc05280a9014e2bfc614805f007e30f41ab8c3880bf2bfc5f0805b187e01740488003804e15bc2b584bf02fa000c01d403f80b630fc22c8c471e9a3112000c05b187e310c1a6805d012201140008ba30052041c26882ec8003011402d8c3f18860d34048807d00f601d40008be1015a043457f802706b6040c0848bcd186e2bfc00c8c2900ba016c61f80910b4212f426480b100bd002657f8019004e30a4022805b187e0d3402e809100f60ca404c83790bd606a40d6856b15de309c08181091b9a2f341388c368003011402d8c3f18860d3402e807b06b6153c0be80270002002457f80af185200fc61e832901320c6c0d481b1035a10445f98d93184d00fe0138aff007e33ba1adc05d00b630fc04882ed8ad603f61bc80b1866230e202ecc4500ba0bac5df8c471872016c61f82fb15fe02bc22c8c2880bb016c61f8c3b05da30e202dc091015602c45b98aff0032016c01d860900ba311c05b8c2901622bfc0558b7300b624ec7708019012200ec1758bbe80b7017462380b100b618241758bbf1889016e02e8c47016a2f8407e805a81d303ac0738bcc80b702dc61480ab16e602c457f805d188e12f4264835b061a03a425f8027016a2f840488383184e135402d885101d614363108bcc87070c9402e8c4700fa34f2186c4cb012e06a40d68bf3031f0bcc61340e999de12f426484bb0a1a017462380b115fe02d45f080ab16e602dc614807906020e0c1868d4f0822309c0ef805b035a03ac0c78bcd04be03a21adcc3d098213dc25e84c901622bfc05a8be101562dcc05b8c29024208446ae8c3881fb03f407d8c43094a30da02ec05d18810cb62d08afe80bb30e405b8c2903ca02c457f802701562dcc00c8045016a2f8404882fd1e9612ec02e8c4306b603f4268405d812202c40558b73016a2f8461c8aff00320bf47a584bd099218845e680eb065a017461e83251789017e02f81ad1bae309a31ec4a71ada12a227ec14712990fbe5d3863d0a310da62f68005095109e627e8456833719cc503819b04fe211c4c8847b14fa126c1d684a31b52182c6d78a7314c22a1454084b10bbe0f1c2ce83ef06d227520cdc7311196264423d892b108e19cc5038279146a1e9410681470ece356c730811b050a048c1e180e714fa126c6658a61002e0df40cd827a8ecf24ac4c8847b0a8e149472284710abd19ce423867319b22642398c8470ce70eb453e4665886a1992147c3b1094d09e613c8dfb150229f413c8281199229844c88479051e27542588d07155e232a13cc279150a19cc540892b051e27544c88a73090e26ea13cca7d108e2644398827d04f2178453042799256211c4c8828f13aa08ac3398a811d8a01641d7827d046a14a4295851109de193c07a818901ba09e2339c6731b3629f442389910e6311ec503874f1c2909de71c81470a52144413b467394fa0a3c4ea8991045624ac423842f086a2a1453082990ce6281c1f6c0e707d90a3e1478a07132211ec3b38bc9093a33c4398892b051e281c4c8822d12c51d9e3b382810bc226b23b3c9910ece2a047628a7d051e281c42383ad0be51d9e4d6843119ee1d9a1d3c18918aa0e9a3b3c28f135a24ac4658847140e26440a38a0d03121d9c0708a7c941b232c49589911dce148c2c08d7f062629f41d680e1074d27960a38e64935b0a3c5038a850e6224ac4c889b311951cc63d282550e610a3e3b98ddf051d258e72288ca9213026c67a48a7934a14cc512481d87e6080c6ed425184a2183a3e8c8b512ee051c48b464588fa191470b474d9e061d347808e3111c11d364648f0112511abe23b849f1c421da2350cce71a950f8609f83e087f70ffc721868b011a080c1718c1084db258c1368a0d07f626b435080f313c91a861368a0d07f626b412a88a704da28341fd89ad17fa10f43a68731121219ae77387d10a510fee33583fb121119ae1368a0d0cd637ec51f43fb87f629044538533841e059c7918e3884db229c1368a4307f629042998909042210fc23d80870e821a8422e4533914e19ac51f843704da290c1fd8a41087e085422e85bb0a4a369c6a589e484db19ac51f83fb148209b42998a4508fa12342e885d70a4a12dc7398909081a2fdc09f86a51a0a26b42fd89e48a671abc453826d08f6021c29989090e8239cc350c5bb0b86145c2a686a1103914ce1fd8a410a6627944e58cc3135914ce3358a3f085e369a136c66b147e10bc21e8e99031214cc484821109520a141558547094614d41368d6513c914ce3358a3f19aa27943358a3f1d320624453867b0a663592335c3cd049d0fee1fd824e882f3dec12143fb8cd610f450d896307f6229c1ff8a450566242451e85bb0b7a16ac2e9848d08d6112c5218417031228444f2827f1c7528461fd83ff148a19ac21e88a712c60acc48484371422296e1978d04947b19ac21e845d0cd610f44b183fb114e0ffc52282b3121208546fd8a0c942314a425b845d042a33dc50642b38cbe0acc73d43fb92c6286c33584530896284451e829b05c60fec7a986211c09) (q (ReplayFast.packedGroup 6 0xb745d440399e9612f42a984bb029a31c45d58b8b1725009e1f1816318122c5404d803d00020fcc1fa8c6d18ce0d6416e8c648037058c11d848104ba12346048b150bae17642c680270036026c7a584b70a9a148425f82ab10e2237436480fb0cbe3d3c66040318006103c175840907c6213c0b18223060e0c1406b8c0918ca31a4633802305be17041638b7b0ab2348476f4003805a213c01081630446305c635858d04ba000c02b803101ae058c6358039175a305c0a48b1f161205c401d8a47002d00ee04d823b154a00fc01d84bb029a2e5c2d3403f85d60bfc17b8c7b1a6631da01cc24b01a22c22018cc6b02c6305c42d887102a600fc11d8c6b013600c401c8bad097603e40a685a7018211fc117802480af088c4278c6b01aa2f9a001c163182e000c15785490ba6123423e89271d4e2622001cc6b000600fe06b8b1e800731ac0b18c17004e006c04d8031175a03e401f8165048e377c6378c57009207a402b805b131211f46e388ed088a0bfc001405b8262051c493847d1c2e150401285d716b611cc2d1865680af231c2ea847d088a371a01fc037161230cc4638b2308fa12d2018c23b04960924619816918dd00b64278021005a16341118031081e31f2018caa305d612442ec854d055e2d1c07d85d7096e14242e885170b6a11741a781f1007e1c74018802b0d8a3ba432e4031814600c201fc0a30d2a1a5c018c4db19ea15c45a48378805b213c0b18223182900861118163171e1d343c987c7135600b45c78223152600c401f80211d4221d2010c2eb15263a844af86d70db6008201fc8e11f022182018cb8f0446302412e80310d3e1c7a018cb8f0446302412e823b07c600c4451895f1ef600fc28285bb1a4e061c23284bb0ff20cf2018c0310ce21c7a018cc1504760bac1f18031075a0e6c2be84b3130e00fe7bd89cf0a0a134c0c140318fd23dec4e78505030e01240138f7b082e273c28285470b7607ac0c38b251cc2330404f80fb069e33d2016cb8f02c61d34111879305d626ac49488c90f3e1e6c51980210ffa2112010ca93093e333471387411b4a1534285851f03d20d3c1b88b25030e06f460980fb1212015c001401988120752004c5e9054212aa002c2250c263b32001c0271a323d2a000c0011746000c06583c28007008461d835f05c6008461d83011889000661c8c410002000c17582fd0031000e05e80211876000c0028aff19c20f0a002c03701b5000e61c80010012310c08883b9187e00b40698aff000600fc5b9834f09ba311c0e78005027a00c2004c009179a31041c6857f1a7500260858621188631041c68021187630e40008be1077a0c0c57f8009003a3d2a010cc3918820bbc0108ba3071e3bdc2bc814d05b6030c2868c42804330e462082ef0002032c6518be1179a033457f801d013600ec25e84c10aa613dc168811f064a0082001cc4105fe16842628571098213dc25e84c901260de41a6834f0692310c6238c3d0c42014c1868bcd1852047c0018be0807f00b43fc82410b9100b60008325066200860338b728033010457f4009898215ec1cc4003869e0d3462385fd1885000661c800915fe00645b980a700b630fc0548c29000201740018273098a15c422c8357188e30f4677836b07e20c4200ccc3900c201d403e800100f600645f085f51852002457f805d00b630fc2d084cb097606a40d881ad0a9e2fcc61384591b26311c208842309f630f200ccc3900122bfc00c805d1e9612f4264805b187e01e407485868013016c61f8009187602bc6148459188e31141828bbe8013310461c80ad17c202945b9805d00b630fc198802112ce15bc2aa82d08007029c5f080a91852029457f805b187e30ec1a5802d00ba024403e807b003a0b7401d83e3097612fc2a78459188e129422b8c37082203ec5a784fb184e108c61e400180b630fc621834d00ba000461d800316e6017c5f080ad01662bfc6148019007e30f419480090132082c2f5403f815a2bfc00c80b3185200fc02d8c3f069a0174048806106f217ac2b68aef099210840d481ad031d018602d80b1187d017e022802d00b630fc1a6805d0122017c0be82ec80bf00fc02d8c3f069a017402f8aff015e30a40f181df186e309c07e856f0ada156c2b084c900c230f416583291ae60d4c1c88bcd174609c4089406180b630fc048807b084602c404b8bf30272364c78481a904e203ac03040fd80ba016c61f809106f20c941948d4f1879017e02d8c3f069a017404881030ade03f201fcc47007e30a405780b3005a017c02d8c3f069a017404884470aae30e2081c05d097e168202fcbe1008a016c61f805d02fa12ec196403f80b6116461f4003800230ec621805b187e02a46148003007e1164623403f987a0b2c0538be1015230a40528aff005a016c61f8c4300ba10f461c834d003a0d5c19385eb0ade15b42f181810aaa15840ef82d30d0a13ea001c003098a15c401f4003800600fe02e805b187e0d340488379064a01f418f4003814e2f840528aff00b630fc02e8091000602a4614807d03ca077c6238c2708460c840548c2903be309c0f28c47014a2bfc02d8107187d0006621800100be30f40818b73015200fc614410780c60bcc61c8aef0985040e621800100be30f40818aff015e30a40f281df188e309c2118cfa8207017c61e805b187e) (ReplayFast.packedGroup 6 0xd84094826d0e6e037403a82611cae3d9403f40dd9aae048c06481290e6e035c70a83610912359c06e82c10c260a5c25281df034a1a2c679840d01c5037659e853f081e038a00fc1e300ca07540be80dd009a014c35d8b0b0bde1dfc38985f3003e04fc3478d81034903760ea855100ca18441d881d502fa11dc3b485e708fa1dd42c483a301ba07a41dd81df034a063c09f87b70d5e1fc44a241e983fe30044fc41e380ca07540be84771ca2289c39a8a210c220ec43b485dd19ba0eec50c81df824e0e141e141d5872e01940be8b97093612640438b5d0f1a1c7c0ff41c18d5e04720c7c1a5027e11dc35787df12de25545c888d8807f10d401f418192261faa0bec18f079a05f423f8397091a17442ca81c103aa194409f8181034907564168341104907061cb83ad038220b41a08a4a83830eb423f848d0ba21654328813f034a0e5c0e0834107b625920e0c47f091a173c1e38397159207041a0896483833c5c4e9888c82fb063c0be83c703820eb43ba848d0b9e25e478c89d312322b244fa41c1831e1f7c78b87b8831f063c0e0883110660eac02b87dc83830ebc1d68a5300ae29920c7c39708fe063c0d2813f10c61f320c7c05703030d04127417d906e0eb4534417b841e0854481415982b232920b4c1f903ed055e077820f1cfd05560bd8af282a723ac07688ee82a3194408e414d9b0618b20a4c1cd09b905160aa82cc826312045f7412f9a0e174c354823482570fec2a241259bf6093a08fcd831631044e03d82a1099e1d2a088c10b07ed043621d82448217113427c410985d62c12083c0511955040e03c821c81fb0d8c1b740ef90d2030c6618879151a093c23d88a901de341c25884f5114903be3da8087027e21a423d80ef01fa21e47088d0711520eb42e540fd84b2030a077c4970187030c45680ef027e013c12740ef90d222b404386af018622941d588a88187030c434824f086a366c44487b511520eb41f085f2818722b4127853f10d2030c13f888904da08b433f40c38f6a22a41d68895115a11dc043885301861c0c2d88da481d7285c108890e81d30f2c57840db8526271206acc931d31034e24685d10bae145c25b80d1997e05d4739403b8896314c01d40cd81c2352c72485228197032c0aa8211037a11ec11c852d0a4a127c2a380ef1649032e0aa80c596761462061c1c1112902f62e38d6e8163083c0a38d111c8902b67c4846f1f01029e0a78215030e17c428240a5859e053c19c8aae81472c743f5409f8a06005a04ec05b06fe0f0a04cca79029e231204bc4010aed02561ff84928127127c6d2854d06e23b1a048cecf02c501c607980ec80d3059c22d87d70b7a119c7be406780ce2b940508b1880cf027404d8be480c3358463a405f84ba09ba02ec74d1835016e095812519023dd4047403b990200ea02bc435169a00fe6d184dd1bce374a01ec29b0eed00ee2178c971b9a0f7a002cd25000900e623e882907d500c610a8f811d6a11bc20e402d85fa0bfc2fc402788f63d62010c47b028e1d040ba8ccc803f08440c5849908ee16fc2ef849f199a1da41f28da50882110c69c859d0a3e11ac2368b25083606e4134801f0bb500760a78f8108e2316200dc43f042a16e2007cdb50b3614b411a84711d41000e1118163003a009c01080031e3200b43c987c7181a3c64016800f079233441e9847f0b36142c28f886d030604cc732400f9812097411d8c17003611ac23f83d30b36165428585bb08ba119400780308037302412e823b182e12346e388ed0bae006c00785090063061c436402d8422083c43340278042000c00e8db70f86236c1d683dc803b163400e82110042000c10a884b0e5a07ec1d687ac803b009c0018021003a3c647bc40278b1a000c010847f091a371c47685d10b9e17641a783710b2a14942b9854d004e3c640a28157151a053c15784b50c5e18ac012811b014603ec0f88473045e00441de83d1110a0ec41638394804f00c40108003005a009c425402d8006052c01640318042000c23f88ed06e2371c21e8223081e194c1cb895c805b16344258215004211fc24685d90a9a23b42c6837110960854763402782c61634175814b042218dc3198027003a11fc2468dc71cce17641a781f10a9a2c940518f0b0ae20de419283ce804f0844476847f003b21b40a588d8803712342e885951812305c1ea8cd104ba0f2411d800f15da0c140688c15181e0e3c5ce400f87c60d3c04f82dd0ff2303c25d83f51a4e05445f840038042058c111884f0006006c00780d517b5003e0108003109e003a00dc84f02c6088c604800f8b1a0abc2a385490a4a174c246846d08fe08dc4bd40038006103c1758409005a213c0108163044600c400d802700722bb400e800f019e2e72007c2eb1e9612f42a984bb029a2e4c00782d51819007600e8c0c807300e40a4885b02a621c201cc0390122028c04a809b16362adc1c0806880730bac01380cf07c600e401d803d158e2c8458c83f31e920e3c57e84e309ca04bc259855d00e205ba01ec3e31e9600f425d814d007e0fcc63c8f49175d00fe5d08f49185900ee1f183f107ea2c8401e8c3480730bac01380cf07c600e456380f9018a2c6408d8301078500e606782eb07c63d2c01e84bb097a05342a9803b00720c041fa8a97174230ac61785a705ae2e5a01dc3591e92))) (q (ReplayFast.packedGroup 6 0x4740a78a82818329fc4248e35141102363fd87c10a661f4a038c9cd118a14cc4924049887e2332023c27d0dc901164bb87e900b22382021ce3300731f3452b400b8016031401c85d100e2123423e861f089611fc2a384a9050a353432a40398086002c02285fb007203140d9848c808b00e429a80c5091a11fc35c81b70e2100e6021803904fe182c005403980721a9c01c8047009214d40388267050a175c25b863717ea3aaa021c0390a2e01c402280491b5619d201cc0390a6a002c6fb813f00863e0c0784043807237dc29a81b7029e190201cc525009600e40d280c480731494025808d0072010c14f800a807308ac239800b00863e0c0608039002d030606280ed0de900e6062800b00863e3c0a1831d02ca187c21e8038811b149411b406f9f06012e09f82388017002c062804b00de3632025c0c500e20a9c0328047009609243c585d10a6a160c12582411c0901be2d685d3048d01b613d8621095500f6046845502e620ac1fe840105c5002e12485d10b5614d428b80c500e20a9c0328043000a002c14d806d01e1002e0628071054e019400282490ba216ac29a85170086002c063803d00db1fac09f8913018a01c40258045009236ac33a869b1b86324201ec0c500e20a9c244804301e2000c0ca803c8017031403882a700ca094c0058cfd1ea9002e06280050096012463080c500e20a9c032823b001601b4037804b008a1b343e7825f04fe06ec5c18b5f051a064406041bb838e128a0dcc4990abd06ce0dc80c480e303140d980710373120423f86ec80e30314038848c8367031403881b3048e3c4c246847d0c3d03c636481b70e3101c62e881b3018a01c407680f1037206a420f8cf6837316ac025804908363554239843d0b0614d4023804b0092129c25483b1050a0a4c1d4826b0e2903c606280ed0ba216ac29a804701e2355421e81b90dea1a5c6448c530e3106e6062832f0a4a145c0dd81b90cf106ee0228049037503c62e8852501e21bfc546811c81e3031407680f10d2e19e43f585d10a4a04fc0dcce110ce903c606280ed0ba2145c0228049037206ec107813f1f061982038c0c50ba2145c0d98045009209140388f1901e218da038c1b30ba2091429a85ab1b1a01c40798ecf049704740db872080e30314038867d036e19d2122c5d1048a145c0228049049618dc6fd80f10ce9092e2e882450a6a06dc2eb84b701e62ff421e86411cf637ec33e42458a6a1b240db80f30e3106ce35681b30d060114024824b0ba2145c13481ba836706cc122826083671834062874509321ccc0d98b96848b17ec12242618496174429a826084970314246847f0e65091635686e3018a0114024824b0d06091439e81310a320cbc0dd424b8dc6031403281310a6e02fc1304245808a01241224249818a091e002849083670eb439c40f1841e06e2062c0c5048e191c06282470d5a06cc37180f10d06011413b41b3998609ba062c0f1018a19d413780c504ea03c41238043008e18bc11182150d22126c1d68f810d2e1844091868d1d0602546b480e70d0e187c16c8bd0818b011402480c50366092427641b384ea011c0228659075a03d2062c26f018a04fc0a3814b0d923a0c358824b09ea1ad2062c0c504ea0834022804903661474277804704e603d2062c045009203146d54275848e183407885f70086011c0258045009236ac28a85810c2a1844120c3b1075103c6078824104e71b041d685fe848303c4120827304fe36a46d7860b105a1d7c6c683c70b5a164420e881a84e7181c1d6871481e3010c023804b01e2369c30883b104e6162c1d286c104821c52139c0f104de369c123804709e214f41308273036e1f9c66186a284e7011c02280f50c0d09c61d785de84df189c02380450f1e0eb407a8627075a011c0258cb309d509a60a3864684c31c240db86ac8497011402483751b5608443d18464849314446d542479b62098434e82490f52092c3cf8247008e01140248d9b0db61c9c79385390a22327c0dd4261848e33da125c24704921ea41258cf70d39092e6c685b30a3e092c337424784921ea431384a10db603c41d78771199214fc34e82470f3d092e02280490655092636d86271d9e1a7402280490492128c13e8727036e14e4288864f0f3e24d47c1424981e210c41d78770848f01140248d8d0d32193a122c64f0e1a1462120c667036d08be1e684890005089634081a4843b057c105c433032e07ea0f8cb7903e2005a0fdc427130a10aa0fbc49f1a1614b411682391126051c47a41f182722ac468041eb9ace100c1b541e9893625aa0f1c483090e220a0eac14f1bd5063e1f88ce3084905f676a8e7a822f2b3c38582fd05ee3122071c0e3196e32b41788b5681c7038c65082f7167d038e17782fd169503761078b0681931594326407f980a047200fc4790f9100160be8005003e2d745cb401f803e385413e807f022e0a4413a407f87da007a003cde50585001600f800504fa001c076828100fe1fac537883312f6299445c89f71236051c3bd407f803e001413e800716ba05f403ac13f0ed21abc72e4007803e001413e8b5d02fa2ff414a843d058608242df4005803e001412a8295000d00162a88123003e38546ab8361025205f403a8341070e069409f807f0c260b0430c800480ff1abc35d4075824603242518e151aae) (q (ReplayFast.packedGroup 6 0x32600c8497198602540bc80c9113628b40b380d7022d0326661809502f200641b281b701921e2400b41b786ca196c00b40c985b2029e0b382151859027e00c88b7144226fc533821502ce30c461682ef185501c66d885130b8e37c4018c0c9078618fc312402d879a00641758071005a330c6d884930816064c018889b134e2d9c51740319b6200641758cc303263dd40918493006236a40ef878705c6027c32d86f307f9027e00c814f014e085404f8eb50a520f5425b82fb08c900c600c81b700621fbc5b3882c836f22bc461881b0d7905be7bd84170a8e3c6a016cdb10446125c3968db102e60f340b18c15003200b40b7407180320f3417584971b62255c249886f0816085403882230e5a058c75a83d5182a0bf40b7c0d715d901c66d8895710de08542498cc30d86006423c82eb1eea064c09187e11cbe1e744b881df1b52023c3c384491ac500961168c84803301c400c80250025027e7088b64804b027c3ba8037004a1fac3a8813f0eea05bc0c8cf37100505be24685d10a4a341440089ff143a27ba012c9e7045a0092098c06501e30a8c07387b6806f10dc6d3401380e20064009809f049e00dc078827f19921c12078c0f108720e0449f81c481e31c1401bc03716a23a542fd89c70d4a04fc0cc81a4806f00dc4fe80f10ebe0892078c785038900de13f8cc90eea1d7c3b44013813e37ec1408037027e0a0400940378d4a36dc3c286e5138d004e6648012803301c404f801b149a006401b8a010f22011c4e6822b01e100de00d809f149a3b3c01b8cd881e30a043c8880314f20ad40cd8dc5118900de1a08c508033006c5268071013e026407888c514621e444018a79014e00dc0af810508960062078c8c50f223e0c53c814f015a37ac0cd81af038a314204cc01b00e2027c53f813114f2026451888c5042a2f2c5b38b6b087e166c2a6850b0a5a348c6a680fb01e1026600d809f013204c63c8880280e3027c00d82f5026205ac4928a4d146205bc0dd80711ca606dc71f8191095106de53f819b087e06da038c57708021e440cd862300e106ee4928a31087a090c2928e6b047106de0cd82f51ca629fc1e581b70b56157c20a8313046631420dbc243124906d67b08cbe83230a146288dc882df006c001416b826205bc04f816b00360644061814705661a9421e8ec3135d0646001817303221dd4027813f091a371c2e8843d0a2e06d40c487551d8601920c8ce3f032204fc0a38f830375064671f86a51ee2371c0c8843d1d86269a0d9c18913c90646069848d09fa06ea0b7c13111fa05cc3ba84b51952371a0b5c01b013e05ac0018191036e013c7c181731c7e06ec0b789230a8224820b7c14702de06ca0ddc8c30a8223020dbc191124a280451882111cd60fbc7c18a7e832304fc0c88925140228c468282110a520fbc28884b701a229fa0c8c13f032205bc4784191832206ce4ee87751f31064609f816e82d7279c04f801b149a05ac1274131813e006c09a8a4d049e04c40b589e682df08b411a852d0bb21dd42464131849e006c526808705ea09f407989af0262172c2518145886a19da09ac135028a05bc0c88775091a174429281b3027e013c7c1834083673414352899a832305140b7827d0eea14fc24680130ba204fc29286a5046a1fbc528416f81e62ff421e814502d6223415988f082d71dd424685d10a4a296a0a2c925118a05145fe843d01e619ac5004145918a24944e6807104ee066c71f8a5d00b220fa09ac135124a231453c820f139e06247bd85051dd205940a289cd125e2d9c53f844b05c237620a2c9cf03121dcc500822d1366371453f8f13033504d609a872d1b6d04d645f891f028e0acc352843d17fa271a04fc01b12ca261c17a886f013e255c10a813512e21dd424685d10bb2174c28b854d034a1f843e6813f1bd2172c5838d4d128e397c46d8285138904d604f898710de255c10a8775091a17642a682af0236180204fc821130e0bd436187c5126e03b475e8981002617443e68de9128e09f4401809f0246039c67f401b803604d46d88a0e826b006c077801b12ca11ec043824f026a19dc33441358ea62d0c0778435170e29244b2890b0a66330c4d7401b880636c409a8957130621bc10a801b128e272c66189368037100c4c18e83130221bc6d88957042a051475a8db5027e09fc3018cc9126e006c256413588f636c42018e83026a08240b9816f117e2304661887f0456316409f819104fe05ac66481b28323196c4468191103633620b7c215145a28ac6e2822d045605ba0b9ce7d1cea23f209acdb108063a0c0b98135036e28b447e85331986269a0dbce83080636c40b981351d6a06dc4908a75082e3c744e7843d14f606242538367085906de75a8e83080636c40b981351c0e247c29981ad9986271a09ac13510b105ce23d8db108063a0c0b988bf1182226c75a8db5027e06b413f8603199221fc115899f0367206c37488c2835b05cc6d8889b0cb611ec446849d0322206c04941919b6207120b9cdb108063a0c0b9878914ea28b40a780311d6a194453d84331b4e20ec0e2874682e736c42018e8302e628ac66189c71396006c4fe80bf14ed05ce6e28e07045a08ac75a816f93ba180c4d34145990e3ad44ab4135917e23040a2889a81e3060c682813503da0a3427f816e818f06b40d88c02818b) (ReplayFast.packedGroup 6 0xb6423a4025833a109a006c16300b9001e0038dfb004a001c01f800c809f126c10c4025800e00ec00684891e2a2084206400d800e013c3b5800d085e095c5e3400d800a001c3b58b5d001a013c09f8053004a363a029c7cd091e1fba006c00700960a5438b804f001a0184355400d97fa0a541018cce800f0034003882101220692006c00d00a61c5c14a8bfd155a0b0a029c76b01da014c1a08006801b1dac003800d052a03b41a080538ebe08d2006c4ab076e12a400682810152014c37940a983ae37bc0e581d880a712a42298102801b0034250828b1dd60a2c0068c81000e0dec63f8d471816001a006c76b1902001c006805b18150036006825501c9003615e8de50c95001e0068053000e0a0414989c51d7e22ca006c00d17fa03b40038281043e014c3d38b510ed100360298efd001a042403c898f1b9e0c2a03cc3630b9900360038281015e014c03c845706da02a477e824f02a633a4006407980f2001c2278109034a054c6f7861882a702a40038281058212941de410989be001a03cc0a900a63bf403c8dcf00820c2a054c007050202a4057c1f903b502a61b1805308ae3b3c003c00700a60a2c387829907d9001e029800701da1e9c24685d10a4a07b40768dd480eb20f42e54007852a001c02982a317fa1c5c77e824f09ae18ec31f8aad015e0424145405380ea054c14a86df1e260894250805307760a2c0e98ecb01520b0a029c2250942054c05885d7096e01d45fe843d002a01340298161034a33ac1a1422580ea054c14a80070dca054e3b580ed044a112c74a8075087a09040a9824504862672122c76f01bd090e23b818b13d211ac0028d8e82a712243b7815284830394076875f03a6355a112c0ed00ea3bf4254828505260fe43df822502ca001411a883d091617442e7852f03d908d60028b510f7e363a03acf7519023bf41408233046a01d425384a907620edc1fc824100b6071c04782c51abe069421c811103a63d9a120c0ed16a211dc22f87851f3e187211ac281052a0a8c081808f03ae072c67b4075850203b410f807484673dd46408293191e2bac08182a8843f33243af407581da112c74a80750ede1bda03ac44b01da3a541408f7500b6071c16084a51eea016c14081c70582184c54c80750349071e30c821f038d089619a82b083db11dc4c087e30dc225220e9cf7519020e141be81c7876e18d20e2c75b11ae10320e0c04b0819009623b846b08fe120472e81c11332009447341bb927a059c43a41ad8fd604fc3ac80d282df06ec53681c512fa05bc0cd804f027e06b435289c2835b06ec53681c502de066c027813f12fa05de4a680b082df06b4512897d038a29540dd8a6d02de071c09f815b1176124c202826d042a3c442dd85c30a4a15347088d051a9a270c4fc828502ed071e0dd8a6d1d0609b40d68a2512fa11ec0e28a551f0620d453888bb075e126476c41c5837629b40b7877d168506ee53381bb093625f47c088ba83770eb441a416f92fa06ec536891d035a2894108816e837706b4512891d0422071466189c31176088c4be8e8305ca06ec13641c583a6066a0d6cdb112fa06b453681c5033606b453680ed0162174429281c6835b066c4be81ad1bf624720e9c1ad12f9071e68280f313f107160a788ba836f0ebc0d9c13f032506b60d68521138506b605885d10a4a08e40a388ba82ef09fc12c8177049904de52c893080e713dc039403d826e0a6c01e8d9300d9012e0d680b10ba2149402587ea835b06b40d98005007106b67a081df077504de225842f053612ba058c48d08fe11f409b80b112fa06b44bd40b1891a124409b800508fe11b424480b11e263e2c142829b0366288c4fb80031172353425c898a83673e2c7ba8c97036614fc19b84f48367112c18f8418816312440028137091a2edc68e847d08fe1fac0588181123906b624880050896325c7a287eb02d704e400b4137879a1244002848d08fa11fc244813712fa06b4246847f0922001423e897d089611dc4a284a70eea1fc41d880830fbd04de1e68491000a122409b816b035b3c4c0d7800282d73c5c2488005026e112c78c848d08fe11b442b888b1d22062411b85231a7219ec6b24137891a11f423f8f17117502c60d6813f025e16f474c843d1ce602c40c981a9085e325c09b848907b21034175816b075a074c3d941ad83523582058c2b3025e10f428c80b083271abc23484711a6d05ce5eb8bd505e22b62005c00b0e45049e0058cf48023002c0084101801634ba039c00b00e5037600584d08193002c2ea40b183663a6204fc3b506d101c61d68d390b0203841d38d948063051c06e402d80320bac038802d013e0b947ba82e2805b00b46d887850a26171c018409f805a01c40d6807100320bac6d8823b0926102c0168981045628ac45f821508f61e1404f81931d2a3dd410a8123012602c4379808f095208041fe40b1824e0f0c1c2875e813f006445f8981123e058c0a388d1016101c66d8801905d6330c04a82e502f201c404f80c902e606dc0e2889b10de196c460847b05b22a7c3dd86110246024c1da87ed0a7e00fc0ef82830202023a0e2c0191c3624844c181bb8456360c05841b79b6203240b98cc3012a125c00c89c905b2035c08f40c99986025400c80c9134e24dc43f89c90fe611ec10a82d9153e2d343b08ed7136d)))) (q (q (ReplayFast.packedGroup 6 0x29fc4628a790da2280200cc02f005a231400c802f005a29741ba8c51015e11ec02f82151e2236942dd84711ca62d542928e450bf62492057c02f005a261a02fc055005e00b4518402f805e03b405885d100be069409f8df70d65017e02a802f079a12240018775005e03b405885d100be3dec6db813f015e173c23b80c3045a0afc2d4802500ba29ea061c02f01da02c42e8805f159201dc44640af8d260ecc21c82090e5624fa02fc02f01da1b0c00b80af027e03444c180c300bd034601786c301da02c42eb84b70b461dd438d8019004a28e408e40c38d8605c4658805c815f00bc07686c3016217442ca802502a1017e02a822e805f1dd402a802f12ae26043f5813f091a17442eb8517096e017c02b8b4d01a2236a02fc0550eea00bc4c0848d0ba617443f5813f0d861f8423b87cd12e206e47b6811d014e0242017c775005e20e43f5813f10c500be017805f169a017c0d2813f02b602bc1d78192815f1d8c00b405f80be069409f817700be069409f85210ec2064a02fc0550cca015421a8f410912015c78a80170eda067c344840d0a860004025805e805f01542448003015e1e1406180b10bae168c5328019004a29dc02e802f14e903be13f81f0818706943ae81b2815f015405180ed138d01566d8800700a901de0a785f080ab01dc14087910dca015203bc925130e015400c813501e6280403b8f1314fe26cc462407780aa066c36f8a6b1ad2103416c82551919015600c80071b62015453c89cd130e01dc492822b1d5e384c752819b0a52148c53f85991a72112c6a984a9059e0a141498a5d1402098c21d4077800e36c402a8a79139a261c1408cc914ba029446240559b62001c4c389cd107e37ec49288c51c7209dc107852900aa016428884b714ba27940c4843500ee0d141b8835d1b460e4c23140a3847603b400981a70476004c076873f00ca009600b84310246077c1448c93004a023a009c0a307c612242048481047603b405180af091a174429087e301860bac23b804f0025030e076897b00ca10c41f18001067e0b641cb8cb4815f069409f823b01da120423b80af091a1a942e8804f1301028e2908481047603b424685d90a9a019405189890d6e0aaa051c23b01da0854438409984462e3c12e8b7a810f103478a403186da34aa00dcc8303050006018847b0002021c077801b1492030c509821510460eb4049401b80360262018c031000225a404a824e813300c4127809902550006000801b998600c2000c0c300360264043800101de00646d381230bd20ec40518215012611ec49989cb1281029e105801681472544405870713b10006061801b010e040c051810301860f8c077817902ae088c0b380011862033c5d0826d05ca0e3c05341038186006c04389331346239423d8dc90abe0a142dd84a9087a0422051c951020623da00dc0311b62006c1278b4d0ced006e373812502a600c4051880b075a006a051c0ef02c2028c0a3824f1cf608fc21e84a9050a2dfc4748d0913d50586077829b014612a421e8e7a8147051c10685bd0b86141c2a68e61050a028a0a9c66d01de049429986e6824b1f6c1d68018814700c40518182821339ec07740a382ca3b6a04cc109014604242508031049e36bc21a8099087a10fc24a896881330424061895111aa08444b08125050a12ac1d88411018600c42448099028b26c42338cdc824b04240618e9b12a1042606184a1049e10bc6d7810911ee28540a2812513b1051606181090062093c21784a11b5e054c4d1814511ee021c0814153894209647174145849e10d4061810914160eac507410988f6021c08482111d2e05141274125936603ba084c24f086a12846d787790942093c6d780c30062055c217890d086a241c23d8489010e179c66f8589050a12ac1d885a50131040e01380ee8147028c08e40c39b6200c2051c42f049d00c60188477010e028c08180c30abe1dbc2e880b101bd040e1278031014611dc02980b10cee0064002804b0ba2175c21a804f104612dc5da8824818711dc0dc85d1048d028e12780310146030c05885d7096e174428b87eb027e03bc075ce7b02ea3992061c0c3014600c405885d308ee012c48584b1081a040a061c0311e6e0602051c0310146030c24080eb01a71fac09f80d281d700c43f5813f0146030c21784a301d61a9446a41039e2a241a075c2a7085e0724077825d038a3e1a061c42f12661fac6ac813f01a6123447285d11b4e149452d8996814700c406180eb01462542075c0070061030e00389a2806325b44138031045a021c0818d0a806327b401889b5103e1284061813f010e29341d684c6806311ec04380310942030c09f81030e85030e1ef824e806300c4043847b142e030c48780eb049e042409f84f514760ebc02c8cdf0ac60a141144109810e093c23d8ccb0a7e28ea061c037049d00c61278109018627b44b680310d0213d2018c0c313da0494487882712da28ec0778ee70a3600c2084c103104d030e41380c302070eb452640c3824a243c4b680871b5a144408180c31369040e092890f12da1dcc0c489e501dd030e01380c281cb04743f287af19721f62057c0ed0fea1a943f140a98dde157a048c49b08d2255c06988da80c3069409f84770abe064c64e405d9eea343421c82a307760df40318d8517f1014e0038064807f) (q (ReplayFast.packedGroup 6 0x102c0e18bdf0851006e05284a70952002c24b8493016637bc01883b5076235ec6af828506e236c409f801901be100c37e81fd040e0a7401a807f00363a046a6401b8936006c0648707045a204c62c8814803704744ac8137003501fe01a80b30016125c24980a5094e36c42548d5f07620ed46768d8101be100c00c849b003e206c0498010806b02cc00580a5094e0ec46768d81027e006424d809f003e206c01a84c700fd027e0058497092602cc05284a70952046401883b91bde00ac6af8d7b07620ed40f58fa119da360406f86fd053a36c40fe820702be04b408a81dd08060bac1b8813f0032122405a80a101f6027a05ac5011e1a02d407f80ef01ee12ec2bc85a107362dd207bc0dd1b160d6462640ef95ba2bec5808ad30826133455940b58a023c3424d817f157e02ec05c8127042a02d4064813681bf33cc20540bb86aa0d645a040b995be2b9c1098ae48167029425383b5001610dc6d781c31d3202cc19183448167029401884a7086e369c74183b50952125c6d8838904b20a92052c031001602cc25280a5012a3a0c0ad8daf038602e46bf8f3710820e145e240b986c6115c03d87490711029605984a500620edc1d884930016207421e83711b62006424d8def1f4202ec000840b08961bcc1c280e704a62da405c813f0032126c05283ad01de047471480de81df03bc07b83c717963e244a940f793e21c1c4b940ef875a03ba052c01901ee051408e8843014a037a07bc80d01ee1ffa077c9b1062e119c01a40bb81660edc0058fa1006237bc1d8843d06e204fc00c84030dfa0e04228811301de028404f80bb01f703dc6d88817102a054440640f788b608542dd8e9b0a4a0a1c11c87d48177006424d80b8814300c41b8801909360eb40508019075a002c09f849b016a131c05d40c9932a277c0d089e08177250c08e8ac1129502d61d680e10e0e0e8c08e85850b22165c32889891d2624e2059c3bf00620d8c005810f077202d417386111bde025413c40318166124c0f58031094d02de04a8e8305c902ce015808a813f20143ff8ac1100d022e11e8309000100ae24b849301b2335c1e1400b801600ac05b80b3078500ae00581691b62089a005c3b300160744015861100cf0edc04f402b90ca002c1d9861100fa07440338387198604ec045802b19e612943108b688057019c015808b012a36c4661800b03a204ec1c3800106e201f403d8019093618f4171843d024a02e640d80a1803e34a2045ccc300ce0e1c01584931b6201ec1d9840b086e369c053808a80cf002c05c402b80160e1405c4023811e17b47264011912e227c56088a080170ecc30883b7076a004403d83690046002c000802b0942125c57084030702180406c8b2a805713a4570402384fe3afa008c569011e02ac1e1400b99860ecc1758611076a0b8c2498db10f0e045410b83b7092e06a400c823d022e0ee419d80ab06d2023c09280cf002205cc43d88f301ee04cc40c81dd014203ec596820501c6002c5e08b45195e30841aa80c88023077408f812b157e00441778b3515c62b545658351014202ec1c7810080232afc08f81dd0056019c5728b1115ae2d0457a8acd166603ec09980bb05922cbc0118011040a0d54071412b89360bf417b8c5b193230745e98bbd09c205641ce8e68823f047c6c1887c824b045c3078d1b11222ca4177815481f703ec10d4109894e0ed417283f519e5040e0848a23025625540928a191132053c03b81030a0a04d447c81630446061c0008c1505fa303209ac14f1b52276c368822d1a0a289c2918d39131504ae09a812592aa04e40848125080604aa092c001024a055e1d58018824b042451182cf019611e43808ea31916179c2dd88fb144e159c2424109821228640928a2702721cd404a816f087e0546308801907621fda084c43512aa04e40928a2711322e1c0b7858f021104964aa81250e6a2d0c09c88fb012a330c4538898824b203c4aa812502722264217854502de1cd466189a50a66029c47d412594320ebc0a8850502ae04fc4aa8125098d055e09c8d75143223ec0358059027204fc44c822311f21d5c0c38b8116fa1014639800082a3255440780cb08f63ce450c4139945225544078139143206dc0d2413982ae288c5148139008602c40a885d082af28a409c804302a7070478a415192aa01dc44c413980ea28a409c8a2301da02c42e885250b2a25540d2813f1d3d04e64aa8a2900ea1fac00c8811027e126c357413580ea2862095c1031131049624e849913b602fc513410999862692081ca23029e37ac0b740cb89360062051ca83131a21145028765125101d61a0805f96c6009202acf371bdd010e029804300aa3cdc00b404380a6017c09c8055008610bc2a181fa808701542448043086a3c540e280528087017c09f805500020be41eb8075000a010a03acf3702d607ea02fc7eb00ab03b4017c001005a27041cb84e70ba6006424d847700e900b600380a28033017c016802f0f22009402f802d005e00643c8883f00aa2974053892500d6016404c40af833e1d5202fc0af005a00bc00c89cd0f2220fc02f8e53020629e406589251cd2005c56d8a8d140214941438c190a8e21ca081c02f005a02bc00c89cd1ca6015c6288e6881a30dd400040c39592000a00cc02f005a1e44057801903be00941dd805703fe) (ReplayFast.packedGroup 6 0x69400280551006004e00b80050912001c0018f83027e004c019812f0b7a1464075802f0f96064a019c489000e000c00b80050066256c0d688de8067122400b8007000600140178f83027e004c23b8e170ba2175c2e98517096e03ac3e580910b9500be03a8086802f00d401c8005086600cc00f8017005e001c11881af00ea2ec40c78dd88083007c23b84b113e100e601984890516000a00bc017006612240038002802f001401984890c0a00e40858075081e0b8c37c8016807f079c18f8f568073001430280a6806b01d401980050912103c08840338096010c04b8004805701d40214005805612240038003000a00c402980b10ba2004c098803300ea10e4251840f006a03f41da84a6806b00d4151808f1f2a07e4101804102d900d6031838518fd00ce00f84770ebe02a2015c0530fd604fc015804b0032126c002805301621744292847703fe00e46828a4f0abd00ae01a80528027004c019802b006b01d424481528057004c05885d308ee00d4015886a806b069409f8177002500ce003801f0f7a004c05885d108ee00cc44786e1003100ce01984891b52000a019c01f10e2069429381b28027001c0198013003e01942088663100500ce01a8065002610bc019884d00861bc43c080d2806b219c29088768067120429080d31095004e00f8881003e004c44e402b8962006200fc6eb003e00cc01a80ed008e03b401580b10ba200fc00f803304fe2c340ca84e8808f10e413f8da3037e38ea01ac02b16b200d201fc13f1bed00d600f8199006700ac07680b10ba2149423b8df71a96053c3d8804f003100c66f78ca6805700c4076801f08720f3401980351bde07340158346806b001c00f803101da02c42e88477194e005c0828197027a10f40a181650032191402787e4806300c4019ccc9003d00c600f828101da02c42e8803108ee006402e804f01c900c600f84391dd500ae1c284ce803f001c1174015803e2814422801901c20054519898d135600ac08d82ad050a1d3c255402b803226ac3a783be803f030c00ac84500321dac50280e1075a007c00a87a1004a385405183b10a75007e422801f14be0054494884500b200ac4c64015802a263450284df0032297c4228ecf019a2a0a015c9d104ee232200fca5f075e2634079801e804711ec2ef401f99b2281200ac7a1008e08cc6d4801913a2066c52f80db1506152c464401183ca07bc0c1400b802a100c3ab8cc3002a100c0058db109261014015801901160dc41c08023087a12a4142801f0df6002c6d88493002a088c661840302f200ac0458011080a0e04011843d094e00641b884a9050a007c1db81031f42094200fc49b003e00c474e884b109a216c42e8855078a0eac0f485de8063163443b889d10ce3a1c44f402381160dc46d880190936008c00f8033006222ac73c88668067126c42a83ab1a5100c6018841710ee3abc44f40318936227401888b08047022c1b88db10936008c74285bb0a4a00cc0a38f7b1c2226e44d483ab003500ce74285bb0b2a00cc4c4893912e60eac0344033893611e40a58db512ea256c018c3ab08c1008e01188d3120223fc74488e28047116c2dd85bd0a4a165c01188cf00ee23aa011c49b00462abc00d83ab1229008e46e86d511bd006e23d8ed2802b330c0158011092636c400580010036005425584a907620edc21e82211eee2efc092814d0046102c4278455089600c402880350c6100c6005801900620df442f873b10a9008e00c80151b62002c249801b095200ac1108001177e053447c801119863ddc092843d1d1e126c04a8f8303c6115c04080311096213442f885d08f608ac01f4015803634cc00d8493092e35ec000802b0022002c00a80310046129403380e300660132011c023077d019e000801b092e35ec008802b002a00c40a68371198636c400583b1076e0ed425280e300f20df4033812502f2043404a884f0f9605ec1e384791b62002c00c849b0cd23e24469406780320004249849b1096019c42a885b08160eac16783331d421b3c3924079800200ac25280e30036124c24b8d7b00220054018800b040201360928067009a216a033c0951f06217421f885e809b0f341fe840a806300ac0a68011006202ac3088067006b00d402680790356307417b8c1e80f3316c17b88f2809b00d417e82f111e606ac6104035809a00d40d58b1305de2c42026caf303562c3a018c14d0062013457981b11571013601a81b1157a0bbc55d403595ea0bbc57b403180620bf41788b89184100c668182f7183a06c45c24015829a0054028804d1a3e041c0928631156a0bdc17e80c71709008e00d8001198600ac0088493092e36c400582bb0772129c308843d1eee2efc03c814d024a3bac21a884f0c6218e420b8648803700ac249808b177e0422008c4970016058c00880b7011603641e140118926335c0058db102c6088c7418001012a35e40a6801b07ae37e409f861107620edc1da83b91f42008c18f838900f6376c08b80310346115c07180190936039c01a881b00220844263884a806b0784786850102fe2afc05d80b901ba085427940318926002c0b183d7178e02bc0ae4023870a368c01180d48037002c0b18e83012a085c172808b0f2a02ac0a4853e8017002c0e780310016125c24980a50952129c6af80b303d6006c6ec84330c16))) (q (ReplayFast.packedGroup 6 0x6e0388062802b112c7ba8f8b050a1a840c4831f0859004e00c806902ae04a4007802b008a038407a84eb0b020e8c1d883be8023003c12f82830716000a007c0110042003c051807700d200d4009846f08e2126472280070a52166428884b7083a03ac0024013801e01a423d8077014600dc020801300ce3334142818900d9004e007803500d201dc079802700f1003e3b58037001e088c12e8a9d00822a6c24f852d00d6026402280151c22004a00ac0411cd2010a007c03704460a6c0078015006201740118081005601140a0801b0082006425484ab087a0ec4016806b150d00b67138b9508c2020c66e837706e6143a00dc06b1511005601b80cb08f62c2c14d80410bca16bc25b801500320a8c2548f2b0091003e01b80410446003c5498a91098e00c4665802a801f0a6c0018223006e00f403580a7001e00c40158045150e0162007c47b001e00b402c8064801f01040078051003212a424d843d0035003e020800e806f08240f98092804300440278055009a00e40ab8037014e003e0658147041e11ec0078005004201cc3a0403782ae01540268039028e083c23d8037089600fc74c803b031201ec0da8471199900fe0ab8055007202b4002403780aa11ec0ab80950151004601f8007006e013c008807b00aa11ec24c801907560c5c2ef85e50b3a12dc32180a700320eac02a80391f0208540028da10029004601f803700aa011c0278007050200447ba805b038e0b0414a804b1c2900de00380f1006e11ec0208499093e14b42f285af0bce16245468079003201bc2d2809b887a0a3a037c3170da600da01fc03f0032013c02a847b0962341c04d806f0009026e02783ab00aa126c7c08038802702cc0094073887e001a021c043028e005a02cc0590446024c5448cca809310f43798c93014e03a4003402980ee00d403489b3009d00560688464802337ec006c01109be029c002800d013e37aa006c409002200140538023014a058c0188db5041e00342cd87c70a160adc69281830bc22ab45fe80aa802300140088015014e07540294015814e0f1401a805300323b3c0038049006626c479e83b10dbe005a008c409014e004400280a7078a02946da8015081200342ca85bb02c637ac018820f1d0a1f1c04e80d7015d0056002802d171a008a008c005014a36d42c98163078a0a9c21e801917fa04a45ee8011002a008a008c005014a36d42cd850b02c6004400680cf088a2e7c06b802901f22be4090809b00e502be6d880a7016e02e418780a503ea02ba05cc4d91bca18fc18840b79a4a0ba2059c04300b201e2029c0530055012e1d8801903e616943c1804a81630184383804c8097012c11b409d81a201a2029c0191b62137c0294085808200ac0d4803700aa12740048069013a01742e58de90b2e151c05880b3082212741388d390032021407080a70fce12ac2538285087a35341328267031a11cc23683ea81670024034802b006e015424e82710b0201041d88315003102c6015800900d2047400c80370e5e015204ec0190012014c01540899eea0c7c4c94053806e01540708069010e3b3c6fd811d000a0f1c3cc843f1222029c04e80b0801300dc02a849d008200ac043801909be038402e849f140614f41d887e700a612ac1518009050a0df41e0400185b20002004c0890011025e24e8184806f09fc6648069017e001c00c8317006e00140ab82b9017e001c01b8069003226ac25383b119b9017e1d585748083025c05b805f000e02e402080b3000a0194368802a81730eb400c40b7816602d66d4876b000502ce01784f5027e01d421a8057169a350400c8531075a10f4015806502fa0182058c2cf0001012e116822b009502be6118bfb07ce3092033ccdf00cd00560f48016800b001400a4099800a0262055c00503750036002800c808b0014022408d800a0232024c005009102a600281f6814f00140cd40a5800a1d32051c0050fa102860028db8813f00147184097800a314204ac0051785024e0028b8e81230014314408b800a3b42043c0050db9020600286d680ff00144fd407b800a278a03cc005137901de002891680d300144bb4067800a287a032c0050f81018e002882e80c300143e9405d800a257a02ac005129d014e002893c80a30014482404f800a27ca026c00511e9012e00289a0808f00143944043800a23ba020c005101100e60028892806b001445a4033800a22f2018c00511c100b60028860805700143f44023800a21d200fc0051145005e0028886802700143fd4007800a004c0038a371bf60014466892d000e28dc0948013109204743d58d571c2a015c1db8a630db2016413b89d68027001446680c5000a001c51b80130ed62822009c0050032212408e825f1a0a038429185b70b021afc0604007800a0064009811d000e21241d6829b095210f4729847b01e239e44964013800a275c002801910920eb47298e690239001e002884900320eb450480e1023a08b45e1847b0046280c69c86c6800b0014009819100260014003802b043a0692003c013000a10cc251827f0032001c00b80b10ba2174c0188525099e077c0d287970081005e01680b10ba200140098017091217ec00f802f0f9a018200fc005005a004c2fd801f1292127436587e30162174c23b8f6d004a25ca016c01f006600b449c40338056) (q (ReplayFast.packedGroup 4 0x10e403a81df1dd63dd409186f3011e25fc2544013816a003a008c003001b003c00680570ed60034003800f09be029400280750ca2166c2968bbb02c6103c60382390141003600784df00ea0034088803b081d0036006802f001f00540098dfb001e004c00a80530022001c00286d1001e006401a80cd00c900560098011000e005400289ab002e00641d58317151e026c66e4017801e01a43688034802b003c020801519b201a200ac0410032003c0038317002a029c7ba8321002e021421b868107bd005e23d808b1b422a8404e80bd1555005600c83170082003c21f86430b5e186c625802a8027004400780070032004c0c5801500d200ac070805e802b003c0c5801904be352c3508529050a16bc254843d19a600a2009c019001e00c403b80cd00c100460088433011200440098085010e200c4d540138022004c3058091001e08b405380410032005400b8dc5000a3cdc267807d001e097c7c1831f0b89005e116847b093a00cc2ef84830c2e01c40024015801e006404880e1045a11ec0208015003e005c1438096802b029c6e281910009004e76780118022004c007825f0032352c29485230a56144425b858109de0054053800d008200845fe86df087a0ec400d80b104b6019410781471d0a0e8419481bc8043006400780710119) (ReplayFast.packedGroup 2 0x2c00780011e82009402b4001800a000c0078011014e11e402080090002007401940018002001423c800f002200240208003014e120c116849d0c2d000600780750006004421c833f080e029c009807f00022aa42418005078a11e400383e90b3e01042af4007808e003c21f8025000d000e0068003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22928 : (runProg 6 (evenMask 217) (s22928,get4 s22928 0) p22928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h84 h90 h98 h106 h107 h110 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u112 (R u106 (R u76 Z2281 76) 106) 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u105 := (R (R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u73 := (R u105 (R u74 (R u65 Z422 65) 74) 105)
  have u10 := (R u74 Z440 74)
  have u78 := (R u106 (R u76 (R u74 Z479 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z481 74) 76) 106)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2117 105) 106) 121)
  have good : Claims4 f s22928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4971 u78 78) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1172 71),(R Z5564 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2695,Z7503,Z2695,Z2695⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u71 Z325 71),(R Z5096 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1541 126),Z5855,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z3022 57),(R (R Z7737 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4202⟩,⟨⟨(R u7 Z719 7),Z5242,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1850,(R Z6810 u98 98),Z1850,Z1850⟩,Z3503,Z4356⟩,⟨⟨Z982,(R (R Z5391 u90 90) u109 109),Z982,Z982⟩,⟨(R u112 Z2067 112),(R Z6990 u52 52),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3733,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4996 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R (R Z5617 u107 107) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2755,(R Z7548 u108 108),Z2755,Z2755⟩,(R Z4107 u78 78)⟩,⟨⟨(R u7 Z342 7),(R Z5123 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1597 127),Z6509,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z3208 126),(R Z7802 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4254 u90 90)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5287 u109 109),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1921 u109 109),Z6838,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z3548,Z4407⟩,⟨⟨Z1070,Z5429,Z1070,Z1070⟩,⟨(R Z2316 u41 41),Z7216,(R Z2316 u41 41),(R Z2316 u41 41)⟩,Z3787,Z4688⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z5042 u78 78),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1360,(R Z5675 u107 107),Z1360,Z1360⟩,⟨(R u56 Z2828 56),(R (R Z7593 u28 28) u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4135 u84 84)⟩,⟨⟨(R Z514 u12 12),(R (R Z5167 u84 84) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1656 u128 128),Z6749,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z3355,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z865,(R Z5328 u90 90),Z865,Z865⟩,⟨(R (R Z1972 u98 98) u110 110),Z6863,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3610,Z4450⟩,⟨⟨Z1106,(R Z5475 u107 107),Z1106,Z1106⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),(R Z7274 u108 108),(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,Z3830,(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨Z271,(R Z5071 u84 84),Z271,Z271⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7674 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4167 u84 84)⟩,⟨⟨Z609,(R Z5206 u90 90),Z609,Z609⟩,⟨Z1797,Z6782,Z1797,Z1797⟩,Z3427,Z4318⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5352 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u71 Z2012 71),Z6918,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3663,(R Z4522 u109 109)⟩,⟨⟨(R u7 Z1135 7),Z5516,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z7413 u28 28),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3874,(R (R (R Z4944 u78 78) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4977 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1182,Z5582,Z1182,Z1182⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4068 u78 78)⟩,⟨⟨(R u71 Z330 71),(R Z5103 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1558,Z6059,Z1558,Z1558⟩,⟨Z3071,(R (R Z7750 u28 28) u108 108),Z3071,Z3071⟩,Z4208⟩,⟨⟨(R u7 Z725 7),(R Z5249 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6816 u52 52),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z3512,Z4371⟩,⟨⟨Z1023,(R Z5403 u90 90),Z1023,Z1023⟩,⟨(R Z2079 u120 120),(R Z7018 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3739,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5003 u78 78) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5623 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2769 u125 125),(R Z7578 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z363 71),(R (R Z5130 u84 84) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,(R Z6647 u52 52),Z1614,Z1614⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z7812 u98 98) u108 108),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u112 (R u76 Z803 76) 112),Z5301,(R u112 (R u76 Z803 76) 112),(R u112 (R u76 Z803 76) 112)⟩,⟨Z1928,(R (R Z6844 u28 28) u108 108),Z1928,Z1928⟩,Z3568,Z4416⟩,⟨⟨Z1076,Z5437,Z1076,Z1076⟩,⟨(R Z2321 u41 41),(R Z7240 u98 98),(R Z2321 u41 41),(R Z2321 u41 41)⟩,Z3801,Z4715⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5052 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,(R Z5682 u109 109),Z1373,Z1373⟩,⟨(R Z2851 u63 63),(R Z7605 u98 98),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4140 u84 84)⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z5181 u84 84),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨(R u1 Z1666 1),(R Z6754 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3373,(R Z4291 u90 90)⟩,⟨⟨Z876,(R Z5334 u90 90),Z876,Z876⟩,⟨(R u7 Z1981 7),(R Z6867 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3616,Z4472⟩,⟨⟨Z1113,(R Z5483 u109 109),Z1113,Z1113⟩,⟨(R u57 Z2516 57),Z7308,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3837,(R Z4925 u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z5076 u84 84) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1472 u30 30),(R (R Z5792 u107 107) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2938 57),(R Z7692 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4174 u84 84)⟩,⟨⟨(R (R Z651 u73 73) u109 109),(R Z5214 u109 109),(R (R Z651 u73 73) u109 109),(R (R Z651 u73 73) u109 109)⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z6789 u108 108),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,Z3446,Z4328⟩,⟨⟨Z938,(R Z5358 u90 90),Z938,Z938⟩,⟨(R u71 Z2019 71),(R Z6922 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3679,Z4532⟩,⟨⟨(R u7 Z1143 7),Z5526,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2634 u52 52),(R Z7461 u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3878,(R (R Z4950 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4983 u78 78) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 Z1197 56),Z5592,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2719,Z7516,Z2719,Z2719⟩,(R Z4080 u78 78)⟩,⟨⟨Z334,(R Z5111 u84 84),Z334,Z334⟩,⟨Z1582,Z6357,Z1582,Z1582⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7763 u28 28) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u71 Z740 71),(R Z5259 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6822,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z3522,(R Z4387 u107 107)⟩,⟨⟨Z1049,(R Z5410 u90 90),Z1049,Z1049⟩,⟨Z2207,(R Z7178 u28 28),Z2207,Z2207⟩,Z3763,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5630 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2806 126),(R Z7584 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u71 Z367 71),(R Z5142 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1633,Z6717,Z1633,Z1633⟩,⟨Z3319,(R Z7823 u108 108),Z3319,Z3319⟩,(R Z4267 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5314 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z6852 u108 108),Z1937,Z1937⟩,Z3575,(R Z4434 u107 107)⟩,⟨⟨Z1088,Z5448,Z1088,Z1088⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3808,(R (R Z4907 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1391 u89 89) u123 123),Z5703,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u127 Z2866 127),(R (R Z7628 u52 52) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4148 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z5194 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1734 u42 42),Z6764,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3382,(R Z4298 u90 90)⟩,⟨⟨Z880,(R Z5340 u90 90),Z880,Z880⟩,⟨(R u7 Z1990 7),(R Z6876 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3632,(R Z4483 u109 109)⟩,⟨⟨Z1123,Z5497,Z1123,Z1123⟩,⟨(R (R Z2581 u52 52) u54 54),Z7346,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3859,(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5082 u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1487,(R Z5807 u107 107),Z1487,Z1487⟩,⟨(R u57 Z2944 57),(R Z7705 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z674 u10 10),(R Z5227 u109 109),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1822,Z6797,Z1822,Z1822⟩,Z3458,(R Z4340 u109 109)⟩,⟨⟨Z958,(R (R Z5365 u90 90) u109 109),Z958,Z958⟩,⟨Z2030,(R Z6955 u108 108),Z2030,Z2030⟩,Z3696,Z4547⟩,⟨⟨(R u7 Z1149 7),Z5536,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2645,Z7490,Z2645,Z2645⟩,(R (R Z4050 u78 78) u84 84),(R (R Z4957 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4989 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1202 56),(R Z5599 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2743 u54 54),(R Z7525 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R Z4098 u78 78)⟩,⟨⟨(R u7 Z338 7),(R (R Z5118 u84 84) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u127 Z1589 127),(R Z6455 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7797 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4235⟩,⟨⟨(R u71 Z751 71),(R (R Z5277 u107 107) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6832,Z1893,Z1893⟩,Z3530,Z4399⟩,⟨⟨Z1058,(R Z5422 u107 107),Z1058,Z1058⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z7202,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,Z3780,Z4680⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5030 u78 78) u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R Z5655 u109 109),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u126 Z2818 126),(R (R Z7589 u28 28) u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z386,(R (R Z5159 u84 84) u107 107),Z386,Z386⟩,⟨Z1644,(R Z6723 u98 98),Z1644,Z1644⟩,⟨Z3341,(R (R Z7844 u52 52) u108 108),Z3341,Z3341⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5321 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1953,(R (R Z6859 u98 98) u108 108),Z1953,Z1953⟩,Z3594,(R Z4439 u109 109)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5458,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u112 Z2489 112),(R Z7254 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3826,(R (R (R Z4912 u78 78) u84 84) u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z5065 u84 84) u109 109),Z267,Z267⟩,⟨(R u76 Z1430 76),(R Z5727 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u56 Z2888 56),(R Z7646 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R u76 Z589 76),(R (R Z5199 u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1773,(R Z6775 u108 108),Z1773,Z1773⟩,Z3388,(R Z4306 u90 90)⟩,⟨⟨Z885,(R Z5346 u90 90),Z885,Z885⟩,⟨(R u7 Z1996 7),Z6903,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3644,Z4494⟩,⟨⟨Z1127,Z5509,Z1127,Z1127⟩,⟨(R (R (R Z2607 u98 98) u113 113) u122 122),Z7398,(R (R (R Z2607 u98 98) u113 113) u122 122),(R (R (R Z2607 u98 98) u113 113) u122 122)⟩,Z3864,(R (R Z4939 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5090 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5826 u109 109),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7717,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4195⟩,⟨⟨(R u7 Z710 7),Z5236,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1829,(R Z6804 u52 52),Z1829,Z1829⟩,Z3495,Z4350⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2052 u48 48),(R Z6978 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3725,(R Z4598 u107 107)⟩,⟨⟨(R u71 Z1165 71),(R Z5554 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7497 u108 108),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,(R Z4056 u78 78),(R Z4962 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4973 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1174 71),Z5573,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2700,Z7505,Z2700,Z2700⟩,(R Z4062 u78 78)⟩,⟨⟨(R u71 Z327 71),(R Z5097 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5858,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u57 Z3032 57),(R (R Z7741 u28 28) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4203⟩,⟨⟨(R u7 Z720 7),Z5243,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1851,Z6811,Z1851,Z1851⟩,Z3505,Z4362⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5392 u90 90) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2069,Z7003,Z2069,Z2069⟩,Z3735,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4997 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5619 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2761,(R Z7550 u52 52),Z2761,Z2761⟩,(R Z4108 u78 78)⟩,⟨⟨(R u7 Z343 7),(R Z5125 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u127 Z1598 127),(R Z6519 u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z7804 u98 98) u108 108),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R Z5288 u109 109),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R (R Z1923 u97 97) u109 109),(R (R Z6840 u28 28) u98 98),(R (R Z1923 u97 97) u109 109),(R (R Z1923 u97 97) u109 109)⟩,Z3563,Z4408⟩,⟨⟨Z1072,Z5431,Z1072,Z1072⟩,⟨(R Z2318 u41 41),(R Z7217 u28 28),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3789,Z4695⟩⟩,⟨⟨⟨Z194,(R Z5043 u78 78),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z5676 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 Z2829 56),(R Z7594 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4136 u84 84)⟩,⟨⟨(R Z515 u12 12),(R (R Z5168 u84 84) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1657 u128 128),Z6750,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z3357,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z868,(R Z5329 u90 90),Z868,Z868⟩,⟨(R Z1974 u110 110),Z6864,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3613,Z4451⟩,⟨⟨Z1107,(R Z5476 u107 107),Z1107,Z1107⟩,⟨(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128),Z7294,(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128)⟩,Z3832,(R (R Z4921 u78 78) u90 90)⟩⟩,⟨⟨⟨Z289,(R (R Z5073 u84 84) u90 90),Z289,Z289⟩,⟨(R Z1469 u30 30),Z5748,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7688 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4168 u84 84)⟩,⟨⟨Z620,Z5209,Z620,Z620⟩,⟨(R (R Z1813 u97 97) u107 107),(R Z6785 u98 98),(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,Z3428,Z4319⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5354 u90 90) u107 107),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6919,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3671,(R Z4524 u109 109)⟩,⟨⟨(R u7 Z1137 7),Z5519,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,Z3875,(R (R Z4946 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4979 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1183,Z5587,Z1183,Z1183⟩,⟨(R (R Z2715 u84 84) u120 120),Z7513,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4070 u78 78)⟩,⟨⟨(R u71 Z331 71),(R (R Z5106 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1559,(R Z6195 u28 28),Z1559,Z1559⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7751 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4211⟩,⟨⟨(R u71 Z733 71),(R Z5250 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1867 u98 98),Z6817,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z3515,Z4376⟩,⟨⟨Z1032,(R Z5404 u90 90),Z1032,Z1032⟩,⟨Z2194,Z7173,Z2194,Z2194⟩,Z3741,(R Z4635 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5006 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5626 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2770 u113 113) u125 125),(R Z7580 u98 98),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u71 Z364 71),(R Z5132 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R (R Z7813 u52 52) u98 98) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u112 Z804 112),Z5305,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1929,(R (R Z6846 u28 28) u52 52),Z1929,Z1929⟩,Z3569,Z4422⟩,⟨⟨Z1077,Z5439,Z1077,Z1077⟩,⟨(R u62 Z2356 62),Z7241,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3803,Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5057 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R Z5683 u109 109),Z1375,Z1375⟩,⟨(R u127 Z2862 127),(R (R Z7608 u98 98) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z5185 u84 84),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R u1 Z1672 1),(R Z6756 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3375,(R Z4292 u90 90)⟩,⟨⟨Z877,(R Z5335 u90 90),Z877,Z877⟩,⟨(R u7 Z1984 7),Z6868,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3617,(R Z4478 u107 107)⟩,⟨⟨Z1115,(R Z5484 u109 109),Z1115,Z1115⟩,⟨(R u57 Z2518 57),Z7309,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3839,(R Z4926 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z5077 u84 84) u90 90),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1473,(R (R Z5794 u107 107) u109 109),Z1473,Z1473⟩,⟨(R u57 Z2939 57),(R (R Z7695 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4176 u84 84)⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨Z1818,Z6794,Z1818,Z1818⟩,Z3451,(R Z4334 u107 107)⟩,⟨⟨Z940,(R Z5359 u90 90),Z940,Z940⟩,⟨(R u71 Z2021 71),Z6926,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3689,Z4538⟩,⟨⟨(R u7 Z1145 7),Z5528,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2635 u52 52),(R (R Z7464 u98 98) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3879,(R Z4952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4985 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 Z1198 56),Z5593,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2735,Z7517,Z2735,Z2735⟩,(R (R Z4090 u78 78) u109 109)⟩,⟨⟨(R u7 Z335 7),(R Z5113 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u127 Z1583 127),Z6359,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z7769 u98 98),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,(R Z4224 u109 109)⟩,⟨⟨(R u71 Z742 71),(R Z5260 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z6825 u108 108),Z1871,Z1871⟩,Z3524,(R Z4388 u107 107)⟩,⟨⟨Z1053,(R Z5413 u90 90),Z1053,Z1053⟩,⟨(R Z2210 u41 41),Z7179,(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3775,Z4674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5023 u78 78) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1251 57),Z5641,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2807 126),(R Z7586 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u71 Z368 71),(R Z5144 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1637,Z6718,Z1637,Z1637⟩,⟨Z3326,(R Z7825 u52 52),Z3326,Z3326⟩,(R Z4270 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5315 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1945 u54 54),(R Z6856 u98 98),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3589,(R Z4435 u107 107)⟩,⟨⟨(R Z1097 u30 30),Z5450,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7250 u28 28),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3809,(R (R Z4908 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5061 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z5717 u107 107) u109 109),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u127 Z2868 127),Z7637,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R Z5195 u90 90),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨Z1735,Z6766,Z1735,Z1735⟩,Z3384,(R Z4299 u90 90)⟩,⟨⟨Z881,(R Z5341 u90 90),Z881,Z881⟩,⟨(R u7 Z1992 7),(R Z6878 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3633,(R Z4484 u109 109)⟩,⟨⟨Z1124,Z5499,Z1124,Z1124⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7370 u98 98),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3860,(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5084 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5809 u107 107),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u57 Z2946 57),(R (R Z7708 u98 98) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4190 u90 90)⟩,⟨⟨(R Z676 u30 30),Z5229,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1823,(R Z6798 u98 98),Z1823,Z1823⟩,Z3469,Z4346⟩,⟨⟨Z961,(R Z5367 u90 90),Z961,Z961⟩,⟨(R u56 Z2033 56),(R Z6961 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3716,Z4548⟩,⟨⟨(R u71 Z1158 71),Z5540,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2646,(R Z7491 u28 28),Z2646,Z2646⟩,(R (R Z4052 u78 78) u84 84),(R (R Z4958 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4991 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R Z5600 u109 109),Z1203,Z1203⟩,⟨(R Z2744 u54 54),(R (R Z7529 u28 28) u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4099 u78 78)⟩,⟨⟨(R u7 Z339 7),(R (R Z5119 u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u127 Z1592 127),(R Z6493 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7798 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4239⟩,⟨⟨Z758,(R Z5279 u107 107),Z758,Z758⟩,⟨Z1894,Z6834,Z1894,Z1894⟩,Z3531,Z4400⟩,⟨⟨Z1060,(R Z5423 u109 109),Z1060,Z1060⟩,⟨(R (R (R Z2268 u12 12) u42 42) u48 48),Z7203,(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R (R Z2268 u12 12) u42 42) u48 48)⟩,Z3783,Z4685⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5031 u78 78) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R Z2821 u120 120),(R Z7590 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z398 1),(R (R Z5160 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1649,Z6724,Z1649,Z1649⟩,⟨Z3351,(R (R Z7851 u52 52) u108 108),Z3351,Z3351⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5323 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z6860 u98 98),Z1954,Z1954⟩,Z3595,Z4446⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5460,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),Z7258,(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128)⟩,Z3827,(R (R (R Z4913 u78 78) u84 84) u109 109)⟩⟩,⟨⟨⟨Z268,(R Z5067 u84 84),Z268,Z268⟩,⟨(R u76 Z1439 76),(R Z5728 u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7660 u98 98),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5200 u90 90) u109 109),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1787,Z6779,Z1787,Z1787⟩,Z3390,(R Z4307 u90 90)⟩,⟨⟨Z897,(R Z5347 u90 90),Z897,Z897⟩,⟨(R u7 Z1997 7),Z6905,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3645,Z4500⟩,⟨⟨Z1128,(R Z5512 u107 107),Z1128,Z1128⟩,⟨(R (R Z2608 u113 113) u122 122),Z7400,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3866,(R (R Z4940 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5091 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5828 u109 109),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7725 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4196⟩,⟨⟨(R u7 Z713 7),(R Z5238 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,Z6806,Z1831,Z1831⟩,Z3498,Z4353⟩,⟨⟨Z971,(R (R Z5384 u90 90) u107 107),Z971,Z971⟩,⟨Z2057,(R Z6982 u28 28),Z2057,Z2057⟩,Z3729,(R Z4602 u107 107)⟩,⟨⟨(R u71 Z1167 71),(R Z5557 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7499 u52 52),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,(R (R Z4057 u78 78) u90 90),(R Z4964 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4974 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1175 71),Z5575,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2706,(R Z7508 u108 108),Z2706,Z2706⟩,(R Z4064 u78 78)⟩,⟨⟨(R u71 Z328 71),(R Z5098 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨(R u57 Z3033 57),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4206⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1854,Z6812,Z1854,Z1854⟩,Z3509,Z4364⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5393 u90 90) u109 109),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u112 Z2071 112),(R Z7009 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3737,(R Z4628 u109 109)⟩⟩,⟨⟨⟨Z88,(R Z4998 u78 78),Z88,Z88⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5620 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2766 u113 113) u125 125),(R Z7566 u52 52),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,(R Z4114 u78 78)⟩,⟨⟨(R u71 Z361 71),(R Z5127 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1600,(R Z6527 u52 52),Z1600,Z1600⟩,⟨(R u127 Z3257 127),(R (R Z7808 u98 98) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4256 u90 90)⟩,⟨⟨(R u112 Z794 112),(R Z5290 u109 109),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1924,(R Z6841 u28 28),Z1924,Z1924⟩,Z3564,Z4414⟩,⟨⟨Z1073,(R Z5434 u107 107),Z1073,Z1073⟩,⟨Z2319,Z7227,Z2319,Z2319⟩,Z3791,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5045 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5678 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u56 Z2831 56),(R (R Z7595 u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4138 u84 84)⟩,⟨⟨(R Z518 u12 12),(R (R Z5170 u84 84) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1658 u128 128),Z6751,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z3359,(R Z4289 u90 90)⟩,⟨⟨Z873,(R (R Z5331 u90 90) u107 107),Z873,Z873⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6865 u108 108),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3614,Z4455⟩,⟨⟨Z1110,(R Z5477 u107 107),Z1110,Z1110⟩,⟨(R u57 Z2509 57),Z7298,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833,(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z5074 u84 84) u90 90),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R Z1470 u30 30),(R (R Z5790 u107 107) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z7689 u28 28) u98 98),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4170 u84 84)⟩,⟨⟨Z625,Z5210,Z625,Z625⟩,⟨(R (R Z1815 u97 97) u107 107),Z6786,(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,Z3430,Z4322⟩,⟨⟨Z917,(R (R Z5355 u90 90) u109 109),Z917,Z917⟩,⟨(R u71 Z2016 71),Z6920,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3675,Z4530⟩,⟨⟨(R u7 Z1139 7),(R Z5523 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2629,Z7437,Z2629,Z2629⟩,Z3876,(R (R Z4947 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4980 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,(R Z5589 u107 107),Z1193,Z1193⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7514 u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u71 Z332 71),(R (R Z5107 u84 84) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1579 u63 63),Z6245,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7752 u28 28) u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u71 Z736 71),Z5254,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6818,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3517,Z4379⟩,⟨⟨Z1046,(R Z5406 u90 90),Z1046,Z1046⟩,⟨Z2196,Z7174,Z2196,Z2196⟩,Z3756,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5008 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5627 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2771 u113 113) u125 125),Z7581,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u71 Z365 71),(R Z5136 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6715,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7814 u98 98) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,(R Z4263 u90 90)⟩,⟨⟨Z811,Z5308,Z811,Z811⟩,⟨Z1931,(R Z6848 u98 98),Z1931,Z1931⟩,Z3570,Z4424⟩,⟨⟨Z1079,(R Z5445 u107 107),Z1079,Z1079⟩,⟨(R u62 Z2358 62),(R Z7246 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3805,(R (R Z4904 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5685 u109 109),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2863,Z7612,Z2863,Z2863⟩,(R Z4146 u84 84)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z5188 u84 84),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R u1 Z1675 1),Z6757,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3378,(R Z4295 u90 90)⟩,⟨⟨Z878,(R Z5336 u90 90),Z878,Z878⟩,⟨(R u7 Z1986 7),(R Z6870 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3619,(R Z4480 u107 107)⟩,⟨⟨Z1119,(R Z5486 u109 109),Z1119,Z1119⟩,⟨Z2560,(R Z7322 u28 28),Z2560,Z2560⟩,Z3854,(R (R Z4929 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1475,(R Z5802 u107 107),Z1475,Z1475⟩,⟨(R u57 Z2941 57),(R Z7696 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4182 u84 84)⟩,⟨⟨Z656,Z5218,Z656,Z656⟩,⟨Z1819,Z6795,Z1819,Z1819⟩,Z3455,(R Z4335 u107 107)⟩,⟨⟨Z941,(R Z5361 u90 90),Z941,Z941⟩,⟨(R u71 Z2022 71),Z6948,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3690,Z4539⟩,⟨⟨(R u7 Z1146 7),Z5530,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2637 u52 52),(R Z7470 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3881,(R Z4954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4986 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1200 56),Z5594,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2740 u54 54),(R Z7518 u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u7 Z336 7),(R Z5115 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u127 Z1586 127),(R Z6395 u52 52),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R Z7772 u98 98) u108 108),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,Z4229⟩,⟨⟨(R u71 Z745 71),Z5262,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1873,(R Z6829 u28 28),Z1873,Z1873⟩,Z3527,(R Z4391 u109 109)⟩,⟨⟨Z1054,Z5418,Z1054,Z1054⟩,⟨(R Z2215 u41 41),Z7189,(R Z2215 u41 41),(R Z2215 u41 41)⟩,Z3776,Z4675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5024 u78 78) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5645,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2815 126),Z7587,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u71 Z369 71),(R Z5146 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1638,Z6719,Z1638,Z1638⟩,⟨Z3333,(R (R Z7828 u52 52) u108 108),Z3333,Z3333⟩,(R Z4271 u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R Z5318 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1948 u54 54),(R Z6857 u98 98),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3591,(R Z4436 u107 107)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5452,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7252 u28 28),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3823,(R (R Z4909 u78 78) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5062 u84 84),Z247,Z247⟩,⟨(R u76 Z1426 76),(R Z5720 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 Z2869 127),(R Z7639 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u76 (R u74 Z584 74) 76),(R Z5196 u90 90),(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨(R Z1736 u42 42),(R Z6771 u98 98),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3385,(R Z4300 u90 90)⟩,⟨⟨Z882,(R (R Z5343 u90 90) u107 107),Z882,Z882⟩,⟨(R u7 Z1993 7),(R (R Z6879 u52 52) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3635,Z4490⟩,⟨⟨Z1125,Z5501,Z1125,Z1125⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7373 u98 98) u108 108),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3861,(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5086 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5823 u109 109),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u57 (R Z2948 u41 41) 57),(R Z7714 u108 108),(R u57 (R Z2948 u41 41) 57),(R u57 (R Z2948 u41 41) 57)⟩,(R Z4191 u90 90)⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z5233,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨Z1825,Z6799,Z1825,Z1825⟩,Z3471,Z4347⟩,⟨⟨(R Z964 u84 84),(R Z5368 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u56 Z2042 56),(R Z6967 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3718,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5551 u107 107) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2649,Z7492,Z2649,Z2649⟩,(R Z4054 u78 78),(R Z4960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4993 u78 78) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1210,Z5602,Z1210,Z1210⟩,⟨Z2748,(R Z7539 u98 98),Z2748,Z2748⟩,(R Z4100 u78 78)⟩,⟨⟨(R u7 Z340 7),(R Z5121 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u127 Z1594 127),(R Z6495 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7799 u98 98) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4247⟩,⟨⟨Z772,(R Z5280 u107 107),Z772,Z772⟩,⟨Z1900,(R Z6835 u108 108),Z1900,Z1900⟩,Z3533,Z4403⟩,⟨⟨Z1062,Z5425,Z1062,Z1062⟩,⟨Z2304,Z7204,Z2304,Z2304⟩,Z3784,Z4686⟩⟩,⟨⟨⟨Z164,(R (R Z5032 u78 78) u109 109),Z164,Z164⟩,⟨Z1353,(R (R Z5672 u107 107) u109 109),Z1353,Z1353⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩,(R Z4132 u84 84)⟩,⟨⟨Z493,(R (R Z5163 u84 84) u107 107),Z493,Z493⟩,⟨(R Z1654 u128 128),(R Z6727 u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z3352,(R (R Z4281 u90 90) u109 109)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5325 u90 90),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1966,(R (R Z6861 u52 52) u98 98),Z1966,Z1966⟩,Z3596,Z4447⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5462,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R Z7265 u98 98),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3828,(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5068 u84 84),Z269,Z269⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5730 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7663 u98 98) u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4165 u84 84)⟩,⟨⟨Z599,(R Z5202 u90 90),Z599,Z599⟩,⟨Z1788,Z6780,Z1788,Z1788⟩,Z3422,(R Z4308 u90 90)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5348 u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6906,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3651,Z4506⟩,⟨⟨Z1129,(R Z5513 u109 109),Z1129,Z1129⟩,⟨(R (R (R Z2610 u98 98) u113 113) u122 122),(R Z7409 u52 52),(R (R (R Z2610 u98 98) u113 113) u122 122),(R (R (R Z2610 u98 98) u113 113) u122 122)⟩,Z3868,(R (R Z4941 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5093 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1530 126),(R Z5830 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z3020 57),(R (R Z7728 u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4199⟩,⟨⟨(R u7 Z714 7),(R Z5239 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,Z6807,Z1833,Z1833⟩,Z3500,Z4354⟩,⟨⟨Z973,(R (R Z5385 u90 90) u107 107),Z973,Z973⟩,⟨(R u112 Z2058 112),Z6985,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3730,(R Z4604 u107 107)⟩,⟨⟨(R u71 Z1169 71),(R Z5560 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7501,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,(R (R Z4058 u78 78) u90 90),(R Z4967 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4975 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1177,Z5579,Z1177,Z1177⟩,⟨(R Z2713 u120 120),(R Z7510 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4067 u78 78)⟩,⟨⟨(R u71 Z329 71),(R Z5100 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1554,Z6057,Z1554,Z1554⟩,⟨(R u57 Z3034 57),(R Z7749 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4207⟩,⟨⟨(R u7 Z723 7),Z5247,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1863,(R Z6814 u108 108),Z1863,Z1863⟩,Z3510,Z4370⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5395 u90 90) u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u112 Z2074 112),(R (R Z7012 u98 98) u108 108),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3738,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5000 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5621 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2767 u113 113) u125 125),(R Z7568 u28 28),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,(R Z4115 u78 78)⟩,⟨⟨(R u71 Z362 71),(R (R Z5129 u84 84) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,(R (R Z6563 u28 28) u52 52),Z1606,Z1606⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7810 u52 52) u98 98),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u112 (R u76 Z802 76) 112),Z5298,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1925,(R Z6843 u28 28),Z1925,Z1925⟩,Z3566,Z4415⟩,⟨⟨Z1075,(R Z5435 u109 109),Z1075,Z1075⟩,⟨(R Z2320 u41 41),(R Z7238 u28 28),(R Z2320 u41 41),(R Z2320 u41 41)⟩,Z3792,Z4714⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5049 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,(R Z5681 u109 109),Z1372,Z1372⟩,⟨(R u56 Z2832 56),(R Z7596 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u76 Z525 76),(R Z5178 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),Z6753,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3372,(R Z4290 u90 90)⟩,⟨⟨Z875,(R (R Z5332 u90 90) u109 109),Z875,Z875⟩,⟨(R (R Z1976 u98 98) u110 110),Z6866,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,Z3615,Z4462⟩,⟨⟨Z1112,(R Z5482 u109 109),Z1112,Z1112⟩,⟨(R u57 Z2512 57),Z7307,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835,(R Z4923 u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R (R Z5075 u84 84) u90 90),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R Z1471 u30 30),(R (R Z5791 u107 107) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2935 57),(R Z7690 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4171 u84 84)⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u109 109),(R Z5213 u107 107),(R (R (R Z647 u73 73) u78 78) u109 109),(R (R (R Z647 u73 73) u78 78) u109 109)⟩,⟨(R Z1816 u107 107),Z6787,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3445,Z4326⟩,⟨⟨Z926,(R Z5357 u90 90),Z926,Z926⟩,⟨(R u71 Z2018 71),Z6921,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3677,Z4531⟩,⟨⟨(R u7 Z1141 7),(R Z5524 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2632,(R Z7442 u52 52),Z2632,Z2632⟩,Z3877,(R (R Z4948 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4982 u78 78) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u56 Z1195 56),(R Z5590 u109 109),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7515,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4076 u78 78)⟩,⟨⟨(R u71 Z333 71),(R Z5109 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1580,(R Z6255 u28 28),Z1580,Z1580⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7759 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u71 Z739 71),Z5256,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1869 u108 108),(R Z6821 u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3519,Z4380⟩,⟨⟨Z1047,(R Z5408 u90 90),Z1047,Z1047⟩,⟨Z2198,Z7175,Z2198,Z2198⟩,Z3757,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5010 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5628 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2803 126),Z7583,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z366 71),(R (R Z5140 u84 84) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6716,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7819 u108 108),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5313 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1935,Z6849,Z1935,Z1935⟩,Z3572,Z4427⟩,⟨⟨Z1082,(R Z5446 u109 109),Z1082,Z1082⟩,⟨(R u62 Z2368 62),Z7247,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3806,(R (R (R Z4905 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5059 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1390 u89 89) u123 123),Z5696,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u127 Z2865 127),(R Z7614 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u76 (R u74 Z575 74) 76),(R Z5193 u90 90),(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨Z1724,(R Z6760 u108 108),Z1724,Z1724⟩,Z3380,(R Z4297 u90 90)⟩,⟨⟨Z879,(R Z5338 u90 90),Z879,Z879⟩,⟨(R u7 Z1987 7),(R Z6874 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3620,(R Z4481 u109 109)⟩,⟨⟨Z1121,Z5494,Z1121,Z1121⟩,⟨Z2570,(R Z7333 u28 28),Z2570,Z2570⟩,Z3858,(R Z4931 u78 78)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1476,(R Z5803 u107 107),Z1476,Z1476⟩,⟨(R u57 Z2942 57),(R Z7703 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4183 u84 84)⟩,⟨⟨Z667,Z5220,Z667,Z667⟩,⟨Z1820,(R Z6796 u28 28),Z1820,Z1820⟩,Z3456,(R Z4338 u109 109)⟩,⟨⟨Z943,(R (R Z5364 u90 90) u107 107),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z6949 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3691,Z4540⟩,⟨⟨(R u7 Z1148 7),(R Z5534 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2638 u52 52),Z7489,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z3938 u107 107),(R Z4955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R Z4987 u78 78),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R u56 Z1201 56),Z5596,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2741 u54 54),(R Z7520 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4092 u78 78) u109 109)⟩,⟨⟨(R u7 Z337 7),(R Z5116 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u127 Z1588 127),Z6407,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z7778 u108 108),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,Z4231⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z6831 u98 98),Z1879,Z1879⟩,Z3528,(R Z4392 u109 109)⟩,⟨⟨Z1056,Z5419,Z1056,Z1056⟩,⟨Z2250,Z7193,Z2250,Z2250⟩,Z3778,Z4679⟩⟩,⟨⟨⟨Z141,(R (R Z5025 u78 78) u107 107),Z141,Z141⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5648,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u126 Z2816 126),(R Z7588 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1643,Z6720,Z1643,Z1643⟩,⟨Z3335,(R Z7829 u108 108),Z3335,Z3335⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5319 u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u54 54),(R Z6858 u98 98),(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z3593,(R Z4438 u109 109)⟩,⟨⟨(R Z1099 u54 54),(R Z5456 u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7253 u28 28) u108 108),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3825,(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨Z264,(R (R Z5064 u84 84) u107 107),Z264,Z264⟩,⟨Z1427,(R Z5726 u109 109),Z1427,Z1427⟩,⟨(R Z2874 u120 120),(R Z7641 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨(R u76 (R u74 Z586 74) 76),(R Z5197 u90 90),(R u76 (R u74 Z586 74) 76),(R u76 (R u74 Z586 74) 76)⟩,⟨(R Z1738 u42 42),Z6772,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z3386,(R Z4305 u90 90)⟩,⟨⟨Z884,(R (R Z5344 u90 90) u109 109),Z884,Z884⟩,⟨(R u7 Z1995 7),(R Z6880 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3642,Z4492⟩,⟨⟨Z1126,Z5504,Z1126,Z1126⟩,⟨Z2599,(R Z7379 u108 108),Z2599,Z2599⟩,Z3862,(R (R Z4938 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5089 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1497 u125 125),(R Z5824 u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7716 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4194⟩,⟨⟨(R u7 Z707 7),Z5235,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,(R Z6802 u108 108),Z1827,Z1827⟩,Z3472,Z4348⟩,⟨⟨(R Z966 u84 84),(R Z5371 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u56 Z2046 56),Z6976,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3722,(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u71 Z1163 71),(R Z5553 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7494,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,(R Z4055 u78 78),(R Z4961 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4994 u78 78) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨Z2749,(R (R Z7542 u98 98) u108 108),Z2749,Z2749⟩,(R Z4103 u78 78)⟩,⟨⟨(R u7 Z341 7),(R Z5122 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u127 Z1595 127),Z6507,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z7801 u52 52) u98 98),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,Z4248⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5286 u109 109),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1919 u97 97) u109 109),(R Z6837 u52 52),(R (R Z1919 u97 97) u109 109),(R (R Z1919 u97 97) u109 109)⟩,Z3534,Z4406⟩,⟨⟨Z1067,Z5427,Z1067,Z1067⟩,⟨Z2310,(R Z7213 u52 52),Z2310,Z2310⟩,Z3786,Z4687⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5034 u78 78) u109 109),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1358,(R Z5674 u107 107),Z1358,Z1358⟩,⟨(R u56 Z2826 56),(R Z7592 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4134 u84 84)⟩,⟨⟨Z512,(R (R Z5166 u84 84) u109 109),Z512,Z512⟩,⟨(R Z1655 u128 128),Z6748,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z3353,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z864,(R Z5327 u90 90),Z864,Z864⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6862 u98 98),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,Z3609,Z4448⟩,⟨⟨Z1105,(R (R Z5473 u107 107) u109 109),Z1105,Z1105⟩,⟨(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128),(R (R Z7268 u98 98) u108 108),(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128)⟩,Z3829,(R (R Z4917 u78 78) u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5069 u84 84),Z270,Z270⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R u56 (R (R Z2901 u52 52) u54 54) 56),(R Z7669 u108 108),(R u56 (R (R Z2901 u52 52) u54 54) 56),(R u56 (R (R Z2901 u52 52) u54 54) 56)⟩,(R Z4166 u84 84)⟩,⟨⟨Z603,(R Z5203 u90 90),Z603,Z603⟩,⟨Z1790,Z6781,Z1790,Z1790⟩,Z3425,Z4316⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5350 u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6911,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3661,Z4508⟩,⟨⟨(R u7 Z1132 7),Z5515,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2611 u98 98) u113 113) u122 122),Z7412,(R (R (R Z2611 u98 98) u113 113) u122 122),(R (R (R Z2611 u98 98) u113 113) u122 122)⟩,Z3873,(R (R (R Z4943 u78 78) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5094 u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1535 126),(R Z5833 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z3021 57),(R Z7734 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4200⟩,⟨⟨(R u7 Z716 7),Z5241,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,(R Z6808 u28 28),Z1836,Z1836⟩,Z3501,Z4355⟩,⟨⟨Z976,(R (R Z5386 u90 90) u107 107),Z976,Z976⟩,⟨(R u112 Z2061 112),(R Z6988 u108 108),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3732,(R Z4608 u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z5562 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2694,(R Z7502 u28 28),Z2694,Z2694⟩,(R (R Z4059 u78 78) u90 90),(R Z4968 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22928 ok22928)
