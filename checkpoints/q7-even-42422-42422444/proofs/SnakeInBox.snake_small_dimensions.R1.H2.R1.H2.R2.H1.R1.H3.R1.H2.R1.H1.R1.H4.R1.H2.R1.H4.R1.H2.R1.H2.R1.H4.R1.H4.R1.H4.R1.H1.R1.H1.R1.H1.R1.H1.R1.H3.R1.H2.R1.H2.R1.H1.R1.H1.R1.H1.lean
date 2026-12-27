import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119858310889516) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 1130514566540247052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330785941) (lf 972862187813158920) (lf 121510330785941) (lf 121510330785941)) (node (lf 16711884985) (lf 936853188446388286) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1130494776270176282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 7674512144379207122956) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 50029725442067) (lf 9150593972437638709312) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 1103486373450989606) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 828753600967917590) (lf 55531981545509) (lf 55531981545509)) (lf 3293511)) (node (node (lf 12013854883) (lf 9371972933313251541088) (lf 12013854883) (lf 12013854883)) (node (lf 14631395522) (lf 1130512370872401982) (lf 14631395522) (lf 14631395522)) (node (lf 69826438291535) (lf 891813892295540772) (lf 69826438291535) (lf 69826438291535)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 119859653066816) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 1103475377126588436) (lf 16040468655) (lf 16040468655)) (node (lf 6376022039) (lf 936839987327189000) (lf 6376022039) (lf 6376022039)) (node (lf 2089087) (lf 999917876880851032) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 8486367065097252634678) (lf 1543675923) (lf 1543675923)) (node (lf 105565801250972) (lf 134701180551200) (lf 105565801250972) (lf 105565801250972)) (node (lf 6510338079) (lf 7969732107153134878732) (lf 6510338079) (lf 6510338079)) (lf 3211553)) (node (node (lf 15944730714125) (lf 9371927884122838220872) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 1130500274902138922) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 891797393312579610) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490133)) (node (node (lf 1026915284114751620) (lf 137999715434504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 1130514570432561222) (lf 16040730831) (lf 16040730831)) (node (lf 1712305) (lf 882806693175001126) (lf 1712305) (lf 1712305)) (lf 1277980))) (node (node (node (lf 145136608681988) (lf 2031736) (lf 145136608681988) (lf 145136608681988)) (node (lf 12953460911) (lf 1130488178931875862) (lf 12953460911) (lf 12953460911)) (node (lf 123709622493385) (lf 882809985133166600) (lf 123709622493385) (lf 123709622493385)) (node (lf 9408965512754617893054) (lf 7674737355146901635140) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5704425491) (lf 8265123229802647207990) (lf 5704425491) (lf 5704425491)) (node (lf 140200686117047) (lf 134704670638112) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 8191327223218675843084) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 2214846487) (lf 136354072559706) (lf 2214846487) (lf 2214846487)) (node (lf 126457663250626) (lf 134702523875376) (lf 126457663250626) (lf 126457663250626)) (node (lf 16711999717) (lf 101166210138144) (lf 16711999717) (lf 16711999717)) (lf 3375461)) (node (node (lf 3154485291) (lf 138002265882632) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573321) (lf 1103503968455868496) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056403) (lf 8781623047872106397734) (lf 2056403) (lf 2056403)) (lf 105563585773596))) (node (node (node (lf 94568470151309) (lf 136354743648356) (lf 94568470151309) (lf 94568470151309)) (node (lf 1396180759832092694) (lf 1130511268676403222) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 50033349713947) (lf 972891874627551240) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 8781623065464292442182) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 116561118134336) (lf 12282159251) (lf 12282159251)) (node (lf 106115691421873) (lf 1103490771363348516) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095064) (lf 891813891221798932) (lf 123709958095064) (lf 123709958095064)) (lf 3440955)) (node (node (lf 35736342749213) (lf 9150593983432754987092) (lf 35736342749213) (lf 35736342749213)) (node (lf 119310502125765) (lf 134702926594110) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449698347) (lf 936856480001851424) (lf 7449698347) (lf 7449698347)) (lf 3359091)) (node (node (lf 11068532859376786292748) (lf 137998104789004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 972854491231649800) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 882806693846089776) (lf 8523800631) (lf 8523800631)) (lf 136349911810076)))) (node (node (node (node (lf 548883) (lf 136350985551916) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 1103503963892465676) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 108856349032456) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 936856486981271620) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (node (lf 12953526455) (lf 134702523695130) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 828744804203675660) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15235342531) (lf 1130512369261789222) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750348836) (lf 7305766419586253045782) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3162443)) (node (node (lf 8338730055520019054755) (lf 9372063008604333998182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1103500668712976446) (lf 5436465223) (lf 5436465223)) (node (lf 17114718415) (lf 7305793448880598712356) (lf 17114718415) (lf 17114718415)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 136352327729216) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 1103486372243030036) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419557378146326) (lf 891806189405683720) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1720444884563640414) (lf 7674728344649111994430) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 8265042165009354391606) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 134701583253536) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862875) (lf 7969759128750899150860) (lf 140202833862875) (lf 140202833862875)) (lf 3326241)) (node (node (lf 121506572230805) (lf 9150620998433449492552) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 1103489672254357546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 828753601236353050) (lf 15504007335) (lf 15504007335)) (lf 3490135)) (node (node (lf 1324087980348203042) (lf 138000118136840) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14966972615) (lf 1103503967784779846) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091)) (lf 125354795368476))) (node (node (node (lf 145140366835721) (lf 126458065109076) (lf 145140366835721) (lf 145140366835721)) (node (lf 12953460881) (lf 1130493676490096662) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 999903577189629960) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 7969930296323065118788) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 8486511180285328752694) (lf 10537312403) (lf 10537312403)) (node (lf 140200551833759) (lf 138004682096672) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018337) (lf 7674539170375017906196) (lf 53332690018337) (lf 53332690018337)) (lf 3375413)) (node (node (lf 4228112411) (lf 136354475212896) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1103489672657010736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999689) (lf 972870983906312224) (lf 16711999689) (lf 16711999689)) (lf 3506533)) (node (node (lf 96218878664867) (lf 138003205521416) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085524113) (lf 1103503968992739416) (lf 123709085524113) (lf 123709085524113)) (node (lf 1728691) (lf 855785095679164458) (lf 1728691) (lf 1728691)) (lf 9150449837458353291292))) (node (node (node (lf 647185) (lf 9371765739143089799212) (lf 647185) (lf 647185)) (node (lf 105015777091751) (lf 1103496267982045206) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 5534689831825006821388) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 8781623070961850581072) (lf 3293449) (lf 3293449))) (node (node (lf 12416376981) (lf 126456722931776) (lf 12416376981) (lf 12416376981)) (node (lf 106115624304824) (lf 1130517866685792292) (lf 106115624304824) (lf 106115624304824)) (node (lf 1859683) (lf 8191237155624174780436) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 10625756950164884652048) (lf 9150621005030519259220) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270279) (lf 138001998348358) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 972886377069330464) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 97318390292621) (lf 1130494775330652172) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 882786895388639240) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 7305793455477668479024) (lf 17114800375) (lf 17114800375)) (lf 8486457122796149047324)))) (node (node (node (node (lf 1335429) (lf 119858981978166) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 1130485979774369812) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 101166075904008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 909835988728627270) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 9150593961442522431532) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 1130511268944838682) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 7674539165976971395084) (lf 14832853149) (lf 14832853149)) (lf 3277079)) (node (node (lf 981871590655615122) (lf 136352864600136) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1613893) (lf 1130517866820010022) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674728322658879438870) (lf 15369543845) (lf 15369543845)) (lf 3178833)) (node (node (lf 6778363941) (lf 137998641561608) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 1130534361105285182) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712428351662) (lf 8191246171619522560036) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1103492969312894996) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 891809487940616200) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 8191246185913173721150) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956079) (lf 16845832224) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 855785093665898508) (lf 140202699612367) (lf 140202699612367)) (lf 3162407)) (node (node (lf 121506572181645) (lf 123159530176596) (lf 121506572181645) (lf 121506572181645)) (node (lf 5302198343) (lf 1130514568553513002) (lf 5302198343) (lf 5302198343)) (node (lf 16577781959) (lf 891813891624452122) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 10847144912193109418018) (lf 16845832200) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1712209) (lf 1103496271471706186) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7674728331454972461094) (lf 2007267) (lf 2007267)) (lf 94568469331996))) (node (node (node (lf 1206988890464952324) (lf 126458467762266) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 100067571941522) (lf 1130496975025029142) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711885001) (lf 972885277557686280) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 7674755370644922777670) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 9371972910223507357750) (lf 14295474325) (lf 14295474325)) (node (lf 1144019871287591070) (lf 1130496975964553252) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12986944728738600517712) (lf 891794094777696276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506485)) (node (node (lf 6375858207) (lf 139653278580836) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 1130514568956166192) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040009) (lf 107764488110112) (lf 2040009) (lf 2040009)) (lf 3391851)) (node (node (lf 11678343330) (lf 138004682096648) (lf 11678343330) (lf 11678343330)) (node (lf 1728595) (lf 1103512765488545886) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 999900283755282474) (lf 2007253) (lf 2007253)) (lf 8265042150715703230492))) (node (node (node (lf 1216014783430770704) (lf 8486367059599694495788) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 135802102669479) (lf 1130525562327777302) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 12349259924) (lf 8412670166292385923136) (lf 12349259924) (lf 12349259924)) (node (lf 1597507) (lf 1103512761596231716) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 8781623037976501747732) (lf 843875) (lf 843875)) (lf 3522881)) (node (node (lf 2617548835) (lf 8486511200076538052698) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 138002669437008) (lf 14564335817) (lf 14564335817)) (node (lf 1941733) (lf 1071975465952673824) (lf 1941733) (lf 1941733)) (lf 3449251)) (node (node (lf 97318390243469) (lf 1130500272888872972) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076869) (lf 82465519747080) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783927) (lf 7969885249331675054128) (lf 17114783927) (lf 17114783927)) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597603) (lf 139650191573046) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1103472078591655956) (lf 7449600047) (lf 7449600047)) (node (lf 7986733145) (lf 999889283538255880) (lf 7986733145) (lf 7986733145)) (node (lf 1941725) (lf 972888582535184458) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 9371981911925203976236) (lf 14026940557) (lf 14026940557)) (node (lf 21072527386) (lf 1103500666297057306) (lf 21072527386) (lf 21072527386)) (node (lf 1826911) (lf 891789696731185164) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 1286173) (lf 9150539933640156676168) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 1130525563401519142) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365607) (lf 747682203089240090) (lf 61029808365607) (lf 61029808365607)) (lf 3342673)) (node (node (lf 94569074278532) (lf 137999044263944) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 7305676356389798494246) (lf 16040730801) (lf 16040730801)) (lf 94568469331996))) (node (node (node (lf 11074183301) (lf 1785946) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430800) (lf 1103500665894404116) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53332287332425) (lf 107764488110088) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678942) (lf 8191291221909447508030) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161240211) (lf 8265096208204882935862) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672799) (lf 138001997414432) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621479582) (lf 7305793435686459179020) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3326247)) (node (node (lf 990895282651873420) (lf 139652204838996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 113263121064130) (lf 1130522265135022122) (lf 113263121064130) (lf 113263121064130)) (node (lf 135805726941383) (lf 7305793443383040573466) (lf 135805726941383) (lf 135805726941383)) (lf 3408225)) (node (node (lf 126456052375714) (lf 138001863180296) (lf 126456052375714) (lf 126456052375714)) (node (lf 1513254010252492816) (lf 1103503968053215306) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023651) (lf 7969885243834116915238) (lf 2023651) (lf 2023651)) (lf 9150359765465805717532))) (node (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669825044) (lf 138001058545686) (lf 20669825044) (lf 20669825044)) (node (lf 51133398278219) (lf 936857579513495560) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 7969930297422576746566) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 138001058660388) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 7969759133148945661972) (lf 123710025212113) (lf 123710025212113)) (lf 3424567)) (node (node (lf 12819095703) (lf 8265123246295321624660) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 1130522265537675312) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315677227) (lf 936853181466918944) (lf 7315677227) (lf 7315677227)) (lf 3244399)) (node (node (lf 24741897609229) (lf 1130485979237498892) (lf 24741897609229) (lf 24741897609229)) (node (lf 680003) (lf 76967961526280) (lf 680003) (lf 680003)) (node (lf 991351) (lf 7674737340853250474026) (lf 991351) (lf 991351)) (lf 119857237147676))) (node (node (node (lf 1433759) (lf 9150485875051465343020) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 137999044313114) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 7010429357724455305228) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 14497022102) (lf 8486484164185122619456) (lf 14497022102) (lf 14497022102)) (node (lf 5033746499) (lf 1103478676869480486) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7010456384819777716246) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 11476967587) (lf 9150621008329054142554) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360290619458) (lf 138003608961118) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 8523735143) (lf 828759099465662500) (lf 8523735143) (lf 8523735143)) (lf 3187075)) (node (node (lf 6936768500368374268044) (lf 1103489670241091596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200348022960848916) (lf 936831191234035720) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25233924214) (lf 8781623053369664536624) (lf 25233924214) (lf 25233924214)) (lf 105564659515436))))) (node (node (node (node (node (lf 286725) (lf 123156845821996) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 1103496267310956556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117112149942421) (lf 93461307195400) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121531563521802424) (lf 972881985465417790) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 1103475377529241626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 7969660049559096819724) (lf 6241869853) (lf 6241869853)) (lf 3326223)) (node (node (lf 6107144219) (lf 9371972915721065496640) (lf 6107144219) (lf 6107144219)) (node (lf 15235326147) (lf 1130507971215212582) (lf 15235326147) (lf 15235326147)) (node (lf 1603340847750594628) (lf 7305703369191469744150) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342663)) (node (node (lf 15235080355) (lf 9150621011627589025888) (lf 15235080355) (lf 15235080355)) (node (lf 119860593516738) (lf 1130514569895690302) (lf 119860593516738) (lf 119860593516738)) (node (lf 13503584176538181550126) (lf 936849888569327652) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1130496974890811412) (lf 11745452199) (lf 11745452199)) (node (lf 7986733127) (lf 972868784883023880) (lf 7986733127) (lf 7986733127)) (node (lf 69826975227967) (lf 1071975470918910040) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812111379) (lf 9150449851752004452406) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 137999715434528) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 828753600296828940) (lf 8523604059) (lf 8523604059)) (lf 3244321)) (node (node (lf 18143888187405) (lf 9150593976835685220424) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404162) (lf 134702523826218) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400238163494748198) (lf 936833390257373210) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539285)) (node (node (lf 125355869642884) (lf 134701314785288) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1103496271203270726) (lf 13893198023) (lf 13893198023)) (node (lf 130857723101360) (lf 891813892429758502) (lf 130857723101360) (lf 130857723101360)) (lf 116558702215196))) (node (node (node (lf 1188989885118226436) (lf 2080894) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 106114751766673) (lf 134700240994326) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 891817184522125320) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 9150566945342316298294) (lf 5704491029) (lf 5704491029)) (node (lf 140200686117039) (lf 134705073340448) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051153) (lf 828747003763834900) (lf 53332690051153) (lf 53332690051153)) (lf 3244337)) (node (node (lf 4228128799) (lf 139652607492186) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 138001058758704) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 891803990382395424) (lf 15504023753) (lf 15504023753)) (lf 3391845)) (node (node (lf 368683) (lf 134704133701640) (lf 368683) (lf 368683)) (node (lf 14027448521) (lf 1130525566220091472) (lf 14027448521) (lf 14027448521)) (node (lf 2056371) (lf 828759099868315690) (lf 2056371) (lf 2056371)) (lf 7822284264148849655836))) (node (node (node (lf 94568470126724) (lf 139653278580836) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091763) (lf 1103490770423824406) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625001034) (lf 999913472794427400) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211529) (lf 8781650087062056714310) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 119859653066816) (lf 12282224791) (lf 12282224791)) (node (lf 106115691389105) (lf 1103492970386636836) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095056) (lf 972878684514615316) (lf 123709958095056) (lf 123709958095056)) (lf 3473723)) (node (node (lf 53330676293663) (lf 9371954912317672259668) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512069) (lf 138001461477438) (lf 13490512069) (lf 13490512069)) (node (lf 6644391979) (lf 972885277557686304) (lf 6644391979) (lf 6644391979)) (lf 3391859)) (node (node (lf 11068532857727317475340) (lf 1103472078054785036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 693635708220506120) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 891813893100847152) (lf 974951) (lf 974951)) (lf 139648446742556)))) (node (node (node (node (lf 548899) (lf 139649520484396) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 1130525561656688652) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 111055640723464) (lf 121510330671253) (lf 121510330671253)) (node (lf 25502253148) (lf 972885284000301124) (lf 25502253148) (lf 25502253148))) (node (node (lf 2214731785) (lf 9150539918246993887276) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184567) (lf 138001058578458) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839366271999406669852) (lf 828747003226963980) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3162391)) (node (node (lf 120407194837147) (lf 119860189937736) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1103492970520854566) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 7969849206241004863510) (lf 15369789637) (lf 15369789637)) (lf 3195211)) (node (node (lf 1351717) (lf 134699569741832) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1130522266477199422) (lf 6376005711) (lf 6376005711)) (node (lf 17114718383) (lf 7674728330355460833316) (lf 17114718383) (lf 17114718383)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 1130507970007253012) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 972870983906312200) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 7969876249829001691198) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 9150485880549023481910) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211759) (lf 138000118136864) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 8191120057635816423436) (lf 123710025195679) (lf 123710025195679)) (lf 3178789)) (node (node (lf 103914386186381) (lf 9371981927318366765128) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 1130511270018580522) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 7969759136447480545306) (lf 16577847527) (lf 16577847527)) (lf 3359067)) (node (node (lf 1324114368627269666) (lf 134701985955848) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 16040714439) (lf 1130525565549002822) (lf 16040714439) (lf 16040714439)) (node (lf 203417570787410) (lf 999900283486847014) (lf 203417570787410) (lf 203417570787410)) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 136353669906516) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 1103473178237517846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 891820483057057800) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 8191291225207982391364) (lf 3227907) (lf 3227907))) (node (node (lf 14295408787) (lf 9150593966940080570422) (lf 14295408787) (lf 14295408787)) (node (lf 864796144030826654) (lf 1103473179177041956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 7969687075554907602964) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 1103490772168654896) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 891809487940616224) (lf 2040037) (lf 2040037)) (lf 3359079)) (node (node (lf 95669055742114) (lf 134705073340424) (lf 95669055742114) (lf 95669055742114)) (node (lf 14027399313) (lf 1130525566756962392) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056518695862450) (lf 882806693443436586) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109961632350236))) (node (node (node (lf 385055) (lf 105564659515436) (lf 385055) (lf 385055)) (node (lf 105015777091735) (lf 1130517865746268182) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 5682263784414951669772) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 8781650096957661364312) (lf 3326217) (lf 3326217))) (node (node (lf 14563860629) (lf 136352327729216) (lf 14563860629) (lf 14563860629)) (node (lf 106115624304816) (lf 1103500666968145956) (lf 106115624304816) (lf 106115624304816)) (node (lf 6913040483) (lf 7674737328758622568468) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 87046201075363972919820304) (lf 9371981933915436531796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119311039013061) (lf 134703731900490) (lf 119311039013061) (lf 119311039013061)) (node (lf 893029) (lf 999907975236206624) (lf 893029) (lf 893029)) (lf 3375481)) (node (node (lf 103915460059301) (lf 1103475376589717516) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 891794094777597960) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 7674728336952530599984) (lf 16712130791) (lf 16712130791)) (lf 9371900838335818137628)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 1130488178797658132) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 882795691481792520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 936857586492899398) (lf 2007277) (lf 2007277))) (node (node (lf 5436088337) (lf 9371954890327439704108) (lf 5436088337) (lf 5436088337)) (node (lf 4228210715) (lf 1130512368456482842) (lf 4228210715) (lf 4228210715)) (node (lf 15101305045) (lf 7969687071156861091852) (lf 15101305045) (lf 15101305045)) (lf 3293463)) (node (node (lf 119857371906203) (lf 139651399532616) (lf 119857371906203) (lf 119857371906203)) (node (lf 46734143692867) (lf 1103500667102363686) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 7674737329858134196246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 10773348923200854310916) (lf 134700240912392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 1103490773510832196) (lf 7449731147) (lf 7449731147)) (node (lf 1958125) (lf 8191327236412815376420) (lf 1958125) (lf 1958125)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681342992) (lf 1130514567077117972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288969) (lf 936845484885409800) (lf 6510288969) (lf 6510288969)) (node (lf 140204310388927) (lf 8781541996272953114686) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 134702925594656) (lf 4228309039) (lf 4228309039)) (node (lf 140202699612319) (lf 882806691430170636) (lf 140202699612319) (lf 140202699612319)) (lf 3227943)) (node (node (lf 846763051944411276) (lf 125358553464916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6912811079) (lf 1103496269324222506) (lf 6912811079) (lf 6912811079)) (node (lf 16577781927) (lf 972878684917268506) (lf 16577781927) (lf 16577781927)) (lf 3178845)) (node (node (lf 127005875298467) (lf 134702925594632) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 1130517869235929162) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 7969876236634862157862) (lf 2007251) (lf 2007251)) (lf 7822194192156302082076))) (node (node (node (lf 86321394720901) (lf 136354072559706) (lf 86321394720901) (lf 86321394720901)) (node (lf 2523172) (lf 1103478675795738646) (lf 2523172) (lf 2523172)) (node (lf 1117015867454554312) (lf 999906875724562440) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293443) (lf 7969903275824812474438) (lf 3293443) (lf 3293443))) (node (node (lf 14295408773) (lf 9150620988537844842550) (lf 14295408773) (lf 14295408773)) (node (lf 9371810785588483047582) (lf 1103478676735262756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517664) (lf 936830091722489876) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522869)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 1103496269726875696) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750920) (lf 108863999754272) (lf 136354878750920) (lf 136354878750920)) (lf 3441003)) (node (node (lf 1417261) (lf 1103463281961631756) (lf 1417261) (lf 1417261)) (node (lf 696403) (lf 1130534363252768862) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 7969849217236121141290) (lf 2023543) (lf 2023543)) (lf 8486403079600620503068))) (node (node (node (lf 1302673) (lf 9371810775139363586092) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 1103512760656707606) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 6272559594774731063308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260685)) (node (node (lf 14496743572) (lf 8486457142587358347328) (lf 14496743572) (lf 14496743572)) (node (lf 4765294659) (lf 1130534359360454692) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 693636808134836246) (lf 6913024035) (lf 6913024035)) (lf 3547567)) (node (node (lf 2885984291) (lf 9150593986731289870426) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819716) (lf 134704671424600) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941677) (lf 828753601907441700) (lf 1941677) (lf 1941677)) (lf 3473785)) (node (node (lf 130304007577765) (lf 134702523580428) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 101165136265224) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8191246178216592326704) (lf 16577781943) (lf 16577781943)) (lf 9371981903129110954012)))) (node (node (node (node (lf 106663500726404) (lf 109964048269376) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702699) (lf 1130493676355878932) (lf 11879702699) (lf 11879702699)) (node (lf 6376071191) (lf 101166210138120) (lf 6376071191) (lf 6376071191)) (node (lf 1941693) (lf 999910180299456586) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 9372062976718496792620) (lf 14027202705) (lf 14027202705)) (node (lf 12953559213) (lf 1130522264061280282) (lf 12953559213) (lf 12953559213)) (node (lf 6510338139) (lf 936825693675978764) (lf 6510338139) (lf 6510338139)) (lf 3244315)) (node (node (lf 18143888236565) (lf 9371900862525073948744) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 1103512761730449446) (lf 125907571876035) (lf 125907571876035)) (node (lf 65428391780391) (lf 101165404782618) (lf 65428391780391) (lf 65428391780391)) (lf 3375445)) (node (node (lf 125355869642914) (lf 16441933832) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448523) (lf 1103503967650562116) (lf 14027448523) (lf 14027448523)) (node (lf 1941713) (lf 828759099599880230) (lf 1941713) (lf 1941713)) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 1835104) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381414416) (lf 1130525562193559572) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 66526963769429) (lf 108863999754248) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 8191327250706466537534) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7748434236364146507923) (lf 8412670160794827784246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 138002265882656) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161129118) (lf 7969876222341210996748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391789)) (node (node (lf 990895282651824268) (lf 123159932829786) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177416278210) (lf 1130525563669954602) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407143297191) (lf 7969876230037792391194) (lf 131407143297191) (lf 131407143297191)) (lf 3440993)) (node (node (lf 126456052433063) (lf 134703462531080) (lf 126456052433063) (lf 126456052433063)) (node (lf 1513262256791076880) (lf 1130525565817438282) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023635) (lf 8191246172719034187814) (lf 2023635) (lf 2023635)) (lf 9371720694350722990108))) (node (node (node (lf 774704907479523460) (lf 136354475212896) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 1103486372377247766) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 972886377069330440) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 8191291226307494019142) (lf 3449251) (lf 3449251))) (node (node (lf 3691241495) (lf 7822320312737077985344) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028272) (lf 1103486373316771876) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 8191120062033862934548) (lf 123710025179345) (lf 123710025179345)) (lf 3522871)) (node (node (lf 14966579351) (lf 9150566961834990714964) (lf 14966579351) (lf 14966579351)) (node (lf 12101460469257547055112) (lf 1103503966308384816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315480619) (lf 972881979022753824) (lf 7315480619) (lf 7315480619)) (lf 3285391)) (node (node (lf 26941055082509) (lf 1103466580496564236) (lf 26941055082509) (lf 26941055082509)) (node (lf 679955) (lf 101164465094664) (lf 679955) (lf 679955)) (node (lf 8121147447) (lf 7969885246033140170794) (lf 8121147447) (lf 8121147447)) (lf 123155772080156))) (node (node (node (lf 1695903) (lf 9371846803936382615596) (lf 1695903) (lf 1695903)) (node (lf 135802505322647) (lf 1103472078994309146) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956382669815962) (lf 7231790286609372577804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 14497022100) (lf 9150566950839874437184) (lf 14497022100) (lf 14497022100)) (node (lf 5570617411) (lf 1130500274633703462) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 747680004065984534) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162439)) (node (node (lf 12013838499) (lf 9371981937213971415130) (lf 12013838499) (lf 12013838499)) (node (lf 119860593516738) (lf 134706147819630) (lf 119860593516738) (lf 119860593516738)) (node (lf 7449927759) (lf 7674638258362913259556) (lf 7449927759) (lf 7449927759)) (lf 3219847)) (node (node (lf 8707709976289488486564) (lf 1103490769752735756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 84664543035400) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 882809992917844030) (lf 206716307161176) (lf 206716307161176)) (lf 109962706092076))))) (node (node (node (node (node (lf 548869) (lf 125355869110316) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 1130517865075179532) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 12348293128) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 1071961177267748926) (lf 2089211) (lf 2089211))) (node (node (lf 2214731789) (lf 126455380754476) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 1130496975293464602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 8191020978444014092300) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 6107160603) (lf 9150620994035402981440) (lf 6107160603) (lf 6107160603)) (node (lf 13624729795) (lf 1103489671985922086) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750594596) (lf 8781442895090918227990) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3457353)) (node (node (lf 12013887651) (lf 9371981940512506298464) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1103496270666399806) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 972878685588357156) (lf 17114718439) (lf 17114718439)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 1130500273425743892) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 101166478606344) (lf 6375923735) (lf 6375923735)) (node (lf 69826975096895) (lf 1071978769453793374) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5570207763) (lf 9371810780636921724982) (lf 5570207763) (lf 5570207763)) (node (lf 4362592311) (lf 134701314785312) (lf 4362592311) (lf 4362592311)) (node (lf 105785658228184424664121374) (lf 7305658327697637818380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089)) (node (node (lf 86322065875085) (lf 9371954905720602493000) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 138001058709546) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911075) (lf 972862187813208090) (lf 16040911075) (lf 16040911075)) (lf 3359063)) (node (node (lf 1368103) (lf 137999849668616) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 1130517868967493702) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947)) (lf 119857237147676))) (node (node (node (lf 1188989885118226436) (lf 123159530176596) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953460909) (lf 137998775877654) (lf 12953460909) (lf 12953460909)) (node (lf 15101272277) (lf 936853181466918920) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 8191246189211708604484) (lf 3187075) (lf 3187075))) (node (node (lf 5704425477) (lf 9371927874227233570870) (lf 5704425477) (lf 5704425477)) (node (lf 140200686117023) (lf 138003608223776) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051105) (lf 7231817312605183361044) (lf 53332690051105) (lf 53332690051105)) (lf 3260721)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 1103486374122078256) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 936839987327189024) (lf 2040039) (lf 2040039)) (lf 3424613)) (node (node (lf 385067) (lf 138002668584968) (lf 385067) (lf 385067)) (node (lf 15101206735) (lf 1103512764549021776) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 7305703380186586021930) (lf 1859795) (lf 1859795)) (lf 8412580074508629049372))) (node (node (node (lf 253969) (lf 139653412798566) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 1130512368188047382) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625000986) (lf 999917870841004040) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 8191291228506517274698) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557171377) (lf 1130514568150859812) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062288) (lf 7305793440084505690132) (lf 123709958062288) (lf 123709958062288)) (lf 3522875)) (node (node (lf 53330676293661) (lf 9150611997831264501844) (lf 53330676293661) (lf 53330676293661)) (node (lf 119311039013063) (lf 134703329247300) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630363545496207434) (lf 909835981346619424) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 3424627)) (node (node (lf 97318390292645) (lf 1130493675819008012) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 81366008102920) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647)) (lf 8043735265026314502172)))) (node (node (node (node (lf 1161964990027153412) (lf 105565330604086) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449485359) (lf 1103512759985618956) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 114354578259976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 999906881764573252) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 9371900847131911159852) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 1103486372645683226) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 7231817308207136849932) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 1130514568285077542) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 8191210135125922136086) (lf 15369789605) (lf 15369789605)) (lf 3244363)) (node (node (lf 3020202019) (lf 137998104625160) (lf 3020202019) (lf 3020202019)) (node (lf 7449747535) (lf 1130525565012131902) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 7969876235535350530084) (lf 140203773452495) (lf 140203773452495)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1638472) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 1103489670777962516) (lf 16040583343) (lf 16040583343)) (node (lf 6510288981) (lf 101166881308680) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563509310) (lf 7674737351848366751806) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211743) (lf 138000520839200) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862863) (lf 828759097855049740) (lf 140202833862863) (lf 140202833862863)) (lf 3260709)) (node (node (lf 121506572230797) (lf 9372062992111659581512) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404100) (lf 1103490771766001706) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911047) (lf 8191120065332397817882) (lf 16040911047) (lf 16040911047)) (lf 3391835)) (node (node (lf 1324114369164140578) (lf 138000520839176) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16040845519) (lf 1103512763877933126) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669)) (lf 136349911810076))) (node (node (node (lf 9887652997286160605188) (lf 139652204838996) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388643) (lf 1130494776001740822) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 909834881834975240) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 8191327254005001420868) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 9371954895824997842998) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287656622) (lf 1130494776941264932) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332555735073) (lf 101165002129428) (lf 53332555735073) (lf 53332555735073)) (lf 3424565)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1130512369932877872) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876169) (lf 936845484885409824) (lf 1876169) (lf 1876169)) (lf 3424615)) (node (node (lf 11678351531) (lf 138003608223752) (lf 11678351531) (lf 11678351531)) (node (lf 15101206673) (lf 1103512765085892696) (lf 15101206673) (lf 15101206673)) (node (lf 2040053) (lf 891813892698193962) (lf 2040053) (lf 2040053)) (lf 7822320292945868685340))) (node (node (node (lf 647199) (lf 8043645201829859950636) (lf 647199) (lf 647199)) (node (lf 135802505339063) (lf 1103500666028621846) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 666609712812425228) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 14564139159) (lf 139650862661696) (lf 14564139159) (lf 14564139159)) (node (lf 106115624272048) (lf 1103503965503078436) (lf 106115624272048) (lf 106115624272048)) (node (lf 827491) (lf 7969885233938512265236) (lf 827491) (lf 827491)) (lf 3408193)) (node (node (lf 10625756967207516225552) (lf 9372062998708729348180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399365) (lf 138002266783818) (lf 14027399365) (lf 14027399365)) (node (lf 892973) (lf 1071965570347876384) (lf 892973) (lf 892973)) (lf 3408249)) (node (node (lf 95119232770189) (lf 1130496974353940492) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995624981) (lf 936830091722391560) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 7969876242132420296752) (lf 16712130743) (lf 16712130743)) (lf 9150566931048665137180)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 134700106776596) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 891802890870751240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 972886383511928902) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 9150611975841031946284) (lf 5436219409) (lf 5436219409)) (node (lf 21072691242) (lf 1130514567479771162) (lf 21072691242) (lf 21072691242)) (node (lf 15101304989) (lf 101164465258508) (lf 15101304989) (lf 15101304989)) (lf 3326231)) (node (node (lf 119857237680274) (lf 8265096218100487585864) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042054213) (lf 1130522264866586662) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8191246163922941165590) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 125905692565667) (lf 137998775795720) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1103492972534120516) (lf 6375989319) (lf 6375989319)) (node (lf 1958097) (lf 8781623046772594769956) (lf 1958097) (lf 1958097)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 1103496267847827476) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8120967257) (lf 972874282441244680) (lf 8120967257) (lf 8120967257)) (node (lf 140204310257855) (lf 7969903271426765963326) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 138001460477984) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621479630) (lf 891813890684928012) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260711)) (node (node (lf 990878240020267148) (lf 126458065109076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6912860231) (lf 1130517867088445482) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 7969849208440028119066) (lf 15503777959) (lf 15503777959)) (lf 3277151)) (node (node (lf 100067236438178) (lf 138001460477960) (lf 100067236438178) (lf 100067236438178)) (node (lf 53331750363153) (lf 1103500669518282826) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 7453376409769309945894) (lf 2007219) (lf 2007219)) (lf 8043555121041219354652))) (node (node (node (lf 95117487743109) (lf 139652607492186) (lf 95117487743109) (lf 95117487743109)) (node (lf 2523156) (lf 1130500273559961622) (lf 2523156) (lf 2523156)) (node (lf 1794139) (lf 1071964470836232200) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8191264204709729747014) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 9371981917422762115126) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019320927797406) (lf 1130500274499485732) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944727638820388896) (lf 972858889278324756) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359031)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 1130517867491098672) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976907) (lf 118759604551712) (lf 7449976907) (lf 7449976907)) (lf 3457387)) (node (node (lf 26941055131685) (lf 1130484879725854732) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 666609712007053320) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 7305793452179133595690) (lf 8523817079) (lf 8523817079)) (lf 9150485866255372320796))) (node (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 1130534358420930582) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 6493920523659648335884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453)) (node (node (lf 118759605059732) (lf 9150539929242110165056) (lf 118759605059732) (lf 118759605059732)) (node (lf 5033730115) (lf 1103475378334548006) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 6125012669280108625942) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 2886000675) (lf 9371954915616207143002) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 138003206307928) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 828755800930730020) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 103915460010125) (lf 138001058463756) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429731908) (lf 882787994900283400) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 8781541988576371720240) (lf 2039929) (lf 2039929)) (lf 9372062967922403770396)))) (node (node (node (node (lf 1089541) (lf 1572928) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 1103473178103300116) (lf 11879702695) (lf 11879702695)) (node (lf 5973270551) (lf 882796790993436680) (lf 5973270551) (lf 5973270551)) (node (lf 1810621) (lf 1071967774337515594) (lf 1810621) (lf 1810621))) (node (node (lf 114361021636748) (lf 8043645207327418089526) (lf 114361021636748) (lf 114361021636748)) (node (lf 12953559197) (lf 1130525562596212762) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 972854491231813644) (lf 69825498701915) (lf 69825498701915)) (lf 3326235)) (node (node (lf 18143888236557) (lf 8265123239698251857992) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 1130534359494672422) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 855768595756744730) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 16844587016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 1130525565414785092) (lf 14027448519) (lf 14027448519)) (node (lf 1941681) (lf 7305703377987562766374) (lf 1941681) (lf 1941681)) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 1867876) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 1103512760522489876) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 114361557975048) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443547838) (lf 8781623061066245931070) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220629) (lf 8486457137089800208438) (lf 1220629) (lf 1220629)) (node (lf 106115691372719) (lf 134704133701664) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621381278) (lf 7969885229540465754124) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3457325)) (node (node (lf 1302559) (lf 125358956118106) (lf 1302559) (lf 1302559)) (node (lf 126457260597442) (lf 1103512761998884906) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870067985174806694) (lf 7969885237237047148570) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 1035927981531652258) (lf 138001997414408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502259728) (lf 1130534361910591562) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023603) (lf 8781541983078813581350) (lf 2023603) (lf 2023603)) (lf 100066027552796))) (node (node (node (lf 85771571798148) (lf 139653010145376) (lf 85771571798148) (lf 85771571798148)) (node (lf 34638307581975) (lf 1130507970141470742) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905995) (lf 999907975236206600) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 8781587036667273412678) (lf 3547567) (lf 3547567))) (node (node (lf 1252030385236402194) (lf 8265042170506912530496) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 175926223028256) (lf 1130507971080994852) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 7305703368091958116372) (lf 123709890961617) (lf 123709890961617)) (lf 3359035)) (node (node (lf 14966841503) (lf 9371927890719907987540) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039095304) (lf 1130525564072607792) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449894987) (lf 999903577189629984) (lf 7449894987) (lf 7449894987)) (lf 3309935)) (node (node (lf 59926672416805) (lf 1130488178260787212) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 882782497342062600) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 8781541985277836836906) (lf 8523800679) (lf 8523800679)) (lf 125354795368476))) (node (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 1130493676758532122) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 7305577262904345001996) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 1269787) (lf 9371927879724791709760) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 134702523793446) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 855766396733489174) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 15235063971) (lf 9372063002007264231514) (lf 15235063971) (lf 15235063971)) (node (lf 13826089154) (lf 138004682702958) (lf 13826089154) (lf 13826089154)) (node (lf 7449927727) (lf 7969786163542802956324) (lf 7449927727) (lf 7449927727)) (lf 3375485)) (node (node (lf 8707655931444491223180) (lf 1130512367516958732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 882790193923571720) (lf 119311307530389) (lf 119311307530389)) (node (lf 25233924184) (lf 891817192172601406) (lf 25233924184) (lf 25233924184)) (lf 1409068))))) (node (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 1103500665357533196) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 107756703186952) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056411) (lf 891820490707484740) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1130500273828397082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 8781316788803793485836) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 6107127827) (lf 9372062987713613070400) (lf 6107127827) (lf 6107127827)) (node (lf 14161600707) (lf 1103490771497566246) (lf 14161600707) (lf 14161600707)) (node (lf 13134568224772871192612) (lf 972878684648833046) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490121)) (node (node (lf 15235113123) (lf 9372063005305799114848) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1130517868430622782) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 7969849213937586257956) (lf 16040911055) (lf 16040911055)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 126456722931776) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 134702523645972) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315781190) (lf 882798990016725000) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 69826438225983) (lf 7305793463174249873470) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 7822320307239519846454) (lf 1812127763) (lf 1812127763)) (node (lf 4362592303) (lf 137999849668640) (lf 4362592303) (lf 4362592303)) (node (lf 123710025195727) (lf 828755799320117260) (lf 123710025195727) (lf 123710025195727)) (lf 3293473)) (node (node (lf 103914386186389) (lf 9150611991234194735176) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 1130507971483648042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007367) (lf 7305649328194964455450) (lf 15504007367) (lf 15504007367)) (lf 3408215)) (node (node (lf 56628540203047) (lf 134701583253512) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 1103500669249847366) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931)) (lf 123155772080156))) (node (node (node (lf 145140366778372) (lf 125358553464916) (lf 145140366778372) (lf 145140366778372)) (node (lf 11879686289) (lf 1103472078725873686) (lf 11879686289) (lf 11879686289)) (node (lf 14564368585) (lf 972881979022753800) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 8781541999571487998020) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 8412724203990356328502) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200551833775) (lf 134706147213344) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 7305604288900155785236) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1130507971886301232) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892553) (lf 891806189405683744) (lf 1892553) (lf 1892553)) (lf 3457381)) (node (node (lf 352291) (lf 134704670638088) (lf 352291) (lf 352291)) (node (lf 15101206729) (lf 1130534362313244752) (lf 15101206729) (lf 15101206729)) (node (lf 1859763) (lf 7969786166841337839658) (lf 1859763) (lf 1859763)) (lf 8486367050803601473564))) (node (node (node (lf 385041) (lf 100067101294636) (lf 385041) (lf 385041)) (node (lf 101717107957911) (lf 1130514567211335702) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350227) (lf 1071975465952673800) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 8191327260602071187536) (lf 3260681) (lf 3260681))) (node (node (lf 100066162565266) (lf 125357211287616) (lf 100066162565266) (lf 100066162565266)) (node (lf 869299194305118384) (lf 1103496268921569316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709823844560) (lf 7674728321559367811092) (lf 123709823844560) (lf 123709823844560)) (lf 3244351)) (node (node (lf 10625612834976808796176) (lf 9371972926716181774420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027399367) (lf 134703463465030) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545496207402) (lf 936857579513495584) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 3506547)) (node (node (lf 103915728511147) (lf 1103473177566429196) (lf 103915728511147) (lf 103915728511147)) (node (lf 981901281160872082) (lf 101165002031112) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974903) (lf 7969849220534656024624) (lf 974903) (lf 974903)) (lf 8412670146501176623132)))) (node (node (node (node (lf 1204357) (lf 1490998) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 1130534357749841932) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 118753161641992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 1071964475802632260) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 8412724198492798189612) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 1130507970409906202) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 7305604284502109274124) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 86871888846994) (lf 125357748158536) (lf 86871888846994) (lf 86871888846994)) (node (lf 8338874188302428700867) (lf 1103496269055787046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 7305793441184017317910) (lf 15906676901) (lf 15906676901)) (lf 3293515)) (node (node (lf 6778298403) (lf 134700106678280) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 1103512763341062206) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 7969885242734605287460) (lf 140203773452463) (lf 140203773452463)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 116561655005256) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 1130512368053829652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385289) (lf 882802288551657480) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884026638398) (lf 7969885257028256448574) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 16443179040) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 7969786150348663422988) (lf 140202833862815) (lf 140202833862815)) (lf 3309861)) (node (node (lf 103914386137229) (lf 119860995244116) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1130512369530224682) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 855785094605422618) (lf 16040911015) (lf 16040911015)) (lf 3440987)) (node (node (lf 1324114369164197927) (lf 16443179016) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8781650092566125297862) (lf 1130534361642156102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 7305793449980110340134) (lf 2056437) (lf 2056437)) (lf 139648446742556))) (node (node (node (lf 1206980094371930116) (lf 123159932829786) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12282388627) (lf 1103475377260806166) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 936856480001851400) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 8781623064364780814404) (lf 3260675) (lf 3260675))) (node (node (lf 10537312389) (lf 8486529194683838267446) (lf 10537312389) (lf 10537312389)) (node (lf 1144019871287656606) (lf 1103475378200330276) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332287299617) (lf 882786895388737556) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 6375596055) (lf 136354743648356) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1103492971191943216) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711983305) (lf 104465953177632) (lf 16711983305) (lf 16711983305)) (lf 3457383)) (node (node (lf 11544125602) (lf 134706147213320) (lf 11544125602) (lf 11544125602)) (node (lf 1008921229322158224) (lf 1130534362850115672) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 972878685991010346) (lf 2007269) (lf 2007269)) (lf 8043681221830785957916))) (node (node (node (lf 647215) (lf 8412580083304722071596) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 1103503964563554326) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 14564139157) (lf 8265096213702441074752) (lf 14564139157) (lf 14564139157)) (node (lf 106115490054320) (lf 1130525563267301412) (lf 106115490054320) (lf 106115490054320)) (node (lf 6778806339) (lf 8191264177221939052564) (lf 6778806339) (lf 6778806339)) (lf 3440961)) (node (node (lf 1335331) (lf 8412724223781565628506) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 134704134553680) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 999917870841004064) (lf 7315693613) (lf 7315693613)) (lf 3424633)) (node (node (lf 103915460059277) (lf 1103478675124649996) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 693636807732150280) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 7674737344151785357360) (lf 17114783975) (lf 17114783975)) (lf 9371927859933582409756)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 137998641659924) (lf 7449468967) (lf 7449468967)) (node (lf 6376071239) (lf 972867685371379720) (lf 6376071239) (lf 6376071239)) (node (lf 2007229) (lf 999907981276201030) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 9150620983040286703660) (lf 11879456909) (lf 11879456909)) (node (lf 21072691226) (lf 1130517866014703642) (lf 21072691226) (lf 21072691226)) (node (lf 14832803997) (lf 882782497342226444) (lf 14832803997) (lf 14832803997)) (lf 3162395)) (node (node (lf 119857371898002) (lf 8412670170690432434248) (lf 119857371898002) (lf 119857371898002)) (node (lf 11953868501719538221060) (lf 1103503965637296166) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365639) (lf 8781623039076013375510) (lf 61029808365639) (lf 61029808365639)) (lf 3293521)) (node (node (lf 125905692565637) (lf 134700509380616) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1103496271069052996) (lf 7449731143) (lf 7449731143)) (node (lf 1958065) (lf 828755801064947750) (lf 1958065) (lf 1958065)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 1736788) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 1130517865612050452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901705) (lf 104465953177608) (lf 8120901705) (lf 8120901705)) (node (lf 140203773386943) (lf 7969930293024530235454) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (node (lf 8523341871) (lf 134703328296992) (lf 8523341871) (lf 8523341871)) (node (lf 1008928926708908190) (lf 972878683977744396) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309863)) (node (node (lf 990895282651873428) (lf 136353669906516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736546106405347394) (lf 1103500667370799146) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143526599) (lf 8191210137324945391642) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 126455515504802) (lf 134703328296968) (lf 126455515504802) (lf 126455515504802)) (node (lf 12396644407632502259728) (lf 1130522267282505802) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056439) (lf 7674737338654227218470) (lf 2056439) (lf 2056439)) (lf 8486276978811053899804))) (node (node (node (lf 95118293082253) (lf 125359358771296) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669825044) (lf 134702523662358) (lf 20669825044) (lf 20669825044)) (node (lf 52233044189259) (lf 909835981346619400) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326211) (lf 8781560015069509140550) (lf 3326211) (lf 3326211))) (node (node (lf 954848892909928580) (lf 9372062982216054931510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 134702523777060) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 828753600833699860) (lf 123710025212121) (lf 123710025212121)) (lf 3408183)) (node (node (lf 14966579355) (lf 139654620758136) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 1103500667773452336) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976875) (lf 891817184522125344) (lf 7449976875) (lf 7449976875)) (lf 3162479)) (node (node (lf 26941055131661) (lf 1103464381473275916) (lf 26941055131661) (lf 26941055131661)) (node (lf 745555) (lf 693631310173929480) (lf 745555) (lf 745555)) (node (lf 8121147495) (lf 7969876238833885413418) (lf 8121147495) (lf 8121147495)) (lf 116558702215196))) (node (node (node (lf 1695889) (lf 7822320301741961707564) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 134700509429786) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 828743704692031500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)) (node (node (lf 118759605059732) (lf 8412697187890150195264) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570601027) (lf 1130496976098770982) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 828747003898052630) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 11208532131) (lf 9371972930014716657754) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 134705074077790) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7969759141945038684196) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 130303739076749) (lf 1130507969470382092) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 891795194289242120) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 206716307161176) (lf 8191327243009885143088) (lf 206716307161176) (lf 206716307161176)) (lf 100067101294636)))) (node (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 1130494775867523092) (lf 12819243183) (lf 12819243183)) (node (lf 6376022087) (lf 891803990382395400) (lf 6376022087) (lf 6376022087)) (node (lf 1126034063100707004) (lf 972891881070067792) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1204243) (lf 8412580088802280210486) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 1130534358689366042) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 828752500785184780) (lf 8523620447) (lf 8523620447)) (lf 3178785)) (node (node (lf 51129505521691) (lf 9150566955237920948296) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377215173) (lf 1103478677137915946) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 882790193923620890) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424597)) (node (node (lf 125355399856260) (lf 134701180551176) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966989007) (lf 1103512763743715396) (lf 14966989007) (lf 14966989007)) (node (lf 15906513073) (lf 855785095410728998) (lf 15906513073) (lf 15906513073)) (lf 109961632350236))) (node (node (node (lf 882795696851353733) (lf 1884262) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702701) (lf 1130534358286712852) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 118759604551688) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555359906676926) (lf 7453376426261984362564) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1946329107) (lf 9150539923744552026166) (lf 1946329107) (lf 1946329107)) (node (lf 106115691372703) (lf 138002668584992) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915530023070) (lf 8191264172823892541452) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178801)) (node (node (lf 2214846491) (lf 126458467762266) (lf 2214846491) (lf 2214846491)) (node (lf 126457663258823) (lf 1130534359763107882) (lf 126457663258823) (lf 126457663258823)) (node (lf 1892581) (lf 8191264180520473935898) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 1400875) (lf 134703730999304) (lf 1400875) (lf 1400875)) (node (lf 1513262256791027728) (lf 1103500669920936016) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2056419) (lf 8191327237512327004198) (lf 2056419) (lf 2056419)) (lf 8412535038512355262492))) (node (node (node (lf 94567664820356) (lf 126459138850916) (lf 94567664820356) (lf 94567664820356)) (node (lf 1396180759832092710) (lf 1103489670912180246) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 52232909840411) (lf 1071965570347876360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 8191327255104513048646) (lf 3383707) (lf 3383707))) (node (node (lf 10671546515) (lf 9150485886046581620800) (lf 10671546515) (lf 10671546515)) (node (lf 175926222913568) (lf 1103489671851704356) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764496) (lf 882806691967041556) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803)) (node (node (lf 999903581552459926) (lf 8412724220483030745172) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614661) (lf 1130534360165761072) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449894955) (lf 891820483057057824) (lf 7449894955) (lf 7449894955)) (lf 3482023)) (node (node (lf 59926403915789) (lf 134699569905676) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 891789696731021320) (lf 14295916739) (lf 14295916739)) (node (lf 1040503) (lf 8781650071668893925418) (lf 1040503) (lf 1040503)) (lf 126454307012636))) (node (node (node (lf 113261375897744) (lf 119858310889516) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076653869361651925158) (lf 1103473178505953306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 7453151215494289850380) (lf 6510321755) (lf 6510321755)) (lf 3260687)) (node (node (lf 1946378259) (lf 8486511185782886891584) (lf 1946378259) (lf 1946378259)) (node (lf 13624713411) (lf 138001058676774) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520101) (lf 891795194289324054) (lf 59930162520101) (lf 59930162520101)) (lf 3227975)) (node (node (lf 11476983971) (lf 8486529217773582450784) (lf 11476983971) (lf 11476983971)) (node (lf 14631420107) (lf 1130511271360757822) (lf 14631420107) (lf 14631420107)) (node (lf 8523735119) (lf 882806693040783396) (lf 8523735119) (lf 8523735119)) (lf 3391869)) (node (node (lf 8707709976289488486540) (lf 1103492968776024076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785989) (lf 891797393312530440) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130745) (lf 909831590682116158) (lf 16712130745) (lf 16712130745)) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p37740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244038867d0c9a1acc77f8b1d1e4e3cb47a4c2d704b60b3277ecf2f1dfa046401a8f2100b93cee79d86b09dff08a40bb8eff03693d1e0a380dc9dfb2b244e88f2f038e07b459f8f6d04522c740f88b5f040e181477e8f4905993bf679781c703e22d7c0f68b3f02ea081c12d8f471df93dce1198eb303513dc63bc86b09edb3cbc0e381f10c22181416a82d11ed30a241774f2f941e2b240428f69167e3db40ae815902aa2f4c53a8a9f023a3c6c7978f4f1edf07140384f6d838e3d9c10f86051e6a0b427b5c77b0d313da650781c71ece2b240428f2f043e074c303860503ca07445798015003200a47a58a9f023a013433686450d2e3da4168807b02ba05641c18bd314ea2ef4053845f02113da60e38f351ecf18443068f6583fe080c1128f629e43071c308860d0c0a01cc03a82d104863c840ff82031ec705e40e84f21838e01cc302807505a2090c5af82d71e26074c3088099178e2b241778f2f04d22c741048f209ec30e9425f4f5f8ef21bea7aec77b0cf5071e0e38b7c9eb71a7c0b44f4f814e3d3a7acc60505a201fc16b83851eaf059c0388f230d3d3d163038112838f18147a281c716be0b8c1688f5580e6092a7a9c6451e9b198402041c79e622cfc0e381d515e6075c5078035040e3d143038ac91e5e3d3408c805b00e63c4c089825b04d609a454f8a75163a029c7a1c1751e853d360488f2f040e3d340ae815902aa2f4c53a8a9f1e363d4605380711e9f19e433d86450c921a7c34c8169093604227a6c2070c0a0b447a4c2d71e913d2e0aa8f009e8b071c7988b3f0c0a01d4102821f16be07540eb8af3141e00d402d81191e8a0b3416b8ac91e93024479781670d4a194436282389e8b3cc459f81c7043e2d7c0ea8af303ae283c1148b1d02ea081403c825b04d63d1453a4f4783521ac43228661011a3cbc7a1800100813d1601a8199002a3c0454f8147014e3d0e06e8f4183521a443ad86b49e7f03740208f3d8d163cee3bc86608d0b1a843bd86849e6f1e343b04f3585c62df2167c6550d6d071e3038605101620040e3815d09462f4a0e3cf31167e07140e382cf110615ac27686071002181440581a305463cd416682d104b608a410f8b1d16be06a4359864d0cfa3cdc0388f3981222b2279bcf1b06ee18bc2b2878f0ea31e043a84f3596fa0b5c7988b3f038a181c40081a305c62b245af80911e4e0e141bb837f17793cce35b80710caa1a02794c6071e513cc611281cc83473cbc564419b833600440d14f2f827a181c09f8141153e3ca453a4f2d82ea06a2795c4bf17a53bf677e8a749e5302c408b4f2784663c9603886bf1e471de433c4f218c0e025411986bf0c8a19e4038838707123c6278fc139026e00cc02f4f1d8066016a78dc607072a0e4478ccbaf1d6e2ef2167c2cf0c0a0a8c4048e8110153c5e30386051e2b202c25188009e271814788c07300ea0b52784c2290a8705dc0da42cf859e3c242a1860116f93c3e1148f0d82ee06da784cf0910113c2e17782d09e130a8c2a1842b1e0a3c1e302880a9e0b17543158e7f9cfe17da2a1c54b0a851d3617e833c8cb7004c00c81988a87150c2a68bcf0c0a21e444d853f112e17742788f050f22196c3a6851f069e2742782c60511360a8c3154f038c56197e3c5865f0efb1df430545439dfa150a780c607022d150e15185428e970ea425f454394ea2f3c3028e811e0221ec2a1889909e2175c2fc876b0cbe1d2c20e851e9e0310dc5e74e818baa3a0277fc26916f93bf61358b7c859f1814166828f16f90b36167807905993bee302822d0b223be603d82d08db7161431d465d8cba1b6a77bc2970dba197c3b585f89daf3b5c36e41818302060c2e54ef58b9a0a3c3014ef3817a03ca778c5d50c593b3e76786dc9ddf1db4365c7810d953bb63b7865b0dde0b6a775c6450e220ee2774c5e30666109a773c5cd051a180a772c5ed0b9a0a2c3014ee39d3a006a770c179006a067276fc5e10c591bae16e82610dd61b563c686d49dbb059416e4edb81a204da366c6cd05ba196c3774ed98f163b5e3c686c89dab095474fc60b1d3e1b3238fc7710e3d3b4e30285e90c753b4617185a30c321804273472b8f1a1caa767c78d0ed51d9632d86d904c11cbe2d5872f0ee21d92392c78d0e493b2676485ca9d9b1dc43664ecb8492090403f45938b26187a764c015002e13ea763c29d0c3d3b162fb8ec389a21cee3b787710e753b062f082af04bd3afe2178ebd87a60fd275dc00f002e0c9265dccbb03b637b275cc22503953ade1d1830507053ad611a8eb38d621de435f4eb180e601dc25b4eaf87523ab60ad84b69d571814754c29b0c3d3a9e3ad86909d4b149c29885ca9d47056c25a85f101cd3a8630587451d3f1dc43c14e9d82f605f42e54e9b87460ce274cc3a507053a5e1d6807e9d2b0e1c1dd4e938b9a17a43014e918ef21c42747c4d90c3d3a364e0845f13990dee17f837a89730e741af82fd067512d625c807b09690dee1cd837a9d17182c16d877f0f021bb2744c78d0ef93a1e11381cc9d0b17e42828e838eda1d0e3c0874287830f041e4807e9d0317e43158e7f8ed639f63c6878a9cf702e40884e79887e17f22fdc5db0bf539de1ef83e1003539d615282949ce705fc11181bc9ce311fc24d846387ae118a737c435086e2372736c9010866237a1acc33306b1) (ReplayFast.packedGroup 6 0x20242ea8ef7020a3f747924f0b950a158454a47bb8f7608c43088605045a3c547854e8d9d1a266278ac7bb0c0e18140ae8f1516f140361d0807ea017081c1048af6a0132cec7f3c425165d3c5e17c800c9dff0e541c88fe6979718140ac826b05a92df60558f4a8f7708c45be8f57045a0a8c308860f0c0a3bfc803807b02aa05742c887bb026e034407784e10ffe202478b880308762f2a509c52f0b211eee2bb86050f7601cc5098f1d2012402c08e852f154d402e2978a80a01314bc4f44f1d80e63c72509c0612012284c4ea811b13b9284e091811d1425402650b8a7902422782803c605200d1eee3dd8e810f713bfe302828f051a0b325becb7d201208b430290071fba05747988eff1e2e2cea7c6c6051f1a164277fc22d041218140ba8eff070a164428a8eb51f5940265be822d0c0a04f4803c2d505120b42802c38320070e6c2d14f07957605045334b7d9e0e071c10481a51e62181c2df85b71f9215845be4fdb9fb6290409f8a449f9304f4555813f02822a147948a5096fb2df428a86518a7a3adc7e245818ca219fc35a80710b0206c2783cf07038e08240d286070b7e16dc5be853d0afe3adc7928fc9012240062b08aba9fdf057425f464d8c0e2cc475b8b2e8c8b0834038867d0c9a1acc33c86450d7e3fba7ffc225039a07440e9816f1dfd3fbe3028fef1e593ff679681af0a3a2cba7fdcf911e593fe63b486b29fef03745284ff58a8a2df27f9c6a31fdb1da43324f57838e08343da86051fd23fcc7f681591e5209ac54082cd154e0b5c09f80e9143e046c7ab4ff381222a9a7f8c56116193fb63da8a4d1fc2071c7f4820d0c0a2a9c048814100e219e432286bf1fda3fbe12d82cd05ae08e27f6c1411fd23e3a7f5c64d14353fa63038393072e3f9e5868eb716113f8604f80a71fc13f963038605084a12fc58c4fe384a63b5c14b46dd8f1a1b727f0cf4b15013f7e03d82d49fbb0244046899c9f933cc47e44fdb8282051c53c4fd9804201027ebcb0d0a3a2e827eac77b0cdd3c9679282349fa7096c7964fd18c0e2a0454a851d1d6e2a4a744c5ab0c163a243b0465f8cbe18b27e7c65f1de13cde5d28fc717851d062d58f370e813f3601a805a9f9705647e38b3b08be052c32480711f9302344d446498cf619f4324864d0e161acc0d5800b06f13e467c886b29f8f0ea47d34fc5961a27047d6808d1d693f0e09f811d00e2013c7e0c6790ef219b237dc01f0caa01140d586610016191437d83369f7f0e6c7d54fbd87260e5c5d04f758e06196603886590d05195635886b70c8a195433087011ee93eee33e80709f7301c433c867d0c8a193433086ff1eeb3dd40224fb785e601c419b867d1f6b1da437f4fb383da07327d8c6b70e6e1c027d7c16f03a13eb60ba81aa9f57181c1bf4fa98c2218142e185b705060bbc1664fa78c0e181425f4fa5802a07427d1c1a91e5a05bc5908fa1844a07427cfc60707260e5c7c2cb511d6e2d327bfceb71755286e34780dc8f6b071c50d87b5045218443028f7f05de0b34168825b04f204f40ae81551f093e765498eb715293e5e020800101b93e361c28f269eff071c50d87b516853dee1cd807e8f6b3d9c79882290c22183c303860504d20b540da807b027a05740aa801902ee04e41c18f7b1efe2ab454389f115aa2c845ae8b51023a117c0ec87b49eff3dfc2b0820d1576280454a8bbb012204741cc8f509eff184430781390c0e27b45688a8515562cc459d81db023a117c3da4f7b82b23cc47bd8a50943708a450d81771efe071c30886051f1a04f40ae815902aa0bbc166825b1f2d3e6e7c980709f1f3e3c0384f998ed21a3a7cbcf8516853e562128a589f0b083452c8ab11516029c04880dd1f0a3e4e3478f918ed219f27c7c6510cfd3e3611486110c0a3c2a363c6550d8d3e0e7be8a9d029e29027bec147029629c27bac005066d286e11486110c0a286c16882d504d20bba7b6ca85028e2942524c7790d15286e7ba86110c1a08a47b681fb038e01cc09e815d02b205547be82131f062b545248a7d15462bbc04883991ea2046408d805b0066286a7c1c1c704523db47ba8f7d0426057409e8f83155a2d741cc89ad1f17008c0458f8980823e1e0388f239e4619827c1c1c704523db47ba8f7d02ba04f403d81d51efe3e0c30380910ac20dfc55d4f8384263e0c35f86450cf23e165bc839900e13e0e10982349f0308a47bfc26903693df611481b504d22c927bdc0190c0e01ec0ac83831ef315845334f758c2218341148f6d03f63dd27bbc6110c0a01cc7854f75802218342d18efd8132017a5bec605101615e440341c78c2218340e38efd034608a45be81fb1edb05fc0e84b7d83463c845be4f3986be0c9a79ac2d702cd3c8630282e304d20b320d1c1a31e413cbe12d82d71ee53c8677e8af3163a05c47978f21038e181479c8b5f043e07a459f820f1eda3cd416a825b03521acc3b4867d00fe0e140384f35838e3cbc0f48b3f041e18140ae8bd31e3601c433e864d0d663cb412d8f349edb2b2404589d09e6b3cd416646518ca21a4406e4f399dfa2bcc58e8171038e074c308860d046207ec7b68f391dfd3db61128f21070a3c6c03f815d17a53bfe104860500e23c9c33e82d70c9a0b34359825b03513bf679781c703a618140f681f1167e2d7c1038efd027a05745e98ac91e36)) (q (ReplayFast.packedGroup 6 0x1d6c33f80710422084c0db8b910a7610945c04e7981163f7479a8aac8383070485681550382285c08c90cf027a01c446281c321a1285e1088207168d070608c90cf027a070479a8f6f118b42dc85781551e5204f430385c30b6e181433c867d0cfe1de43b4875b0cc21a7c347804301ba028450b90a302d2127c4628281051a25f412a8eef1cf1285e4f08ef7142d3cd6045808f157e3efc85e8aba83830464820813d0096020c86881d30382076403886790ef21a7c79a817720660662868c083219e42bc0aa813d00f60134834866f06861dec33d8071084a08441098b81172214ec19f50cfa08242dc857815702aa04f403980790c0e2e345628b3b0116084486780710cf219f43bc87690cda1a7c347909301ba0b5c16c809f000202845ae81151476092c08c8ef703a6013450550cf82ae181c8658bbb1d6e2eac1c490cd9f7e2f0a865c07b00f218141c7839317562f4c864c53b0b2142de85b815704b6069458c9041167601ec03c8607036a0064848838317a615845dd50b7834a055409e80790c0e42dc83d8b03154e3bfc86290c315ee3fd40e881d3002a045408c90c90ef619bc02689e921022bec16c820b1e4d432633d86a100e20aac0b350c3834a42bc03d80790c0a430c5868561163a1644863c4250a5a2c22862c01f004227a477b8a1ea187069485786071d6e10945844eff8c0e3bfa85bc07b00f2181c30290b721830e441cc83951e36164429d837f174142fe10c8b3ea17b15842cc8ac8a1770b6411c50b7a16e410412d8155027a01ec03c8607036a005400c81150706046455d8b831662022c10880710cf21de434f90b9854a059a85bd04104b642bc03c90b70ac206ec29a8fe6a16f096c8578079037610948488535175d42d61a48336a16714540db50b189960ef2857cf29034a29348208a5100f6181c8488a750ac20dfc533509180f601e43028a12834b055c0aa8f29027a42440d28a4514ba29c40458215212a01c433e87690d66428603c8f2d03523ebc52841a5834a4284856c08b1fba2ab2850d091027a4284855c215000d3cfe03c8f2d03523ebc55540079f2e1cdc35b81a9000e000c79f41a5a122055c09e80792142085485581a51f2e1cdc35b8f2d03523ebc59d4f978cd21a4c7cb50aba1420854848813d00f2022c04189e11dee420450b8aab01423d0a854c3991e3506968488f2902aa170c2db81a5050e181485484a310313e467c881aea153424479481550b8616dc0d282870c0e2042850d0911e5205542e185b7034a0a1c0ab813d0c0e181478a8ab5171a022c02086610cca199c3bc87690eb61a2c35190a301ba231404f849f2141429e303860505522312852cabb1d6e2ae2851c6a50d2204f430380dd013e126c850c115023205a2551caab20de2a8a84cc5971591424e09e860701ba059c04f9092a12342440aa8f29148a297404582152132423c7948a4502aa297416c815714e2425409e909f80e2427633c87790d7e08e284dca6b0b3229d284ccf292132276400f815714e242540aa8a5d042a2914045813d00f201c433c87790d3e19b403986072136045408c8167009a0b5c0e9824aa1373ca452280ab1422048c02750999e52055c538909502aa297410a8a45011604f403886790ef2198477b8fd91421425e84089d8a12b181c1c8839514ce3adc532509182aa01e4303825d1e2a2ad404580410cc2198c3bc877b0cf219bc8488209041e2d1c5938ff5210207440e989f7002a0134849c119022942460aa8ab50116055c5c6813d0c0e10945c08eb717060e44038508f968e097452a4f35827a01cc03c86110c1a08045518f350495423610781750c0a19fc35a8071036214542bd85911e362f4a845c605043e403a7aec00d00e23d743234ad595aa3d8c590508984d640aa837c17920dd421e1498b3e8def1da437b508582f207fa841c21b15ed1c0e3748702a10307a40e64fe99fd2165c58e507f9f8201c283ec03503da05e40cc4e9180e20ef47488678a0f7022c5535079814602845408f29149941de590907585262d1a839d04305bd41c604b824a93eb046408e8fcd13e941be0f281cea0db04640b3506b9fe6059a7c0c1771f0141a6041804d20cf010c832cfed0ce1418e05380dca0c311fc1eb849b08c9417e24d8980a0bb18140aa821f05a1416e78080ab027540ce308860f0c0e003c01c80352065416615482daa0af3ca42e185b701e22df414046df8f021b7a82ac08b0282059c06e90539f321a8a828c2450331413e38c86e90ced41361ce904b85fa0ce2824c7370ce9411e04b81f1049541161b3833e9f9b025c0f88fcca0871dbc37746598cb21c62820c17f0446074281fc4c1096940f60f8805ea07708740da50398bf240de305876d0f021dfa81ac0711e473c8c021503382760452818c28f05d140be10e8542a05b1cec269502b8c0a0b8c16650298baa17e2813c535037540963c7872d8f021cb23b7c7710edd408e3408070a0432a3c7948a5ca03f0a24174501d878e139a80dcf2915151c763c0871ca0330e0c5c1501783a22c9a80ac2e31515404e2ef849f0c5940465c183931721403e0aa82d49feb073c0e6801500f23c02794c1531e513bde3038ef69e2b181c00f802113ee28ac77bc0ab024a04523c5c78d0f163bc23ddc2a30c0e18143dd81c7041a202c4008ff50afe) (q (ReplayFast.packedGroup 6 0x74c73c89d8a137085409e807b00f2181c85086b70d621cdc3bc86810d7e01c41498a5103a2073400c81d3070608cc5338a5507260e1c84d504993c242047f3c29315553f8612e90aa9f53074c0e64f578d6a06ba7a7c217011a427a759c20900f601e430285910a2a06ac35aceb304711a2e0e88aaa838307040d2868b1e7e1ad453c4f3f82ba2ad235ac1c10d6a2b1278ec33b17170d0c02247638f021d8c2d546b58382181c35a8abb08be20e235ac6071d6e109455c468b8d1607040d286b514f12dd60bc82029477013482486b693eb181415488188d6b097410a813d20c61a443ad86b51e7d227626083bc8d8b1a3c831468b83822a9a198c2a5214d0ace3038605113a0ad447e41c183820acc19886c50d16096c8158afe8d171b140e082b30662057458c8eff1fc20694540808b027a01e483190550d161a4408e87790eb627a434f867f210205b40388af70996084c588859916391b16159815d03820cc406c807b00f2181457d8fa91eae1b142c849f185fa102419246c5a18e2c62198c15d066227d44f886a30d4a1da43ad86650d661b14045807b00f201241a18a3b15aa2d741078fad084a145419f8b4c9477022c104823893e304f40458167023205b44fa815d034a01cc51d811d13e2282c5778ad9806a017251dc9f1153927d6198808b034a04f403c8fe90cca1da435186c302da059c4fa8a87041208cc0e981d5039a2a124fac11902ba046c08e89f116ba282c51d82090466074c78e49f18c0e181424d849f10a90cc64f8825b02ba022c0d2813d00f640ac5458b79014e0cc456c802302e23fa433086650ef21da432186a3001a05b417884250836132c5b48b7516e20d9419c4331834a2a2c045813d00f641bc4fa8b251e9e083c03883911f562db2159c1c10116069409e82b3066241ec7f38a8f168e029c83190550d16046408e8779171627dc33080431f9a008c56e4fe7827a0acc198808b2155287e12282ea86630acc0d281c1011601e45408b03014e3f9c82a8a1f13d10ace0d281c1011601e41988a8116063f9c4f482b3143f046408d8a1f1e3a430c862c29315ed430e0e9908103da2bec566820b217b008c11990b7808242be7f686c285673f9c4f481a515020704045813d00f2059c35282b305261d6c57b86c5039a42040e9823315f53f9e0d28a810382022c09e8079023a059c35282930eb62bdc33981cd03a6192e00f804c86630694045813d00f601e4308860f04ba2a3c80b80a71fce046409b8139215e059c01982eb0d461a9484087690eb62c9c32586650cfe083c03890b7008600341a1833105e20ce45c050b780e6008c81e8adc9fcf097485b41c18c0a0b5c0e0825b059a3f9c12e90af216f2e2c0d280d902be181c30290bd096a130485b50bd80e6007400f805d13ed42de0d28a8f011604f402186650ed21a8c8618168a02f01e40b78175202d2e2e06c81a502be181c3028343217a2e1c85b8b7f06aa2e2c26d84b4a16f069406c90b702bd430e039811b023a28ac50d89f6a16f01ec3038605096a136c5c5841d20962e02857c1a50c0a096c166825d01b2057c045813d00f6181c08c90af02d21a8c3b4866521460d0c25a90bd170e136c5c5841d06aa42da85ec34300f60d341a990b79702412c5bf50af834a181412d82cd01b2057c303903ea147022c0245093a07e05a27f3c2d70c0a070412d82cd054a2c0a50dc03300b9070604581a5027a07044f88a8120c61a2c34887790eb6198433f8a1b00e23f9c83ccacd1fd3008c0204fe7811601cc020801d003e27a47e6805b15f607b48054e79803e3f9a50dceff1632057458182d91fd22bea4f8c1a5027a01ec303907b13e22a1c50d8a7d20de165c54f837f1e15286e04581a5027a01ec03c860502e2001c7cb82170e6e2a7c35b907893e304f483d8a1b0116418c34587790cc239e44f8908d803e010283dc08b0412001a73cc13d20c61a443ad86b50d161de4330808b00f601e43028e79000e010410b800300463e6c83cc1ad206714542c84fe7823a01327cdcb3f20de2bca73cc13d20c61a443ad86b50cfe022c03d80790c0a05d41078071036214542c8908d0af60a4c0ae8b9083830704308860f034a04e450dc13d1436418c34587790cc21a443ad86b5011604f403d80790c0a001c0208209041e085c001802315aa06b484085150b222cfa50dc08b034a04f403c80070412083c54390811509231603d8faa8383069408c808b027a01ec3038a81014e418c348868f0eb61da433f869b021207041bf8b0c838304f422f8b1902ba2c0c153837700e1069609e80790c0e170c2db8f2902aa055c0d290af216e0704143907b16062c6455390c521862bdc7fa81d103a6005408a8119118a0b648538afb214642043ad89e90ce60132462d0c520f6059c82a86a520f21d6c50f86731dee01344f441c180f601e43038605219e43048679041216e42bc0aa813d03822c9c555808b1cf201c433e88c50ed2000450d4e79a08201ec03c860504322cfc2c8853b1fcd231685790411556022c0aa8b27219e42dc09e807300f2181c33c867d0ef21da4336869f0d1e0374849809f05ae0b6408a8b210232092c46281d30099070673c90b7215e055409e81c100023c5479ac0dd04223e6a0e0ce79219e42dc8578155027a01e430381c1022a005404f80dd0d22) (ReplayFast.packedGroup 6 0x41040398aab023a286c4f650d5869a010a869c0a901ad43462d08658a19f109453350c9838241040d290c79e162a7a85cc1a503824104542813d02b6294485c90628fdf181c302862708be1fba85fc211217d42ce33e87690dfe0bc400c834921660cda862c25b0369430e46281c1208206941cb8a9f167e071c1498b90a183181c38a87190ed21ba437f8683066e01c417882f904220e0c5984e9189963a4281fd03f077942967908b78a1233c8452c50199fda1c5232cc1c10cb240645a390910f69427630290c8a033069432c8a87038241041498b208cb3070484886589dff3eac5d04659834a070432c87b520822ad4555829314f12b4675b8bba8d8b07048208b2700f6181c0118173001a0bc42b090188cb306940e09041027a01e4308860d0cb223143da85a30cea2b440e981fb02ee3efc0db81b50a6a096c7de80711e4e19f416c8769151e1b1477f4fbd9f7a2ebc1c78bbc9dff2e340ad8a5c95a307048208ad10046010433287690d8608d485d81d5164d2b460e09041034a3bfc56e8a7d05262b4277fc1c100f23bfa80bc67900e13c6e7df8b828cb3070403d80790c0e18148608499034a0704820813d00f223143da815f0cea196277fc177036e3ace29f819a8cb301c433c87790d7e410432c90bb02ee06d41378b62918b42440e04675942e082c593465980e23c9433c87790d7e42ec59381d515b907060d2813d00f219d40e081591e3619645408aa716062c6477f808b118a2bec16c8f2703a6073486248c58b2e231232cc079118a19d480b8659158a022c2cb8b5d05b23acc0b7817503a22cea84dc1d102de428284bca851f3b05d4850468b8c0e0e441ca8f9c8cb33c6c03d80790c0a23142c88515027a181c32c868b212e42841c883952149425e046808f155a166455f468b80f205bc0ba868a9ea73d4c33c46598116405c78d88c5027a165c84b865900e20b6484e509780f601e4302859107220e5484a82d91d6605bc0ba81d10c9942562968b4c8cb323142bb90971e3604f432c9094a133165c5435097a1322ab284ac07b0c0a01e446285910b2e14b42ca8b4d16aa132c1a683bca02f3c6c03d80790c0a23142c885150382056433a813d156a405c5c6808b21423c763038391072a2e0c75b8b809e3723140e081591e3608541048597168d3c6e46281c102b22c0c105859715f523160e08159118a2a8e551821704322c0a551cb1d042a2e42462c8c50382056433a813d00f22a8c5c88bd31e3601c433c87790cc23c7459f81d102f23fa45794f1d834a0a4c54f4aa3918a07040ac8675034a2a8c58c8b8d153a3c747bfc29316753d3e7bf8bba9e3b04f403d80790c0e074400c816f02f20e0c5778bbb00460e4c85080710a2a147433c8bab0ef239e2551c8c50382056409e86110c0e18141cc8aa305d6425478e80710cfa1da437f90971e9e2a9c5818b0d15f6189c84d50b585b223f27a7cf4f0c22056417580790c0e18140b78171202e074456a862715562cc484dc2d908be23f27a7c399027a01c433e87690d6618440ac82eb214206a428e825b216a189c84d8f4f1576117c19850b58a2a01ec03c8b81164e0744855c0190681426e3138f4f05b2426c1984f4f8732181c30288fd1e9e426e22f8b509e3b07040ac8399034a04f478e5095838205645518399034a04f484a8f1d95022a3c53c8a8705b23d3a551c399118a069409e807b0c0e2a8c5408f1d150a3c2c03885611d6e0e0c33e8fd115260bc417f876915221bfc85a4f1d834a04f403d807903a2420400c816f13ba007c03890a10cf2145428e8779152639e63308f1c95470e64462813d00e219e43bc8661212a39e47f48aa29cf30e64462813d00e219f43b486ff212a425c33f875b0e6a19e43bc86610cda07040ac80792156189c84d845f1662073484081d31cf22802855c079164e073484081d31cf227da84dc8c5027a1294265909b214f168459a509b834a01e4308860f0c0e1814840906f02721fbc08e8fe913c9425e03d80790c0e0dd41c1801905e20bfc0e88b2b15ee425c32650958382056403d860706fe425284bc51d2169425614990498ac22e0a462c1c102b2069403c808b011a020c53c8ab520922ab20e0c675038204f403c8a4d14e21ac484a88c514a2074400c909b14ea085c85390a1011a020c84b8a54a14f01ec28a851d0682299284dc1c1034a290433a8a7100f6181c03c88c514a2074400c838314ce117c52690950d6204f430786050b22145484d90a1041229542cc8a4514d6138c265884ea1433ccc0d548c5838219d45389095149a1ac409e807b00f2181410788c514ea164428a81ab0d6e1cdc3408071213702340478a550b3229aa462c1c1118a3de233ac1c102b629340ae8a5d148a170c2db82870cea0cc43588215011604f403d909b0d6e1cdc340807106ee3eac533509b842a0a940d446758382056c52686b1034a29040ae8a5d042a2914045813d00f601e430386050cea06ac28a909b0b22295453a851d14ca3adc533839300e219e43bc866d2141426e3588a45011604f47598a750af63d3a358c07902de05d40e88a508ceb07040ad815d14ba06945208a4d148a022c84d82150d621de435f86750472423a33ac15b03820694520815d14ba1adc39b8675214342841498a50a14306940ad8a41148a022c03c81cd2102)))) (q (q (ReplayFast.packedGroup 6 0x2cc41098b6d2152052c8768071011a16845a850ed9e2e117c5de8a011662084c0a580ff0c0a19f43b4868f0d660a4c5c182d504b63cb48768b0c9403117c87c808d01062d448408a0096db3c5c22f8bbd2152052c5d9808f16da43ec5988293170608a410f90fd961a19145a850fb8c1a086c2d14b6d88be2ecc0478f17177a42a40a580ff0c0a2db473c8b31042601c433e87690d1e1acc87d829317060b5412d90eca1f7084c07f8605161a0a4c5c18fd39fa60b5273cd04103a22c3400c816f02f2085c5728071004619e485087790a2a39e47eb4b6d88be2ecc0478f17177a42a40a580ff0c0a0ebc19790f91662084c038867d0ed21acc1498f3f05aa096c7968b0d04d22db287ccf1708be2ef4854814b208207445868179042e2b947a9c07100463d4a87bc3a71f5543d609f8ac4a1e70e1c17c90f1869a0cda35ac6b51e5943be1718b78a1db09e483190109dd701c47758678a1d741040e88b1902f208547918aeea1cf0d247dc4f4381fe181416a825b16a214bc1038f431619438e308860d039a074403f817921cd437e1c5808f21930d3424d83bc9e2f0414081810721c6432486f822d1e2e2e3286fca7101fe181478b8b8d05aa0b4412d82d720aa2b12864c6072192437a874c1d50f75437e86f845f21c6041c08180ff0c0a40445c1822d05aa0b4412d82d720aa2aea871c107020a438c78b8b8d045a2f2c5bc4f1781fe184430682931676410411381cd21ca074458c8bbb02de05e410a8aef00463c5c5e183a121d13c5e302808f070e428403885150cf616443bd83ab0c8e3c5c5d550e388be437c30390c9170608b45e58b6ca1bf117c08280ff0c22183414990df14c2410411381cd03a205bc0bc90e51742438c1ce90e980fe1664873c0990405439611381d10032181c1d38382a1c718145d08bb3161a0eac047838b042a1644870c5152141437e14981050b2a0e5422f86072192430e5988bb32082089c04790c2a1930e9c1bf50c383a20d345868179042a2b94791c07100463c8a7a4cfed00893c6e29a833e918b42745a68599174919665e9842514e907065c68b8708be3c6a0d2cb3b166a117c7df8b3081ff03fc045808f157e3efc55d81c120822aac4628561159103fe0e081a500f601e430380ff0cb22a4c75b909d219119667a488c501fe19640ae860721a13d4600280429e93231403c807b038203fc32c815d2172056c82090911ea119660e090411e92231403c807b01fe42e40e382130cb23f367908b249e9323140e0865901fe3f347a49041027a01c48618f21038e438486f86071d6e15845b64b8b85e200145c58338a1c303fc5b450df8382435e8208b24a18704f403d80730c0e430c868c29321972e045c88eb72091430e33f875b0e6a2c9c5978aab16762cfc31384a50982132c2648b351672424e1b283ce8d071a0c038501194e2117c5334f4981fe070403d80790c0e3d240ae90b92126430c8658eb7213a0a4c80850cb82ba03fc0e090412165430e8208b2f213a424285cd0b90422084c5c0909d172142e68208b27165e427485f5093827a01c47a48103217219e43bc869f02ba04f430386050526424c55a50b98cfa1da434786790ef21a7c0ae81c120822c9c85c8aaaa1672cbc1498b80a12319341c98b3ea04f42fc86f4f518382410409e80710cfa1da434780ff00f22cbc528906304b6409a7a4c0ff0cb206940e09041027a18145308fcd2122057c85981c7042601c433c867d0ef21da434f868f02063d445388f4915893d4608181c1208203fc53081a52122057c85981c7042619647e6813d0c0e117c8618eb715763d4453350c381fe04f455c8f5114c942ce32c81c1034a057c79080ff00f601e484e8b68a123070407f904114c205641498f3e9f9b01ec03c86071f9a42a45d590cb15a13f3684e859917560e2c5d24f198c0e3c6279fc60717022e3475b845f17052986326845f167503fe0d281c1208204f446290c301fe2a7c54290d7042601c207fc0ff1f9a434486188c5034a0704820813d14c2424403890e11e7d42467e690d10cb2070409e867b0ef61a6408480a721222972530c0ff1f9a434486188c50382410409e8a6100e242cc870c15d21bf2c9c1098b90a167070482081a51e7f057c86f81c694c3434409e86070c0a19e43bc869f14c2424c79f4a618cfa1da434786790ef21a7c7e686590382069409e860502be3c845588a611e93059c7a4906294c33f3486181c100f601e43038a7108be299c1c190b305fe29827e6d0d1118a07048208159164e2e4482481c12082430c09e90d1118a2e44593821300e201ec03c86070d8b0e0c85982ff16fd03fe07f86c502ba3f3286fc21321b93f3636281590cb207047908a59084a2de2362c11921a2430c46286590382410409e8b2717222ad4109811d00e227dc33d8fcd0ef62b7432386c4a1a3430c46281c1208204f485f807121a2435a86eca5121b7109459d50d7a18623140e081a500f601e430390c9070642cc17f8a90a1a343440e09041218604f446290bf00e219fc3ad87350cfa1da434786790ef21a7c86b8293167e2cd455590db21722cec31384cb0949436e86b81c12082430c09e88c5217e01c433e87690d1e19e43bc869f00f6181c55590b91676117c1bf8b30a1af070482090d721b30a4c555811b1445435e14981190382) (q (ReplayFast.packedGroup 6 0x4fc7ed8ab513db09e416a49e98c0e0e0a080c1a50c1a0e7c1d685a301fe181403e89e1034a0ea488a81a5075a0e7c30685a301fe181403e89e1034a0e7c0808b8705a20b8c5b84101870a27840d283ad17220404109810500e219e43bc8711179d04060d283ad073e183408085a28cdf083410b8afa8203278408090411f9a2c9a080c9e1034a0e1403e80ff0c0a0414081866f0202146459382d105c62c92080c9e1034a0eb45c883a5070a27b44f48217020119be00f804f0cde1dec3898bce95733f1c55c4af3873e0ea45d249e195e6022c041808d155a0a4c4f0510f843a01fa4f0caab0a322782502ca050a322cd2886c39f157d442e1a983b6a13b08ac84e51098c0a08ac509510587520eb45d74bb7869e0d345db84db17652bce1498af2a07f0e7c1d68bc6979f181c302903e95e706945e78af2a1bf181c83cc3a506fd2f3e303860501fe3d82579c1a501fe29845e78af3043205240d280ff0c0e181403886790ef21c4483c904121be426e82086070c0a426c881c0ff1f4d426e1cf8b35207f0d3481f507995e608640a481a5219a040484d81a5029241e2877c0ff0c0e18143a58b08a0f3086403880ff0c0e181483c80ff0c0e18140e681d30e9619e43bc86bf043208d45a6509b8432052403880ff0c0e18144f28ae520f301f425f4ae58cf21de433081d102f241e24f2c0ff0c0e181428e84bf00fa426a080c071034a03fc10d906f0a3207340e881d302de04047e386790ef219b488089fc820301c433d877b0c8e19e43bc866d13ca008c5778b0d13d20be408049e58cf61dec32386790ef219b457289e505f2007c080c1010099433610c814900e219f43b486ff01fe181c3028b3115ee433486fc74b165d433607f86070c0a14748798b351f670e7c25f4af3834a298407f8af3179f3f1c7de4af3967e41041518aa3029203fc303860500e219e43bc866115e61d2c5d74af381fe181c3028af3069e0d345e78bc7073e136c25d4af381fe181c3028045003e008c25f8a0f15e601f47d94f9b8cf21de43308fe91f35001e12e8006a14b42045d083870b2a2e92840c38f071216545d94f3f8416085457d4f178c0a089c2968590973b2c24597822703a205bc0d54a618c0e181407f81c083bb165486141c1875a12fa0d2c6071e2e07040ee8eb7175606945308293171a43d4505cbd31416084c1cb817515df14748504a61811e43320d2cf1703822f4c30381dd1d6e2eac1cb8b3b20822c6410b851d034a146c5c6814914c106960e08b3b03ba02340d2821b16b9298653086071d6e3ee45d54a618c0e3adc5d58349069a2e741bd8bc283bb07040ee808d16ba023c2d08bc28a33086c84041dd9e2e07045e98bbb072607745c6851b0a31282e58c90a50f69280607f8605043e43bc168451b81fe181482082251632074416a821702de096c0d486b70e6e1a0487a807083bb3c5c0e08bd303ba410428c41dd9e2e07045e981dd0a33158459d41dd83822c6478b8bd30726052410c807108b611845008b5d04323c940e981cf02de05e48508aef0a3614640ee8e88940319e43bc866d0382086c84081cd1416074c8804101820200320e0cf1701fe2804530910305263cfc045808f038208a488587b49e7f298478b8a0122060a4c5c882132152052c30380710cf21de438890df0f6a3cfc8649119170d437e78b90a914c22804881829321be2e42822c6072089437e07f821d220e052c109810321be2e1c7908b70a1bf087403886790ef21a7c3038eb701fe437c8865045a08a43c2881ca01220a280407f91090116023404791032217441c55f510994c23c5c8858b910426181c5008eb72152052c038867d0ed21acc8849113222e443c88cc39b06fd445e854814b1722084c86fc0710cf21de438890dea2272e445c08b090c8a2d32884cf172152052c530910b1722084c038867d0ed21acc3038a011d6e03fc883911309464422888d0b1154d44260a5821300e2040c8889108a22b2e0416882e316d1444e8878ba4a22319e43bc869f01fe4444886d10d09962ae2884c0ff0c0a2c0c88482d0a2231a0439b875d042643f2887c21301fe18145888b8702ea147416a825b036144363028b8105a20b5c0b58ab8a2170a4c5305107873643ee04d807ea08b0bc41c04a6181fe181487d904520822984593822905aa09e4873c42514a1411678b90fb17222804854814b0c0e441c822807d040a089410d83831e7e2c0c5a382ff0a3a02348738b7ea08b441c8228a00a2130b8c57f50458c0e41125c8c1c71721441e87d860714023adc5939009140244163039104a01340245288bcb164943ee500860721f6441603e837ea2073efc5aa50ff8c1a168a87dca011e2e069487d8b6da08242a40a590bf00e21a0439b875d167e189c2c185150c0e2db40db41a581fe02040468083011e069403f839b16aa420450250fb9e2e181c50090fb208a43fa880c01f00a143fe3138f172152052c1518aa300e21a0439b875d14c22bdc87ec51d0b0543ee3038b3f208b07445b6c0190701280622f8f172152052c5de8a0116da2cc48228b830452087c87690fca08b117c5b6829316612db678b90a902962804102845f04362d440469041177a08945c1862700fa2db487d8515208a3f5a87dc0710d0243e639b875d0b0543b60458aba94033c5c22f8bbd1402) (ReplayFast.packedGroup 6 0x42c252cc6fd043a410407f860514ba0a8c16a8f211f9a096c13c8ae916d229640e34b6da0c6299252ccb25042601c433e87690d1e418c52c4b6987562da2574ca5d0dfa03fc302821d05aa09e416882d705463f3479090410c0e2ba40e38f9514160e945b6821300e219e43bc869f096a13042b0816d15752db637e8f2121ad282e5058b3a95d3297437e8f21075a2de452e86fd01fe181410e82d504f20a8c7e6904121ce3dbc1d38a5d0dfa03fc302821d05aa09e4867867b0ef61c2c0808b6294bb2974574814911f20ea45c04ae994ba1bf482085970c0e2ba4579d0cb164d2ba637e90410b2e409c038867f0eb61cd452e8101222e2ba41498b3b07522cba574d0411573189c252829309962aaa52ec6fd01fe2ba40a4814715722972574c6fd2082165c813810100e22ba433d877b0e162bcc5c683a517062d8e17c837895e71bf48208597204e01c4574829320822cec33c87790e22426a574c5970dfa03fc5748af315732ae45b14af3884a2972574c3b1065e12641d782930dfa08745b64ab984de40ec00a80e691f305240a58b8c856f0ec430784cb09c6181c3028975038a0adc59341a58cfa1da437f90f321e206945c146fd81fe1bf447c8ab90b2e087c0e390a9072e0e4c79b91071f7a3f1c5dd4ab9870a0e247d39120940316645b848f9940223e437e821f01fe181416882e321f62dc247cca01157204fc88688f89573280437e821f01fe181416882e315d22da41ce8b70940303fc5798a01027e2ae447c4a0195e61bf42cb81c7043e03fc30282d105c62bfc10f80ff0c0a0b441718a011f8e2da2500cab101fe181410f82d105ae2e2c500451b8a362cea558c0ff0c0a087c16882e315612e2e10b80710cf21de434f84cb02d92bce37e80ff0c0a087c16882e315d204fc5584ae98b2e1bf40e3821f01fe181416882e315fe03fc30286fd043e0b5412d82170a3a2b467c8807091f3052c87a47ef841e3cb237ec6fd0fde16845c347ef81fe181c30287ef070a12fc47c49fd8c0e0e141bf8fbc91f30e14303859721522f4c1cb839315a244a23f7c7ef0dfa440c08086070b7e16dc302807d073e0ea41d683a5207e2bcc5888bb30a7a14744bd85610552433447c824503991fbe37e80ff15d21fbc588809b00fe0a4c84147ef82921bf45748597154601c45c589fd0526181c75b832f029203fc85387ef0c9a086c73c50a797862cec7d7c09b179d1fbe07f87ef00fe086c85347ef81fa1844307809b012e281455f8139023a1fba5c5c10101fe181c2df85b70c0a14f489491170a3a25ec1498627224a2cea574c1490dfa165c55180710cf21de43308b8b223e0e741498b3520de3fa45744b8b8202181c2df85b70c0a0cbc29e8b8b16322c4458e8b158c4e25ec20b8333162a0dc44904b8b829201c433e87690d6601f408086070c0a27f428e897b05260ad43138b3b1f5e06c24fec149222e01c237ecb8b0dfa0e1488146fd93fa2c0c5c580ff0c0e181437e84be9f731c441de46fd82020ea41d683a517022e445c1851d05f21bf48794f9b8ef61c2a4fec9fd07120e341c385971e3127f65c580ff0c0e18144fe84be979f086c03f49fd82922e2c1d483ad154601c433c87790e2227f45e78b0893fb0524038867b0ef61c2c33c87790cda0e941d4807d02023e6c1a6910517420de42b0800513f93e6e0a480710cf61dec38586790ef219841d683a9074a04047cd8ba11ea20de27cdc293029201c47cd851d1f712e2e080860722224454890911d171a2e040a58eb71706165c55180710cf219ec3bc877b0cc21c2c5c58378a243181c1c583871e9d447688a911101fe165c55191290c0e3adc0a48071224244ac149867b0ef61c2c080911d1f3544ae1a182f10671448689082930cf61dec385810101fe44941bc864ca2530a4c597912584364492893c0710cf21de4330804500064282892c1cd2237091c03f5115a2220404303807d070a446c5c68b8102963adc1d58b8315462e4403886790cf61de43bd866d0e160de400291150ac22c9a88ac519039a44544fb5123807a0c9a88dc38522220404303814922362a8c038867b0ef61c2c88f8eb7222e448c88ec6070c0a44741bc8bbaa2474444080911b070a05245518071222e447c33f875b0e6a449489183430d021cdc3ae867d0ed21acc178800b067a14540d882b50b0544960a4838516322c7431384a509962a9a891c6790ef21c441c283b8a24319e43bc86611ea1447e08086070c0a2eac5d7911d8c4e215288dc149070a01f41d383ab17422c2410a80710cf219ec3bc877b0cda1c2c1bc8005052627f65978519039a27f488ac1d300a1444608086070b7e16dc302832f07120d342cb8aa30a7a44445c68b031722052c88a51118b2e2a8c1c4814900e2165c33e87690dfe19e43bc87110cc2445c1a683891ea243c428e91111631445e1498f9aa22b1474038897b0cf21de4388849f07791bf637e90d98ef61c2c1bc49e1802e0e020eec5c30b6e077407380ed04fd07760a4807d002a027c05481d121b204220d2c14905f20a4c0ee410181fe06944f081010102022c046808f156a2ab410f8abf22270e7c03f50959722401e302822d01fe0b44308900705dd3d5e07f8605045a0b4416a859105ae096c28a852d212a3d5c5844101834a181c30280ff020212fa7e6c0fd0c0a))) (q (ReplayFast.packedGroup 6 0x23e42db85bf065e14f44fb8aa300e219f43b486b30cf21de435f866f14b23c9411c81d30662073c12d816f0351296619786070c0a2cfc7fe851d056a25ea362c1d10d8a07324fbc149027e2ad247cc8f90b2a06941498b8691f3165433781a516222cd45c38215044e07440e681490d8b05bc0e986c48cdf069415b810101fe2d5433788f916be27dc5a688c5073a283c2b08b20941f089487149f78f6a2bec5af86070b7e16dc197851d0a7a2142337c1a5056e2d545a3814911f22d7c10c80710d021cdc3ae866f169a0e745a38b5f0432440c5ae89218c4e160c1b38515067d19be15b88f9034a040449090410cde2c82490cb5512420e7c88148f9856e06942ca8b54834b06941c4838d070e44845308f18918b181c7c241a587620adc30681a50b451a66038867b0ef61a64080801d0002000c00f81090d8a283c08c81d300c51b16038867d0ed21acc0808f270352096c19841a5834a03fc30286c5045a0b54462910904d22da2462c2b7118a23e47ab900b04123c5c58448f981fe181411682d504b60eb41d58b09175608240a58fff00e23fec59748c5969a0eac78b909d1eae2b3459046c5834a1b148209109075642ca362c1a514b203fc303860511f21b140d28a5911f218144628b8116063c5c1048b2702ea43842c880751e4a074c0eb81d513ee2b7401a805e918b0a4c0d28a59041601c433e87690d6623e452e8b2f118a14b41a1835306760bf45954a5d8c0a089c78b85910a2a2e7247cc10100fa0eb41d588f916122e0410a80710cf219f43bc87690d7e1acc792823903a60cc40e6825b1e5a2cba52cc2b7169a0eac78b9076834b0ec415b860d034a168a490c32f0b6e16fc29e86070c0a2d1c57d8b5f16ba0776313851d12f506960ee834d0202181c3028577034a0a8c11685910a8e15144908e81123d06960ee910901fe181c30286c5069a0adc0d28a17144b01c433c87790cc20122337c2b720e9069615b866f034a3cfc1048b02834b19bc0ee834d0c0a01c446290e5044e40cc0d248c580e219f43b486b30cf21de435f866115ee2c9c022800303520a9411c466f856e2d1c59090e514b107761d882b70c1a168c0ee807d01fe18141d6866f11f227b47be466f874e0eb40ee904100fa0adc07f86050cde0b4416a82d704d209e486e88c5040e1bf2462c2b70dfa2de451290ce8dfb2d742128a548cdf0d3415b86fd074e077482082b702022c9c5908b31041628020eec3b1056e18340ee85a283472a8c33781a283bb01f415b80ff0c0a0eb40ee806b029623e458c8b5d05a20b5416b825b04761ad459d423b80fa07440e6816f03a63dca0eec3ad00fa0adc07f860503ba0b5412d823b16322d7410480711ff6297211dc2b7047606fc4628ad5a0162b361078afa918b08ec07f860500fa077416a825b05a20b5c1d382b700e219f43b486b3118a28947968b0c944b01c433e87690dfe43cc28a81c31f19231603e8b43084a2f2c52a423b80fa03fc30281dd05a20b5c1d3834d056e23140e881cd02de05e40e98a5d144a08245668023008a19943b486c30475289603e82b716a22b5417c8023008a19843bc8643001a109420b80a314aa2d640758a2494bb01f407f860505a20b5c46281cd03a601c433e87690d663c9c07f860500fa0b5412d8fa315f523165908af70412427a0eec3ad00fa0d340ee8b8d21d63dfa0eec3a700fa0d3415b88c503ba07440bc8a5916062d1c56e82091e4529661d882b702023cfc8618a0180e20be452e48c5869a0adc37eca171dd5077615b810101fe2c84593820b00e219ec3bd8425082e1a6452881dd16710ade07f82310dfa410410e82b7070a28045b688c51e6e2e441c990fb14b13cde85480ff1efe3bfe7e389fc96db28041c2821d065e0e3c52c91070b323ef252ccfab176528061c28389071a0e1c78c909d1dfd0ade37e821d01fe296415b86fd043a410411880ff0c0a28047b782d504b609e45b688c5038e3cdc10980710cfa1da434790fb1f213cde07f8f3696db2ba45b8821300e219f43b4868f1f220e745b64f91a0c629aa7b7ca01056e1bf410e904101fe3c847b782931e6d3dbe87d8b869e6f43ec59a4f2195d20a4c73ccb87073a2e025b8ca0b178e0e745d74ae9966a0e745974a0b87420eac5d24a01856e1bf482080ff0c0e18145748f2116e228040e38f37084a12fc5054b7195d21bf407f8605043a0b5413c82b7208239e40e38f37084a282c1cf83a516e22cd279bcae90dfa03fc302821d05aa09e415b904114d629448838f789cf30e845798b8b884a29aa574c2b70dfa087482080ff0b2e2ba25b8c56117652bce1d683a117852ba68138ae9164e2e1c5c8910720912ba603882930cf61dec38582b70dfa0874820810101fe2cd48838ab996c62cc252ed0d90cf50ade37e821d01fe0adc52cc1491f991b1625f88f8856f0adc37e80ff0c0a08741688a591d950ade52c86fd01fe0adc3628ab9171a3f1c5c046c594b21bf410e82b7217201c482086070b2e297457942b794b20adc3624ab9a08203fc3038605097e3dfa362c6fd2082440c7bf8b8c856f296437e821d2082181c15b902700e229745938b910ac21b145c14a5d8cfe1d6c39a86fd2082040455c9116856f0d3437e90410202297455a8499056e3a4252ec6fd043a296430285910a2a41041a68fe72182) (q (ReplayFast.packedGroup 6 0x1da43478a05084a3de2490c08f065e3ef40808a9f15022a5428e81a490a3184430786071241129608090c6883f03fc303807d083e1294820885116e22ba42b08a1317420e745d9485180fa165c82088511e5203fc2c0832f14b2441c52ecb8b178529662d083ae941f294482a8aaa90a3040407f8a97153e441c78544a58202107c2c0833100fa165c07f8607154612945b888511e52045c00a809f03a22ba42b08a0f14273adc8838ba4941f1cd44fb839d1741214654b839d1525160603e810101fe181c1cf903f074a2a5c5d981170ac200540e88b34894b107c03e810101fe12948838a9717863ca45c544a582020cc42cb8aa300fa03fc30385c30b6e16047948117050e005404f81d10e6a022c21190011591108e2db85bf065e14f459d84a5084516061c2807d02022a7c5408f0b0a3207444ee816f01062bba20fc38500fa165c08080ff0c0e023c20f88510662283c82090bf0b023ca408b8015013e06dc5098eb714ca01c481d867d04b63faa509c3b10a6a0eba507c101083e214419885971546283a428c07d01fe44147e383a510a215845d04a0f811e0e1403e80ff0c0e16047948117002a027c0e887351d6e2c245328a0b84ba3e3a39ac3850e6a01c433e87690d1e28142b08b0d0c92299a502ca750c922c7239ac38515ee294412e80711f263fda2c0c08f070a01f4080860715262a7c75b8f0b20de14640e68a7d13ba074c03880231f82014220fc07d0b2e03fc303841f1e52045c00a80ab03a242fc26181b70a2a16041d286fb069a023c1c281a51466008481a45818b2e160420f44c380fa181c07f8117002a074404f8f290b8616dc1438581074a130c37dc14d14ea299c34cc56114a1130e85f808f070a130c25280710cfa1da434786990a3a29d4324c25d01b9130e19785b70b7e14f4047838500fa18140d28bbd161a19242618a668b030cbc30380ff022e005c1d88381075d157e0808331065e16dc2df853d217e18145e98b3b163229c428e84c382ea09742c088d4894b2cfc28e8af68847181459f8af714a2189c12e88d4883f023c1c28101153e086437d9041150a3c2c2af8557074a0cc454e80710c4e19e433f87790eb61c4439a90c9094a130c211841f1d111bee0808a9f04320d3404783851502147437d8f0b074a27f237dc1010a321bec4ee49fd82022a7c540851d065e086404783b1070a0cc41d780710cfa1da437f904492433d1408b80ab124201fa4fbc08b011e2afa490c097027521567af86608a37040407f8607151e146c5934851820203fc3038a930a362cba324c10101fe181c54a8b310a373e9408b4331829a05445388f2915390ade1a68eea834b3dd487941018202022c0468aad034a04040458ab0834b0404046808b155a04040468083011e16845aa8b8705262812080c10101fe0adc28d838500de0cc442881c70f6a1a040d28397141e19248484851856e401c198c51b070a03fc303860506623c74337c4bf17190cc6149866e85670cc4159466f8a360adc08080ff0cde42a434086c5072e0e4c77f870b8c0e3d3a362c6110c0e2e441758ac905b220820d2c51b034a181c5e3839313fa3adc5d946819f3e2d7a337c51b0ca219bc326839114c22cea337c3952102437c59d4651870a439478b90a48a370adc080866f0d021c2c0e387b50346146c324c6070b7e16dc30288550af2070c2b0865110a1146e15b86810e161ed40d181c70cde069408080fd01fe181c2df85b70c0a1b1428d8a0f15ee21542bc88510a7a0cbc3268fcb1eda1924038451b834a19bc34086c5056e1c2c3da81a3038e0e7c49080710296146a490c0ff0c0a1a0403e82d504b60b4416b81a50cde1b141ce839f056e1c2c3da81a3201208ec52e46c5966a0894362470b8d02069407f8605045a0b543858595162209e48848a6b14161094579470b8cde1c2c10380ff0c0a1a0435ac22d05aa096c16882d70d691c2e340822d0cde06942ca86c581fe181416a825b05a20b5c59a90411e62074458881d302de08247b946818d021b140d286070e162e1c5c8856122322e0a385c2930d0306943409041166a2c943858f21165e23e61b38f1a8e171c2c3409041164e0adc08080ff0c2223e419882eb056523e682086070c0a09bc25f90dc8e171a0482081a5166a27dc33782b70cea01c433d877b0e1604041cd8ab88d8b06943408605045623e414986c5170d23e611590410c0a2cd4362c3a114251a0630388f914b2434434046999fe22c72340ca59034a27dc47c8aa300e219e43bc86610cde1a045c38b811cf22c0c593869909722dfc0128b2a8d33145456e468194b206944fb88f9154601c434087370eba1a6458e8b0921de2c441ce892116311a6652c89f711f22a8c33781010c0e181458a86c515ca01f428a86990af2215234cc66f00e219e43bc8661175e1a64595c04506860cfa58aca5911f219bc15b81010c22181c3028b3f0c9a0dd48668f7f0c4e0bac85a8aaa95cb01c433c87790d7e2b44850825b02de0cc40e781d304651b16362866e94b327dc47c8aa300e219f43b486b314b20a4c5818b910a3a3eb252cc8f9154627dc3378a5916062c9c5c8851d15bb42840b781cf159b074c7924a5982020adc47c90ff0b6e16fc197853d13ee2a8c03886070c0a296458e8af714ba440c58a8b1894bb01f45724a598202) (ReplayFast.packedGroup 6 0x3fc306855f1526045c00b90048abf181c07f86810abe278408b455f820203fc30386051482157c21284bf15391a060808f29150e2a7c046839700e219e43bc86610abe27a417f8a91004a0d24021455f8c1a400a261c607056e040407f860509860cc67b083308987107c79f8607056e3adc1ba8101098623145498b09011a3ca443444c3883e0adc79f84230c0e03fc2af8f29022e005c1c184c307360e9452e455f9e7e108c1ba8101153e2a1c5408fd1072e02342af89e905fe2a441a491268abf04041cd83a513fa2a5a211c6071d6e040407f83a713d2005c17f8f0115222a1c54980250692023402286610ef219e403883890b2a2a5a15bc2b70abe41042528f290df60adc2af9041094a181c07f81170156027c00b8015083e42b479490bf084618143408ba114ce28cc010868b00e20e1485484bf17751a2e33c867d0ef21da4330868f008603741a1825b0d151a0615b855f2082129430380ff022e02ac04f8017002a107c8568f29217e108c302868100e20e141c883931e551a0682086790cfa1de43b486610d1e1a042b08b2f14463fdc010825b00860d0c345c1b500fa0ce2340c6790ef2198451f8baf0042010c1a186598a6a0cf22afc423056e107c08080ff0c0e1814551855f1e5219640a683310e96299232cc41f056e108c551855f215a3ca451b82b71546107c211855f1e5242b430380ff022e005404f868b0cb21a44340839306ee1b12348cff50c0e03fc08b809f215a3ca4038867d0ed21a3c5668a550c922bea32cc691220628122afc10101fe2a7c2528a87152a2a4c1c9855f1f8e0cc22afc08d00e219e43bc86610d7e02342af8015039e16060e982348abf04047f4804114fa0074012817900360bf45484423856e107c2119041094a3ca4856851b0df6129430380ff022e02ac85f832f1f7a181432c855f1466008403886790ef21984021834d176e160425d455f8c0e03fc30284bf217e01c433c87790d3e198430380ff022e02ac7a28119073e157c2b08ac905b2059a32cc4a51e52298433d90db0ac2196233dc69914e9146e5a88b210ac22d7a211c2b7083e0404551851b08460cc450884c30b01108e20f82b71546146c30380ff022e027c00a8f29215a181434584bf056e2a8c20f851b1e5242b430380ff022e005404f868b142e0adc20f8aa30a363ca42e185b7050e42b41978fbd08461bf45668ff48847146c79490ad0c0e03fc08b8015013e1a2c1978fbd0cf6108c50281751fae4282345c07d03a21cd228dc32f0b6e16fc29e8fbd02022a7c2528a810a36050c53c451b8a3a0404543808d0c0a279454e845d8c4e219215bc2b722120adc50882b701fe181c30284bf083e0adc28d845d01fe181c08b80170d162c2435bc52d06811a2e20f82b70a36117479480ff215a181c08b8a59044e005c79f868b10d20d0451781750a2a43847d683910d6e29c439b825d1f2d296679f86050b2214b45848a1110d3001c532468b800e294222ecf3f01fe181c30284bf02022a4c78b8a85150e02341988a9d0d16070c792445788ba115c744451b856e442415b851b1e52284420f90ad1e7e21a4113867b146f2c34517c00714cd284608080ff0c0e181425f83308cf70be41c78f3f01fe3ca403886790cf619f43bc877b0ed2198432386b31426284450bcfe51499284630380ff022e02ac04f8f2902ea00340108a1104ba3cb2509c60701fe045c0558fd9144521a630380ff022e005479486050b2201fc0e885150102165425f8f3f02020cc4530838f034a2cd47ce8b108a370adc0808a95083e040454380ff0c0e181425f8101071e082c046833100e219e43bc87110b2a2a5c1a683b8856f107c08080ff0c0e01f41c283a1075a0eac4fb83310a36045c00a80ab03a219d415b8a2f00e219e43bc86611fb10ade20f807d0c0e03fc28d8117002a0adc37fc52f036d19d650b86751641157e4fb8a23166a008486a42b78c0e03fc20f851b022e02ac08083ad06620e844fb83851e7e01c433c87790cc20adc4fb8fd9146d0ade1c2841f1e7e04041d68331074227dc15b451b82020eb419883a113ee0eac1c28a87152e2a74549820b069a01c433c87790e220ef42638425153629040768a8a883f040407f86070b2e107c54790211722045c78a80170a36084c2b08b831d6e0e0c5c0838507360e944fb8b87171a0d340a790348a37107c28d821b164d107e2cb80ff0c0e107c2af9041043a21441bf84a48abf107c08080ff0c0e157c37f8eb707062a4c385c017022d1bfe2af85971546107c07f86070b8616dc30286ff1e52214414384bf04363ca4080860506622814348864d0e162c34533862704ba070c11f88688d23181c07f8117013e3ca41c9856115ee294412e80dd0d221d6c33f807101162aaa502c1010662181c07f8117013e3ca45e98a0521521a443ad867f142601c237fc0ff224a12922afc41f01fe181c30284bf0b2e2a8c20f810101fe181c198855f06ea0e0c00b82f105fe3c045488a9f1fa20d241cb83370dfe1da433e807112433efc4fb455f8b6e165c20f80ff0b86157c4908f2910a20a1c10d842314b21584530d0cf1775296679486589427022c5644921820203fc54b8faf0949157e2cb832f1f7a04041988aa3083e03fc30385c30b6e023c4908f29022e2144143809f0436108c2af80710cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x26844c6808500520ada0e3c1c708c119be0bb822b0dfd077600c832a838f03fc4da81dd038d19160bb819e8aff038405d455580e601dc25f41dda082077228dc0ff13a215844d441c7838e118607f8998838f071c198445b844e1642211c079097d071e32281c71e7e052430885c30b6e1814175868100f2108c5868b51177a2aec16c80910d222eec0ad828714ce097445282930afe2cc47d48f2688471a0403c8611038e0bac32285c30b6e19bc0ad82870a36073422d8aa71592291412e842288b7074c2e185b7050e0acc79f814908b60b6404883771e4d116e2e185b7050e2bec5af908f084727d4159845b08c21814211451b8b8616dc143861105d6146c7f382b308b6118430282d90cf6421c2b0855d0aaa2bdc12e88a50bbe3a22337c1c701fe19bc4d6469195762ef40a486070c0a42a4313807111fa19e408187790d171a7c0b34681838e191431286810cdd108e2ae855508462292340c6070c0a12fc30686508cdf18440e382eb0c8a03fc303860513a2267474689cd05b2189c47e4651873e168a322c1c703ba089c0e681d30ca23cfc0a4862501fe26747ee82d91e4d189607f89ac8c4703fc4e0455f8cfe01c20e3c1c700f204f42af8a8f152a2a0410a8623218e2a7c8378519039a0e4c53e89dd03a600a415b808514f1188e11890988abf03fc4da80ff1382165c55181dd20de146407f89d1133a26844c68393005202147e144c3889a139a198c0ff1369077607f82931351071e07f899901fe26d42cb81c7043607340e9851920de05240ee84a501fe0cc44e044a58136115e1ce807e866303fc4e88393066107760e3821b20de14640e681d30b2e05240ee44238c463a220eecfbd0662077420fc09b222507762db85bf0a7a03fc3038605134a27444de8e8d03ba2732198c0ff134a27144d0898d042a00a404482b7a0fe014211dc62508ad071e0808597218e03fc14989b4820326a407fc60501fe0adc20f810104520b4416a82d704b609e40e3823b1fb6130c1d288508477071c080855f056d071e15b810101fe181411482d504d20b4430882ef04760adc08080ff0c0a08a416a827904b60b4416b904110a219bc26183ad038d08ee15b810101fe181411482d504f2410420f8f830d021292080c2b701fe181c30284230202045c00b838300fa0e9416882d505ae096c261410188460cc420f806500d60adc08080ff0c0e18145408a870c8a2a1411282d105aa074416b825b003208ec1c14645866204045438a810c0e108c75b8a9306ea107c036806500d60adc32281c71fa23eb432a8fbf069a2a5a322c41f00ca01ac15b80ff0c0a1ad2211c2b701fe181c2118117002a3e842118f29056e191433781c68d131d6c344466f883e3f242b08f068c8b0adc07f86070c0a08b416882d505ae096c0e084c38c0e03fc08b809f1e8a0464794841f098641540a78ac4898729140a28a7088470cc420f806500d60adc08080ff0c0a2a0454384231e6208940e881d305a20b540b78f2e8847040420f806500d60adc07f8605094a1ad4542441f856e107c49084230986157e87b87b489870adc20f8921084603fc302822905aa09e412d82d105ae4104303855f1e8a045c26188510232027c1d38a0f0426071a2afc0ff083e0adc490866f0847107c07f86070662108c08b8017070601f41c283a70346157a211c41f0662181c75b82b702022a045498a870412108c0e383970a3a3ffc84b441f856e03fc3038605083e410411482d105aa0b5c12d82790d1627dc87686451e8a045c8568119013e16645078561038d1a2e15b841f01fe181411482d504d24104345869101fe0adc302905705a91a4608081c515091a2e15b841f01fe181411482d504d20b44308868b05de130e30380ff022e027c00a8f4502320adc302822905aa09e44288077070a3d6403884c314891a2e15b841f01fe19be302822905aa09a40808a8a883f0adc2e185b7083e191479490ad0c9b417484582e305051916045810114f1107e15b80ff0c0e170c2db8605083e081416882d505ae096c3228f291e8a045c1418119002a027c17181d115aa283a322c2b701fe181410282d102022a041049015150d107e15b80ff0c0e107c08b80151f42191419882b70cde071c28d8397072615ec32681c31f8919be32283850c0e107c07f8117013e3d1408c82b71e520cc4302822d0b220b4416a82d704b6283c7ab838f1e86299a322c331056e107c2af8225045a146c0e380710cf21de43308a130ac21914586455f8c0e03fc08b809f1e8a046479482b70c0a0b4416a82d704b601c433c867d0ef21da434f868f02ce0374522441f86620adc1518101150e2a54540841f0726425220fc101056e03fc30280711ffe19f42528a850ed208b43598fd286630adc08080ff0b8616dc302821f05a20b54171901b05050ade08080ff0c0e0adc5478117002e0cc41c08b828663040415b9021151e181c07f8117013e005420f90ad06622c0c8208b270cea15845c8822b0abe19bc0a78b8d0d030eb4884466f898601c22afc385071e42745c044c38cfa1da434790c501b90cc608082b720420cc40a08ab48663107c15b8b4702022a3c30380ff022e02ac51590ad1fb219843bc8679041218140388385072219ba15bc41f020203fc3038605056e130c820867521ee0cc43038eb70202) (ReplayFast.packedGroup 6 0x2d0e3708ecd04a92cee2188b3b07ed2cfe38e849f0e731ce42684b3b8e422ce63ba85f6966b1c7c1fb4b318baa17da597c22505a12cae27b84f500352c9e1ee8472964b08fc88d4b218b16162403f83cd09c52c762c5807e9633410c16e4b1581a2103a588c43115e52c363a78760961303bc09b4b038efa1b7414c4afb848a168a57bc17903952bce81b85f695df1dbc2fb4ae9873e0f3403f4ae5844a403a56ec3930e7d2b560078198959b0bf41b08338959300dc02e4ac58072067a55fc027010a013437d8a490cd90136091804c9577173c0cf4051810e014255cc08700560ada55ac49502752ac60128349155b0cdc42a804295572aac6f883551bd12aae1a4834f1bd92a9e0a980b1021d2a8e22684e49477013451d8168953f0b640a1867e8c9305343244a9d8112014601580509537043c08980b908e52a5e01b805e952b008c0224a9388aa12da548c39f097914e629c838b072a394229cce650712395229bc5370a72172a547c4970c3d2a2e2f8863886130c2418385ca8d5f1abc329467b84ba3d0433d4a8786060c92542c5890c712a060b88fe914fb3cec0d44a79871a0e2470e8e110a5a0d8c19d4a7587161cfa538c15900fd0b96172861e94d7007c1a98a5894cf0d5c532c04314c319ac37483bc94bb29247ad4a599422010a2cfc59f0c3d295603e83ce94a305741654a4d812e00d481e4a45843e057420f4a2f82ba28ba520c0a901cd1a3e0ac868e947f05a40278a3b9faa1a8251bc27b04ea172a519c3a9068128be1168e9694570ea419f4a239fe605a250bc2fd14270ea419c4a118cc63f540274a0f8dd20efa502ced7052927c601d89f093fb0d9c19c49f7873a0ce24fac4cf02d127961b1833893c30e741e749dd8b36187a4ecc12f0c3d07d60fb81f50c3d274604c813100b927362a5819a939318dc2c849c585fa0c924e0c019064d26f62e6861e93731cfc7ad49b587e6031a4d8c63705a926b606389a98d12193a4d2c6370599268617e8340933b14541a041a19d3a06820fec6570d9107e60fe861b03f1266639485aa932b00d44c8c09900b9263609f811b004219fa490c2fd06511e3601980628f13182c37882dc86070c0c18085ca8f0f01043c2cf3d11f91e0e01a81f700bd0a161c683b884fb09f42de82848f033ec419b41a5871e06923bdc1411f151de6047910a8ee30e2c8584769841642ea3b3ce6f1cd91bee0a086fa8ebf050483d475d871243c207fc0ff1d191d6e01c81988eaf01d47bb46d98ee21b623a2c7710e891d563c087668d771e0435d46878ed21a1a39fc779202d190e3bc86428e131de43ab46f38ef21c22378c6f30de11b9637986e48da71bcc369473d8e7e1cf2398c73f0e611ca639f87288e431cfc39047078e7e1c1a3a7c75f0ea91d1e3af874e8e0b1d7c38247198ebe1d1a32bc78d0cad1ba637487188df31ba437c47378e6e1d72357c7370d5d1a963ad86a48c8f1dec32346f58ef61bd2305c7890c151dfe3c3860a8ecf1dfc30547618f0a182a399c7830c1516ae3b385aa8caf1d842d5448b8e66122a006c6570019194e329800c8c9f193c00646478c8e0032321c643001919fe045867e91fb029c7a348f9892e3b6a462c39d11f11b6e30286da8c831814320463f8c0a18fa31dc6050c7518e630286388c7b181431e440f8ba2103a23ac60708e911de303847688f3181c23c44738c0e11ca289c5cf0a2510562e8841488231744208440d8ba21032209c5d10825180e2e6860288f7181c23d42b386ea0aca452c3051d3521ce07f89d090db03fc4e6486981fe2722428c0ff13891ed607f89bc8e9703fc4dc473581fe269237ec0ff13411af607f899c8d6b03fc4ca46b181fe264234bc0ff13191a3e116900c8d0313d4187467fa0d601020f1c1e30d9e1d7c35e46658cca1da436190ba826b0a6c0fd4133826a1874099467d8416024416c82328cf7052412e90628ceb1c441dd464d9f321b9a28cc61d05cd0ace03885c30b6e0acc794864c856701c4159902b0d310ace34c825b056601c410f860505c60b440ae90891fb619d483785191e62074c07f8999133a3a344d0898d014e00a408e8085009a042433686798ef21a5a33ac0ff0d690ace038821f0c0a0b8c168815d00f642247ed8a4d148a1ac45388391056601c4844821f0c0a0b8c168815d1482404452286110c1e181c28c813913b204743ec42b38c0a294433d820f0b321644535851501263ccc0d8423b8412021c79681d71475071e04381db00520132038c0ff136a03fc4e086810dfa410433a861105d6071c79480ff135a3f744ca899d029a0b6411d8991014219fc0ab89cd072201c433c867d0ef21da434f868f02da037412d849b056519fe07f86070c0a3d1408c81670d4a1d6c33f8071070a0e4425f89cc847703fc4d489ad0c22181c302860d1dee02ac4c681ff1e02075c436815710e6156c2b1823b13991bf607f89b501fe27040e38f290b8616dc14386110d020bac15983771e7e3ca407f8607134a26b47ee8995133a09740a682d900e219e433e87790ed21a7c34786fb132202ac83681148df7028406e46c5802e0caa340c681208203fc4e086b59352165c2b089d08d67055c20f469981fe26c2340c68106611a4626783b68d03071c07f89a51382267410a81430b2e27441c9856113523fd4837851903a6)) (q (ReplayFast.packedGroup 6 0x2645e350fb8112013a026c027009929ae0448a6a8ee3024c3b8476981221da2834c01f20d1432e01e90caa18b0e1c86250c182ae430287bc157213942c604b90b0a107009c84145078ad6141a4f6c15913d93bde0468ef69dbf0abc76f4ba1890a2e82785c0991e1543d604191008eaf025c3ab50f18c0e045400b811300f60e0c0aa80709f8f055c7e350b58a5242d24e8c03313a143be28e8654a1db0eb4875c22700fd43a61d48acca1cf0f74872c0d108251aee3b785f883c31aec0f050e385823f22870c21d0375437e00a800f033d43760bb81b8a1b73cf40214a9f80422a7a86cca4101f52ab604c80608cfb075433e4655955a195286bc3ad02ba18dc25d4fb182ea3ec2692c03901ad327624084890fb1324e6498c9d1a494356249840ea1a3178c2ec85df1311433e18a882c9f8f02e47e350cd86ae1a42865c1e5219314440bc819ca18f0f7423a42b781120e3415b4e7f8baa39fa862c2f506f1430e2968fd094bb051c52e88fc95170b4454582caa1830e9423884baa17f1e640c887a8865b125419650bba17623bc2188900a17710b421a88f4a1730a7417450b58b7216c42df85c5030242ce10e81b6a16307a4857c03700b53f5e28e8fd6a15b08247c450a9868a318a853c48107aa0fd273fce7f0c5128fe0138a3ea14b05c47ed4eed9dda17f283ac16920ea1aa284fc2cf03554276238811089bb137430f509b8332144a84cc5d10b9a114a84bcfa105d542561f385ca9927048c08d8c929c4b16ec2e482869c3721a430f4dd19c4a386c2b08dd0a123053c06e508f855240aa59cc4270e522ce2845c3d31331422610b820f1bb9420e0919082a10f05d43235083810a013a34dc0270242031a343c6870d3528fe0918a3ea1031714209507f8bee1c1c1ad507b980e30341a28c0897f30d145fc507784ba1d7a83ac6e9077541b60b881a8a0d71b4c12c5063a0c630ec1aa8e06a0c70d3c1a38c38a0af17642fb505589321382824c34d1c3d41161ab8e12a07f2e8c81ec353172540ce2d084e69f5b083c7d6502b8f1640a2813c3471861353e6a782548ceb1cfc33a5025a1d20402159c2b30c4535866af834d1ac1288e5118fe8a04314fc194501b8bee195c3b5501789da15ac28247078e0e1dd280ac6cb04b134660a08d18a023007c7c44ef186923822647cc8f1a42048464c4c8f8246046c6474b6d8b9e2db25f2c5d50c512f8e1548ef097b30f7424780ef08250a9e153829497af2f5c5f28bd5023a2f8a5ebcbd717b204845fd4bd78246046c5eb500d832215bc2845009a00230ea556c00b00062ab2803c29b048a0bba802c34d06a63392801cbeb068a2fa2800c34d06a6381a7ffc5751d553ff62ba861e95630bcc5584ffb9e8a094a7fbd0af04691bd637a83169fe30abc76f8feb85b61e5e37887969fcf187c24b83249fcb124430f49998bc626647744f338c2e3cca7edc2092141195632a81aa8dd7051c0a486ea9fb305c47ebc21703553f4e24b840c9e933d2438a4fd187560cea7e6c5351e1927b611489ec939301dc03a89c89f97028c09081089f9317c431d4fc788de045a7e2c14f20453f0e18685ca9f830bfc01d801a9f7b11c475b4fb1841e06c27d7c0b501cd3eae0928b869f530c8401c85129f4f2c642fe4fa3824e2e1a7cfc3a7061a0df27cbc5850bde18e27cac3df064d3e4e18a8f9189da140a7c6c5a71e6d3e2e24a84e29f0b17c4160863c9e3f186c30c8f1e8d8b003c3624f83855e0b727bfc44516a13df601b80629ef3306c6d083491b453dde6cb8da50ac236b27b9c4490c053dbe21f848715e53db62f284f11d111b6e2f786da994f076c6534f61889e180a2d5c5ab1eb71c841fa4f59896e18fa666c577054618ea661cccd1986047463b4f578eda3d3e36582549e8f14147a2c7190d9d3a7e74f82529e871db47a0c6cb04a53cfe27685049e6f0fdc12a87238da61c8a292c5250b953cce55d82008dc715b40e182990ace1d3c3714f2f8ec21c642814d2f8e9e159a586cb0d0acd32c66588d2e9e5b176c7964d4f8da6353a796c2610bee19743bb4f2b893a1192791c01f008641948804c918246046c6484b35966a1cca5accb5907e93c8630e82ee9a9f1ddc2fc4c9d82423272658ccb1023a353a671cce31a66048465b4f1d844605fc0db4f1b9e7a037278cc21d1e193c5e2b681c30efa1b7414a4187830a061c2e54f15840e408a785cefd053e0172783c1710c853bfe1c8873e9def021c0488bd89af702340478d7a9d9b05540874e9b8bba18aa74bc3ab067d1e2e3c5876a9d1b3a0c2fc450789da141a73cd02508c939b600f804e9ccb117c1bc4e5183ae2ae270ec21f059537c680c83b8936b00bc4da4ded844a01fa5e9c22903692f2e05080a718d52f1e2b9805e978702dc08b4bbd807a14440cf4bbb807a006a5dbc1530162039a5bfc3a316fd2ece0aa822505952ebe04b805e8ddf3b343774bab97560bba28bc517084d2eae52284e6974b13ac2824ba187a610b41fb4b9d8e7a1e525c8c49509c12e36249861e9717124c2064b878156043a5c1c4a706f92e061ee840c96ff0c1419d4b798e8a1d4a5b8c6070c3d2db62b8861e96d31734196c29f0ae6187a191c32300260cb25afc5bf0c3d2d7601b82ff06492d66390877e96ab11fc2694b51891e0f742074b4d87ba104a5a3c2af04c1) (q (ReplayFast.packedGroup 6 0x379416c8d5492b3128c4ac479184a20c0a36cc6d90f21490605680af0b9548fe2488472940b094c1548a04a47b3b6489b523b8b2e07ea91cc49d128148de12986d30eee46b291ac057027146b62fc9029235948ce24a861e8edf1dbc5f2523180ae07fa917c159245548b61578f04a457114c0795229853e015c12181fea323464449c4d1187c60df243bc431086e21da687c43711b52fd66888bf5069a343a913c1911c9548961e284be97072e0c23c522389da1592910c21f05a5487e226901c997732ec6c64f9b878a139a232c4650ef939e67cd87128c53177c25183d71cf218a277ac44f1de948764a08481126d486e18a8910a43312b431f4b21892a2c8431c5217892e103a90ac4851265484e76582ee8abf0e34109855ea3a30c448e8478b8baa1e2a0fec19103f93a0e2b58e828a0f141c74f521187aa3cfa907c1911d3d4626379866c8e8b1d142b3501b812a08347924f3f8bb6406a741c5f71d063cfa391c7250ed50fe639183f892c746244b141fd8bce07f412951fda21247f425b520d8322202a905c48508fe2572904c0fd026d481e76f8ed99db2094a902c0d10892103a438c57910e1159e2768566a40710e418a90a6a40306447fd8f3ea3ff089c7694d2f8ec213b469751fd9da60eb488451fb874a12da7a3cf4704a547e636a82609eb710e47ad51f786120d028fac07b079d1cae03e82271eb111963958464967f10e459f8ebea3c7478c23c51f3802a00641f351f180ee12f28f7c3a506f947b68f391069e571cb47954b118bb22c428ccc4990c79462e8c5919890cf15b443351eb8ada21f28f4c01100320c928f3c56d10fd3cae1ea8f2a910315b444041e383c6094a4b0c963087e246a465c8cb087222aa12fc5db04bd23be477843f11b522e645c843d1151248e491898713060ccc2bc8e60922b2454216843523cd245648a843123d124564b08437122947a62178922a3cf10cc48c48d58baa176c2eb88d4a137006400984f5213547961d283a722e9478e1d284bc9ab3356471c84cf1ab9356626484c71ab147866ad8e37099638ea8efcd5b1c76311c0a28a22a3bb004402f51db80fa12da8ecc2ff06f922262b688888e73126c39c8e70a3af15b444351d5892e03442238414a3a7034409d51cb87a2472a7f5cfeb0c5547461e8840ca39f44dc1578feaa39b127c21a8e7ea39744e420951c99d3a06628e3c2ff070147162eb8af29c973d0c8144c639c96396c1a48c62a387034420a51c1855e404a8dfc191100546f64a0847f1291230e46188fb055e25f28ddc0970b45439624b90e4a373239423f88e2a36f064440047a588fe1e9216fc16505bd46d674185f6a367123c1ee840d16a246c617f916f80760c9a35dc6bb22dd459e2b89166a35f17548d6c5d712a945f6278917c90df15ac43751ab8fc246a62438948a34f111c20751a5812242928d1c945090e1f728d0c8e5090e1f028cfc48f07ba00f401c8412a2cb15c48b25199a33224ba8cec56b1265444688881ca95f715c41bf838107360e9c57d9164a33715cc57d4e8d8ad63a347c8519988fe24c27adc3151eb63e428cbc3151f263d6e7ad87488ff306443fc5195890224f2750cea11f21464e0da853ca22313dc88851918902250a8c7c5790bba18a28c6d11d06fd462e240848512754626240848512e9461e21d88c690df15b4437518598fa460e2128c84a3030f1c551517f893e18a28bec333086e17dc3b987470a3d45ee2f28656a22b13c42bc9114a2f310d44af450789da178412986cf0d921c6432b83eb0a0d45de7a185faa2eb17a431c5167a2ca459a8b9c3b10aee168a031c03500c545c60c882529f870c2c7e1506ba0d6182a8b3d16706f945b62b5916ca2cb00640099164a2cf01f403b9166a2df13c42bc8564a2db15b4441516b817a3d5a8b4c5bb08e9459e125911ca2cb0c3417f909aa2c7144c2a68324a2c310ec8afc0c31ead45767a287d722b7121c4984f45890a12243ed478982ca1e2212bcf4504ad456611881fa9f1b15ac4734f579f1a3d5a8abc56b128945562b5894ea2a715ac3ee51518c4e0b6a88ec39b2239453e0618d4ea29b0e6c1be514b8be218f28a4c43b1289451e185837ca28b0c141d1837ca28715ac3aa514187aa44ca89fc4ed0ad644f6750850495df165431c473b89a61cec2fb47538dc2175457747458ea61d147c84b19855e2c6289dc10305311ce63968738a27302f412a5073a0e617da89bc5e1055e18aa89acb250b4544ce27885d70ec64482898c2a920523b3c14a512f84aa3bbc814512b874e089c895512d8bde14f2895c1d100320e0a3b7c76f0f2144a60a980b102213d5e7ab85f6a24b3d0c2fe51218eda17e235dc5d50d761d4a80ad0150ed9410e2f48a8485bf0b7c82185f896770f4c59d511f8026067a88ec3a70b45446e86c80f8a22f090c1014ed785323b5c129478b8f1617da88ac3330a3d44460bc85129743030c5d04b3b8186176459d4b19963217ea3b7c76f205144363aa876d2051442e1548fe29d0b175474251098bd218f2882d105098e133c56151078baa2bca81bd0370bf9441656084cb1791440e1488b7294cb023c5324a3b810a28ea866c08f219929760458a5c947f021451f4f338c263cca880c095047143fe04581688cf7085433d41a5811e069234dc0a30d353e4e2b58f92978f) (ReplayFast.packedGroup 6 0x540bd82b1095600d40cc801507ce078a255c49524661a644348b090521078e01a8efd0332062c02586111d3a138c2e9849903c50ac601a8efd033200540c584950096181c919812f09c6139c24c84ab056203c4073862f02ee05ec01a925704fd0ac624c8607006a06640bb817b0316012c14880ed05623a74317c5d303c718bc43d8f430bee226c2b681e28c5f18bc89288df120a23d4278908a8c5f3b6492f42b18b76495c1434067922a18bc502851b0a7e0ac403346bb845a1642158c03520fa062c248811900be01cc03b80971b0a36541be8453248e12f423b80fd024a1aec43882b11c7a37e46b88cf1153e319a438cde710e11aee4c18d5b0563189c6e985611c69019e44c853f0a3618bc50285710b9e144c27b8b030b8a124408c8d6f16e248fc23a805306ea0df47cf810b00fa0e6c12582d1036e36fc2298067093e220448086bb11fd019e6aa888d00ce0ac46c391e123bd35be248860723de35ba6dfc87101fa36fc6f3433b87520cea6f3c1c3249d36fe84791d70386212c91d885a9607171424888891b7e0df41d2847501fa2c0c2fe876d0eaa493442e4dbf8922181c6b7d1c508f12c0e444898711364934581489b8386226a5a3c5e1168d2ebe15288d68c5f18bc01a851b0a7e15c4491cefd00be23be04b8bae8c5f207429f851b140a35bc477918b0ae214fc28d8d6f023218ba477c231012e165c125821f122a01f419d80790976114c6df8923247223ba6dfd029211e1ddc37891511ab70aa471e462f9b7e168c04c83cf1df601f403d82d1122a18bc6ad84531305356e31384531bce361c6ad8091093e477a6dfc577122a18be90591d70efa39f4154862e9adf146c4b1c96112c630ce444903712ad2cbe15482dc940b146c44c85712135260e6b78e3b05b237da477c2a91c7522a66198deb069237ba28dc8990a7e15c42e7829f140a22a424a92330b7e181c289838103da39ac28d86229153245445484f7140a016493088a90a1a2814454838109ee171c2e2805900ae0a7c29f85710b9e23bc0fd823f0b42165c6df90b5026204b4229833d096a0ebc00d807f0176260c0ac8b2e91df015c14f81e903a2089c477410d89220432454c9150ae222642898195140a016429f9261067a22a2930c491003604361f2810d16e249768f784789153062c454510b852203da5b8c49108ea043400d495b87ae0f4c4ad4a05853e226429f85710b9e13d42899261140a48cc34c85c1092a005c1488b0909ce0f147df833f061d2c262db8b0901da3d2c780828700f23c32502c9150ae213d444c851303e2062c14f853f24ba2dc41828307221628125b8c5cf0ae2226429f84f50a26062c0f8925d053e2dc4454525f855218b292ec0570922497c454c453248e22a489282530d9239f492e85771246498e1549012a4c315c427a88990a2607c414f853f0b9e170c930861f09224632930c29f0b8648cc2e48057061e497e74b89e10b45442e515923e940b462c92388a924be442c07e8137017a28142ab8ed4a4bf449492ec25305521b2473e862e9153392c47548a7914e22a421d88aaa4b709ec07848998a7e226292cc5f31fce172a451c2a91145482e1548f0490570084021481990320a94415480d856a0aa44064963a416258a92bc05f1b0b01d403982d0975f36542d148a19bca36140ea8dce913300dc4508baf1131495622980faa4a7111427351c58256187a82ec8d515e53f9e1268fe69cd739ac30f48999142225c2b8905d0b45225e01b8efc90f321e444884391115224e0ad80f890e3224c44c8871211e15e444b48999cfe221a449c89311362264444924d2389417645080371fe3365402f4e6981c203ca6cac07500ee1642446c29104b622343138d87188e379c8f0808d23bd22366ca8df918ce37047348095150121ee44d888d10f622642fb83d30e463ba2450c51111413f9e127801a9df70e7c1e74e9b845606da735cefb00e1228614f85710b9e22845ae82ff092e2dc41c048a3856a228a6dfc23f036e0acc30f4959893e2562597ce1f1c3236a47018e15187e388c69982170a3a05240d248ef83f6168c52a81d091430a7c2b885cf165e07ec450849701a2187c038905d026d228614f8571165e07ec11f8231006e3f9c2e78325003206dc2d082b32466187c0988491006e0c9400c81b705fa015c4508499075e01fc2298e9a91430c4447788a104b6114c48a84b51b2636fc6328e671cd6085c92448a19fe2237445088ea9fe3423c7f888b691df25844775249811e2a02597c037053e15c42e7924900fa01ec59781d0a493015c01b9253092e0344924840f088a00dc02b81e91fce15c4928524981a239dc1fd81c92491494e0f480371fce015c14f85710b9e0c9400c81d1044a01c49199251879e168a450ce7f20560ad42bc88a0a49f23ac814876d0dbe0a62926c485127148ee2428b029fcf0a7c2b8923b0ae2173c113845b03a201ec1d38b2f80322cbc0388fe6a4970f5c2518ee8a48b125c73b801b019a103a921cf4316612586922924312c1492603f8e9b81f6260e148897981c603ca317c62f1d3625e424e8982a48f44944ab48ef91de17f44ab48ef8eda1c744a190a71271232e2e4827e917f232c45f48dd91ba237c47a843912012376477843d08762372922c92d12da10e44c35243887a10ec4924d559c06)))) (q (q (ReplayFast.packedGroup 6 0x78403391d3113323748c5889916be2022438c44509c11a5e34b88428d0b1a1406346978346019c4208b310eda1b7c34b887110391a5e584886a820318940808696961344bc58488728e7311fc39c4b7d863a0f7c2094b718dbe0a5a5afd1bd16bd21c6598876d0d960aa4438825296bf0aa478b47578ae21d5a5aec2370b452c2607e80bd02652c0e6e18ca71ae92b566fd8e0d0c4e383a502ca051b8e32bc0ec8d7c953f15c42d14a05940a07540ed8ca8940b32840eb8d7690e70aa414b46fd8c4a01c443986fc931b15c488e8922930700e409d4973843607324b1c61f20b604e2491d16506f908de03e823683c3125c24a891503c1226e0e182949133258444c889a83c312540d18497092211f40f0490580e647d20f0c963103a0aa40f047bb80f23d5211bc0770495068e03385710b9e0a740d18495246604e409d823716fa287a0d1c29d00ce15c42e781a3092e187c4828571092e08da080cf310f76075c08048ff805643ea11bc5cf053a187c2df88bf11fe144a0d1c29d00ce15c42e781a3046e187c47f8905848a3d9c175490182f2073a47fc29d027204ec446875a846f068c0338237053a15c412281ff032a425a11bc915046d23ee09988f981e6054c08b487980ea01f4928453982aa045a11bc49108fa0a74033853f046e0ba41518878846f11f41448539046e255a47ac1c31dad235600a8ad4918733046328e4d14d6399a0d1c29d00ce15c42e781a30c3e16fc28988bf827204ec44680ab16fa00ec03888b985fe006a44dc88122191b061c084f505fe144a0d1c49108fa15c4033829d03c61b0417482a310f2258444d8899034521e661981e183c221e40d146c1922a1b0244dc881221a252244cc43b23d64432360c0670d8215c414e81e308fa30ca360c2890d8121e6815849d23d91d5e008801922c51b062b88067053a078c29cc47d03c211f424885390d82441c07e91eb22d604ca0f0c1e112911b0629c9029220e1db48f58f2b23cd14e64438f17056a22da0f1c245040505ae1c8853880cf019c14e85710b9e05ac24b861f0b7e181c0f18513006e2bec03887570dfa125c14e82e30c4a21cc360888d1db51d5e803875700bd078e03385cf0ae20a740b584970c3e3b6c2e08497024a144420941a39e2e221a0b5c067053a15c40f1853f02d6124424a8131025a068c01b832500321b042b8889711de2a5a0d1c5710a7e144c27b86c103464952360c2450d63425c0fd41a388fa012c0e781a305c61b042d18099079e01f435846c18d7608b4358c07b0c570a2416a41a389d20bac0d1922a846f222482e41e19102441a0d1c28904620b5c06c80ed046e25840d1862b23ae22fc43c85e104c2070c0f086d68c57258446a90290c5647e43b54237846e34ac6158d49131a336211bc2370d4f070c4434237a0ba47ac8f3921110cd068e0d182b5117d068e15a862a82d715c429f829d05ae04642e7861f0b7e1a6437e851316ba01c417186250d7a3f74358813708c203a409f86b5014e1b04260816b0d421a9c7b586c7021203fc43981d300ae07ec11b8a2f1e3a068a439cf3120491ac65ae80711d763d2a0f1c067053a15c42e7907d03c6125491985110d32040435880ef09ce16547df88730ac2188a0f1c067053a15c42e781e30262187c34c86c181de245443441e38a7e019c14e81e300ae091417586c1200e0a2491782d48d8301f411683cf2335078e2b881e28d6341f401a829d05ae15c42e7861f0c0e1d2c34c81010d6200bc44c819903a6091457d862500e2188c1038f8105ea1cd409b8fdd1e9608dc04f90870d81226614e8137111b006400a8607022e3d2c03d86cd93d201c20f1c0351245019e0338497113215c4068841303c6171428941e3806a173c0f18067092e226420985c107ba07d477e84e30aaa017a0f1c06711321b3444681e30b924392446c4970ae2173c5af851283c7019c24b8899006a078c0ca889b024a39dc20941e3806a019c44c8199002a05dc446889b092e049408b8413082a05540a985bb03c603c244dc0670d9a23e2446c49721cd1b360338497113214fc2b8812f053e104c20a85bb0b8a17241ee83df07c21b34289487b8946127c4b946cd806a0cf47f886cd24ae00d40cc817720fa12d40f180f104fe039c03d838310f6230c446889b125a229e6e58c2506923732446c4a31ba121ee7028dc90ac237fa366c42b0cbf17f43b686cb0316094a0f1c1e3052118ae45c843f114d146e366825282f746443aa876d2359019e44c851b00ce12540bd842b09ce3bf45c8862b00660f1421584bf0c5f056c079462b892a15c42e78607094e48cc09584e71dfa004c01a837d0a26171423c417b80ce146c44c853f0ae2173c0bd85130b7e13d4919812b0c5e18ac4ab8889232240da315c62f09d218ac43d91d721a2197c47d88df120a23d41ea89988cbf4874154865e8c57130408c862a82f7146c01a8199003205ea43dc5d5205240ac3b682a90ec60f4c40f462b90f623ac8eb921d0eaa1e3c30586f105520b6c16e8145012205a434f862b0732083439f462ba1a218aa43dce4b103a40a43bb86f105523a0416d82dd041a051404881690d4e1b1c11a8871a0521ddc37882db03aa44c2317c5c5092a2e0c23a44ab811604fc51142b184fe078e076828682f7019c24a851b0a7e15c42e780350332) (q (ReplayFast.packedGroup 6 0x20c7914c8f991e3252941c48d08f14a0608e8168a4ff006400b8250a4fb15cc4de527b8bb246d68da8d2a8fcf121c24287e6a4f3181430f5277840249d604b805ca4e702fc12a50f5890e1d52832d06521e949c6061879aa4df0d345d3526da4d2298c52f808f156149ae047808d16a549a653485a114a5499e0b88252a4cb2b9c2d08ad2835b05c40d652618b9a174448a46f58dea198a92bc5db211546fe8df8856a4a71744422524f83ba067a915c56f24551d063a08502a49b0d541ab8b9690ab21540235247811e2e72750c56b1d4149165948b950ac22e7a921c3cd09cd24862e785d1124148ee06187a68f3f030c3cf52398c2a0f242734ed7805e3b5a14cc1c3053145661528e7505b606fc8ac522f80ae080a547c5d1053e2a3a185c30b08da0e0a915c1911e8d270600889c09fc7040c7f14c0d811a3032911c6110c1a07ec37e4c0d812202546064bf1828e04fc5f84d4d811e022c6a6521385820bb2908c5d10c0e123c30f4be5893a2f92902c5d909363b128fcc445082947d62468495022147b630c861d03fd479e01a8efc8d9b1b3417f8070a3a73e4c21e91b49a3700ec2064c8ba3a6346c64551e183b6021c75a51df892e104a8ecc6170c2a04da8e9c1231915232e2dd88caa1df0e5c8774f83844e074268fc39d067d33563cb8f82992f12243aa4c8d991a048408d8c96991b32340918d1e992b325463e4ccb9906332c08e8cd4998f331408e8cce992b334408e8cc69917325408d8c8a9a37048468d51c590c2064440451c39d3a2b128d3c0a70211466614e8138a323061c0e5516b8b420bb28b1c5290b9533e60a18cf8a2b70d7c826515185f20e3c19b5117803e010a880c493088a03ec27080f3081e0a2487fc15b1f5d43ee1cd91d8a1cf124c929500d801e005c19347918032005c3c8425784ae40324fac09313e935666ac91e0a1b705fc11181b4a1a30e8c18283409eeb3dd419b800b2141431e85a8f190a251a461a58690a1370bfc8f741358ae604d284bc48d095211d24b3c967088a2602847c22b03753d1e84585a51e8d422e7a185f8a10f030c2448f569fef02347fb804496ab126c5aa5081870e0ee282ec0bd21a9416e2e2847508f20c348f74e0f8c0e383a815c2bf05d936163a387928a0b13b438c874f1b0a141250fc29b143d409622f8d289fe304940884fbf8a6a26827c8c0210146046c045810910ba010a7aac35f142d3cae051813f021129661aa8a589db713240a290fe9db302c487b4ed785e60d1c1f983169d03136c77d4e6b81320e6c02e8013070538d624790c69c3711247494e0f892226f2702cda904ba380a6ffc5731d5537de15191989bd702340224de781161bec01090da9ba702f46a74dd18232043a6e5c1a70a411e061cb81710f012c5624b8b149b93040c8304dc7892e03448d341678116059c7f980429b87111c6d44dbf892e3b1a36cd1370db23b026c3c6cb0cae1d5423e91ca9b0b159c0c581bf03f535f684085129aef14ec74d4d75841a44020b5c49902d535be2b592229ab7125c90245678ad6159a6aac60516d93526244915a9a5715ac7c8404d810a01325c0c48f1701343e2f6828d1ec11bae09f86ea94f30e1c53c4a238116288a3c0c51d0f023f5a5cec353004a010a121c4d1173a18b211ec243047a01fa619c48d1865163e2f7858f0c7533c60df81f899b3030c12a4cc19d96484c30d85a2995f00ec1924ca9888a435258ec5891639329e2568a8499430b14161807e986712a42714c2582ca121c2694baf8406080411e81d0967f015c88b4b09890a2cfa4b0ce21084a385247dc0e10505230e496842f12d9226644c88e290bb3dac3314301853a2ad20bdc3dd07c2045a033c06702f60a7c180849723a51a5e152851a860314fc0bd829f00ce15c42e7830103fe080c0bc8697184a23ea34bc0670ae205ec14f8301040607fc0bc849510b90c060bd829f00ce15c42e78301184a05ec14f89608603125434b849112ae0c0403381190b42114c48a84b510f6230a483cbaf120d1a5e0bd829f00ce15c42e78697161230969198ab50272258c30380c90a722e0e03d8b5f86fe01c2584c17b053e1a5c4b0c5710b9e114c48a8e1a91f741bc42e48bf89ee1d5a34bc49500ce05ec14f83010d2e062c45f896111bb3d043b691af0bed22fe0bd80670602125448a829f0d2e21de0c5924290bb07fc0e8807500fa089c92846978ae208041018513047e13dc0e8430182f60a7c03385710602006428881e0860305ec14f80670ae20c94008819703c30804101823f03a1068e068844509c204cc7e3840e82f714fc42081a310ba1a5c21581e100ce15c42e7817b117e459c18083dd16a2049c23c43018d2e05ec033885d0856034486a83e111f505ee0d188dd0b9e15c442e869703c2019c8b3817b0c0e48cc43b91ad0eda1b2c36f81c30602094c0c585130b8a2c2423c4301860204cc584c0fd05310c0601d8127064a0c0423c417b911205ea46ec1a303c21a5c215885d11ba207245fd233117e17045c548f98862343a46ec4e10932423a44cc48111c1217634b889912ae10d442e48999132237434b842b01a22d4246ec9150d2d22660d186970856078446e91c3113123760d1869711ba2264190831d0d2e019c584842b11f200549224b0981a204ca47cc42b024e23e246ec1a30d2e) (ReplayFast.packedGroup 6 0x1684501467b83a63252324c37d23de0e0403d810f08e9077601980d6835b00dc2e785d103b9032611f82450192022c0418aa1208e277a064c5a1019206b42cb83430b9e1744324832315bd19261a181e5251e2e5c5948b9f069a2e4c8a28561172906b606485a10b9e174411f8245035a2b9c5cb904703ca00f4799832a835b032402685d103a606b4324867b156e27e4834811902463494516467b83ca3ccc2e785d1007a0caa324c5d115422b7c4f190690232048c50c84ff8076035a0d6c0c90b9e17440f88adf006e06b40eec2ff065506b606481f115be00dc0f48acf1542013430a85cf0ba216cc5718387035a010c00080211432035c092811914f611e41498323027e2b6c90f81dd0d3a1a0c084821308be2bc486b8aec83bb0e1c37490cd06de2baa0d6c3870b9e174433586e9219a2bac06fc36f064503262d0823f048a074c01280df019207c4573835300863fb43358715035a420457141ad83e22b9c02686e90ee22bb41d2837f08aa11c453d813f0ba2010c7c886610cce286433c86a50066035c08c89f502122bac05380eb148d03260e98245047e168406f8025009a185430b85d10192280c4f1835303ca3ccc021866b0dd21dc450481ad075a42044ff838308aa11c44ed8139027e3e4469289d2835b0a1450640c9809a074c06483530692165c5738bc51746079459991450ac22ec2064c025035a032457341ad804a174402190690cc604640918fd51a4a2a7451a40df804a2a8455e904706a6277c064d067153901962e785d100220772026c5cf0b9a091411890df009a019405480ab01be0a44077825b01922bac5238a7b11fa3a9c33392650b9e17441ab86c5251903262e785d10d8a013403280c9001e091c0d6808b010601744ef41ad848a173406f829104b6019407780ab0152013430a84ff035a407492944ff848a173406f829104b6019407780ab0152013454c929f14da1e1454a41ad804606b42d086150ba2139c9268b8f105e10ec41841ad95321e1c53640df809a037c0458aae81bf0194054804d0b9e437c56b80df164a0e1400b800f0b9a174407c910316de4a941948b65035a0d4c32440df80ca02a452b80ab1512173c86f8ad7009a005430a85b3047e037c0ae8b7708ea2abc045867b16ca06b427f866102e2292457e88fd04b640ea33dc5cf0ba21b1227fc04d00ca02a42e790df15ae2abc0458a570046027c0d686610c86109417a8b671d6e2daa0d6cb9d0b422dba06fca570b5a16d41408b61036a2bf40b8867a80cb16840d685b50b66037c05d85cd02ae019430a85d109c6114c11f8015035a16d42d980df017605542d682450b9a03c414882870a8e06da0d6c065253601342e790df0b9a17440d680e101da02c455791d915122b5c513811b027e1ea43d18a230f5a1e6c1e985e7090a2bcc27f8f3e835b173c86f804d00ca2c9488192a1070a005c00781ad15ce286401092a3070a173c2e685d106522b7c1a98649173906b62da85b30176091404f85cf009a019411f8b2522064a8494d8017001e00542e88bc1254a0ca40d646498cd61ba444e8452835b0e142e785cd0462165c2a9926d035a19847f441ad8b9a173c2a98515070a16b452486f30e1206b43248bad07460ea429a8b0b150a2c5c58290c506a6128c4894bad8a2a16c42d6919304b60374035814f029a160c3c58b8f069a40f25c7c5cd1069192628a8b9f16362ac429a8bac835b3dc45248649035a3f647d6825b171e2ecc59e526d8a2a29cc52f926d173a14d43308a4b1ee23f62952c04d00460e14951c3431be2010a5e0c04d0046027c032823f164a440c9508017001e005453492a30cc24a941b48ba3084a2f041d28547176206dc17c8f07161d4a961c285cf0b9a17441948b970b2e154c5e2851515622e8c1d183a90a6a2ec45e08b0f029e085c77f52a39fd20132950c08f01162af2881c5cd0ba20f0c1e2845280cb4a6c02685cf21be027c1228aeb0046440c12d80e101ee29b403280dd1d4e199c94f8043011e16845df529f809a005c00785cf0ba20d0c19485a117320d4c5df406584b601ac032814d15022e241348b12a2071734881529b8856091c11f929b253a01fc06f80f2a53b17342e883c3078a245294dc42b0c2a4a66273925294cf023c53352538b9a4a64929843110b54a662e685d1085a10d442543bf87560d02026c04d0b42270a026c245001e4a5c070899304b6173c86f899f013e005c2e685d1133601341a183290aa6165c0a080dd136e14544e78693068a0b3c4dd85351346085c0b881b0809b266c122929704b6027c02680a90156264c4cb814701ba1a5437483bea52f173414889ae877f024c1df84cf138e03bc4d7404d9336024c1228247047e4a5c2cb89cf071a013438983b8809b273c4c780170b6a16cc0e98fd5009a262c0f489a70ac226fc1d28e9900fe11c406f80baa52f263c4cd89cb0ee21c547cc89af0b9a0a4412d80e10df6264a827d04f07714a5678e8f1904014a4e1918b969e6700640098f32a5230c8c4fc4921806e2482947c5cf0ba20c8a946c08f152a2e7456f528b816e043a944c7f910494a1e1cf8905097918a608186289d9f122449a4e75892a487a1fbc3d308620fda665c5fb1d9e39d2649cc9319951106220901ca50b125493c4f038baa3c0a66accd51dbd1e262438788992b))) (q (ReplayFast.packedGroup 6 0x2976071825b190627544e98bd501f609bc139826718e2297463e830914e70d9c4fb4a5d80d201bc1c2834f072e321c03f822718e605d452dc1a91e760122527cc7704de31c2521c303177528f64ea89d31fd20104637801d02ee009400d830318f528d60a68a3198ee09bc6344a279f6a1c548404a238b2e321a510ca932189287663a8095041a3c7411a8a1583aa31ca22ec45d077928360738c6893af023c022475983aa08d2384ca0718e205dc04a87090e221d647da8737072e0d341de845d0a2a3c747868c7304523c5463c814d18d206e4250c26f18ed11761a690f313ae31fc25089db19090b4610d904118e217142dd914700f60e9c1d183a5190e31f429e8c85150a1474168845d18f10c2e1d2830a941309a463b489f91fa31aa31ac03d13aa274c09e81450286050409f8c8518f231a4635839f09b602c425e84b7176e18d423782751d3a227a503cbd513ff025410b89fb869a43ba4f9c20921423c940b7817503a63ae46394007800e31a24edc38913e61d647da89db066d27ce10680950712160c31089db066e3ed438a83bd098243044f3cc6b13bf04fc63649db85e247ba4ebc20d012a0e2477549979e3a31ca483cc77120703b45ea834f1905228e636813f176e31aa44fc303003514ae5a182968a4b14ac292483186c6430a3c2c29f00ae04ea3abc40f162a2e1a328c07f163a194454246fb8df631441a68e488df70d141a48c608d5b322c661469191a20a94481468d85520ad444f43b99146241a0f4c9ab05b226ca0c1c08f1e924202064c01903061d5c195404d8192266c0648245009a096c94b40df87120ee2026c0c9048a074c06f85a10d224a5c4e189930126050402680f1131e09a455f80a11366262c0f489a71e6a0a4c1c2838b132e2c940ab89ca809b09140648691132616844e192970d1a037c02685ad0b6a185c123823f0ae603bc14086ad0a6a4a540db86fb00320e141a046ad8b5a16d4348824501924a5c34680ef0502264c2d089c301be013430b82470ae626ec1c486fb252a06cc356803915751ab606f85730c2e1ab237dc141012617440f481dd024a269c08c8997014e23f47c78f9904261a8c4e78169145e132c4e546ada082080234ec4e308a51a4634680c90d111a3606486150f0a271a33dc3ab0cf519162e786448cf735dc29d90aa81bf03244d180c901be19ec344c0ed135d19ee06489c724a6185427384e1078a056c592464787121a4206fc0df0192074c3238993131605040428abf131e03bc4e385a11386133c2cb89cf042e0e3433a40df81be191e06485ad0b6a0914141929681bf037c0f485970d1a168406486150c8e03bc94c89c68c8f264c4e1898f0282024c1c6855f81423e3a06fc597139e032602685cd048a032433d81e901be0a4412d864704d209ac344808b0b42165c2af8a810d1b083c10b8b3c8abf022c57a8a4b0d1a2c3c58d81411d4e157a346c5d114961bec47e8a1d14fe04940ee468981be09142e682910c8e09a412d867b03d203245548aa5041e2a04047869c8c8f037c2e682450d1203b43238a4301de28540508ab3029a1ab4148825b0b42165c55e92a1158e0e3479a46478d5a037c34480ed0cf6032401182310116191c52d81430422165c9348a73071a3eec7f68043173a0d0c1a68a5f1242298a323c08b0d5a037c34480ef0cf605043238a29042216842cb8a35147a0e347dd8fed173a158451681ad1461191e0a0808b01921ab40b985b50b5a09142e680df05221a24076828704b619ec011804d0b9e028437d868d1d4e191c33382f100860d0c2a985a10b2e06cc29a801b006e20c45c28bc517460e5c79a4831973a0d345c946ad8b6a16b412285cd01be0a4434480ed050e03bc12d867b03d2032401185cf149e288455486fb01163a9c33380430686154c2d0853516660d345964689848a173406f829104b619ec0f480c9009a174434486ad01e6077408c812510622a0c5278b371552297426785a1166520c633d85cd048a037c06481e905221a2435680f30ba201340ee812510622acc1498a76906319ec2e6824501be03240f482910d121ab407985d1009a0774092811904b620c452d8a8d1712297426785a1170920c633d80f30ba201340ee812510620a4c54c48318c2a1e162d092988d5b096c074826f142a28845148a1d011608445404689848a173406f829104b619ec0f480c90c2a02f4079897904de2c943449253253a139a344cac1166e2c4c045820f1501192634486ac850b49bc5df40df955e022c064867b03d22c8c011804d048e08c4020866b0dd2192408c80df017a04945448293027e19fc16d8f4f0dd9037e0118aaf0116010433586e901f6037c1428b6481bf173c2e880de850b16842cb8b6f16f60d4c14246498c2a16cc564805d16ca004c2d08b6f06a619248408b6a8d3b168455e467b8192008c12287850cf60ec404780430cc2292434e89f30b9a0a444ed825b13a620c407689df0df6275a418c6151061276e30a80ef10634a64503469d8cf6023c3c2869c8cf71e1433d479b87321cfa3c2c0c90b9e17342e883430b42165c2a985150f36280c5e28785161e14d4417cba306924a4a3c2c0830f091e6e2e685cf0686154c2cb80c9011e0d343cd8fe903a641923cdc515141a27ec29a89e70f0b3fa479d8fd88d3b074c791467b8cf6) (q (ReplayFast.packedGroup 6 0x31c40588c6b0dfe14741cb87ee8a6f1afc35c8c8b18f202d4059801713aa274c35d85150a6e31f46bb80e50d7201fc0408ac718e202c463586ff071e1fbe4ef89071ee91afe07286b900fe02046458c79158e31c40588c6b0dfe005c00a8637190a052c1be8c7f07223bfc81186bf059e074463987ef04b60b2c16b8ecb047231d26bbc37d18fd28061358c768d733e9463986b918fa0e8c1d58c7f0e07158464346b99ba232045638c71175a3e946398385016231ac37f86b9190e0eb41d38c8518fe052c22f8a008d7305d41c280b118d61bfc7eb851d0d723e74381814b1aee321417c83a518fd37465d68fa518e60e1403b8c8b18f22b1c63880b118d61bfc1ce868f073e31f46438c850a3a052c7ce4bad84ee32045d68c6c9aef1d745ea4cc3877e31f264ac0e5010209dc03f83a11901322e0588c6b002a0744628c29318e52b1e250801503691bfe6288205002a06d462886ff190e08645634c61869a2f5237fcc51040a005437f4c5198e2083c63982051f492cde0a888a304d631e258dc38b04ee2a667dd8fed1739265e00c8341132e0cf2532c56118e5265e1d48c85070a265a524c1451531265e1a1836906c6320c5ea8c7b098e06ce0128a64836305bc00c8515132e096c0d98c71042e06c45ea8f710cc229cc6408277173a3fa463d8c6f0a220d8c4e04997802a039407346e7871a0e5c64084a518f919fe3108c6d0282096c0408c750456039404e8c7704d231e458d82d905761b9c2978fed1e1a2cda33dc141013e00045e58dd10cfd19660a68fed04ee084463986610e7e0854638852f1e3900260a682770d2a19643308fed1ebe292406e8009178a321c33d8c7d07121d741088515132d196613b89d513a62e7463d830300860d0c1a6865918f91a560a68277000a000401180dd18de1a547cc8f190e0614543ae8c7d0a76321c5e2c38d04323eea5e0cc79028631b25ddc387076d2e3e01282f3072e0d1c28a83370e0619ac2d08deb18e92b8e0458042808f1ae47b887030cc20cdc00280468d072a741a68277072e084c39f8661171e1a0c28e8c711e322a54637468384260e5c13b86830e061cfc330834d15c52e3e13b86830e061cfc330834d0a2a2b8e7a8875c913f0d147db479b83aa3c92072cbd501ca1e6c6408b8f18fa01ec1ab8353113e320a53dcb9d18f503963cd8c8101ca2e3c53d40e581ca2f520d3c66b0dd21dc2072c0e518e22eec6438ae30f36320413b81a701ca31c409e912697771e6c6408277171e31f40728c71027a01ec10b8fbb1fda2cf65ce8c7b13cb0bf44f2477b944631d213bc09318d9069e5ea877b01ca31c410a81a718f22cf413b477b8a2a2e3c63e807b0ef6268463d477b804a1dea5c7c79b19020394638813d171e31a40ac815b18f23214636821501262f541a68a98971f1e6c640838901ca31c409e8c6d01261094642815d02ae31e45e5821514151e6e5ea80e518e204f43cd8c7902b205746368c69190a022c5c78bbb18fa2f042d0904d18ea31ec10480251f112f061cc8391190e2dac63f4bbb8f3631e40ae8c8502b22ec62128c68971f0d9c2128c7c8f371e6c5444b6b860a430a3cdcb6b18d231b4045815b190a03946388215027a16543b48c870f361afa5b5c0e518e204f47f0808d15112cf679e8048913f2b3463d477b827a3e2233ec18703a117ce1b28d1e8b330244636427782b2055444f8c6881cb2f54072877b18da022c0ad8c8502b231e409e8079008219a47f686c704ee06d486d817718e631bc33e821118ea0e641c58c870b32320213bc4a10ef503963bd807913aa274c011802518de31ec0bb81b7036a17cc13b80e514852b1e5048c78913b14d40db477b98da31a40798bd501161dec6438b8f02ee05fc6378c730046010433486c7113a31e433e8ac68ef72f545b5877b00462cf4637477b827a022c3bd87871f1231ac10c815518f12eb60488a88971f01e437f4b858926104a5b5c397071a0e4c63e8c8118fe29761b288a48ef7096c86d8c73042601e40da817718de06ec5ea877b072e29725a1c5a119012cf65ea808b00f205dc7e68f0d18fa14542978c87072e2ac45de8c7a966f3fa46374b33a1422cb639f80031e99297629a8c7c913b14bc0bf8c7302ee31bc00c83bf18fa109420e8c85190628bc0ae889d14ba0272594c213190e081c63a852f11392c8e0ac80e69637082c10c8c75190e026c1d0910e962f436c6394ae384122b1e2cb8c748ff707e40ea87fa957f05040a18c6904f231e255ec2070eb12aa6260816c913b026c6408abd01022f5404d8c8118da2aa46388075113a31f455f81b6913b31b45ea814101363204040807700e60d342128a95190a19843358fed0e7e1ba4108821318f2321c31b889d09792afe00c807706812af61c3838918fe434463e4aa98282083c540877b1fc2096c1c5838d18ee31e46428c87134b0b8c4d24aa5884a283254ec14518d92a661c58e909513168463a4a8398da206c04080fb04de09ac6388c79042a050c39f4a7f8286082c39f421184223eea40dca77103529ee1c3838d18fa31fc643852d21a129de0768c7694bb0e8431b84db0979206e1c289d513a603ec139826704d631e440d8c8107120e3463e8c87104714b48fb481b98da038c6418a5d00ea026c63a80fb05b20a241468829086a10dc41183c11035) (ReplayFast.packedGroup 6 0xd341c2821718ee0b8c6368c790286069463f83a5190a1dc431390f90e2d1fbe7598f188ed331f44ea89d30ed208dc2ce87ee8ed316745ea89d513a6165c2d08c871902187c0f3876918e51fbe1728c768d270d344eb418386a6060a10dcb430fde165c643869318e2147463e851510622dfc63f8393042e2f540728277113a086c5e7824b075207946428c6f00462a747c4489d8b2e321c3498c710a3a31f428a883116fe299463f48318d2631c42cb8c87042e0d9c640883101ca2f3c639851521a214a23f7c69318e2145407285970b4209041228c871902085c28e8c7d0fde01fc418c3a90f3632123f7cb7f18fe15844b98c728f370d8c63d8bd5153a2c6a349cb430a2a3c7463980e50b2e321c10e807f0d2631f45ea87698d0632141d285288d27087433f8692830306040db475f94622a9237fc20d1f751ae663e8c71041209dc1c280b501ca281c64383ad190a318454e90230e7e0b3c3308aa504b61da45ea46b3990e0eb46428277070a05dc0bf8c6f18e6081c54e879a8cff265c44e467b87520d0400c830518fe3c7474d86658e0631ca252cc770cca31d410e8abf0116096c072826f001231a4640867b1e6a2f2c35984a5230919ee04d80e5070a443a332c231157e096c63a8599016a03945048c7905b231dc137827104ca31a451e867b1e35002612d826f04d209c41328c69001231e22a1c5991fda0122003cc69029a001a29dcc83041a16641a7841f21de31c220fcc8321ba09bc20e8c6885270bf441840bb843a279a05cc1451dfd01a607280690442107a034cc6d17aa31d405c838501ca01fc05d8c71052601a433f8ae9070a039425e453784ca31da034cc7905b22f5405c806900de150c637852f217a39cc50a429398da2f541c280e5017218dc25e80e515d102ee05c80e520ee31e45748637070a12f205cc22b045a31c483b8c78816b005c29d8c7d017631ac05a8385072a0e3c29b8c84816b1ae4642853b18fa02d463480e5083a320c05c82770b320a4c6408c7500fa136c110821b096e321c3af8c72817302d463486e70cca096c3f78c790a7631f437f8fbb1fda240c05c8c71017631ac37f80151f3a428463981711d722ecc637906f03a60b5c7938c7492070ccc0248bd48fdf02d463480b918e21bfc04f8a0a8ccb02d43328c688a6f14dc63f40b98d72321405c822318e608ac64386ff043a31d42cc80b518d208a463c814d0ebe1cfc34f807d01ca31b416c814d155212da3afc0bb18d611c4294c56118fd02e605d8c6b0172005c007801513aa274c0da81b70a52496235fc3a50a6f11c41c1429381ca020413b807f073e3202113c595190102ee1138537190e02ec63880b518d2051c29d8c7d0dfe027c0728221192a0a4c03f809b19020e2463b84251f1e321412d825d134a31e2149c537190e02d4634853b18fa0eb48c14227816a31a405d8c710526097463c825b044e14dc64380e51362321435cc53b18fa02d45d8429398ea02ec63880b518d22f543af8c6c844f14dc643822d044e0a4a29bc0bb18e202d463481470a7631f437f851d072e14dc35f8c750b321ae412e890318f11afe35f8536852731cc1498c788a6f14dc29d8c7d072e02ec63880b518d2051c37f9023059e3f5c5968bd48d7314ec4ce8c7c8a6f14ec63e80b518d20394040827700fe32041cf91828177005435c80bb0b3242cc63a40bb81fa1ae405d80150a6e1fba4f9c39f09b612da05dc53b18fa02d4634801501ca0e141cb83950712321c6428c810456107c0de807f049e02ec5ea83e50cfe155235cc0150d7208a44f3ca090369277e31b85548d732eb463c852f0d7214ec63e8c87133b0e5c3f7c0b518d2051c33246b984b6436c6284693873a320229dc0b518d21b9c05a8c690a761fbc6388c7704ba31e435c86930a2a096c37f80e51206267463a82e3059526762cc86b90d26145405a8c690a7609744f98c789207087c1128c7518e616647ce47ef8a6a1a4a35cc6930d7232041c6852d190d1ae600b838513f91a4e00b8341073a320413b80b518d20e141d48c85029e1bfc39f8661002e106c19e8c8306c231ec5ce8bd48a7714ec1d48c85016a31a41c2814f073a320413b8665813e1bfc7c7453b802e0ce435c8ea70cce2f543498c710a7631d41b38c810b322e747df8c7a8a7700540728665043a14ea349cbd50d723a9c3338693059e0d0c37f87ef120631d4034866492070d9c1b18a7b19011da63b480448fdf37ac3b4c00303511ae605a8c690d721b9e0a08c6c8d7302d4634809f01b9199605a8c690dfe005c35c821d043e086c6388c7918e605343328fbb04ee27f464046b9816a31a437f809f01ca01fc0408c6d02823e3a29dc6e7190e14ec0db46659ff226747d8453784b606e205ac0170d72321c05a8cc30a6e1ae4643822118ea08b463c85990dfe31dc5ea89030092199463640b58d72321c05a80b313aa274c29246b9816231ac29b86b918ea1afe10f8c790436314235cc6b918e2005405980b513aa274c63b826f037214cc8b146b9802e1ae41c68397190229cc63e46b98b321afc29b80b501661bfc00b90230d8e0b3c35c8c790ed231b235cc07d044a31cc0ba8fd70d7231f235fc0b113cd1ae64ea89d30d7d14de05a80b3002e27544e986b90a6e31f435fcea5068114de29b8c8701ca1ae403f8081158e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be002809b19020124638800718d22f54004806f0102086434a8c870cb20102036cecd1d72045c248878480d30a4430080f28093002410482170ef50026004806d000a02740248c7f00d20802024c00718d20e4c1c8804880db00240348c7d000a026c6408387228a31fa034c00718d20e241cb8395190201266438069190900260038c690dce0124638800718d200140408bd51f1200040118f8f18de096c0044049800e31a43738005010201dc5ea873f1f763e243308ff9000601240d583430666145419f8c7c801305dc00280750369001e05a80e501ce293c004800718fa00140368227013901b60048c7504122f540038c7d016a0394073881b000a02044838654801302d407280e70012280463c4009800e31f405a80e501ce206c12d800918e201b428e8a2280db00140408bd5042a2a046378c6d02862ac463d90cb034a31ca004c0b501ca1284073400794ee02d407280e71036096c002808100ee27544e980071902026c63680fb18ea09bc135827304ce31c463c91f70412050c28a8ad0800f02d407280e7000a01dc4ea89d3000e321c07d827304ce208a003cbd519060d5c05a80e501ce0014040807713aa274c07d827304ce2a0c8fb83090cc206c400d801d008500160368c7d000e00141d48a9d190900160368c7d001200146388007030631a40a68c7901ca37b463982090b3209dc33086691ee21b1c7d682350eb214540e98c6f0cb60d020c1c21b190201b463e8009000a31c41048bd5016a0394073825b04ee19847b881a9035e000c28a90d1134231fc0c18c7a84ef086c640806d18fa2f5400485991679001e10d8c81000e00240028c7104122f542cc8277153231ea13bc00700da31f4004800518e208242cc82fd04ee3eea167c343114909de13b806d18fa0cf428a82ce84ef2f5400483430a85086e2ca821b18fe321c0368c7d073a039413b8bc11bda299213bc2cf00da31f413b85151a3d0b3e0038009000a31c41048bd50b322cca13bc06d05a1086e0368201859e31f2003c00704ee3202003c21b190a00240028c71041216645ea8201000e31e41c68a2f190d09de0368c7d04ee321c1c98c7f059f0d9c452427784363214004800518e208242cc8bd50402001c5178c78843700240028c71041216645ea8201000e31e4072838b07320e446408c8718fe08b47bd4201816a039413b406d840201b410d42779036039a100c0b501ca080412d8a0d0dce086a100c00518e20804640822717aa0024104821b0b3219541a48c7b069e320c5408c6f0c6a31b2113c51d04471654643421b80120014638820917aa166410d8c870a3a0e5c599421b844e08061978009000a31c45ea80e513fe1ae4643820121d631ca100c00518e22f5400489ff190e0cbc35c820118f208b410d86e714e231a2110c6370d75086e0028c7107122f541a68009041216645124201800a31c40ba838917aa0d3400482090b3228945ea834d0012001463882090b32296c0a68200800b00242cc8bd50436081411582230452321c6398c79044232041c6827718fa0d341678c6f02ee1c2400285150b06189c2b08c8518fe2ef44ed889f18f500165ea80090b32086c115822318e60884640827718fa0d341678c6f0462001463b841f0c022a7c2a94277800a086c1118c730456321c29a8b7f0a51001610d822b190e00241108c81044631cc1148c79040a16645ea8343059e31bc002845718f900161a1838d0b322f54002851521ba09dc0bb8bd5016a0074012801b18f60c6c0cf44578a6a1e6c33d8c848443086c1118c730456321c004859917aa08841a182cf18de31dc1b3837106da31f46418c7b171e14ea168c36718f90b3e01180450cd21b1c55e42218442231463e422184420b3c87d8c7e859f086c1118c7304561c0a110cbd518f60d24110821b044631cc0048231059e43743fd8c6e859f2f5410d822318e608a463c84a518d909de51a90348443086c1158c87072e088c004859917aa14543328c7f21f62ac463d421b8436088463e421b8436320407284568443086c64080e50442444c6424221816a0394212875e843700241108c7d043614542978c87041a001613b859917aa1a4c00e8005004a008c3ae8c7b18de1c0428881770d8e16040ce427787122f541a685990cc219ac7af86e908b9086e1108c7d001208c45ea80e51e1a31bc01186930cd21b1c50e81b70d6601fa004cc7500122a24640821b18e20874110c5350cfd086e5448c8104ee31d4004821b01ca31dc1108bcf05a20e141d483ab18de321464381711fb2085c16785332141088663b8a89190209dc63a800904360394639820f1f5a3fe4167822100fe0e141d49023190a14ce59b8fc518d1088613b8221043e321c63c8bc117890b465448c8118ea00245ea80e5179e432c1d18c7b18fe0846012818280131684004420184b6228c63441a584223fe47d84009801203948878c71190231f42cb8717190d002663e821b17aa27544e987690c32187400482010b2e16846438c810e2e31c485a9295034a14cc3f78c7f074a32143418c7305a214dc2e547ef97aa0d3413b8a2721e51c5e10b8bd504ee27ea100c2450011069686d902f0401002610d8597190e2f542d08c81069a09dc11b8385034a31c43f78c6f18ee0b8c6368c790012050c86d8c73152a3fb410841a597aa) (ReplayFast.packedGroup 6 0x35a460d0dd045d22be75d84fe9023020c8464753854a0a5a39dd28b1d92043a394c61d0c36416c289472391c2421c3e046918ea621ca346cf9f08e51a1e08d8b2e8c830aa43c545c38d1a1a42168c5bd0b6a170c2e4867c856b02cc59141cb8a6e11e2069c32f0856111422388a50672430c1d489b101a609340e582d10c82176415a88c1119a1a1c3918b30856b10ac2228447114a0ce41d489b101a60934861833d03960b4432085d907d20ad44ba83d70bee1db43b184ed0a7e259a15ac42b088a111c4528339075226c486181cb05a217641978b310ed61c9434382b514121e2a343c3d70946109a320c33d085614fc4528339075226c419785d90f2a17dc3b6876b102239f42ec864112ee15ac276855d24f5190615a90128abb0c446c342d18b7a18e20e5c447114a430c19c83a901a6061412681cb065e10ac22482d1116e179c2ae42d18892281a0e5c44508922522069c641088a111c224833901a61a1c39485d908560ea403e90c313ee0cbc168855d2336072a168c641088a111c22480cb01a61ca41eb85d908560cf42e483e9065e1cec1688413062214fc4b3856b09da1d02394c949067a10ac457853f0e5122be2ef89568e53126c1eb832f084e1c9c3b184ed129d158e2ef85e711ad15761eb849b084e1c9c39687631ce215742b18dde8d0f10ac19786870e521e562ec83d709362ce2394c49b12ae0f5c2ef842711d61ca43ca925e8d0f1a1c4a4473b894617541eb8b388d0f0cf4215832f0bb20f5c4a584a3084e1c9c3b184ed0a7e2512320c0d3088e0ce445283a9088a19044d8893a8c83112422388a5067a0ce41d489b1019619044be842b140e39fc22388a506720ea44d8844913ee430c0658641067a25f4503807b00ee01f44d885d9019610ac2e483e903a228545e18a0b115e3f9c39d8a0d0d0e05243c5473b943a00dc02c841308fa1cec08d87d8915f26c450a842b1786282c2e483e905aa288c3438a0d143a466c4574a23829204fc6ae4a1d952e43940304a1599b615846774a0d997e15846554a0b9a5a158469f48af96621dac73e88af2382238a503c9b1128125f64be842b0b920b44209831124f614fc4bb4641888e0ce445283a91362430c22285bd140e1904504ca0b128521ee43d897c940f032c22388a506720ea44d88449088a10ac2e480d31412281c20982d11417127c49d4a0786220c845034a0980f601f47f382d4940f282450340d3888e0ce41d48f970679032e06580d30035282624f897724f625f2503c96f24f609da44ec13f11390b4624b82d0940304fc7c84457804a115a323c0930c8d27fe2ef917e821b005408649fd853a2cfa395c0790e55208e1c78b62894316c4411427984f212824fdc1ed1dc104067b3810093cf02346a649db8106445a09ac2450269275e226923893ab046c79549d3851240aa0f1c57303c526c62478b26934b026456449a185362eba4cec57303c1265e2428f5a93230e3480d4987870a29e2086c00f0219068e24a81a292e315b4900472b85861caa0f1c29b03c51d162b58744920f12248b0490385fa0c1c20948a38336067c0bc91ec8d370d7c4f046879f961a1c34d41b588e206d244fc0391dc5227604292808c97075c3254871806e0bfc19346fb82aa37b20d5c1ab0df60d3c1a58347189d06ae0d5887106aa0d4462c48719c820d5c62541ab8356390a418d0091c25208e2dc85c70b7e0c6a40dc2fd1e711fee2b98a8e8fdf40b482b479b851e401a3cbc4b11509090e24e824285cf0b04173478780ae02723bdc29d203d1da62ef82a920b21e5c316475f9a1e039a3aec4930886343c3accfaf1482103a38bc495053a2eac85c4709888a2c52232c48302061192381c49509cd1c0605e92088dff173c7fe46e78546452a35cc5731d511ace24988708d2b17445c64683858e3f220d5c1ab1cb106868cf81a0835f0a6c0d7467f8106404233dca9b08ed13e627c81d08ccb23546924281a4fe0c22114c281050608a40c04659845206f232ac5db207118d60c88f408b333b2c024458d8336067c2b990848b0305040b445438a5e423a29dc5ef095a163431c4537821e04540ab8472894b129441e45358096075c581453386120ce2294c22914a1129686788368943056411482ca88bb0d9c4f0445786aa3b6c7f98ae2883f0e44732417f853605fa203c0ab02210d06019899085a30b44224895686370c2419e42d18fc6124c247894b08fa101c20289430856111c48984b50bb2126c1eb92050bee1db43b587750e5a1c9439e9061084e2d5408d834519d109de43d898684e710ec57942678ae63c7a0cec015001e0672113c15d0db5088e2b58d2e8437169c2448b3484330a7c09b42018926139a0f2c49f12e106d60ab91fa836316ec2e48280835f091417341ab8df60d4c62d41a5994e490c03f4183853e05fe2b9921081cb057425e405b8132016a05dc5c70b7209fa05ac0ab1fe101be04886fe80db33dc08e8c8880930a7417540099dfa004c8a64007812629d2002c06d04b60124638800718d20024002806f205e31bc5948b1680df0024037800480db0024002806d00df31d404e820d044501b60248c710012001c634800500de31e40368c73165231bc0bb80ba80db01bc63c804918e2001c6348bd5000a020405a80e502fe01b46358787003a008c63781e50331)) (q (ReplayFast.packedGroup 6 0x20c52c4ee3853648d2542c0951509158e2ec85628f2b10d43ca464b8106192a064c1770191313e21a8c4e876716f41d9410d802e043215ac275056933f610491e08a0f15ac2834485811a42b2139c48504e529660158a588a6b08c429a4a7f812229fa003c145000d032600880c88eaf05ec3ab49978ad6265a630c5fd0eda1b2c3a184ed18c234aa34ac5730d2933ee67d837d00f62e1c67e4ee1a31640da1d9c5c90766425a1f5c4ed1d1a0fac32b491b886e246a47bc7c5090623da10cc0d1092e086267bccf7106d3b3e2bc922c9d2303e47488b229bbf377c3ee4ec9993a2a64763c483125d3b1623f87da9d733b3c3ef4eb3873e0e8416a4d0987a63422748c0fb015203e273fc2091fed25be24f896e9ce3056c0ac863c9ccb176c2eb88ce9a230a6c2b98d1102691b8e27886e29cb34654499495f92be24ca724d14922f130d631b8c3483cb128c0f248c9a42a251245ec8c9087622f2458c5710b9e3b1a456c8b1090a22b2721c7e3091224e2720c8e109121f02711c83b090e1e824afc4890fb91ef645684890f791fc641b84890f411f9e3f387f112bd381621a8856916b22d4701c885038623a2346c48d0d19296e68881fa8d77328435d468d8b721a3243acd5500cd135667d8b50876b15b443a43b38952296c31e42ab887e17ec3bb86f10eea1cf42ed8edd02ca121c15582ad20e613541da83b31e4937de04c81fe9bbf120c49e4ddd8d921b547604dd1891a072a58cc2cd0b86380a0e1c1c31995097e598876b1cfa3b7c9168399055e1ddc37886d50eda1b2c1298b4704be2c6416d8141234936fe16385f1092631ac22281a48d1b1714254868d175936c614f86fe9b330efc519863884ff17c4144827e9aef08f414d82ea930700d44c1482184de03ca3cec79d020620826b7c15b050d0b1e163858b1f91353624a8ec69a7f01d45644cc38862330a25dc15d097534be18f91d49a5b0a2415f8d1d81c609f24acc9591099346e440843b23d534664a386091ede1f7a688cad903fd343624f8c249a1713dc0654c6b8be20b246354d0981862cd2682cc251bee3b724c0c48d0c3d06c60d8818092df26044b74cfd9c6a0e9467d4845a476211267dc3dd091e33e60e580ab08f133de242883a99eb01cc8f84cf3a17e121c8df4cef85920b1c66a4ce98ba2181c1ee85ca82030acc0804cdb81e609ac07d4cd587860f2c03f4cd380fe2c943c34cc3886a211227cc22509f132fe01a813299570b1c03f4ca585fa430a64fc4bd02ae11e264acc6f192a2bca53dc1fb14f607fa64dc04d0f75289e0078059144d32562b5890e9917346c2074c89a2da1d5224ec5d508fe127476241a187ba0682643c39d0a6532160ae807e97c7128c5f14c839f0a0eb48714c75889a31d41e0c3c109cd32062448b3a91f7093c47d46ef84a61bbc82c4c7f8582407a0d0c5d10c0e068263ec2bf00fd1fc63f384890fe131c663887ca98f710c448449178862245a48dc431123514162b585049723127466a47178e2e2e425f7cbef0f9931e6259910902aa38d263bc5d11b7d31d625784e098e70f4482e45678386159a5d5c493175531c6241890a98df1f2c243890c98db05748ed82ca9157237c15288aa98d712bc31e4c6986222b1a630c31118a3472c79f43278f220c9a627c47f24092cf693f85328347125c0d1870901a2111456384e709c200dc7e38b3c986b12bc1758bf184922fc25fdc6db0aa52fc67658b1d24312fbe21887d497ab176481c4bcf812e01825aac16516a91bae25490971a2211da245caad2376018208fc753054a3cb437582dd014e047c08486790915169e5ac85a715e52f2e160877a978707447c182250c752f066538ae922692ec61468e92975f0a6c17749279232486c4934bad895218e25d5c4a909c12e761a48db08f030bcc3c04b8f9c2a36a428e8e22971b0a74177464d85361bfa15dc64d05752de62e8849324f12d8e1a48d66969b0cb402f4b43826a3e8450f4b3f891e2d32547c575151d2cf609b8f0b02652ce614f81fa953f2a7c68647ef886a1fba59bc08b011a41ca599ce051a0d2cbe2228b8a965b17ac3014b299a0a37d420e8df8964f30bc8138c3496370f1c2d14b17953e342a220c49308812c462eb85db10292b4611282d0958f125c20a4abf8ba24904201889e957b2de46b74121957a048408e8cd2957b001408d8c9a9553075464f42d58c720b52552caa51bea084c6e24aa5840e08346ee47ed8fea128c3f64a9f953e109420d8e2e953f38c420e8e3a953b032c2084a9b8c7612fa54cc7d70fc232745884a8987120e341c38e56950b0e341de40af815e3492541cd2509fe144a540c28d0bda3dca53dc035033d29e61e685a294ef2a2c31f49d58666323a42ec9d510ba28920a3c13f028e33fa53aca75027e051c67d4a759a3233d2539cbf117f605045f741498292051c0a0814d1a390526539813f029233f2539ccf919e529961d3837c94b70554945498189462602527cf430bed28f61d685a2946b32946ce81d71b3128c624684a708ed289e099813b092214e2512c02101160102511c2071f75287604580831931285620b841b1a1128360ab83a51e02005c4f448958ad615b444a4a0b853e1f82504caab1869281e21983d7093626624bec5dd093a18b24bac63d0e7a12646124967a0aa2f8a46bc0170026) (q (ReplayFast.packedGroup 6 0xd24689475390a21d2c1a287b48dd720c43758ef118791c263848c3d069630ea384c34f20890c3e2e3830e8dff28ac74b91748d571aac70546eba0020d1461c46af80fa3f7a355cc3f069238522d4c7610e320c5428185a916b10f6e30384910dfd035619080d5167d029630480a518a23c8c1ed468791b24454474467b9d8e1f5a324cc6b0be212342548bad0cf60e9c1be86eb002e043a280c5f117590fb61ee89b505fe11e21f5c7a707b7120c42742a78bb245f20e2c1c5054d086e10d8af287b321cc343825485a30b4402e899c87670ecc3b5422b845618ea1d9c4f10cad0036006880e86b7461c45d43358bb217e217bc56b11650ab63b184e90a250aae2e7928504c339d4033425f9c3e16846f2417399aa334a08fcb25245e01fa06dc6091d91031e2de8f8315a218ea05fc61d0c3635f2052c437086a2432006c5db0bf21db43658255017a0034215811e801b029405f800d0a7e20dc8438f1f0fbd02960b980bf001a176c2fc876d0d9617d412a80bd18c202942ed85f90eda1b2c12a8495023213f42fa88750a7e0a7c06d8af3018e0fb48998e0283871fa419987cc83271abc0c94173801a02fc2ed85f90eda1b2c2fa82550a9a114c05e811f8bea0a4407d40dba3d63c7c45a40bf8bb617e43b686cb0bea095405e80db052202fa06dc11f0bb602942fc800d0a9a14fc0b9847d18de34642788ec50622176c2fc87730e8e372c92b876d0d960954016876b0daa1c1406d8333066a0d6c59b8f8882e7176c0528af3001a14fc2a6811f0bf21dac0b981c304be251c49d84f107ae45ea12fc56d0bb617e43ba873d184a126c155890a83871f2c3ed87df0fb213c450341738bb6029400685f90eda1b2c12a80bd091e2df44da80fd0bb617e43b686df0ea5047e052800d09fa0fa408c80c7a4ae176c2fc876d0d960954016876b0daa1b7c0e182a50ea6332c13080a702e6064c32480c6801b097c08f800d086224ca0c7c437122d047e12f80a5055a0bdc1d984c1023e176c4af8af2823f176c2fc876d0eee1bc436f856b031e0fac5798483023d0bde2ed80a50bf21db492b818b0232063c3bb86f10dbe1aac14f857322b10ab6156825f05ee176c3f38af307674674843915285ef176c2fc876d031e35248a142ad855a176c05285f90eee1bc43b686df24ae062c17b86ab0ad20a7c8ac42f7855a097c2ed88c915e50ab608c818f8bb63a0c8da80310bf21db427686cb04aa063c79f83eb07b20f6c4d640db855a036c130425f8bb617e43b686cb04be0bdc1d9800d2272068c3e28c8885ef17d414885db0bf21db4365850104be029417b86ab0bb615ac7418cf30ca90bde17b86ab8386201212fc5f50522176c2fc876d0d96097c280d139017d097e1d985f50522029412f84450926068c3e186550a022c645d58dde8a03176c2fc876d0e861c243b5425f814a097c28091a30bb617e43ba873d0eda1b2c12a8af3017a1f1c0e986aa8f8f111c5a8915322ae2d5449e425f9e3614044a88ecf04bd14062ed85f90eda1b2c2b5850123691f167bf8dde8f8711142ed85f90eda1b2c3e1825518e63cfa3e1c55919951aae2ed8c9522ae0aac8a943b3801a381214cc3b30b9502fe22280fa814b029414c86ab0f8a2384218854d017e122429f87c28f8b176c2fc876d0d9614fc3e283d110d51f1689c8ca88d571aac05285db0bf21db436587c70f8a336447847c78ad6390432a46ab85320294355470989da140c8e886568d57176c2fc876d092611143fc80bd1efe10541888e8d11ee1c2214cc299014a207a05fc4fd0bb617dc3b587730e8e1db4365825504a61d54016856d0a7e1f0c66c80bf11b623cc27883330d5645ea3e1c7c31e3e1f1a40fc81f09fa176c73785f70ee61d1c3b686cb0ed6094c29f8ac7234240e2563c255005a15b446c88e90f8213c4199917b017e1aae29183d91e0e499c3558192903f176c73785f70eda4684384cf8d0ea90a662a680a52342176c473856b2071029605282990e12068c73a84950bea14fc43a829f11f23c7c70147098346207a14cc709014a0a642fa8c610bb60fa447c85f70eda1d0c4738f9311b11fe62ed8d4e8e13029414c85f518c21c240d188f88e13176c14c85f518c21c242fb876d0e861fe2384c8e1092a0a7c09d80590e1211147ca8ac698c31254226910b176e04dc09984e109ce056c78589a9801e039a14cc5db1ba5029614c80a511c23c7c29f88e890d744cc474429991ca02942ed88e70ad609cc47040a58bb60a6473780a522410a664d480d10bb617d44358af3053246e2435cf2d0bf50a6624b8b7d136a03f42ed85f70eda1b7c2fa8f2d053221aa4dac3dd24ba38d24d4c8e705ef125c63040a5a3aa0c443a18d2b1a5e239a006c5db0bf21db4365825524ae00b42b584ed1d1a063c0528c970ec649cc17b800d0df210dc18b40a5805a17e43b684ed1d1a063c3b180a505ee26a44da4f35a1c2423c2d140cd81aa03345954f33a1c206ec84788789e5b0a7c795c4970a9a21d2168c57300ea091c16881fa9e47121c81b47f9904a1fe480b45fb8ada21aa1f5c56b0bf61dac2ed83eb15e53c7e1e991328af715b487a45018caa11f4280433589e215ec19a851e9b9713c42be8dca9e3718143fd4ec58eda1b2c3b591cb22f5314676287d88a0345dc188850118a13c56144921294b3) (ReplayFast.packedGroup 6 0x3c5407b8193055a0bbc17386110d620bb440082298c22173c55e80bf0b8a171c07582289003173c20483fb01e2142c51b46b181ee064c15682e70b722af4204925b05d90fd625e8a9114790b9e0c980f7055a2634177861d13a614642b882e719aa0b5c26a8757096a0fd228cc4450d66439c26a8fb287eb22846f28cb71b9e38646998e21010e081c1c8814b1e4d0b9e0e68e8710f10aae1da8c6e81ef17d40c980f7055a0a74173806681ef064c07b8575053607ec14488bf1f4206ba07bc5f503260ab445f81cf0ae20aac2298f15235e33542fb8a050eda1cb43d880f7140a173c55e85c50b7e171c2dc8229154e0bbc394880081ef17d40c982ad117e073c15584531efa28144e98ebb021e142c457831122ba173c8d785f701ee1db438e83f50a322fda1fac869146e0f441fa87fe8a3314644bd83d119a22bca155c5f5055615c4433851309ee268414d86b09343173c0c988670a26171c2dc85bf0b8a0ab411480e110ce144c2df85b90b9e17140c985c7055a08a427b81cf09ea22b41608cd5117a03ac64648bd807e006a0e5c48d0395219e2fa886705570a7415548678ae247a4433829b134207ea433c1931e2a219a456c28905d9219e457857103262e744338afb0dfa0a2475d85cf05da03c413a827b0a162fb2433c8af0ae2064c1448ebb13a60bb4078810f057a29c488e8a308f7b175459885db8eda1c745fb452185820ba2156c289032717d40c982ad001a147e14e8f2a855b14840c9800d053a173c2fa8571117e2d54156851f02690ab6156853f0a4222b443388bc855b064c2fa82ad053e3cac00682ad117e2d0a156c193001a0ab414e85f51e550ab629f85710f7a14848c585db0bf222f46a7876d23d6346c38e8cd306220fbc15647bd83261244006860711611cae2fa8ce68a43064c2fa82ab053a003228fcce70e560742155c5710555064e0c988370862064c28f87bd24e23d5a28fc1930a3e176c2fb876d0d9633643d0451f8bea10f428f854d17dd147e2ed914e87f3030c76a42fb81860fe466c41938a7e2c442fc876d0d9635c4006817f1a92074c27e825504a600b43d0883f107249cc0c9919b0762313a0c9c5f90ee61d1c2bb84f12266148428f82fb02e2064a6a4cd49107535f621f83b49ae3352429f8b111c4640e42b687fc9ac316848734d49801a440405e85d91a9d34fe2708fef05d9346621b8c70927724ec3aa4d178d5a2a9c0784d138c3a080a637cc6f206d1fa60ab807e8f3f17e43b686cb106e10f43cf82548b4f1fc42d387e899e7182475e8836997b076c65e4ceb9612286c03a81d09343268469f81d099cf15340334cd580c236542454bf797ee334e2b691eb214e21fa668c60907ea47aa667ce4311122bca665c3b5087a47aa663c62f09c133162ca81aa98c3165c63041898b96062473b49698ae225a4289854d1d7532ae1648caa993b26548f641cba0b6072c087807b06f9325e758824b0ca1325630d85a3078e154a646ca050ff931ce2b687b098db0e841cf863e98c3165404e8b1c961b3c5c6668b0c823f15cc08f447f88fe20ea45ec8bd206d30b62c2854724a1308e302818717852dd65ba8bc28b1f0b0c2c748bd917a40e2112c57300ea08fc1128a5a89071f8424189408fcb0f4c1eb87e491a70b0c1628cd52335179e2f385e311a511fe23f8838885b330c42d842d109524f604d83ce9153039c07948019006372440047c5915224f43e24c21866624b24b4cbed0a2524664b483331231249e4b289268cb3186c5958512845745d46368ed2800b32346638004837b06f432c822a983b0d042734aef95de138a602ce871e6218ea089c11302aa055c31e4bf997ee175c75c4bf795e619ee64e867a8d27008c3494bf59ae237046338d171bf241dc71e4bed860642525d6cc6b163924fe49a8481127d22f62eb85db117902960529036975746cc26a4b9d9b2a29e25b1d07b16b335841a98b62930b2e745ac8984973b389c620834f1c552df6449911a96b30d541a38c42958f30145638d5092db25a42bc896c861f17241874b558c0e3f9243dc65506b507960f2887a966f24cc2b7887c963301ec88d4b09a4ee07ea4b2cb0912ca0c544a74b09862a24da4c0c60713012b1e1a48d529277120c243893a930b311c1a48e2e92ef417c4bb497ba3c611d20f2c1e5093625ea43dc1e5130909de13b849b10f52af62b88512936b0c5449846b58a22154a230c13f0282118479486b491e326d4478834906a638b24dace2918820d34713490d991e2f5c1a48c8d000a243408e8cc4935b4014673834919d524f61a9834d1bd1245e8018bec921b333c1a48cd091e715c427b851291e3310c1a28c448e131c2447846298c52247a46dc8db18351d865fa876112191e2e488891311e61e2a486cbf917ed242e2498ea88d57418c35548f7983e0d1c60e48f39226128c48548f19c2a412461f48db9b460d346d348c998a642a462e48b5a0762f4c1754873864606aa435c2091061219642c884916122192428c49b1dd1213e16186508ff31fe46114831811a42dc11c481f9bc637841a48c2c8f9b1f1c3e645338a6214ca3fccdb3069236e23f4d10710991f363e68c208fcf2af480b47cd983a0d1460f47c78f8e0d4c1a68dae8f8f2e746db47c5985e0d1461847c3811605b23d3cc2718aa1584626476186a6)))) (q (q (ReplayFast.packedGroup 6 0xa0c2fe87770de21dd439e876d0e5a15a42f880a50ada0a9c16f83ef11e6144c0e881b70b8e13d415882e101960a8c05f81fb04620b6c47287c11b92238a1f7c321063a0fec1fb42df8ad20a0c1f782de87ef17c430285cf1fce142c2e543ef83260a0c0e2854d06b2038c2f88569058e02942fe87750e7a1ddc378856d054e0fb430e831d06421dac39286051fce0fbc1e883f70fb21f6c3ef88510f950fde0c980a50be217f43ba873d0eee1bc42b682a701c618142b482c707da187418e83211fce0fbc20185c502261b041fb8e1919c6156c0f78dce87ef064c2f881130b9e17c43028c9303de20840c443ef8b9e172c685840e87db0c8430285cf1aaa2c241ff867c854f17ec15387b086b307141418dbf03250ab60198cea855717f481b82ad0ed90a9e6828880838b02942fa854d038a0a9c8d782aa85bf144c47985c509ea2a72153c1c50a9a0a9c21b8912854f0a0c2a691af0926071421580a507da40a20e2c2830a9a15c405283ef038a0a9c188851311e613d44a5895512260ccc3ca82e112850a9e8d785f70eea1cf43bb86f10ee61c143b6894b12aa23b43f189130af60d641538c251dba0b7c0a88990838b0fbc141854d014a064c12d83f7235e17dc3b987470e0a1db436f86cb06222554476891304a613c41ac8333038a148c924907e87ef15c428985c5165d0fbe8d785f70eee1bc43b58e7d0ee61d1c3b686df0d96153405283ef0d0e498c1ec87da87df46bc14184930a9a029422285f707db1dac73e87730e8e259c34342e181962cfa156c93b18a10aae15687670bf21db43bb86cb0dbe1bc421a843707b21f42141c28303260aac1f682e1086a0f5c497864912610fb61558283032617c405287230bfa1dd43bb873d0de20fb432487d71a0a24c21f6c283125e0f5c170d13312690a0e15581930bea0a0c7a280db8c92036a141c431050615d42fe876d0ed61c742ec82e085570aac66191af014a0aac2fc87750e7a0fb43918939126234343eb43eda35e0aac2fc876b0eda1c748ae82830aea0b861e98ebd0622144c2748656855746bc05283ed0bf21db43b586df1cfa0fbc23d82e1125e0aac5f184d4855724bc155855907ed11ee215848d08f6259c26ac54d11f111ee2a6891a87df10c41f6c283235e15d405283ed07de24bc26a81030fad0fbe2fa80db0bee1db438e8ebd0622144c274847a87db0a0c1f691af0aea02941f785130e5213a407e847b09ab1c8c348893888f717dc3b583f987a6195a1f7c0a507de0fb430e91af0bee1ddc37880a50e4624e4141864120b2126411884e3134a33c489843efa35e0fbc7208eb91c8615e490543ef862217dc3b6871d1d790fb68d785f70ed60a0c2ba85cf13020fb428984e907de24bc1fbc3d70cad0fbe2fa85750a2613a42e7898101b617dc3b6871d0ed63af41fb83ef0cad0fb61418575117e0fb41238ac913390fb61018b9d15910aae4ae913b0fd50a0e2a682830bea2454155915d206d0aae8ae8d1b07d90a0e14181930c920fe466585d905550fe62fa80db07da40da141c54d05050b8615585d50bae390c3f983f912d50aae33d903885070a0c17081930ae2144c2fa8915094246bc22984f50b8a0aac26a81ab155a24148a68a9108f62e1c01f8e6916550b868d780a50bea0b8406d84d5199640e226ac5f501b6333c88383eda3d6457c63942e18ae2173c1f6428385c20c442fa89150bfa1db438e828285c315c418880a50b9e46bc3cf82e107db0a844c042e18bb617da141ccf30b4d079603e8ef8819b171406691de814b153405241af851206ba052c193014a038687182c10b2e22b2052c5f500ce038412280a483971d348e383ae81c713545a88b8105fe33ea052c193014a10ac0e583ed0a7e0a242b8827501c2079417082830b42165c18e874d01f203ec0718cfb096a2bec1d78eca83cb0ab490882e91a320a8c0f243ed8396358407041cb814a17d448a80a51996029421580e1123640cc23e910c81c317d403381930d6202940c980e1039610ac1568275131a135468c910c855b10d421b892483cb3f3c781857903c909d66be888083970a2428c40e18326038407bc29d1ed103862fa80a5122a064c052842b05123da430d861d09ce138407c839f154e038469f905b150603ea052c193014a2f2c05280bb8bea019a052c53f01ee091407b81930a3e064c07b81cb1ac20a242b880a50a2642d42d085971a5a02ec25082e124222bec25a83af198102961448bcf04620294202825f881603ea052c74d04be10240788aa707da029468b8c7284bf385461f82ab069a097a0e5c0f7048a03dc0c9851f0396457413a80f70b9e17d42b885130b4216fc2e385b9063646bc22981ab076a2bca141c2e90c36144c86380ba83970ab413a80f7179e064c2b888bf0482144c28f81b70b4217142e385b909ea02ec47d8283067a0a8c0e5878b01d622f23c5c5f503561e2a28fc59721c509d61568275115e17d492a43b3a506426c23a4275855a3aec8f488af062203dc5e78193048206dc13a861d05c2232c2cb85a11f92138c84d8dd10f7a46bc68b85f70fe61f941d942758ae2064c2e78981238e0acc17485cf0ae22604078827504f6142c4b442e7a3d223ca07bc53f0bea03dc28f819305ce1ac61448bae8a33274c24984450d66439c1cf85191a7e426c5c042e78326) (q (ReplayFast.packedGroup 6 0xc246cc4701942a2a7a373c80d10311b7e6158ddb0692375a294ced30a5245d2358c347185d1a466b18d690692303a346ceb11df51a1e03a8a548cfb06ac2ff831a8cf72f5c090834d191d19662f686028c8332d45ed83491965186e6708be70692337a2fdca2b1d2e18e206ac0d51afd176e21789108b8f347c19f8e9716b916fe0028c8f068a04860908d230242324466445ab98c623241a683531c8913de2ba84f7032a144a0c3ce9d030d169e24f85988b4b1eec11b84be819315c486380c9036d16662ef918f1b0a44522c8c3dd0c0e17448cf91c8830306dc8f981808a3f05dc28f453b9116030c3dc45218ade14ea13ec29b0a4106c62f685cd036209f22bfc9ad122d15ee30d82ee857f0a7415f82e88abb15bc2ae456587a610bc8cb455d832244f22adc3d30bc616aa0c3c1871611156661089888a770644835452383e6036a28fce9b1e32168a28cc07900f61642285c2c91a39121e36586df090d13e619c89f707523e2a27ac4cb237d04360868ba689d3006488f448784aa1c0414b43eb845217d427e83eb002a0f64122804905860b1424385ef0c66234c2a944878ae60914328922902f22f0a10cc24502fe012429c821887d700540c5884320521db43a1901687b3066c00a42ad8de63ee214cc3eb090e1e92114c0db03c3062c2b58f4681b7005401f80db11ce1f740f0894502ca468c274829912a210d43f78fa709321b9a0f0c0db007e08a44af8ddf0c0e13a414c81e0845313a401f80db053225443ee8dbf04510a6600a803f01b6239c3ee81a5205107864a885f1053106963b687770d961b7c37883d883130ab40f040db81b615ac0d240db81b645742b58ea1206e3b541f9883681b713a42fa818909ea036c72144f5831213a42fa84f50fc619242b58a9889eb15ac76a80c3106d062627a8609031113d62b5910c834b17642fc8e8d09da069214cc5d107ba1a3414c44e9802a003226ad0390b4a3cba10dc0c30435061653c85a3078a3282063c185018d12763028c7688f715cc5e0445da1e21cea22ccff523210fde24684e687db024c52443db8b1216621acc2451a2109fe160827e86430a7c513410d86922e6207ac13b015614e200ac03f021a00542fa80f50ae609144fe8049058a0b0c58e865111a617bc2a9431d90f640da07ac0f505bf48ac3fe42aba2d218e2153d1bf149d0a0e2fb8b710ed90056141810d002a064e1608a1e802b0434141813503c617d401f82a71c4600540df81930aee088a0c9c5f5054e436c8cd809908ba0aac16f40158bea04341418135007e0a9c18e85851f0639942a98015143e00fc8d185f920721db40c986cb088e09545918ef2863b17d401f82a7026a436c0f1919b0132117415585f505bf154c4698a1e85571b6c27c912c854f0a6c1538585186a46042a942a7848a15cc8cd8a79078a0f1c6508bfa85070434070828301ea00fc8b68e23245619543fb428381ea0434141858f0a761b6c7cb8585194217641628ae9049229e430c84e7085617dc3fe86350ed90a0e086828305860aac07a87f112e21e6459d87fe850717d4086803f05060a9c2a942ab8d66439c2578ae8854f162c1e382a717e212bc55142a785d6187463a42838c7e12b42578ecb192a0baa13cc5970c7d08a659d8846838b10ac634410d821a210a0d2c76d0aba1daa086c10d026a06fc814876d0dbe287c15182948327455c8ce890722a506263f8910c825b2f948b9849c82570a6c1228f68821b03d4086922b1015043607a92270ff903d601f883c81ab30441a48d80819f034488040cd936a251205dd27f1f85029614e8b5480b30a7c1ed403f8a7e15340c980bb0c0a06940e285f50ae200fc3fd8db1117e029428985c50b8e13d414f899d00b204b4098857f0035029630287fb117e36c414f85710be2173c5e1899d03f601640988a8724aa165c1318fc8807f15c40e2803f014a033428940a5807e0c840d281c5032602ec2f885f51e56033c16381cd014a15c42e780f508562c542e285c901a903d601f81c501a20c7419081a5032602ec2f885f51e56033c16381cd014a15c42e785fd0eda1b7c7f380d50b8a13dc5958b15036e15fc15880fd05460a5a06ac0d1058e17c430281890b960fec4bc8c97229609e413480f4819f043406a8b2b0cb233a418e8fe6807f06942b8803f0452144c27485f5122a3b8444083b50ada2214503887e807f15c40e285cf021a2d5411486590e52033c095803e8453069467b8311034a17d448a85fd0eda1c7481b8ebd23d502ee05d81c4834b06940d181c4834b07142b88229032617c46358283117e0b1c24a86051b6202941538513036e2bbc2e382ab08560692155c5fd0eda0aac2f88ca7058e31ac03f81a505620a8c4e48eed046229e2155c5fb11321d52153c1c5045212542b881930be231ac1418ca7058e18146d880a5062201fc0d2842b0bfa1db438e8cd30eaa0a9c2eb893e854f17f43b6871d19a61d4481c8899127e13c489982a70aee3f2453c82a304623bb2153c56508b20f4c497428389522c82114c72b038b071421582a7050615340718d1917a907161ac8193050607142b882a70be20aac071921107de2f6411442a7832607142f882830ad20a9c215854d058e0d6413a82df0bae44cc6a783d1017a1044207861d07d90b7e21a8946854f0d640e28193058e) (ReplayFast.packedGroup 6 0x366c00382f1010201cc57e8aff0e1e368c1c483f71b5a0834542841d14ce1c446808021004629fc39f90d919ae35cc6cf813f015209ec6948303113e11bc05a43f78136369c3878da3071211ac65182071b52306c6a080971b36001c03b81491b3e18dc4ef83f701c9052653f81488e1f1a4c6d0807713c91a4e1038da9183611ac6518d410136369c26780971b36001c178806f0e4619ac3748a850e5636b46d283050a5a28ca235cd411836007c1038da9000e0bc404d8da7099e2b8c331866b1faa1ba4178809b1b4e02040399083009e0edc66b838708d514960be8cd6855b369422a8387055a4312203c11d08aa101c694420782c6328c1038da31836026c6d3838905e202046f889da838f328c60d801f0136369c1c482f1010206cc338870d0e2a0edc2608eb108aa02040399083009e208c2924163840e368c00382f10136369c0408c1b00de36840b186930086008466b836f0f91058e04d8da7000e081c6d1806f1b420e2417880810cc219a433586c70dd20ef42608d41012e366c04d8da707120bc4040836f14fe367c0e38dad02c636944388511007e152c41a4163841a2b740b18d74838f18dc67a406f9836368c1788081004a010c330866b1fda1ba404d8da71a82025c6cd838905e2020457e8aff21020ef46d284c1036a34a409f8a7f00de288c6cf8dad038e365a23fc47f0cd5081e003807715fa2bfc1034533a1023692103c3690a6628aa003c0071b56026c6d384cb1a81001e6d58007040e328a0d9c2f10365081e60d8d4105e2026c6d387710e2a06ce7f689da800f001c6d18c1b0136369c6d582f10366081c6d041b3871606ca103cd41012e366c04d8da705e21c3c1038d968e1f00dc04d8da70e1e1a4c0f690c88d27306c3498d728e1f19ac37482f10136369c1c5870e800f36ac003809b1b4e0e2c17887f30e2a3fb43fa8d9b012e20061198ca28feb083460d8dad0136369c14992471b411fce178809b1b4e1c3e04083b6800f350404d8da71b560e2c00382f10136369c0408fb885e3026c6d3807706860bc46d48351069636848258da28a4b335c235c17d1b490bc6178807708d62b346d0446b8136369c185c35318350bc604d88da838f2b4418585251391026e04d85951b5905f608c811d1a5202ac84e4161884a03ac680409b98360264651801f010205840e38f790086071c6d1839708d636ac04d8d9b041a3504040866102fa1cfc09f8d28838f071c6d4846b1b56136c04d8d9b041a01dc039836514560ce44f988a519ea145417884551b4a18841c9837921f21c3a235cd41028a026465183990102026c6cd820d0fe508ce4ed8c1a838f05846d0809b1b36083460d80991946007c6a0808106aa2b8c33081c71b560e640a2873e838f02646518d4102c2368460d801f06aa2b8c0be8d29023a29620bec6631faa198404d8d9b041a306c04c8ca3003e3504040817d14fe1cfc6cf81411a0202c402781191d9905f61cb83931b463ef46d241618136366c1068c1b0132328c00f8d4101022bf457f915b1b460e5c2358da9069e2b8c33086630cd229fc39f8fd50d8e367c0a2813f028236ac6948d0102fa35cc0e381db02c208ca0bec0fb016201cc86c82b504f6290c181817d1d3a2afc23791f288d7456c6d183970136366c10685770132328c040846b0fe51f2620487c88fe7404460d446b9a8201cc03a8afd15fe05140a1813f028236ac6cf8d291a02136c4f981b5176e11ac237827b01d62a9c3c291911eed1fc62f4917514a218ea0a4c7112199051e0a38a750292349c7c08d308fdf06443f5cffb17491f966f690ed1535040603881011f021a62230c4610d790a5624991f88017182c3728e9f03163a2c14a8231037e002a3f1cb5f0c3d1f6e03d84ad14ed081e10383ec8fb3022c4dc47d79162154a3e8c87310591f2628883228e031c0458b45db8bb624da20fc5f100190cde17a841f2312013a023c39f1909002e2b98b3880070e5c28e80471fae002c0018855066d1f063508f6b014e04243dec45509691d4e4c1819885670064302882d0f7a1d4c03882b3059a3c4c7d0922309d2196c308860f0a9621d41ac47538c0e004c00b80191d6e22e488c87528f7b181c3068bd32076463403845d78a7e3652036c54b0a9a01b401f891080db062c036854b0a9a14fc12986d30eee24442fc90290bad1ec647887c505b22d8a2ebc5d712551bbe49686ef11bd006e0cb8195003511a60509090861b1fd43b487c880db18142b885cf228a1ef400b82ff061a153428987b10a960e9483c892308e211a42598d5503ea3aac0368c611f9101b636d90dd01ce003414888b7141632c44558f79158e097403647b18ae2144c3e0914b0c7e16542a58a1f052200342a687b10fa21bac45547d18a9a1ec4478882c8f7b1ef41be47c18cb6248c3ded1ef074e18fa3dcc9290af224b23d8c53f0a9a2dfa3d2c51d072e3f6a394c38f1f75150e104906c8a5305c467e82090351135633b847f8dd21ca20e2c5430a51060e16f81830346034423f856b09aa071481b479f87d60032313c62718a91e664d284f68f2b0b34038478b967a0ce23b9c72b1cf243123b3c9c117791d4603a807305951d1e2968e968e77246c461472d8be212fa395c3870ef11ca61a280de8e47009402192470116351238ed1f31d391c164b789768613))) (q (ReplayFast.packedGroup 6 0x37c65185a11836366c053906881bf02d406f8000816b001c50d8c1b1946000405a80b70686001c4ed80831fda0dc41b38da91b46105c6d5859b0b4216546cd8dad041a0e5c7dd813d1ef60fd4163911a816b04bc05a812581d636a206fc033178e274457e8aff13b102d60978c1b01be36846d282f5000202dc1a183671b460e3c05a8ca313b6198420b86f31b560de41cf815b152502d66d280b700020d9c6d1838f01be3684003812f183600941a180b5023204946a08d2901162b8c22b813f0cc236ac39f839f02b6081403f40b5806602d4869812f800202dc680837106ce36a420e8da281bf00041b680b68003369c06f8da902da369c6a08093055a36ac06f80b70686306c00082671946276c09480f90cd6056c374817d17763692000cc1b1b4e350404980df1b5202dc1a181190252328c0928d29027e27d43528667152a35cc00080f88253024c4ed86631faa39b2000c0a90232306c1568dab0252368406f8da91b4e02dc1a180b5000e2bf457f8125025e1e0c694813f13ea1a8c3508fed1ed62b8c000810908aa3a8c28889fb03361c745268a7a855b35046d380b7054b0d0c0a4c06f183504a606f8da91b4e04a46d584c70716306c098d2470cd61ba43bc41299a820c4406f8da91b4e02dc57e8aff099e04c4680815b18360dcc9238eaf0cc2199c22a86f314821a943b981291b4a34a418290d108da22747528ca300663f9a098cda701be36a42678093016e0d0c09881491a5202ac0ab90f7055a04420a4c1310292369c06f8da9099e22746518267800e286a0a4cda7016e037c6d484cf01260d0c50786a8826305046d380df1b5202d408c89f50d461a847cc8f6b1faa107447f8da319460ea40928d290f8223f48d38e9308aa12dc0ae8d9f21720a9485d40df816e037c1b48da282530ea40da81571442369206fc0b706de35046d38c1b012602dc1a18da1248e19ac37480de816f35040948007029202d446b80eb1a0202dc4fb8da3084a3bec6d540b7983602dc6d08da7061636846d392470cd61ba404580df1b462294299412998360c0c05b8da1023204a46d3813114d6328a098c00715fe04bc092813082530c0c0038aff1836022c0948317025e04c6098826713790c5e05b8da11836009408c80071946013c3388fed13b627847bc412995fa2bfc094812713b90c0e0a480b508a50bc66ee8254829336a405a8915016e368474981490606369c25a84551836491c33086f3218a36941d28893097905266d58da9082e15146d1833f0c0601ec2f6911a816f05246d182f11b5202dc17880b51b52245432c8b7c86073a4c4498a9085e302d4229827b8a960c8a126c34f1835052605a803b138902d60a480b501f108ce20d8a131b55071e923866b0dd21cac0b340b5829236a405a8da7038e081e1ab8c1a838f05246d480b51b4e071c1038da3049a36ac26380d1114a08ca126ca1717023aba119cda51b5626c448e91292049081e0a48da9016a369c1a5882d038f05246d480b51b4e071c6d08b8106e6306c923866b0dd205b43958eb71b49071e1a181491b5202d46d3800708060d8c60d8da3038e328c6e38a1a838f276c33586e90367191c6a0416d899e35020b3c8a51b49052622384091b4202d46d383e90292368c4528c1b1b4a0d4c012924705ea1bd20a4c4091b4202d46d383e9068a0bcc60d80250dea491a05ac007016a278477d8da31b5605846d58da3082e36a205ac1491b4202d46d282f507d2001c1a180d11436328c01583170df219ac11940b5800e0e6c1e78dc3073605242158b811d6e368c20e80b51a0105261b680070d36368c2048da91df602de20b8daa816b105c7568daa8167456c6d140a783a6075c0ed8d97120235ca04dc089209e013a003cc1b000e36ac6a0809b1b4e0bc4037c1a72145001e00382f10136369c0408d41038e02cc6d08c1b0e46009433086630cce19e47ea86a5016a34a403788ff02ce05a465184c1012e3ac46cd845505b204246cf80a7029101be0598da105e2026c60d87230cd61ba433386a5000e35040e38da7010206cc65180971b3601bc75884c1150a05b46d682d913be367a037c1b31946350405a8d290236335c00380ad0166368403782f10136306c39186610de6081c6d38455218a369418281dd01a62e0205ac0b31b420bc404d8c1b0e4619843798207000e369c03980b7022243dc05a41b381663684178809b18361c8c33086f3040e35040038da700e604740d98d291b4a02dc08884552189081e1038d29023202cc6d080071a82071c178809b1b4e020460d8723004a29ac330866702ce328c33c86a5012e05a46cd84c105b23ac46cf8455056a04240538d00840f04640598da1000e35040e385bd0b920bc404d8da7010201d457e8c1b0e4629ac7f68ca3012e01bc02b8d9b08b23ef46cb8da5070e288a059c0b31835071e0a181411b3e052615a8d00816702cc0a480f88367048c292414985e20dbc41640b39a82001c178809b1b4e020415a8d9f0166335c07d802121d2010c6d186610712071c04b8a7f1b3502ce00380730166039c12682b51b3e3504178809b1b4e00ec0758fc11fce36a46d283870292046427f8319105905260a1809b1b4e27d40a486a31b3606cc04b8ca2816b11548628da4800f1a4c6d082071b52306c2358ca31a82026c6d384cf012e) (q (ReplayFast.packedGroup 6 0x335c0548da1005e020c0a2806f1b4a05243948fed0086306a003c00715fa2bfc4fb8013178e278402e8f0b246502de0378da5015236840418391028a02cc0758da8816716842ca80b68153000407880a9183602cc694808b024601bc6d28083072205148ad8da3066604943ec9023093e1cdc2ca85831b5904960a98007040a01fc1d08dad041a05b2059cc1b0002335c0378da50106117c42e40a9815234a40598153183601bc6d280830002335c00380210116010c3308f5f0172081403f83a1073a36b46d1857d22a102ce0418d01084a02ca054c08300de36940008cd708be02a2091c00119ae046409189a5194503ae60d835501163e1c0934083825236ac041812511b636ac07580071d0104960928daa8137000466b8123013505260458c1a824b03ac4164109814e306a075c36f06e236840418da31b4e024c60d80a388fe491a041c06f1b4a001c8748da10146369c04980830686306c923866b0dd24202041c0070002028c87483a906720c1c0758b85010503ae515854501d503e664f84b481d70ea419c83070026001c00080a321d2114c59f91df096e01740ab8ca30d5a026a051c3a909b6424a037cd4101f236840758da700de0e8c1d28da31b560d140a4406f80de03ac6d38d410002335c09280a31b463adc7de84551a5202a65008c1a8147306c0758da7071203e46d082f300de12646a080930002335c0178375248e2ac433086790bc602a426084cd036a34a4051813f02360424321846307ae13cc39740a981d6369c07c8da1248e199c352838900de3504049800119ae001c054807f040a04c4694847106fd04c609f811b0fb101be6a080eb1b4e03e46d08dab18360d4c037412581f236841a18345114a368a075cd410252297407540f98002335c0988ca301f2026c0918d4081f304a409280f8826304a41b78037000e017454b82ff15fe0c945478870825f11c40ab870b0d7d04a600080fa81a70f3c05ac4930645026e05a8da91b4e000466b802701a636941c382070135034e06982cf1b4e35040948c1a81a702d46d48da70002335c0138da306960e2404d40b58002335c0138c1b01a602d2092c3611149034e6d38c1b14d636840448afd15fe0d0c46d82cf05fa261c73686770dd20eec260874d0a62149c2a282fd08a60fec06985ca81f33504075cc1b01d6368c0008cd7011603e433386a5024a04640918ca31cd611c46d58425154e3402092c39b000e04941b883ce824b130426d8169028a36aa07cc001144a335a075c00119ae34a4051811b027e306c010808b01d61a8c3508fed1ed6010c08480df1ef103ae60d808b0002335c694813f023610ac1cd83b106ea001c0b484c1079e0d0c39c8a0081bf11541bd40839b4e020c17e8363114a36943a68c1b011e130474a87131faa037c65180372041037e0008cd721063502054c00119ae056c0ab8d011a8234a408d8580814f491c80c872a810736846d384c11836491c0e3866b0dd21cac6d2854721a1000600080a701d603e468080a901be369c1008c1b010604ba06fc1251b460e740988339024a368c06f80eb014e00041838b8b11ad04c61e3800081f3036407580f8825f07746514127804a2b8a092c0eb1b52037c6d08347014e001c50d8ca3024a36940938d01183629644ed8661082e1bcc6d588231a82056c203412781d610746d44125800e029c50d8ca301d636a409380eb1b52037c6d080a71836105c6d58ed9025d02ae0558d2481bf03ac6d480a70002130406f8da3024a369c4d28ca30262306c4ed8667082e10743528dab1a02056c6a0889d170e34a2098c0df1b4603ac1268da8824f1074680412581be368c0758da9014e001c1a581250e2a3fb450d8800824b037c6d180eb036636a206fcc1b01be456c6d340df8262328c092808381d636a41ab89db0cd61ba433386a50106029c00084c1076e0e2c1c38dab1b4a43dc06f8d28824b0bf41b180a91a0203ac1198da881d7049c09280eb13e23682075c001183604c4651801f010603ac6d384db1a8236ac0b08da507220bd40b38d2902fa1c347f6881082fb02ac6d280a706f2115408a416d8b42366a0b3c11d066d05860938125114903ae0928127183603ac1c381668263001c0538a1a824f306c6d181271b4e236c1c480eb1b42023c05380010982001c5648ca314c2276a093c00109b636ac0b08da2824b113400040eb8002130409840a795fe2bf400080a71946001c0198b4c814f000408c80a71b42306c6a080eb1b4e05b409440eb81d634a40938d411836029c6d08001092a2bfc0be8da908120dac092417d81060464260800722b6368c1a789db0cc6199c7ea86a502d23b6c0a18dab1b3e0e7c37d8a451b2e192c6cd40eb9a82306c0538da100760004260889d0d463fb44ed834302da03ac6d4834f1b4612e429f881a81d7000420484db195e36ac07582fd1a0210946d1416d892a139c7c590e911b504965b68322816f36b41068d9a814f029c0428d40814f000405b8d01005604642608c1b14d6369c6a08141147616840538d9a816f049405b8c1b025f34a400084c106aa276c33386a501bf22746a040b7823202dc6d18347005602d460d40b79a8200ac08c80010982001c02786730d4a05a40a281431b56367c1d48fbd0df628bc7bb40b593b6020c5084001816a046400080b70686) (ReplayFast.packedGroup 6 0xe041bf8c590b2e41bc5268019002601f403b8c5f18522f7c828824b042600ac0e982b68157302400d8c5d028a00fc2608149015616842cb906f149a316462f8c2917be022410986748157006c0a48c57007e31746048571098230c404880ab18b2168c33783bb183e1c4410480b8815700fc62b8c090122006c0a48c5d028a144462580930982165462f820d015604644dc40ab828a26545ef802b147e059c5f580ab17fd024e00d86b280cf32d47088d531c2e37346f18e07072205147284047a302006e2b880c90a96153429f801b02ba12bc28c8a1f008e136c2d1820704b1011e2a5801b095e339c83c815d00e2032450f853f0a32056c03c854d1456011c24c85710b9e019c2d184d91d1e024c01f800d0ede14447868bf51c4a103448d40938906254c50588eb1652024c2ac83330c51024e6b682d91c65019e2a5801b095e14fc28c82071081006e00d81c101923ecc8cd853f0ae20404103854b12a61534049401b8a7e15342a580c90ae212b459280670b46162c58e86310c6e35dc099816d0c3a139c873842b0c0a28ac83c84990b9e0604158824f003600fc4a9895b122213c44cc401b8a220c3c00d416d8b9e15c4064854b0a9a14fc2d186310c0a0cb4515927916f2135c0b689110f963204484416d8c0a15c40b68b7503fd05b62a685cf00aa33142888a8723d20b42099c00d1081019e064854b0c0a173c26d84d903961ae4033410183823ecc2d140c98a962104080853f02da04cc0f580c882db14fc080847d008e1264006876f02da46bc444903882db00fc080849500c6136425684af058e01fc04e8c61040d040683c85f50366339c2aa8061007e04045b6816d054106ce0b6800d0a7e00fc2b885cf0c0a12b4257927903960b1c2f884e700fe3c340d989c9040e168a0d9c65b11aa045c15882a10b923f9c44f8cbe82db14fc01f85710b9e24040998605095a12bc0f58d4d00c605b41e6809c82db2c74650807f21c62302099c54d0a7e00fc2fa855519ce01840da81c7044214640e040c98ae2187426c82eb000e168a023c1330aee011c103854b0ae2093429f89530a9a41e4515816d095a12bc59281b309ce079c28e8001218e3cd410e83ef0191079e70889730ac237320d9c53f0a9a28ac4a9849309ae099c000851d0bb638520b6c5770a7e15345158133008e081c119816d0a96254c83c87b9066616940d9849309ae25b42178e1483672db40f38dcd0ac23842099c24d02da15dc02382070466152c148825b0ae214fc4a982310a9a173c51582a50546057410f826b04da06cc23d9071106a12b403f808121ce130415681190e0603bc0998117013e3aec5b18761028203748298580855b439c150861f09ae03cc45781aa854b011c2bb853f02da081c2a582910a9a3f2412c4267843a032212cc09312a509362d0804682db152c2bb8047040e07ac0b642338c0a152c0b6c53f02da254a103c54d20f200fc1038a4d0201081e01f818b040e14fc11984af246d08ce01f818b164a12b491b4207807e293411885cf040e08dc00687bb0e5a14fc2d0851111aa196c19d84bf0c760a8c29c823309ae2db41508133113e0ff41f3423389ce06ac23e83b51d162362103c53f038f00fc32d833b03d6173c2b88d4d149a168428881c70926135c332862f007e196c19d84d703560ed4249866508fa235408887cb221a246c64941c7807e14442d085cf0ae2353417281c683d712b42578eca808f15dc83c85710b4629e429f83c509b2011c103864d032e00fc48081eb044315c42a6803f0b46062c29f84db0442056c07980bd0466244c8d782590da61ddc21b85f68467405481442218ae248942d142078c0a3fbc03841eb895e072c65088c115d1065e2a5884082db15e44ab40478aee15c42d184db0a96011c033c29116f9011e2bb85710a96168c26c84db078a14fc2a690790932173c0e58067008e12fc03c815d02b601c43f181eb040e38944bc834103f2062c2868511032e103406b92410ba6422c0b642079e1a06dc3cc81f883d707ac100c03f1081011e2bb85710b46072c1e284230aee15c453c854b0a9a168c0e5806709b20f142e7804705421f8a0b6c95302da1ee20e5c4af058e2ba20e3c6eb076a31c48868912836b181c57d81008367255c47585790bba3faa0bec6c1075e072c2508512812708c424c809302db16644ab4093812624b20b4c5bf0fc105863ea8fe3123d054e07786ea829331741c88c5682531fb4186412792a60ccc41a412590ca20ca091c7f70322204a084d20d10c503ae8e28ad6816f42fc8df8165251102ce92989c68153006c01f409b82ca3e9c2fe82a312ea1dd2049c76911bd02161b1874c810720248e288f480df0efc93f91f6800300046a04007875a0882000c083000e369c265809300de36941c881450cea001c04d8ca3010a368405480831b4e132c049806f1b4a0e440a280b3000232946d6820d0426366c6cb90b1023241d2000c00711b63fb40038da70126000466b882b183502ce00380831b4e132c049806f1b4a1c5474a40a98106001c1528da6810b01bc6d28083000e369c2658108800f020c0a2806f1b4a000466b80a91b4200bc05980b7000e0d0c1b28c1b1b46022c0218fed0e51001e059808300de36940008cd7000e328c0429083017219b2003c0a9000e368c7bc80b30002))))) (q (q (q (ReplayFast.packedGroup 6 0x401c3fe41959dca15442a58195121e2cb43a68e9122d61c220cac19509d60c4407182550d9e1c6428184fd200e45b20e5c29d2061071e3fc88f706aa0d3c6d741a5834a3984727834918cd06960d28e47069e31520d2c34706aa317a0cac54b0c0616ec0a381950386038c59681a50a4225320e1c47d081a33da0d2cb2d200e201a0cacb2d032a201c2a5831101c62cb442f819104ad06562a581950aa20c8a0cac6030b6e0a6c12f927c828f3b945be84e109ca168479040e3817a03ea054c42b015206540d190e70d66033c1cf84370386038c0d28605028e20b41e48ca0834b069400a41c3885602a40ca81a3002a1acc873839f019e05740da81a5028f0a6c0a3852305d506d62e086cd17150696002819a81c7033c35990e701c63eca0d1c00d034606546df80a88347006c5ea85d9032a02a42fc856b000a068c3ee88e7034a25420d9c56b17a906562188195003646745ea4195800a02a666180a9031f036c0c2c18b01a3094c3698777066902a6054801b17aa10d48ab40a988562c5400d803f1a5e062c74f827507c20f7c054401b832a1754068801b030a10ac23e901d031e12947464195830a006c0ca8047086221320cac195030b006c0d18184832b065400d80051cb106560ca83f10bb23a320cac185003610dc73a8908830b08a40c2843718e215346ef41858856038c00d8185000a257a0c2c01b008e182406d8e43031613b474240d1800a006e00d8299003610ac0718cf6803733dc23e842b030a034420a83110bb23a3400d8437121d061621a8cf71a5e47542ec83111d1a25120b3cb1d00fe18ec10f85a2805700ac0b3417d8dfe1baa0b6caab164d0556275855c829747941be414985161a62058c07b0161051e2e8890a825317648e940278042009a093c5d90bcd047e2d790f10c1a1844307888d0ea607c44b181550c0e2e0a080c48d0765032614f811e8173122417d40b180fa3aca057c44f1a1e2df427040ab851e113c38b40a78b2a1a3431c4093851609f2036c5cf1ffd00be2b38ccd1135009e013802f17b9011e2468047186501ae3c8916e80cf436c78481fa808f12a427084a91f2e0f1c2278553000b152c00288408087152c67340058b9e15c4002898100860a740068047186614041e68bac808f010c2fa8260808700fc0c585cf0ae200144c0853f00860a6c0068649246d010e2a6853f008600fc0c585f5000a011c25491af149e392c39d4047800a123401f88d50cb6011c6e885bb0a7e062c2708aef08562372023c005091a47bc8a684e2808700141ee8b2f0037144401f400580da019c049853f008e010c002806b003617f43b5872522be24e449a892f2496242200dc60917f1001600d842b09c201ac30e8067007e01b427289950b420f34002832f0126011c2b880a7015606547d08a5a815700fc28888d50cca0454486882c814f006c21584e50b2a010c033803f0a220014049804708560cbc63d843d068e0d3c4c289390c4e314a021c04300ce197c01f406d8a9601b4673406b8a7e01ac03687df008e14fc033806b00da024c00281c3014e0ccc00240a78f9e45043e9406d8c0a019c29f854b008e006c24a87d7083e2bba035c54b19ce001429f80470f960ccc3ef4067800a14fc2a58047024d010e2a5801b0ae210ac27285950b4218e431f85f1030a0a4474840058a7e011c021801b00d61684272833d01263e2c2b88067067e05f400c801320a201f446b854b031649d403d80170e9a10ac11887db022244943778129024200141a98bd680d7019c023853f0ae2347c2d14067808e1d1a021c197003602ac03680a70b2a16840338043011a022c6a5406780ce0e441cc8e5680cf39541c98e62808700fc05385a1015614fc00d84c10086019c6b58dbb1be63c3c718814305b229fc34f87c2808700fc03680a70156130400d85110b2a168405c8025008601ac0578d6b1be6050c0a088311c2e38c468a82d704d60032021c4850086085c6fa40af828a052c0a8814f1a42355c67f80b10a71010e39f84850cc21a7c6a580430f86378c55582d701de03b40068cdd1a06096c2af40678982006c01f8511015601b405385950b4202e4286818b0f6a024c29f854b0ae2173c0648f1d1e1a43747878aa500f20b1c4568ce7132a019c137826504e2172c0578e7b01e6323c0a384dd05421f640e98c991572352a064c0251a8636746de8145041a3e2205cce3f1c8a37a46af8e47072202440a2820d15ba1f6434f81190f86265416c8cb91c4e381c00f8f81090a36ba053c06d015600fc288801b0ae213047c58101017205ac2d189e70cde029c6f48daf1abe08240a2867f1e4a32e40e98062814f279c0b58025014e03246f78d67041205147c440c9a48e0d4c53040a79b6a029c6db40b980da02ac01f85110a7e13042cb906f1e3202e48448db51b6e029c6d740b9807e1444055806d0b2e41bc06484c1003604040a280b88203391472a80a71cb503266b28d470ac235b205cc0ab098201b401f8a4d20de006c2cb8a1d09c611f405c818b1d3e19d472e85571bb102e6544816b1cb501b6055803f0a22024c29f801b0ae2130488c918d07020dfc2718f8b0b2e293478c8019002e004c03e807b070a41448fa88d7191e2a2c03688f116b21f1c10a81430fb102ae01f8511003615c46048c5d189605140559119231a) (ReplayFast.packedGroup 6 0xfa00ec48f00da0072068cbff023a2f7a02cc5e307f100d60c2854b0a9a14fc4a9803500b200144a484f11222281c4a04035806a0014015854b01a200142a5802b11d62524002854b005605942a580350316094c368873d024e00148d5854d0a360a8c8a5849909a610cc48840d1831605940688816824f00ac01a80050a96062c2a6853f026a049c4a9413583462372099c7470b45049e4a489110b4e255a031c5f100c5034634b8828808712cc8a5402b81a2010c01580dd844206ba015c575048a03742d1802b0bad010e2ba824501ba168c0158043053601dc08aca5b1f060176008805d040503762a6802b0086091414d80050aea049c27b868701ba01dc0e88a5a81bb1534122829b000a15d41e78a1f01323d92068c1152336049c27b80d1000a153406e41278056010c28889a503c5045650f802b0a7e0344357845a81a300ac122829b0aea04d40ff804315b23c4450f40bf8a9a01642ba85cf0536181c30f802b048a02fc8f6835901a2095a05fc29b02fe016450f8225017d037634381d08143036c0c5908a8057065c015853f007e062c05040d1848a327409a40bf9f423d8c17340a18bea049c8454061a26e3b7c1cc82af0de21b4c32e82db05ba094c7608091028a429202dca81049900ae0c9801b8a96018416385f1003615c430285cf0a7e00ac050806f006a143478688d50cb6172c13f83e700ee016a050c54d0be214fc2fd80350a2220b42f88cc50d56098c31d406f858e17c403f8651190608da015c5f10a7e006c16386050b9e0b248a584b302b606047128201005625e2031c2c91ade452a030c00500360bea02dc53f003615c4002854d0a9617ec229891500b60f3c0b384b30c7a0b240ac829112c2341a02dc01b0a9a00142a584530a7e17ec2e78075006a062c28880d100c218ec02d875080c3331441a405ba3ae2bdc48a84530bf6336c05e802b07a2016c3538dda80b7245467b8b35123100d62a5820080371534037854b00c200742b880050c0a173c29f85c722ce016c05f818b0b22029c2d1851f003600d474e81ab07fa15fc37587c50f9a03b41488c0d04122d8c3b08e2504b605042af800702d616aa01ac62103321d6c01a8cc50afe1bac3e287cd01da0a441048c610ec2096c09e82c90142037447887b10575006e03191bd0036449205fc5710a7e00742e3916700b602fc2a58061000a00fc28988f30b8a439417080a7122205945b1406f80c200742b880050b2e459c11b87bb0c7618e425b821f091e0f74908847905423e8c16590e507de485a031c3b517aa2442030c01d0be217a4099405b8a7e152c02d401d803a152c18f853f00b71ad4100401d8ae2127400e848f07ba2cfc67c916519f500ae01c82d4803b00742ca801d0b1215c402d82c50a9a1814015853f0b9e0b04037849d0226152c030853f0402049c0c58063211605a441a40bf87be1a02030c78d18c1016e00e85950a9a0074002857105ea1624015863d096e056c29f81eb1d2e3ac402d818b093a0184089854b0b2e0bb4175861d017e104c20a8e250856049c527825912a502fe0c5801d0a7e3a5c00282f503d603bc69681ab024e422c41a405b807e152c2cb883505da0bac66280ef017d00ae2b8849d003a14fc2dc85d30c6618c42f4854d157a3a5c0c588d5022a018c84588350b2a331437580ed02be318200ec00505ea14fc0f590e30ae2444424e854b003a049c17f854d157a062c46a865b022a0cf40a985a300b60bf457d908b0c7e0a8c4a981610666214c01586a71b8900ae19982d71dee0c0c6258bdf1812317462b802b17fd0c0e1998303003e0c1e0128cb886070ccc183886b146a224217ec0050d19054e2b882ff157a29342d090e30a96153429f865b067a127446a81150316049c84582fd1222054c0d542ff803a152c2e785c50b72080416ac6052391007600e854b0a1a080200ed0e3001e0074009854b0ae2127400282f50a7e07ac16b854d157a3ea419e818b024e0bfc15182c516460c0c2d1868d05aa16ec208842b149e254c0b0885312920c1e199849b18ba37cc4358dba86070b8c07842ff800a15c424e8fa921c614fc2a5800f024e2af401a854d0316004c19e81150c7618fc2dd868d082210ac52782fd8f5a19ec41a42fb8a9a114a17ac07900fa0b0c2c58f58830b061401f42f3887e24c2172c19b01b50b4621c85a8859f34f469d834918010af61d6863701c90ade5558c30855b12b43f242a58892038a113c2271f2d0a66071860105d90a2e1628a1e84fb18043754279895e18042724275868609d448284af04f109d61a182750d1a09e62ca917484eb17a430285cd194e113c7b08ef5065a0f3468785a10b2a3b4c8ba8ded09b209d40fc8c1d00ba26a40344275a1be349459180f284e30f3c77d904284db00540ecc1930335075e0eb81d903b62c7a0ebcacf03ae2b4a133cb030a6a07646bc426585d609e4130c4b109663b2a0e7c39f0fd107360e681cf00ea477212cc7e113aa244212bc53f11dd093e22780e2849b33dc119c56f241d08a608c80da84430af463e4213858a09142b9884e840742141014207811a082475a854282cb20a43d6816510b507ae0db8f0d11e506560ca8a1283cf0f747d941c38b9a18142f48308832b152451941479146080a071c28f0a9620f430185bb032a051c0e180e30a42)) (q (ReplayFast.packedGroup 6 0x1ea204bc5cd0ba2025c425856519ee12247c587ac812f16b42da85d10f3e0a1c1518f050252213204ac00324d602544d5408f8c2a10ac26f9252811741dc52b408980ae495c0d491ad1dde499a027c0030b9e185c3098177009d020600181d713de278c0ea89ea80db000c4d583551691012e4db89bb133e1e044d14031809626dc018899e809f29ec0cd404d89d20ce2014c03d0b9e17449274003809a00a4001882d0b9e17342e8887d110e04a444140298b9e074c0cd8028809700940118ade8053074c01485a10096000c2e785cd0b2e154c2d885ad1316267c8e2804f0a7a08741ec9070809f173c2e88003124212944db404b800620b42e785d10096280c1a992908097000c2e785cd0b2e154c2e8804b009e24842528b96809f000c41685cf0ba220ba025c097000620b42e785b10b5a185c2e8834d06a60d5c025903f0a7a42bc01b821d065241c400c8b6705c61dec45a404b812e000c2e685d10c2624845cc805f0916114c0098a131f1500a62d0804b03a6013c036802916dd013e0e980030c2a173c2e685d109ce33dc48a8aeb03be40dc8e240298112000c2e6859703a6012c2e88453098201b40758ad716f600a41c683bb0e263f54114804e80db000c2e685d10c2a173c30b80ef02760c8c06d91c5124e2b7a001c06d01020a24001861705d231fc4f680f101160054036808105120134075408b80721912036c0030116151c0dd40038102185490f806d06d2165c1a1808f135e00045b3800316f5023e04086150b9e487c036804d03360d0c17180ed002a173c0cd85cd238a04d45658adb04ba291a036c04d0b42165c2d6815300da18ec929808e82a70a24059d25316e5022e12080818c2a326c045821d010211341e040818ba2022c10e85a10b9a0d0c11885cf009a165c0cd8153049641c404080b324a64a248e28eed00ae0aa408440b395422b5c4cf8ae713c62bc4137826913b6291c56d8fed02822f12045c5cd0686173c2e880b30b42022c02b8165009a165c0a99071238a2bc412d8aa1133e2b9c4f1838d026a007c57584cf14cd05962e7804d0335022e02680b30b4217341a182310b9e066c0a9824b13ae33d42cb808b0546059492992891dda47120b2caa115962bb45738af1042e0fb2045c25b0b9e066c2d685b50562022a059c3430c2a173c2d685b5043e01340cd815304b60ac490f808b8166494c04541358b9e17340cd91c501d6267c55080ef01da04d20a1c5cf0b9a050a0b0c5cf0b9a057c5b0414384ee1e7c382408b95822c4c5c48aeb011608540a140eb8b9e17340cd80ea82bf0ee43cf85c282a7326c2e682910b9e17440cd8ad7238a4a240918057244204241578b60828705c453e8a94811f173c0cd8bbf16e62bac58989c7179a023c1c682e30246042401182171f120ae45c44135948e379c50c40618eaa182c3c7806081eb1d543c786d70bba13ac7448b4708423b7a04dc1431dd5015e02b8135006a006a02bc3350eda03d402b8cf702a6320400e8057024e24c447080a90135054e8a9875481eb04d407a803502a5056621e82f281eb015c67b80f5044e06cc4998f1f129903d60a9801d0ae60b1c0938159019201dc07a8651054608c40d18eed103905660a9829f0ae60b1c09386051ec605640268b2521be13a45aa871d01ea0f9c0cf889f064105662b9829f246219420a9c05719ee0cd43b6801b1911015e0c78135066a1db40a982c718d6049c6538005092a181414f80c9065a013403f898300ae16320a9c1590e860014023916d0eaa46540a9901682b300140238b370eaa396431a887c82a7396424091b6827b11341b94127824e17c409ac01d0019049e2f48840823b1724945927f24b902c65818267155232b2036c2e31d2100760c2801d058a287c1ec401d803a0f6201fcec30bf9007600a818b003a174c845401d807e01b408e801504da02c430c801c823b31b411e804881630b0c0588f632452328200ec03f014a007408b8015053a466477181f7017e213c175406d80da287a07ac63d075a18ea036c06d00ee2c748cd40bf83e20052052d0df0029028614e80f5233101b601f823d0f0e328201fc03f00da0fac73280a080db076406d403f8db616142c785ef01b60f647b1829b0ae609148cd8df70425007600e803f00da02940bf80bf0c62068406d40bf8152029400e85d902fe011c153801d07d601b402391a3007e17642fb87750e7a098424c84d10762168c2b48af2814b01b400e804701b6062c1f585d91c92293a036c03f04c200fc054801d0bb217dc3b686cb092212c40248ca107b244e43c2403f9f0a0fac00e8047007e03f471a80bf19ee036c0c592570f7e0d6c45d82f7043500fe01f801d1f0a0fac023806d0b5a174c054811d01b6468c0c580a515e504762488dfe80db00fc7c283eb003a011c31e8639054601b42c48491054632843c2810b817a14aa036c0db234601b40c580a5a4ae0bda036c60b0dca0a5a01fc0a5008e00747c283eb22da00fc91f80bf021603f47cb8e65023a15dc7cf83a707b601b41be863304e649fc67488bb19ee195208ec0a5017e03f431f80a905460a0a05fc49108ea0aac23b83e314c9029600e82e480db25fc371888e807f0f7467b831c803b173c01f80a50152011c00e8cf7017e14fc81b806d210e47aa036c56d0f663c7c3db403f8a1e) (q (ReplayFast.packedGroup 6 0xd0c00185cf0c2e17342e88613005229ec00f889701023fdc40187ff101210ec5ab40218146185c00b8547009a184c04780070aee1264001802903f600840468ad2804301340ab801f010602a200fc021003e008c4f18fab1431020e10480030c2e184c0fd801724d603f42a38343009a12642e785cd0ba201143308f71011a022404140a9809e005c1a18b0115ea082c565802303aa3fda051c017007e013c2a3804d011e001c0ab80fd0686000c05180a924d60dcc05980cd160e2c3c580838904163bac000814d01da292a066c04f002e0d0c2e785ad0b6a17341048e7f1bd6074c33486c704720b5c04182b1001902ce00b803f06e6013c2a3804d011e001c1a1800316a62d2c5a28b1f15f20e241078eeb168205340768a52815301340ab8017011e0f2c1e38b1d1521028e0108025003e28b47d589f8811f01340ab8017009e0d0c00185cd0ba2184c2d1836d0796073c117808f00ae1a0c1619245252e0a4401280eb168200040e98e7e811f005c00186130b460f1c548804c809f005c04780a3229a00642a3804f0371028e0518017011e0f1c026839f0c2a16cc07c40a38006005c04783c7079601341cf8613185a013c2e880570006028c4d585ad0c2e173430981bd1ce605dc4d381fb133e075444340a38ba2005c04783c7079601341cf80030b5a185c2e68613009e028c02b8c2d037a39cc008817703f63bf404088868147013c0478097802e0f1c026839f0686000c30b8a91096a03940ab845505d601e45598a8d24a628045c48a2901de058203cc5cf0b9a057a027c017011e0f1c1e5804d000616b430b8613012e151c78e804f03f602a403c815d0c76028a054c06f1521028e00b808f078e01341cf86150b6606dc00c914d01f1025e2ca808f807e005c1a1804d0932000c2e786170ba2184c2d185470cde15dc74d8f351e3a07ec0088019011a267c5738ad315c235ec5678ad7071209bc1348a4715b605345118fed06564a32046c5cf0b9a17448e28057011900fe01f801706d2271c1b380030c2a185c2e685d11336139c04782eb03d242ea047c01706d20d9c30a84e70006184c2d182bd009900fe00b8367007d02363b7810880db005c1a1800300da2d2473f8b0480db000c9358017068603c473f8b0b21022c3a01fc01700060d8c1b4854724d6184c2d183430b9e17342e880d921a213a401880450cd61ba401f842d002e185480e403f802e0d0c5df90811769005e02685cf0b9a20b401f808f06aa025c1d480a3011a056c7aa8339118a01b400c801700262c1455d80a901ce2b7c430825b0322081a04bc03f105a023c1aa8096811b00fc416808f06aa10ac02685cf0ba20ea405183230b2a01b452f8b9f156e02340a08a2b114a0ce44628515172a00640798b05158a0e4c8528ade8147000c30985a305264932047c03f105a173c2e685d1251e26dc0548964807f00fc4e3804d0ba2173405989bb105a4a3c4db8345011e270a01fc04d007e028c0598a17173102ce02680030c26426426d8132814700fc05180030c2604ca051c5d10b9e1734416896500ae013401f80a3075218542d988a509b603e201fc82d009a12642e785cd0ba20c8c059809706a60d244b28ba309b633dc01f80cc812f20b42e785d1064602cc02685cd0252023e26d8452809b173c2e8809701d220b4026808f064602ce0868355069e2e4a047c04d0c2a138404740a38b9e174419184a51731023e047839d009a028c074882d0c2a173c2d685d10b6602cc2ca83390c720c14239926117321c1418a89588167456c047404d81d2173c2e88323011e02cc07480a3012e01342e785d1094901362e685d108a604d4026839907222e7c5b58b94809b2adc09a83c5009a16545cf404d828a000c5a4808d0b9e08347a9804d15bd04d65c980ed084a297a051c0e90166025c047813514de028c0768bc8814703a441680970b9e17441aa80a2826b2b0c0a0800316b616545e8820d011a20b49478b9b004a0d247c48ba9072622945dc40e9811e0dc404783c70b9a17442168bc901d22e9c1ca813b171205440018b570416025c0468343011e04d40129034827716b4074808f078e02cc2ca863924a62f245d3813b084a29b209dc6150b6609ac5db8475028504d61b68b9881d30d9c04740b3811e03a41e38371016503a62e785d1064612945b240a386462e6a04bc08f0c2a17342e88097138e028c2708914814717342e883c70859025e4e580971326023c051836501d1028e4c980a301d310944dd40a38ba217342e78323136e249c416842b07620cbc19a870706b9025e4d789cb011e18542e685d101da03a44e3899b09c2263c2648931082e0fcc48a89bb06be26da047c097011e000c09a813b24d6054c5348a6d06d20dbc53180a314bd054e09d81350686054c1b780ed16ca2ddc5b78aaf034e491a0a9c003027649ac09a8343011e2efc5b98bc9071603a48828a39077a4064415413b812e023c4c98689138d04d604780030c26168c30a85cd0ba21d1c09a869d138d04d641686150b9a174434e828482532e4c5cb834d136d03c60018b53135608445a740d987561ada04bc08f0b9a21042e780d9012e17342a985d100ae000c30985a30aee2a8c41d91cd1085025e00186130b4615dc2e785cd0ba216142a3852f105a025c430884710c6473484388571f16) (ReplayFast.packedGroup 6 0x5622580e2801b125414e80ab019e39d40158081124e003400a82891ed20afc05f81f300a102060158e75019e0c8c3a5807880eb10bc416404d82320132030c0c30a55013650580418ae60202018c44f00622ec402086050bd2018a020c0310aa201342ca85510062010413d404d8a9602a2020c54b006245bc8ba84af0eba03ca018c551006217a42a285fa806320b402685a1008200c43fe404182da010474980e30bd201d404c809109c20184045808d013a07546c4834f1b1902766ea834f0dbd0236045835506921b7c0ea8d8e8117023404581d518560d1c614408d98260754613407582da01d40468c1303b62f72046c08b03b62f841a38bde811730541a38c1680eb01d41aa8349197a363a03accbb069e36240ed8cb8809b343c2f4860509ca0154256808a80832734018c6050062113c0718e9300ea0104048804c808302348ba8ed302ba00c42278e930a96437c3af84e9032a011c03a85a11f0218143108e99013a1544416816d008200e407940419dee20b40e381a5042e437c0e984c1033e05bc0bc80790222027c11a86c31fda3fe402088111fae0c1a04fcef7042e29cc04f80a5204626e439b90fd01a102961c9839718ad027e6018561181502761b69122811b165403ac07500620234274819501b245d2046c5410a9e1bfa03ac031089e015428880b506861d9a02ac1ab06e620b2018c0310bd2113c74985a104f2329c59240318bd200c40fc80b300aa018422784e080c3011c25782ac80ab0f3404e8031889e3a4c07180310c3218740fd809104f2015404f84ad09c9015622780e31d2600c404882790c3218740fd807500aa3e943af405580621254249844f0a8a038c749809100aa03cc2728e9304f217a430281dd11ae343c0568a33014a20b4030808c813f01fc6f691fe812312542f480990682136431e917507421a3c65580688063113c3028079012202d2014c011001e004c014825107ce00c2048c091134a139a048cd0f0bd20d0c27084ad0c0a022c07181c5008e044c25781ab038e39ac04c87e500fe3074102804709820a5407980e7013e02ec066809106aa0d3c6af8ce51b1234e408d84aa812302446048beb17fe312c1f9811b0f4502461a38c27189a301c5f48c1317fa05d417c838f012200b409f8f5c819b0adc55586b0817720e416786910dbe1e745048175027e081404882d9130a08b40d287a519da316c7298377026102d62a8882c8167186468940a9816a139a052c54f01c60dcc362875f09fe01a2001c0030175028e00183268137000c0c3409780060a02035c00300d502560018592811f000c643408d800619f2045c0030f1502260018180810f000c611408380060c6a040c00316a901e6001832c80db000c22e40658006470a031c0030f2101860018a8680a3000c4b1404f8006167a026c00303e9012e00189dc808b000c755403f8006187a018c0030b9500a6008801309f5007684f8652801b00740064025888a331a00ec3d907d620b4014802501b6062c00e843f24ae231a00ec0db031600741f5803122ee2342018c87701b500961f58031105a00a4052821902b200a4598876b1cfa0fac0128944805300a401f90290eda125414d8045017a2ad405f80490546121a022d12f007f0fac018c01d12a100a61f580db0316495c459402580060a741228573025a2d5441c40238dd620b2010c2af0a35007e3648e7d20aa3b7a00cc0f500c1005e1a8882c800716b401080190006165431d40038b6a185c00c801700420f1c026804f000616b4548815b05d60a1c03c809713650066026801700420f1c1e5839f003e000c30a85cf0b5a185c2e685d10c2616cc0ae80e519de213c6f684b700ae11e48a68019052229ec0754021803e013400186150c2616cc2d1802108f2008c31b815d0381008e30a85b3003e008423c804d0006184c2d183ad002e013c2da86170b9a0bac90f84b701f2056c031929705222d045b0800101162aba010c003002e008c30985a3009a18dc1d680210966162c03f804f007e16b42da86170b9a027417581ad06e60ac494b829116ca2d045b08163155e009416c886a8047000c30985a3002e013401182bd13ae28ba011c023009a000c309804f0b5a16d430b85cd07ea0bac0ad828705220582011c021002e00fc00f85b3020204f2010c04d002e1854010921f096900861ba804d0006184c2d183ad0aee173c30b85cd0ba2015c1c184e9225607ec43091c50fcd007e026812f009a055c0018613003e012c2d190ed013a00840258017003e008c027802900620d0c001926b008a19ac374806d03a60732025c017003e01340ab85ad009500a600b801f009a055c2d6802900970e7c1e583c70b2a1bec31d8a90805341f402680030c26168c04e90ec80470c4400f81bf002e151c02680030ba2184c0114021803e06fc00b8547009a000c2e8861300420c44011c36d0b4615dc1d6845b00ae173c2e6874510c1008600b85cd007e013c2a38343009a17444db80210096273c1d6845b00ae2102010c017007e26ec00189ab0b9e185c83e819b131616340e9808700a200e433884d5131e1bdc4e18ed706e2271a00fc04d002e00fc02785470686000c0478007003e26ac4dd89a3137e26cc104838f0b2a270c04a809b1335007e0518021009a005c1e581cf040a01941b583c702ae)))) (q (q (ReplayFast.packedGroup 6 0x9c2a880290081009e30c8001003617c4018882d0bf6009c0cd85530c0230140218fc90c720b24028848b064609f42d0804c80a31864015848f1d6201ba021c595000217c401380310036154c2fd882d150201e2013c0310002006c2f88ee70aa500060938003014200d4018802b0aa220b42fd8a81051a3a4c1918001014e09f2000c551150200d4191828d1d2600c42fd882d00a2000404c827c8003014403980430aa22a0401a8323051a00c42fd882d058e096c40f864100ae3c347b190df1a4a0004453810f0c361ab4013823a80af190440f81f901aa41042948000805f0104017809e80a317c43cb82c700ad01168df8e9e8087091c2f887971956010c592402981ca44fa001c0a10bd200ac022800304561814018854b00da00a42a8882d0dfe165402e860500a101b60508e1b0142112405085e9000600ac03b91fd1ce200c42a886ff008a152c043860500d9021e015808680ef02842f480a50062154437f8003005601dc043c0a700a901de05085e9008a15442a58605201a2c8c036c06b00d1011605080e308920112028c06306510116050854b00ce0c8c41680310bd2038c001802b0c02029c0be400381421544050854b006200ac37f8045000631e448287d08007028402280310dfe152c0018ed30b2a01443e88d5b17550146050804500063b4c2ca854b00621bfc0364003814217a402280e30a9600c400186ff0f2e00ac3a8827102ce1864028806d87ba1f42028c4790eae1f42022c0a10bd21e5c04380971da601147658e1c808b0114050854b033600c430080971da6021c2f48003105a014401580a501521d447908b8d0af6122c03b806d08f101de1e88076815300ac01880a10a960c8c30086ff105a09c437540a58892028204bc0a1089202842a5803106461bfc416859504f9021e01880a10dfe20b42a5802b18f2241403cc32304f9000e2f486050006052a03bc0b10ffe200c4cb8804808b0114033c55101410116033802b0ae6014405085e90f2e09c449e8687013247b402285950fe1019e04380a10bd200c430280770aa201e40334087814217a42a580311e360f742478c7900da416c23a811d19d101e604b8fd080ef15cc050919b0b4608fc3f840678142152c191882d00c309f402a4051814217a43cb854b006218140438c05018e2f0c1f283e307ba15cc0e1801102f207240288ed3221212cc2338fc7019226f406b81ef065616542a8882d0b7e1e8202ec27d1989014605085e9010e00ac6028bc303921e6c3f882bd17661d442b983e3029611dc30e84910b2e0452026c0b10ff900be0c882530d9e1b243a786dd005d011e015860519ee1fec05f40318a8a0282015c047107200c402683d70056027c002804109da07f46df80b4809b00c402380cd024e0014020802b013e13b42b580ed161900ae0238839006200ac1eb84990c0a01e40558005008215ac232402b8c0a01e40238031015620e401582a302060184359809c805700c47cb80e90c0a01e402380db000a01042b58839229602d41eb8f6c800f287c01580070ae6091402e85a3045a01340398baf0aa61614315404d848a15cc02e85a30aee00ac003805101b2013400680410536296c0df874480bb0134006829b048a15cc1e68a5b00ba3e82026c0ef000e014401580d9009a20e441680411a561d24390809d240602a2028c12b02fe0a6c2b980510d2a2de40038a1f056620e414d824505ae15cc0e986af00ce0e0c31287350c4608241bb8fdd08c23c9a028c17f10720144003829b048a00ac2b98a1f00ee168c11690d70aa616142968587014a00fc80782b313d203fa052d0d7053602940398114814b20b406885ab080a02ea03bca1f000e01dc05240bb8816403445440a58d5e3c441e7407782fe001c015868d1f2e154a003c0070ae6091458d919b07860f2c06e80a5076201dc028804d01ea0122052c29b051632841328f5880ef091414d8573000e466c1e58a5b037e2c6c05f85470056010411180e90af20292003c245143e08b414d802b008215dc2b985050d9e001c039807702e602ac66c80f0800f151c07b8a1f000e2a8c12282a3005601042bb829b0ae603a428287930d76162405480bb009a20e44be80a4817702ec05540f787860f2c35d8a1e81eb0a8c41c8cf70ac602a42168243014903c604e8051088203be05580a90177130405d802b012203bc3bf817f0e62372441c40ef817602742168d08808301044a7404d80820132076c0410d4d03ae020853a81d301044a940e58082471206dc04109050366020892681a3010413b40cf80822252066c041243902fe02091aa817701048d440b5808222da056c04111d502ae02087e08153010442d40a58082255a050c0411081027e0208808813b0104425409180824552040c3dd107101fe1a28d8080af32ac021807e808301040c2883c80a301443fd40418082063c02b8842808340a43b5876d0e8601042b584ed1a560c442ea8d8680830784020856b0101010616f80db053e0102046c4731071022e71a883880af060c02b408190722f54240883680a3003414e860d0c0a181c41c8051048a07ec07b82eb0d5e2b9425d837f01fd0146307829d00a2183c3038605001a0a7408c82d701ee0bac3578f09014212ec0f6837f0d7a1184312886d0c463f748058eff0d1501460f8811f0271) (q (ReplayFast.packedGroup 6 0x5e00b8069008200c401e80090b7601540128d1f009a002c48289c1201a001c6458a9101ce22e4046802f00b2210c2518e16802f00c403380170b2a0024012401780ce00240128d1f0052166c01e805500d23ccc343800b120a2e3c0038759009e2ccc40a4009802e014404280091c29005e02d8017008e30e202dce0b00ae30fa028c06100b630fa026c04d18760144703404d809a016461c40878112021c0238061188502266228e2d00b238da043cc4700b638ba03fc0411381001600281e480f306540504003800a000a03bc0af014101ce00286e680e306c4050406f96d20282034ce930141019614680a080bf17fc05040558bda0282029c0050599013e00282d28097001441340498c02028201ec603014100ee22180a0806f11440504035814a0c8a012c0a10aa202842a580a1004a112401b40258142151470f8035004a30f201ace1f1c26016461e402580a21d34704400f8f7a02842a5800e802b285c00a400f80ce00d4052802501021034806800f00d900d605080811ab5004622780a0801f46c4008400581420a3c0508035049e33dc071842b001e001449883d31e6d003e050854b014201240008035049e33dc2a88031001e038c215803d07a600ec38d8725009e177c24f804b084e08cc022885e809f33643d7404b81421c9473e803101c610ac80385df093e27fc40385170cad00f60508031006a093c67b803c809302840078035049e33dc2a880310da21c84020803b007b2124423900702aa1ffa01dc0a101c610ac01d4005800a003c01a884480773af45d090cf0f5100de19184a51c11003e80380a1053a0bbc2d0859d049e152c01a80670646000401b8149001e1ef4252819b1afe354470484f51c1900e624d84a3129500de050829d05de16840e5854b006a019c191854500021abc19f8022806b0a9405040338e9a347c6fd80571c0100be5f9841d1875004e009802f18860144717402f809a017462340139c56310402c8e26801709ec050400781421544050800b000e180c2dd825f0025001e0508a810a96002c30785ff005e001c0518012805f02842a28a810926183c2e48401010600bc7d780f2801700cc0508035004a124c00087bd092e038c54086190a8a152c2e3819b0936002c6c88d9300b2306201ac0a10926152c42b4033800215ac05084fd092e038c5408025092611f40058e9e802710342088fd3000e004c02083410c3a18642d081468027028400985510142180c2f685eb0065004e05080130822103430785ff006a0192009c0a100ce004c2f585ed0bfe00ce02a8b19067d004e208840d000e3f4c30e86190c1e026c0c44007814215440508c8b0026001c20880330a8a0cf2003cc8b006e00f405985a10142322c01b8497081600e430180e3150201a45db80070f4100e605085ff01f500ce01d8039006601542d080b28083152c050402f87fe241402a4015914a0052015c5df0c5a1264251808a805330fc705805d1c2900460128010802b020403740118a6e00aa007c29d004e00fa006cdfb00ba37f2005d289237e042409180b7172100260238c3a800f324c5eb8047024100160028015001602740618009000a00540554005801600241278005000e010407280eb0ade03647fd8508801302f424a829d026e0034004800f0052012c24a8005001a0a7405e83010012003c1778049001600bc0088013006e260c0298fa123de28bc76884c301b213e40728d8b0f4e016c6c4402f853a02f4180800d0012003c177804900be00041448f108053055c0028f011fea28340ce9222801f125414e813702ae3b2c0148249001a0c0402f800f005d002624a80bd053a04dc006830109c63bf4004800f00e6013c7a5807080e7125427180bd060200348f38009053a1bf4025400b817a000435990e71952002c0f3406f804a0232036c081004a103a030c34b105901761a4882c80b70d344164059869e20b202bc353105901461aa882c809b0d1c416404786ae20b2022c3331059010e219882c805f115408b402b88f220e2014c4a71071009e2488838804b123c41c401b8c0e20e2005c4930049000e302879480030004001801b0a9645b2000c0030ad2006c2a8882d0a960004018829f1e36383c19182750dfe0182001c00300361544416854b000200c40058573053e3c6c7078323051a09d40be400b8016006c2a58027150224ca013c01b0016009c54087fe804f006c015805a8017006c0158031004e000430280290ae60a7c70783e919ee0b1c2f4800b051a0a8c044850b23f900a601583e919ee006c2a8882d0a9600c402282d1087200a412d87551daa1ccc393871f100a0304062818d10be178c1e983331dd210a475f846906263a9c327402980560fa467b8e9e8037000c014801b008200c407480cf0fde027a014c0011e36027401a8041006203a42758047012201643be4027804e02b40008bcb0005009e013881d0126000a013c00301c2152c41280030a960384944802710de1faa013c03111d1000600180010062006c014802f0b2e009c16082990aa5009e0138605005e025400082a0805f181401580310be2000400d80291f92009c87182a1005e45b402582a30086066c41685f115020a341918d830bf601fc6bf4043a37e4a243c490be8053000400d802b0aa2010407280bf227d009e000801b08fa) (ReplayFast.packedGroup 4 0x848ad8011000a014c1988063004e01b403f80ca804f1ef401c8c491c7601647184021892600ec2708021004e435487f80f2804f00ec02984931f3606d4002836d004b010403540218076124c02984e10042487c00940218076456c03c83df1715003e873805307d2003c0528021004a009c0818105020e252c251802b1c76357471c878f0d96094c12a802d0d0a27d2013cd351a6e0a5c251841908361b843b288cc804b001c07e8bb70a561c0405e8903082a103c0bd836300f60ce2010c08b00da03f40854019806215e441f40098096201c2b7819122e20064010920708fa13140048858804700c4467401fa19e13ac03a83d30ab618243a0400580be0012008c0490009003603280048013004400f40058002002400880048017433c4a84005806201040048037014a001400585f30762129409280451c0d00160068009006e1a6402a8005004602143a3808314560ad40208009014a00dc2528ad51085008e0048037004602940054005801200dc34c80a5000a0cfc0058022800b003403e800500e1005e013806e801b00c40048037004a00040298073002e0032012c041006a002200bc033186d00360068c368013019c00b8025001200c468f8041078a0f3401480d309c1009600484d900ed0026018802500ce0022014c04d0051))) (q (ReplayFast.packedGroup 3 0x210c3d588150186001a009c0110062012a008c011008220f2008c003106e0044006880e8023019c2f2801e801f006c00b4007855e095417886c90d9639f436a86ed226e3b7c5a382db05ba15e41cc814f234a141a002c1710039000e000800d00ce0294003800f0982014c008807300261ef46ac800301e624143ac40038022003c260807300a6004c3de8d5901be000c00280248027001c00784c100a6006c0368015010e166c943803f011624147d14011800a001c00784c1081a17042e480810f7a010c24d8c651c9a015c02e8e67011e397a007c07300ce003c0298011000a001c010840d0b82172404780128043) (q (ReplayFast.packedGroup 2 0x44001800100222554008885f0032002c009800d0022205400385e1239e44dc91e86d90012031406082090f1e003c00283d509de1d8a005c0130016000400680310029000e00188488017000c41b8013001a1e84000801b19b2005c364800b1cfa006489b401b8022008a00bc3d3017100560018011106e) (ReplayFast.packedGroup 0 0x3380410062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37740 : (runProg 6 (evenMask 217) (s37740,get4 s37740 0) p37740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u26 := (R (R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s37740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5065 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1127,Z6080,Z1127,Z1127⟩,⟨Z2169,(R Z6775 u68 68),Z2169,Z2169⟩,⟨(R u116 Z3117 116),(R Z7736 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z334,(R (R Z5261 u38 38) u102 102),Z334,Z334⟩,⟨Z1390,Z6244,Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z6896,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3388⟩,⟨⟨Z606,Z5636,Z606,Z606⟩,⟨(R u65 Z1694 65),Z6414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z7217 u28 28),Z2570,Z2570⟩,Z3649⟩,⟨⟨(R u65 Z851 65),Z5842,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6576,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z2842,(R Z7524 u28 28),Z2842,Z2842⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5119 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z6122,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2202 43),(R Z6813 u68 68),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3211,(R Z7763 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),Z5438,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6294 u80 80),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u43 Z2408 43),Z6955,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3470⟩,⟨⟨Z657,Z5686,Z657,Z657⟩,⟨Z1758,Z6452,Z1758,Z1758⟩,⟨(R Z2635 u52 52),(R Z7300 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3713⟩,⟨⟨(R Z915 u90 90),(R Z5976 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2013 71),Z6632,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7589 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u120 Z1217 120),Z6172,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2279,(R Z6848 u68 68),Z2279,Z2279⟩,⟨Z3263,Z7798,Z3263,Z3263⟩⟩,⟨⟨(R u26 Z450 26),Z5481,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1586,(R Z6334 u80 80),Z1586,Z1586⟩,⟨Z2454,Z7031,Z2454,Z2454⟩,Z3546⟩,⟨⟨(R u7 Z710 7),(R (R Z5730 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6494 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u116 Z2694 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3775⟩,⟨⟨(R u53 Z1027 53),(R Z6008 u68 68),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2061,Z6678,Z2061,Z2061⟩,⟨(R u121 Z2959 121),Z7629,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4980 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5181 u20 20) u84 84),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6204,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2313,(R Z6874 u68 68),Z2313,Z2313⟩,⟨Z3351,Z7829,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5598 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1634,Z6374,Z1634,Z1634⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7130 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3593⟩,⟨⟨Z761,Z5772,Z761,Z761⟩,⟨Z1846,(R Z6534 u28 28),Z1846,Z1846⟩,⟨(R u53 Z2735 53),(R Z7463 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩,⟨⟨(R Z1100 u30 30),(R Z6044 u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6727 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z7689 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z5010 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5071 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z6090,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R (R Z6786 u68 68) u80 80),Z2177,Z2177⟩,⟨(R u62 Z3191 62),(R Z7743 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5267 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1426 76),(R Z6254 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2367 62),(R Z6907 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3417⟩,⟨⟨(R Z621 u5 5),(R (R Z5653 u38 38) u102 102),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1701 65),Z6424,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7258,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3661⟩,⟨⟨Z859,Z5868,Z859,Z859⟩,⟨(R u7 Z1984 7),Z6586,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2859 120),Z7539,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5125 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),Z6134,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2213 43),(R Z6822 u68 68),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7771,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z5447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1557 29),(R Z6302 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2430,Z6978,Z2430,Z2430⟩,Z3475⟩,⟨⟨Z685,Z5700,Z685,Z685⟩,⟨Z1762,Z6462,Z1762,Z1762⟩,⟨(R u116 Z2643 116),(R Z7322 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3722⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z5984 u68 68),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u71 Z2021 71),Z6642,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5152 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u120 Z1228 120),Z6180,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2284 76),(R Z6853 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3320,Z7808,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z467 76),Z5489,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1598,(R Z6348 u80 80),Z1598,Z1598⟩,⟨Z2461,Z7063,Z2461,Z2461⟩,Z3563⟩,⟨⟨(R u7 Z719 7),(R (R Z5736 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z6502,Z1822,Z1822⟩,⟨(R u116 Z2700 116),(R Z7430 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3782⟩,⟨⟨Z1050,(R Z6016 u68 68),Z1050,Z1050⟩,⟨Z2074,Z6690,Z2074,Z2074⟩,⟨(R u121 Z2963 121),(R Z7643 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4989⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5221,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1372,Z6214,Z1372,Z1372⟩,⟨Z2323,Z6884,Z2323,Z2323⟩,⟨Z3357,Z7845,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5603 u38 38) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6384,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2507,Z7149,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R Z780 u12 12),Z5781,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 Z1852 116),(R Z6544 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2772,(R Z7470 u80 80),Z2772,Z2772⟩,Z3854⟩,⟨⟨Z1105,Z6052,Z1105,Z1105⟩,⟨Z2136,(R Z6740 u68 68),Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z7705,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5094 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z6104,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R (R Z6796 u28 28) u68 68),Z2186,Z2186⟩,⟨(R u126 Z3199 126),(R Z7748 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),Z5296,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6264,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6927,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩,⟨⟨(R Z647 u69 69),(R (R Z5661 u38 38) u102 102),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1712,Z6432,Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z7267,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3689⟩,⟨⟨(R u26 Z882 26),(R Z5960 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1992 7),Z6600,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u117 117),Z7549,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5131 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z6146,Z1182,Z1182⟩,⟨(R u43 Z2245 43),(R Z6832 u68 68),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3254,Z7779,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5457 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1562,(R (R Z6312 u28 28) u80 80),Z1562,Z1562⟩,⟨Z2441,(R Z6992 u28 28),Z2441,Z2441⟩,Z3498⟩,⟨⟨Z696,(R (R Z5710 u38 38) u102 102),Z696,Z696⟩,⟨(R u43 Z1770 43),Z6472,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u116 Z2647 116),(R Z7355 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3739⟩,⟨⟨(R Z943 u3 3),(R (R Z5992 u28 28) u68 68),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2030,Z6654,Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z7607,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4926 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5167 u20 20) u84 84),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6188,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u76 Z2288 76),(R Z6859 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3324,Z7818,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),Z5498,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1603 u93 93),Z6356,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2475 u64 64),(R Z7075 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3569⟩,⟨⟨(R u7 Z725 7),(R (R Z5742 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z6512,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7445 u28 28) u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3803⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z6028 u68 68),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2083,Z6706,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4995⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5242,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1376,Z6224,Z1376,Z1376⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,Z3375⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z5611,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1659,Z6398,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7169,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3619⟩,⟨⟨(R u1 Z814 1),Z5818,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1861 116),(R Z6552 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7485 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3861⟩,⟨⟨Z1114,Z6060,Z1114,Z1114⟩,⟨Z2147,(R (R Z6749 u68 68) u80 80),Z2147,Z2147⟩,⟨(R u121 Z3057 121),Z7714,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5101 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),Z6114,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2195 43),(R Z6803 u68 68),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u126 Z3207 126),(R Z7755 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),Z5306,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6278,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2401,(R Z6939 u80 80),Z2401,Z2401⟩,Z3443⟩,⟨⟨Z652,Z5670,Z652,Z652⟩,⟨Z1740,Z6440,Z1740,Z1740⟩,⟨Z2626,(R Z7294 u80 80),Z2626,Z2626⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5968 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2914 120),Z7571,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6154,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2253,(R (R Z6840 u28 28) u68 68),Z2253,Z2253⟩,⟨(R Z3258 u128 128),Z7788,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z5466,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1572,(R Z6324 u80 80),Z1572,Z1572⟩,⟨(R Z2450 u107 107),Z7009,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3506⟩,⟨⟨(R Z702 u80 80),(R (R Z5716 u38 38) u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6480,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2656,Z7370,Z2656,Z2656⟩,Z3759⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6000 u68 68),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6662,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2955 121),Z7614,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4935⟩⟩,⟨⟨⟨Z290,(R (R Z5173 u20 20) u84 84),Z290,Z290⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6196 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,(R Z6864 u68 68),Z2300,Z2300⟩,⟨Z3328,Z7823,Z3328,Z3328⟩⟩,⟨⟨Z493,(R (R Z5587 u38 38) u102 102),Z493,Z493⟩,⟨Z1614,(R Z6364 u28 28),Z1614,Z1614⟩,⟨Z2482,Z7114,Z2482,Z2482⟩,Z3575⟩,⟨⟨(R u71 Z748 71),Z5761,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u52 52),Z6520,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u53 Z2726 53),(R Z7456 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3821⟩,⟨⟨Z1082,Z6036,Z1082,Z1082⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z6716 u68 68) u80 80),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7668,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z5004 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5256,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,(R Z6236 u80 80),Z1384,Z1384⟩,⟨Z2346,Z6892,Z2346,Z2346⟩,Z3382⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z5627,(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u1 Z1672 1),Z6406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z7179,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u65 Z843 65),Z5830,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z6560 u28 28),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R u53 Z2836 53),(R Z7512 u28 28),(R u53 Z2836 53),(R u53 Z2836 53)⟩,Z3866⟩,⟨⟨Z1123,Z6070,Z1123,Z1123⟩,⟨(R Z2161 u58 58),(R Z6759 u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7729,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z5060 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5066 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,Z6082,Z1128,Z1128⟩,⟨Z2171,(R (R Z6781 u68 68) u80 80),Z2171,Z2171⟩,⟨(R Z3120 u128 128),(R Z7737 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5262 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z6246,Z1391,Z1391⟩,⟨(R u62 Z2358 62),Z6897,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3390⟩,⟨⟨(R u29 Z609 29),Z5642,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1695 65),Z6416,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7241,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3651⟩,⟨⟨(R u65 Z853 65),Z5845,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6580,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2850 u56 56),(R Z7526 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5120 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z6124,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2206 43),(R Z6814 u68 68),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3229,(R Z7765 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u1 Z392 1),Z5441,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z6296 u80 80),Z1553,Z1553⟩,⟨(R u43 Z2413 43),(R Z6961 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3471⟩,⟨⟨Z663,Z5691,Z663,Z663⟩,⟨(R Z1759 u102 102),(R Z6454 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2637 u52 52),(R Z7302 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3715⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5978 u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6634,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7590 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1222,(R Z6174 u80 80),Z1222,Z1222⟩,⟨Z2280,(R Z6849 u68 68),Z2280,Z2280⟩,⟨Z3317,Z7799,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z459 26),Z5486,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1588,(R Z6338 u80 80),Z1588,Z1588⟩,⟨Z2456,(R Z7058 u28 28),Z2456,Z2456⟩,Z3547⟩,⟨⟨(R u7 Z713 7),(R (R Z5731 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z6496 u28 28),Z1818,Z1818⟩,⟨(R u116 Z2695 116),(R Z7416 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3776⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z6010 u68 68),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u120 Z2062 120),Z6680,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2960 121),(R Z7633 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4981⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5182 u20 20) u84 84),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1368,Z6206,Z1368,Z1368⟩,⟨(R Z2316 u61 61),(R Z6875 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3352,Z7831,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5600 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1637,Z6378,Z1637,Z1637⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7133 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3594⟩,⟨⟨Z768,Z5773,Z768,Z768⟩,⟨(R u116 Z1847 116),(R Z6536 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u53 Z2738 53),(R Z7464 u80 80),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3835⟩,⟨⟨(R Z1101 u30 30),Z6046,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6732 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7690 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z5011 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5072 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z6092,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R (R Z6787 u68 68) u80 80),Z2180,Z2180⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7744 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z5275,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1427,(R Z6256 u28 28),Z1427,Z1427⟩,⟨(R Z2370 u38 38),(R Z6922 u28 28),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3422⟩,⟨⟨Z629,(R (R Z5655 u38 38) u102 102),Z629,Z629⟩,⟨(R u65 Z1703 65),Z6426,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z7261,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3663⟩,⟨⟨Z864,(R Z5954 u68 68),Z864,Z864⟩,⟨(R u7 Z1986 7),Z6588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2860 120),Z7541,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5126 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),Z6136,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,(R Z6825 u68 68),Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),Z7772,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z5452,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1558,(R Z6304 u80 80),Z1558,Z1558⟩,⟨Z2431,Z6979,Z2431,Z2431⟩,Z3488⟩,⟨⟨Z686,Z5701,Z686,Z686⟩,⟨(R Z1763 u102 102),Z6464,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2644 116),Z7339,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3733⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z5986 u68 68),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u71 Z2022 71),Z6644,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7594 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5155 u20 20) u84 84),Z247,Z247⟩,⟨(R Z1229 u84 84),Z6182,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,(R Z6856 u68 68),Z2285,Z2285⟩,⟨Z3321,Z7809,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z470 76),Z5492,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1600 u93 93),Z6350,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2463,Z7064,Z2463,Z2463⟩,Z3564⟩,⟨⟨(R u7 Z720 7),(R (R Z5737 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z6506,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7437 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3784⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z6018 u68 68),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u120 Z2075 120),Z6692,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2964 121),(R Z7644 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4991 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5236 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1373,Z6216,Z1373,Z1373⟩,⟨Z2325,Z6885,Z2325,Z2325⟩,⟨Z3359,Z7850,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5606 u38 38) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6386,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),Z7153,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨Z782,Z5782,Z782,Z782⟩,⟨Z1855,(R Z6546 u28 28),Z1855,Z1855⟩,⟨(R u62 (R u53 Z2777 53) 62),(R Z7471 u80 80),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,Z3858⟩,⟨⟨Z1107,Z6054,Z1107,Z1107⟩,⟨Z2141,(R Z6741 u68 68),Z2141,Z2141⟩,⟨(R u121 Z3046 121),Z7707,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5096 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),Z6108,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,(R Z6798 u68 68),Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z7749 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z343 7),Z5297,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u29 Z1461 29),Z6268,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2386 126),Z6928,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z5662 u38 38) u102 102),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1714,Z6434,Z1714,Z1714⟩,⟨Z2611,Z7273,Z2611,Z2611⟩,Z3690⟩,⟨⟨(R Z887 u20 20),(R Z5962 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1993 7),Z6602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7561,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5133 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u20 20),Z6148,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2247 43),(R Z6834 u68 68),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3255,Z7781,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5458 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1564 29),(R Z6314 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2443,(R Z6993 u28 28),Z2443,Z2443⟩,Z3501⟩,⟨⟨(R Z699 u80 80),(R (R Z5711 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u43 Z1773 43),Z6474,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z2648 116),(R Z7358 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3742⟩,⟨⟨Z958,(R Z5994 u68 68),Z958,Z958⟩,⟨Z2035,Z6656,Z2035,Z2035⟩,⟨(R u121 Z2952 121),Z7608,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4927⟩⟩,⟨⟨⟨Z284,(R (R Z5170 u20 20) u84 84),Z284,Z284⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6190,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2289 u107 107),(R Z6860 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3325,Z7819,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z481 76),Z5501,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1604,Z6358,Z1604,Z1604⟩,⟨(R Z2477 u64 64),(R Z7077 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R Z5745 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z6514,Z1831,Z1831⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7446 u28 28) u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3805⟩,⟨⟨Z1076,Z6030,Z1076,Z1076⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6708,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3018,Z7656,Z3018,Z3018⟩,Z4997⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5246,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,Z6230,Z1377,Z1377⟩,⟨Z2342,Z6889,Z2342,Z2342⟩,Z3376⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),Z5612,(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u1 Z1663 1),Z6400,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z7173 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3620⟩,⟨⟨(R u1 Z817 1),Z5821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1866 u68 68),(R Z6554 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7491 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3862⟩,⟨⟨Z1115,(R Z6062 u28 28),Z1115,Z1115⟩,⟨Z2151,(R (R Z6754 u28 28) u68 68),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7715,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z5050⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5115 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1158 71),Z6116,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2196 43),(R (R Z6808 u28 28) u68 68),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3208 126),(R Z7756 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),Z5312,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1541 126),Z6280,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2402 43),(R Z6941 u80 80),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3445⟩,⟨⟨Z653,Z5671,Z653,Z653⟩,⟨Z1741,Z6446,Z1741,Z1741⟩,⟨Z2631,(R (R Z7297 u28 28) u80 80),Z2631,Z2631⟩,Z3707⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5970 u68 68) u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6618,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7578 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z6160,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2254,(R (R Z6841 u28 28) u68 68),Z2254,Z2254⟩,⟨(R Z3259 u128 128),Z7791,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z436,Z5467,Z436,Z436⟩,⟨Z1578,(R Z6328 u80 80),Z1578,Z1578⟩,⟨Z2451,Z7012,Z2451,Z2451⟩,Z3528⟩,⟨⟨(R Z704 u80 80),(R (R Z5725 u38 38) u102 102),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1814 u67 67),Z6484,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2658,Z7373,Z2658,Z2658⟩,Z3760⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6002 u68 68),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6664,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2956 121),Z7615,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4936⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5176 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1341,Z6198,Z1341,Z1341⟩,⟨Z2304,(R Z6865 u68 68),Z2304,Z2304⟩,⟨Z3333,Z7824,Z3333,Z3333⟩⟩,⟨⟨(R u43 Z512 43),Z5588,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6366,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z7115,Z2485,Z2485⟩,Z3579⟩,⟨⟨(R u71 Z749 71),Z5766,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1842 u52 52),Z6522,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u53 Z2729 53),(R Z7457 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩,⟨⟨Z1088,Z6038,Z1088,Z1088⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z6721 u28 28) u68 68),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3022 57),Z7669,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z5005 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5257,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1386,Z6238,Z1386,Z1386⟩,⟨Z2347,Z6893,Z2347,Z2347⟩,Z3384⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z5630,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R u1 Z1674 1),Z6408,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),(R Z7189 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3642⟩,⟨⟨(R u65 Z845 65),Z5831,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z6566 u28 28),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u53 Z2837 53),Z7517,(R u53 Z2837 53),(R u53 Z2837 53)⟩,Z3868⟩,⟨⟨Z1124,Z6074,Z1124,Z1124⟩,⟨Z2164,(R (R Z6764 u68 68) u80 80),Z2164,Z2164⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7733 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z5061 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5067 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,Z6084,Z1129,Z1129⟩,⟨Z2173,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7740 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5263 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,Z6248,Z1392,Z1392⟩,⟨(R u62 Z2360 62),Z6898,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3413⟩,⟨⟨(R u29 Z615 29),Z5645,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1698 65),Z6418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7247,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3656⟩,⟨⟨(R u65 Z854 65),Z5846,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z6582,Z1977,Z1977⟩,⟨(R u120 Z2856 120),(R Z7527 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5121 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z6128,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),(R (R Z6819 u28 28) u68 68),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3230,(R Z7767 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z396 1),Z5442,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u29 Z1554 29),(R Z6298 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2425,Z6964,Z2425,Z2425⟩,Z3472⟩,⟨⟨Z683,Z5692,Z683,Z683⟩,⟨(R Z1760 u102 102),(R Z6456 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2640 116),(R Z7303 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3716⟩,⟨⟨Z917,(R Z5980 u68 68),Z917,Z917⟩,⟨(R u71 Z2018 71),Z6636,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4913 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5150 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u120 Z1223 120),(R Z6176 u80 80),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2281 76),(R Z6851 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,Z7800,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z460 26),Z5487,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1589,(R Z6340 u80 80),Z1589,Z1589⟩,⟨Z2458,Z7060,Z2458,Z2458⟩,Z3548⟩,⟨⟨(R u7 Z714 7),(R (R Z5732 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z6498,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7418 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3778⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z6012 u68 68),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u120 Z2064 120),Z6686,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2961 121),Z7636,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4985⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5186 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,Z6208,Z1369,Z1369⟩,⟨(R Z2318 u61 61),(R Z6878 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3353,Z7834,Z3353,Z3353⟩⟩,⟨⟨Z531,(R (R Z5601 u38 38) u102 102),Z531,Z531⟩,⟨Z1643,Z6380,Z1643,Z1643⟩,⟨(R (R Z2505 u80 80) u128 128),Z7145,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3596⟩,⟨⟨Z774,Z5777,Z774,Z774⟩,⟨Z1849,(R Z6538 u28 28),Z1849,Z1849⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7468 u80 80),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z3837⟩,⟨⟨Z1103,Z6048,Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z6733 u68 68) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z5013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5089 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1139 7),Z6098,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R (R Z6788 u68 68) u80 80),Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R Z7745 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5276,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),Z6258,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2377 126),Z6924,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨Z632,(R (R Z5656 u38 38) u102 102),Z632,Z632⟩,⟨(R u65 Z1704 65),Z6428,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2590 116),Z7262,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3665⟩,⟨⟨(R u26 Z869 26),(R Z5956 u68 68),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1987 7),Z6592,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,Z7542,Z2868,Z2868⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),Z6138,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2243 43),(R (R Z6829 u28 28) u68 68),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7777,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5454 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1559,(R Z6308 u80 80),Z1559,Z1559⟩,⟨Z2435,(R Z6982 u28 28),Z2435,Z2435⟩,Z3493⟩,⟨⟨Z687,Z5707,Z687,Z687⟩,⟨(R Z1764 u102 102),Z6466,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2645 116),Z7340,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3735⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5988 u68 68),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2023 71),Z6650,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5156 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 Z1276 121),Z6184,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),(R Z6857 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3322,Z7812,Z3322,Z3322⟩⟩,⟨⟨Z473,Z5493,Z473,Z473⟩,⟨(R Z1601 u93 93),Z6352,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2469,(R (R Z7072 u28 28) u80 80),Z2469,Z2469⟩,Z3566⟩,⟨⟨(R u7 Z722 7),(R (R Z5738 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z6508,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7439 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3787⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6020 u68 68),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u120 Z2076 120),Z6698,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7645 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4992⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5239,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1374,Z6218,Z1374,Z1374⟩,⟨Z2332,(R Z6886 u80 80),Z2332,Z2332⟩,Z3372⟩,⟨⟨(R u76 Z582 76),(R (R Z5607 u38 38) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6390,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7154,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3615⟩,⟨⟨(R Z783 u12 12),Z5788,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1856 116),(R Z6548 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7473 u80 80),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z3859⟩,⟨⟨Z1108,Z6056,Z1108,Z1108⟩,⟨Z2143,(R Z6743 u68 68),Z2143,Z2143⟩,⟨(R u121 Z3048 121),Z7708,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5097 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z6110 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R Z6799 u68 68),Z2188,Z2188⟩,⟨(R u126 Z3205 126),(R Z7750 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),Z5301,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6272,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3430⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5665,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1726,Z6436,Z1726,Z1726⟩,⟨Z2613,Z7275,Z2613,Z2613⟩,Z3691⟩,⟨⟨Z897,(R Z5964 u68 68),Z897,Z897⟩,⟨(R u7 Z1995 7),Z6606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7563,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5136 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6150,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u43 Z2248 43),(R Z6835 u68 68),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3256,Z7783,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5459 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1566 29),(R Z6316 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2448 u107 107),(R Z6994 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3503⟩,⟨⟨(R Z700 u80 80),(R (R Z5712 u38 38) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u43 Z1782 43),Z6476,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 Z2649 116),Z7366,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3754⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5996 u68 68),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2048,Z6658,Z2048,Z2048⟩,⟨(R u121 Z2953 121),Z7612,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4929⟩⟩,⟨⟨⟨Z285,(R (R Z5171 u20 20) u84 84),Z285,Z285⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6192,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6862 u68 68),Z2295,Z2295⟩,⟨Z3326,Z7820,Z3326,Z3326⟩⟩,⟨⟨Z484,Z5502,Z484,Z484⟩,⟨(R Z1605 u93 93),Z6360,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2480 u64 64),(R Z7078 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R (R Z5746 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z6516,Z1833,Z1833⟩,⟨(R u53 Z2722 53),(R (R Z7449 u28 28) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3806⟩,⟨⟨Z1077,Z6032,Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z6713 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7660,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z5000⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5247 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,Z6232,Z1379,Z1379⟩,⟨Z2344,Z6890,Z2344,Z2344⟩,Z3378⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5615,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1666 1),Z6402,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7175,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R u1 Z823 1),Z5822,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z6556 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z7502 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨Z1119,(R Z6064 u28 28),Z1119,Z1119⟩,⟨(R Z2157 u58 58),(R Z6756 u68 68),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3071,Z7717,Z3071,Z3071⟩,Z5056⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102),Z35,Z35⟩,⟨(R u71 Z1161 71),Z6118,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2198 43),(R Z6810 u68 68),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3209 126),(R Z7758 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5435,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u126 Z1542 126),Z6284,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R Z6942 u80 80),Z2404,Z2404⟩,Z3449⟩,⟨⟨Z654,Z5680,Z654,Z654⟩,⟨Z1746,Z6448,Z1746,Z1746⟩,⟨Z2632,(R Z7298 u80 80),Z2632,Z2632⟩,Z3708⟩,⟨⟨(R Z913 u84 84),(R (R Z5972 u68 68) u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z6620,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7581,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z6166,Z1210,Z1210⟩,⟨Z2256,(R (R Z6843 u28 28) u68 68),Z2256,Z2256⟩,⟨(R Z3260 u128 128),Z7793,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z440,Z5468,Z440,Z440⟩,⟨Z1584,(R Z6330 u80 80),Z1584,Z1584⟩,⟨(R Z2452 u107 107),Z7018,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3531⟩,⟨⟨Z705,(R (R Z5726 u38 38) u102 102),Z705,Z705⟩,⟨(R (R Z1815 u67 67) u107 107),Z6490,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2665,Z7379,Z2665,Z2665⟩,Z3762⟩,⟨⟨(R Z969 u67 67),(R Z6004 u68 68),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2055 u56 56),Z6672,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2957 121),Z7617,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4955 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5177 u20 20) u84 84),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1358,Z6200,Z1358,Z1358⟩,⟨Z2306,(R Z6866 u68 68),Z2306,Z2306⟩,⟨Z3339,Z7826,Z3339,Z3339⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5591,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6368,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z7121,Z2491,Z2491⟩,Z3589⟩,⟨⟨(R u71 Z751 71),Z5767,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1843 u52 52),Z6524,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u53 Z2731 53),(R Z7458 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3824⟩,⟨⟨Z1089,Z6040,Z1089,Z1089⟩,⟨(R u121 Z2115 121),(R Z6723 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z7672,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z5006 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5258 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,Z6240,Z1388,Z1388⟩,⟨Z2348,Z6894,Z2348,Z2348⟩,Z3385⟩,⟨⟨Z599,Z5631,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z6410 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7193 u80 80),Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u65 Z847 65),Z5837,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z6568 u28 28),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u53 Z2838 53),Z7518,(R u53 Z2838 53),(R u53 Z2838 53)⟩,Z3873⟩,⟨⟨Z1125,Z6076,Z1125,Z1125⟩,⟨Z2166,(R Z6771 u68 68),Z2166,Z2166⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7734 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5068 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z6086,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,(R (R Z6785 u68 68) u80 80),Z2175,Z2175⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5266 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z6252,Z1393,Z1393⟩,⟨(R u62 Z2364 62),Z6900,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3415⟩,⟨⟨(R u29 Z618 29),Z5652,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u58 58),(R Z7253 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3658⟩,⟨⟨(R u65 Z856 65),Z5852,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6584,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),Z7535,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5122 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R Z6130 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2210 43),(R Z6821 u68 68),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3231,Z7769,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),Z5444,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1555 29),(R Z6300 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2429,(R Z6972 u28 28),Z2429,Z2429⟩,Z3473⟩,⟨⟨Z684,Z5696,Z684,Z684⟩,⟨(R Z1761 u102 102),Z6460,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2642 116),Z7313,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3718⟩,⟨⟨Z935,(R Z5982 u68 68),Z935,Z935⟩,⟨(R u71 Z2019 71),Z6638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5151 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u120 Z1224 120),Z6178,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2283 76),(R Z6852 u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3319,Z7802,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),Z5488,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1597,(R Z6346 u80 80),Z1597,Z1597⟩,⟨Z2459,Z7061,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R (R Z5733 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z6500,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7427 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3780⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),(R Z6014 u68 68),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u120 Z2073 120),Z6688,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2962 121),Z7639,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4986⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5211 u38 38) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1370,Z6212,Z1370,Z1370⟩,⟨Z2322,(R Z6880 u68 68),Z2322,Z2322⟩,⟨Z3355,Z7843,Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5602 u38 38) u102 102),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1654 u128 128),Z6382,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),Z7147,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3609⟩,⟨⟨(R Z779 u12 12),Z5778,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 Z1850 116),(R Z6542 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7469 u80 80),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z3840⟩,⟨⟨Z1104,Z6050,Z1104,Z1104⟩,⟨(R Z2131 u107 107),(R (R Z6738 u28 28) u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7701,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z6100,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R (R Z6789 u68 68) u80 80),Z2185,Z2185⟩,⟨(R u126 Z3198 126),(R Z7747 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),Z5292,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),Z6260,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),Z6925,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5657 u38 38) u102 102),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1706,Z6430,Z1706,Z1706⟩,⟨(R u116 Z2599 116),Z7265,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3668⟩,⟨⟨(R u26 Z873 26),(R Z5958 u68 68),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1990 7),Z6598,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,Z7548,Z2869,Z2869⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5128 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1177,Z6144,Z1177,Z1177⟩,⟨(R u43 Z2244 43),(R Z6831 u68 68),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7778,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5456 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,(R (R Z6310 u28 28) u80 80),Z1560,Z1560⟩,⟨Z2437,Z6988,Z2437,Z2437⟩,Z3495⟩,⟨⟨Z695,(R (R Z5709 u38 38) u102 102),Z695,Z695⟩,⟨Z1765,Z6468,Z1765,Z1765⟩,⟨(R u116 Z2646 116),(R Z7353 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3737⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5990 u28 28) u68 68),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z2024,Z6652,Z2024,Z2024⟩,⟨(R u121 Z2950 121),Z7605,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4920 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5165 u20 20) u84 84),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u121 Z1277 121),Z6186,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),(R Z6858 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3323,Z7814,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z477 76),Z5494,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1602 u93 93),Z6354,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2472,(R Z7074 u80 80),Z2472,Z2472⟩,Z3568⟩,⟨⟨(R u7 Z723 7),(R (R Z5741 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z6510,Z1827,Z1827⟩,⟨(R u116 Z2706 116),(R (R Z7444 u28 28) u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3789⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6026 u68 68),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2078 u102 102),Z6700,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7648 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4994⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5241,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,Z6222,Z1375,Z1375⟩,⟨Z2334,Z6887,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u76 Z588 76),Z5610,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6392,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),Z7160,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3616⟩,⟨⟨Z811,Z5817,Z811,Z811⟩,⟨(R u116 Z1858 116),(R Z6550 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2790 62),(R Z7483 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩,⟨⟨Z1110,Z6058,Z1110,Z1110⟩,⟨Z2145,(R Z6748 u68 68),Z2145,Z2145⟩,⟨(R u121 Z3055 121),Z7713,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5100 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z6112 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2194 43),(R Z6802 u68 68),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3206 126),(R Z7751 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5305,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6276,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6938 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3441⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5666,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1734 u38 38),Z6438,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2625,Z7289,Z2625,Z2625⟩,Z3694⟩,⟨⟨Z909,(R Z5966 u68 68),Z909,Z909⟩,⟨(R u7 Z1996 7),Z6610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1206 u56 56),Z6152,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2250 43),(R (R Z6839 u28 28) u68 68),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3257,Z7787,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5462 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u29 Z1568 29),(R Z6318 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2449 u107 107),(R Z6997 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3505⟩,⟨⟨(R Z701 u80 80),(R (R Z5715 u38 38) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1788 u3 3),Z6478,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2651,Z7367,Z2651,Z2651⟩,Z3756⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5998 u68 68),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2052 u38 38),Z6660,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2954 121),Z7613,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4932⟩⟩,⟨⟨⟨Z287,(R (R Z5172 u20 20) u84 84),Z287,Z287⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z6194 u28 28),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2297,(R Z6863 u68 68),Z2297,Z2297⟩,⟨Z3327,Z7822,Z3327,Z3327⟩⟩,⟨⟨(R Z491 u90 90),Z5508,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1606,(R Z6362 u28 28),Z1606,Z1606⟩,⟨Z2481,(R Z7097 u28 28),Z2481,Z2481⟩,Z3574⟩,⟨⟨(R u71 Z746 71),(R (R Z5752 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,Z6518,Z1836,Z1836⟩,⟨(R u53 Z2723 53),(R Z7454 u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3818⟩,⟨⟨Z1079,Z6034,Z1079,Z1079⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6715 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3020 57),Z7663,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z5002 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5248,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R Z6234 u80 80),Z1381,Z1381⟩,⟨Z2345,(R Z6891 u28 28),Z2345,Z2345⟩,Z3380⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5626,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u1 Z1668 1),Z6404,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),(R Z7178 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨(R u65 Z840 65),Z5827,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),(R Z6558 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2825,Z7508,Z2825,Z2825⟩,Z3864⟩,⟨⟨Z1121,Z6068,Z1121,Z1121⟩,⟨(R Z2159 u58 58),(R Z6757 u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7727,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z5058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5117 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),Z6120,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2200 43),(R Z6811 u68 68),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7759 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z387,Z5437,Z387,Z387⟩,⟨(R u126 Z1546 126),Z6292,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2407 43),(R Z6949 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3469⟩,⟨⟨Z656,Z5685,Z656,Z656⟩,⟨Z1752,Z6450,Z1752,Z1752⟩,⟨(R Z2634 u52 52),(R Z7299 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5974 u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6626,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2920 120),(R Z7588 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u120 Z1212 120),Z6168,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2259,(R (R Z6844 u28 28) u68 68),Z2259,Z2259⟩,⟨(R Z3261 u128 128),Z7797,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u26 Z446 26),Z5471,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1585,(R Z6332 u80 80),Z1585,Z1585⟩,⟨(R Z2453 u107 107),Z7024,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R (R Z5727 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6492,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7385,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3763⟩,⟨⟨Z1023,(R Z6006 u68 68),Z1023,Z1023⟩,⟨(R (R Z2056 u38 38) u56 56),Z6674,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2958 121),Z7627,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4960⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5178 u20 20) u84 84),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6202,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2310,(R Z6868 u68 68),Z2310,Z2310⟩,⟨Z3341,Z7827,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z520 76),Z5596,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6370,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),(R Z7129 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3591⟩,⟨⟨(R Z754 u80 80),Z5768,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1845,Z6532,Z1845,Z1845⟩,⟨(R u53 Z2732 53),(R Z7461 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3830⟩,⟨⟨Z1095,(R Z6042 u80 80),Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R Z6724 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7686,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z5007 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5260 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1389,Z6242,Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z6895,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3386⟩,⟨⟨(R u29 Z605 29),Z5633,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u65 Z1692 65),(R Z6412 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2567,(R Z7195 u80 80),Z2567,Z2567⟩,Z3645⟩,⟨⟨(R u65 Z849 65),Z5838,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6572,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u53 Z2839 53),(R Z7523 u28 28),(R u53 Z2839 53),(R u53 Z2839 53)⟩,Z3874⟩,⟨⟨Z1126,Z6078,Z1126,Z1126⟩,⟨Z2167,(R Z6772 u68 68),Z2167,Z2167⟩,⟨(R u116 Z3106 116),(R Z7735 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z5063 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37740 ok37740)
