import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s39495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201653272) (lf 7453277329477995986980) (lf 57349)) (node (lf 55528894308389) (lf 1117009263874179112) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 126457528238156) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 138001461477438) (lf 974899) (lf 974899))) (node (node (lf 7379382255801213173892) (lf 1116994971498381370) (lf 1044931877553242160) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 954857686116761644) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 136354475212896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902398014) (lf 7674512142180183867400) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 1035947767908483124) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 138001058463756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 5534689831825006821388) (lf 3195179) (lf 3195179))) (node (node (lf 14698143899) (lf 8412697165899917639704) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 8265123235300205346880) (lf 14161633475) (lf 14161633475)) (node (lf 130857454854310) (lf 1103478676735262756) (lf 130857454854310) (lf 130857454854310)) (node (lf 3277151) (lf 738671708655091732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597573) (lf 1105960) (lf 828759099599880230) (lf 1597573)) (node (lf 11745419427) (lf 1117018059967332392) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 8412724220483030745172) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1103509464806129726) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 122058139484248) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8486529189186280128556) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332377) (lf 1032298) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 6125057697579801018376) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 7822194189957278826520) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 126452293746740) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348688) (lf 1103478675661520916) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473717) (lf 6272568601973985820684) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 1035911485635477528) (lf 6375596059) (lf 6375596059)) (node (lf 15369674885) (lf 9150503904843137646664) (lf 15369674885) (lf 15369674885)) (node (lf 128108608659657) (lf 1103512761596231716) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359079) (lf 999880487445659668) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 91265371258918) (lf 1409392645)) (node (lf 10920940892388331913224) (lf 11543150636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12396576851988690042896) (lf 136353669906516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 134703731114058) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 116557561708628) (lf 1044957166320730182) (lf 1187979)) (node (lf 35737416622121) (lf 102261695397940) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357961242) (lf 1130496974085505032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 8191102041038283653128) (lf 3293455) (lf 3293455))) (node (node (lf 1252017190694215686) (lf 7822257240352062128152) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 1103472078725873686) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 828755799320117260) (lf 3506497) (lf 3506497))) (node (node (lf 1843359) (lf 105557411659816) (lf 1843359) (lf 1843359)) (node (lf 57730333745223) (lf 1008916276150272072) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288167125515646877738) (lf 1103509463195516966) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375481) (lf 1044936278686892054) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 9060728884) (lf 1044928579018211370) (lf 581639)) (node (lf 837764100167843978) (lf 8043681230626878980140) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1035947769519194202) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 1103509466953613406) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 15301927012) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1008918473160097844) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1103509461182251016) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 1044936277747367944) (lf 3162395) (lf 3162395))) (node (node (lf 84122774184073) (lf 109961363914776) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369008) (lf 125356808634426) (lf 21475369008) (lf 21475369008)) (node (lf 9003074085041039229092) (lf 1130494776270176282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 76971720097804) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 102263037575208) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 954875279644983372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 134702523875376) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359103) (lf 1044919782925189146) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155655) (lf 83571944439832) (lf 8781442902787499622436) (lf 155655)) (node (lf 125905692565637) (lf 119853881704488) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 1117004865827848268) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 134704134553680) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 12885426187) (lf 104465953390654) (lf 1138699)) (node (lf 1062946280693907620) (lf 8265123224305089069100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832804051) (lf 1035953267077333092) (lf 14832804051) (lf 14832804051)) (node (lf 17248821441) (lf 6051207670890045292552) (lf 17248821441) (lf 17248821441))) (node (node (lf 3422773267) (lf 774702701744554008) (lf 3422773267) (lf 3422773267)) (node (lf 104465954128038) (lf 119855223881780) (lf 104465954128038) (lf 104465954128038)) (node (lf 12913288357382577569822) (lf 1103492968776024076) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375405) (lf 6272559594774731063308) (lf 3375405) (lf 3375405))) (node (node (lf 120409073868947) (lf 981868290106933272) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867587) (lf 123158187999296) (lf 14295867587) (lf 14295867587)) (node (lf 57731273498697) (lf 138001058660388) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 765693306419363860) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 9060728872) (lf 8560081975002093977638) (lf 1597575)) (node (lf 1035923583015338118) (lf 868392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 138002265882694) (lf 958565) (lf 958565))) (node (node (lf 11610988677) (lf 981901273039798283) (lf 1044939574134489150) (lf 11610988677)) (node (lf 11879702695) (lf 1026915281496997932) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 16845283398) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 738665110377365512) (lf 3293449) (lf 3293449))) (node (node (lf 10268876947) (lf 774702705905336344) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276715) (lf 16643981364) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321425) (lf 1130507970007253012) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 6272586616372495335436) (lf 3391803) (lf 3391803))) (node (node (lf 1302683) (lf 10201579544) (lf 1302683) (lf 1302683)) (node (lf 1026937276696379524) (lf 954873079279550536) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 136355080093924) (lf 1130500274633703462) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 6272631657866327261206) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000343173) (lf 94566456066059) (lf 8781559997477323096102) (lf 10000343173)) (node (lf 58827831877675) (lf 7822257251347178405932) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573321) (lf 8486511200076538052698) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200461496) (lf 1130531063375659082) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1695889) (lf 14630469643) (lf 8781695125257353756746) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 105560230330420) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066955) (lf 138001058430984) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 828755799051681800) (lf 3227925) (lf 3227925))) (node (node (lf 1253527) (lf 837753100688637976) (lf 1253527) (lf 1253527)) (node (lf 11732696719070832476190) (lf 116560715481146) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13134604257418583777378) (lf 1103478675795738646) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3211591) (lf 8560054939110678544396) (lf 3211591) (lf 3211591))) (node (node (lf 1843353) (lf 125351036878888) (lf 1843353) (lf 1843353)) (node (lf 48933703852041) (lf 126457259802696) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 138001058709546) (lf 7315742797) (lf 7315742797)) (node (lf 3473785) (lf 999881586957139990) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 918836583665713163) (lf 101166881488944) (lf 1122313)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 136354072559706) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 1117018061242564708) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 1117004865827602484) (lf 1466515) (lf 1466515)) (node (lf 14832853205) (lf 666609718516678668) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 936823494653034504) (lf 3293467) (lf 3293467))) (node (node (lf 10268876937) (lf 8412634115505134338072) (lf 10268876937) (lf 10268876937)) (node (lf 141300197744817) (lf 12483117114) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 8191264172823892541452) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 954873077803057192) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 981896876067078220) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040902862) (lf 134701986136112) (lf 16040902862) (lf 16040902862)) (node (lf 3506559) (lf 747687702794911780) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286739) (lf 105557411561483) (lf 1044936279626416164) (lf 286739)) (node (lf 125355399856260) (lf 1026943867054456872) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027432077) (lf 1117004866230616140) (lf 14027432077) (lf 14027432077)) (node (lf 2056437) (lf 134705745166440) (lf 2056437) (lf 2056437))) (node (node (lf 614411) (lf 13422911560) (lf 127555697705030) (lf 614411)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 14967005335) (lf 136354743648356) (lf 14967005335) (lf 14967005335)) (node (lf 3227907) (lf 7010438362724686807048) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1008889885857480728) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 123153758814260) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101321375) (lf 1130525561656688652) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 666609715362562060) (lf 3522861) (lf 3522861))) (node (node (lf 10403094669) (lf 123155503644696) (lf 10403094669) (lf 10403094669)) (node (lf 15369609417) (lf 1026926276613275712) (lf 15369609417) (lf 15369609417)) (node (lf 57731273269289) (lf 137999715713060) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 936830091722801172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 837764092583575559) (lf 909828290939273254) (lf 1335443)) (node (lf 26940786663433) (lf 837764092583641132) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 134705073340486) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 14227767303) (lf 111056580591686) (lf 647185)) (node (lf 12819226795) (lf 11543593004) (lf 12819226795) (lf 12819226795)) (node (lf 12691792317210304249880) (lf 1130484879457419272) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244301) (lf 8191093033839028895752) (lf 3244301) (lf 3244301))) (node (node (lf 14295441557) (lf 900803493190074392) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998078618) (lf 105565599039546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564942032) (lf 1130517865612050452) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211583) (lf 8191048000041778364428) (lf 3211583) (lf 3211583))) (node (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 138001058676774) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162479) (lf 828753600967917590) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1155205) (lf 109960223064116) (lf 828759099868315690) (lf 1155205)) (node (lf 90068884532267569981440010) (lf 102266124582956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085524113) (lf 1008926171754922074) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040507) (lf 134704133767248) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 119855223881735) (lf 1071984262045827160) (lf 1302663)) (node (lf 106114751783085) (lf 981894675969933364) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956933029675210) (lf 137997836664840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 7453277314084833198088) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 8412580072309605793816) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 8486484160886587736122) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777316) (lf 1130507970141470742) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3342663) (lf 8560081960708442816524) (lf 3342663) (lf 3342663))) (node (node (lf 15100747921) (lf 918836583665713192) (lf 15100747921) (lf 15100747921)) (node (lf 14027399305) (lf 1117002667207360584) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 1130514568553513002) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 8191291199919214952470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 981886982677020730) (lf 1071957878195994672) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 918828889097732140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 125359358771296) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 6493884492663606050824) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 1026937269984591924) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305037) (lf 1130488178260787212) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1071931485487415304) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559289) (lf 109964048269376) (lf 17248559289) (lf 17248559289)) (node (lf 108203214782563847118798918) (lf 137999044771866) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 6124994653782087483412) (lf 3227993) (lf 3227993))) (node (node (lf 12013887651) (lf 1008918473160097832) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 8412724216084984234060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 1103496269726875696) (lf 131407076245678) (lf 131407076245678)) (node (lf 774702707851493400) (lf 8781397866791225835556) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1106053) (lf 126452897726504) (lf 936838888352776228) (lf 1106053)) (node (lf 10846892702916925472774) (lf 123153758814248) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695823) (lf 981901274113589332) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 1008918475777507404) (lf 114361558040656) (lf 1663115)) (node (lf 7449485359) (lf 8486511174787770613804) (lf 7449485359) (lf 7449485359)) (node (lf 1818774) (lf 136354877866086) (lf 1818774) (lf 1818774)) (node (lf 3350935) (lf 6051225685288554807304) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 774702702281457688) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 1117018059967332404) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 8191020978444014092300) (lf 3309873) (lf 3309873))) (node (node (lf 120956615032972) (lf 125354526933016) (lf 120956615032972) (lf 120956615032972)) (node (lf 15369576581) (lf 136352327729216) (lf 15369576581) (lf 15369576581)) (node (lf 66527500509225) (lf 1130517866685792292) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424613) (lf 909808494495481876) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 954857684640038923) (lf 1044936279760633894) (lf 1089541)) (node (lf 57727649128485) (lf 954857684640104492) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 1035944470984310868) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 134706147213382) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 1117009264881107028) (lf 999913472794427462) (lf 385055)) (node (lf 16040583343) (lf 11543756844) (lf 16040583343) (lf 16040583343)) (node (lf 51133398212635) (lf 1103472077786349576) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162383) (lf 828753600028393480) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1008889885857579032) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8265060181606887161914) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1103509461987557396) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 8560027917512914272268) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 94565113888808) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 8486511190180933402696) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 1130514568285077542) (lf 58830516477995) (lf 58830516477995)) (node (lf 3482023) (lf 792716003695263766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 425995) (lf 8560081977201117233194) (lf 1105927)) (node (lf 102816082649251) (lf 864785693569187884) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322190992) (lf 1026940570264436826) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 1130534362313244752) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 1117002666804314164) (lf 97318457409680) (lf 97318457409680)) (node (lf 1810525) (lf 134699301928968) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 8781442887394336833544) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 8043681219631762702360) (lf 48929945329673) (lf 48929945329673)) (node (lf 864796144299262110) (lf 123157785346106) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906709733) (lf 1130525562327777302) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 1044936278015803404) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 1026922976333217832) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 130307430383788) (lf 1130525563669954602) (lf 130307430383788) (lf 130307430383788)) (node (lf 3441021) (lf 828753601236353050) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760605869320014209030) (lf 12482723847) (lf 1044931877553094704) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 8043735273822407524396) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1035951068054077536) (lf 1744981) (lf 1744981)) (node (lf 69826975096895) (lf 6493920521460625080328) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940553) (lf 868363) (lf 14026940553) (lf 14026940553)) (node (lf 12416606375) (lf 1117009263874179124) (lf 12416606375) (lf 12416606375)) (node (lf 1810637) (lf 1103475376589717516) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863))) (node (node (lf 10404368998033136959498) (lf 116558433779736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 918839884214009920) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 1103473179177041956) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 8559982885914686996500) (lf 3440987) (lf 3440987))) (node (node (lf 29139809902627) (lf 981901273039798312) (lf 29139809902627) (lf 29139809902627)) (node (lf 981897982089117834) (lf 9150593979034708475980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 1130525564072607792) (lf 958547) (lf 958547)) (node (lf 1026904287253135384) (lf 8560054952304818077732) (lf 1026904287253135384) (lf 1026904287253135384)))))) (node (node (node (node (node (lf 155653) (lf 10200743947) (lf 7674638258362913259556) (lf 155653)) (node (lf 55528894341157) (lf 116556688949288) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285802504266) (lf 9150621000632472748108) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1007715) (lf 16443179078) (lf 1007715) (lf 1007715))) (node (node (lf 900799099506311300) (lf 102263037575179) (lf 1071953475720118320) (lf 900799099506311300)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623764) (lf 15033417824) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544365527102) (lf 666607517547266056) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 119853881704500) (lf 12819259543) (lf 12819259543)) (node (lf 69825364451359) (lf 1130507969470382092) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 5682263784414951669772) (lf 3244331) (lf 3244331))) (node (node (lf 12550627475) (lf 981868288764755992) (lf 12550627475) (lf 12550627475)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704486) (lf 792723702625468452) (lf 130857387704486) (lf 130857387704486)) (node (lf 3293535) (lf 6494001592850987663380) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1138823) (lf 327691) (lf 792724798580326438) (lf 1138823)) (node (lf 127005338427555) (lf 125352782102568) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 8486511196778003169364) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1130531062570352702) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270128132100) (lf 13690830859) (lf 127555697705048) (lf 9887797121270128132100)) (node (lf 7449468967) (lf 1026915280154820652) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 136347898544234) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 6272631650169745866760) (lf 3178761) (lf 3178761))) (node (node (lf 46732801155093) (lf 8043555118842196099096) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 868404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401323098192) (lf 1130500273425743892) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506485) (lf 6493929530858903093260) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 10201415704) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964864194) (lf 918844283602698312) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 136904835915977) (lf 1130534359360454692) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457383) (lf 1044916484390453268) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 999890383050162214) (lf 2483134469)) (node (lf 1400875) (lf 1116987273641361452) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 14228111444) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988130267224) (lf 138002265997386) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187975) (lf 1008926172627337306) (lf 1071984262045827142) (lf 1187975)) (node (lf 35737416605737) (lf 12482723892) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357895706) (lf 1103478674856214536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 8560036922513145774088) (lf 3326223) (lf 3326223))) (node (node (lf 1252017190627065862) (lf 8043618169236979400728) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823216705567) (lf 918836587021303866) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 7010528436916257636364) (lf 3522881) (lf 3522881))) (node (node (lf 15101075615) (lf 116553870114856) (lf 15101075615) (lf 15101075615)) (node (lf 48933166964745) (lf 8486529204579442917448) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 1130534359494672422) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408249) (lf 855766398478565398) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 8456142859) (lf 8560199070791429079082) (lf 1122439)) (node (lf 837765199679471754) (lf 8265042159511796252716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107586627) (lf 14630600794) (lf 6107586627) (lf 6107586627)) (node (lf 1711434936395595868) (lf 1130531064717836382) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473613) (lf 15301640203) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1026932871938015284) (lf 3959857203) (lf 3959857203)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 1071957875511640072) (lf 3195163) (lf 3195163))) (node (node (lf 10268893321) (lf 9150485864056349065240) (lf 10268893321) (lf 10268893321)) (node (lf 106115691389105) (lf 1026922978078392378) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 999876089399001100) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 981890277923356712) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 8265123241897275113548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 138001058758704) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 936833390794637338) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 94560953106439) (lf 101166076182564) (lf 155659)) (node (lf 94569074278532) (lf 14630469672) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980237) (lf 112158642618444) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 138002669437008) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 1008916276754251848) (lf 1044939579503476798) (lf 106507)) (node (lf 1062946280693907596) (lf 8412697176895033917484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916693) (lf 15301689444) (lf 14295916693) (lf 14295916693)) (node (lf 141303889002688) (lf 6124994647185017716744) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5570256915) (lf 83566373699608) (lf 5570256915) (lf 5570256915)) (node (lf 104465954128022) (lf 1026943867054456884) (lf 104465954128022) (lf 104465954128022)) (node (lf 15101321435) (lf 1130514566540247052) (lf 15101321435) (lf 15101321435)) (node (lf 3391789) (lf 6493920523659648335884) (lf 3391789) (lf 3391789))) (node (node (lf 8043618172539877081226) (lf 8412724187497681911832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609411) (lf 9150593972437638709312) (lf 15369609411) (lf 15369609411)) (node (lf 57731273498665) (lf 1103486373316771876) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408225) (lf 936849887495585812) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 8456044555) (lf 8781442903887011250214) (lf 1204363)) (node (lf 26940786663461) (lf 136347495776296) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1008922873220038740) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 138002668585030) (lf 958549) (lf 958549))) (node (node (lf 13758734477) (lf 1026937269984591883) (lf 8560199081786545356862) (lf 13758734477)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 53332287234073) (lf 134705744666728) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 7453223270889304653832) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 1032244) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248821471) (lf 134700107087892) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 828747003226963980) (lf 3440955) (lf 3440955))) (node (node (lf 1302679) (lf 1116976278928293912) (lf 1302679) (lf 1302679)) (node (lf 1026937276964814980) (lf 116561655005256) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 128108541542600) (lf 101166210785318) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 6493992586751244533782) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074084997) (lf 102263909990452) (lf 936839987864404006) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556937) (lf 1008926170412744794) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905574121656) (lf 1071967769841221706) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1302667) (lf 14630871130) (lf 999913472794493008) (lf 1302667)) (node (lf 11215841098488869093392) (lf 12885426228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066907) (lf 1103486371437723656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 765686708141637640) (lf 3326229) (lf 3326229))) (node (node (lf 10671546515) (lf 102264782405656) (lf 10671546515) (lf 10671546515)) (node (lf 12953575611) (lf 954865384040333370) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 1130500273559961622) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 7010555458514021908492) (lf 3227975) (lf 3227975))) (node (node (lf 1581201) (lf 426024) (lf 1581201) (lf 1581201)) (node (lf 57729796874249) (lf 13422641224) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 1130507971483648042) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 1044917583901933590) (lf 3506553) (lf 3506553)))) (node (node (node (lf 22541666230281) (lf 918836587893719098) (lf 936849889374634032) (lf 22541666230281)) (node (lf 24741897609229) (lf 8043699245025388494892) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 14630764634) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 6051162634893771505672) (lf 2105589) (lf 2105589))) (node (node (lf 5436219409) (lf 125353654730852) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 112158642372660) (lf 12550824099) (lf 12550824099)) (node (lf 14832853197) (lf 1103463281961631756) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 74772696842248) (lf 3326235) (lf 3326235))) (node (node (lf 12416393365) (lf 918817893981454360) (lf 12416393365) (lf 12416393365)) (node (lf 17248559295) (lf 102263037968442) (lf 17248559295) (lf 17248559295)) (node (lf 65428391780423) (lf 137999044624410) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473749) (lf 8781559983183671934988) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 109958276907048) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 119860458373196) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902830) (lf 138000521019440) (lf 16040902830) (lf 16040902830)) (node (lf 3539327) (lf 7674593222366639472676) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 109960491499560) (lf 1071957877390688292) (lf 548883)) (node (lf 1026915284114751620) (lf 123152416636968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 8265123246295321624660) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 138004682702958) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 954875280248963148) (lf 130854232637510) (lf 1155211)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 1818834) (lf 15301853284) (lf 1818834) (lf 1818834)) (node (lf 3252619) (lf 675614715594063880) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 1026904284635398168) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 1035953265466703924) (lf 12953526425) (lf 12953526425)) (node (lf 14967070927) (lf 1103509461450686476) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801))) (node (node (lf 1220749) (lf 9150593950447406153752) (lf 1220749) (lf 1220749)) (node (lf 13758963845) (lf 126456722931776) (lf 13758963845) (lf 13758963845)) (node (lf 66527500738633) (lf 1103492970386636836) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539297) (lf 81369766608916) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 837764092583575563) (lf 936849888703545382) (lf 1597587)) (node (lf 57727649128487) (lf 864785690750517292) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 1026937271729553492) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 138003608223814) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 14228185172) (lf 1044946171204288582) (lf 253963)) (node (lf 16040452267) (lf 1116987273641803820) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987383320) (lf 1103464381204840456) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260685) (lf 8560027915313891016712) (lf 3260685) (lf 3260685))) (node (node (lf 117108257235077) (lf 918817891967991832) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 109963645616186) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859683) (lf 134700107235348) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 8781343810401557757964) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 12027736542807803314182) (lf 119860189937736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030211084331) (lf 1130507971215212582) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244399) (lf 747680006213517334) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 116557292929076) (lf 7010555475006696325162) (lf 11074183301)) (node (lf 96218878664867) (lf 837764097147093036) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008921229322191048) (lf 8486529214475047567450) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007723) (lf 1130525566220091472) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 119855828156506) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1008916274136809524) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675162) (lf 1103492968507588616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 7674638242969750470664) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 864774698452910104) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 981886980462428218) (lf 12953575583) (lf 12953575583)) (node (lf 15638241507) (lf 137998776188950) (lf 15638241507) (lf 15638241507)) (node (lf 3162443) (lf 101164465569804) (lf 3162443) (lf 3162443))) (node (node (lf 15101075609) (lf 954865381221548072) (lf 15101075609) (lf 15101075609)) (node (lf 15638012041) (lf 8043735291414593568844) (lf 15638012041) (lf 15638012041)) (node (lf 15906676941) (lf 1130517867088445482) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 8560226081394077073430) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760533807327459983364) (lf 1026922976333217803) (lf 936845484885590064) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 112161729380396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 1026943868799320160) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 630578719320277000) (lf 2007261) (lf 2007261))) (node (node (lf 14026940557) (lf 126452293746699) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 1035944469373550644) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843421) (lf 1103472078054785036) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 936823495189987336) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 8412670144302153367576) (lf 1269787) (lf 1269787)) (node (lf 17248559281) (lf 8043699256020504772672) (lf 17248559281) (lf 17248559281)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 828744804740546580) (lf 3342681) (lf 3342681))) (node (node (lf 15235113123) (lf 112157300195368) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 8486511192379956658252) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130517867491098672) (lf 131407076245678) (lf 131407076245678)) (node (lf 900803497686532120) (lf 828755800930730020) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 1138821) (lf 126450682626059) (lf 1044925280483475492) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1035953265466703912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 119860995244116) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 1008918476045942860) (lf 999913478834339920) (lf 1155085)) (node (lf 3154468903) (lf 1008900881645305900) (lf 3154468903) (lf 3154468903)) (node (lf 14899888278) (lf 15436071014) (lf 14899888278) (lf 14899888278)) (node (lf 3416479) (lf 6125012661583527231496) (lf 3416479) (lf 3416479))) (node (node (lf 12013756563) (lf 7084324427007554584600) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 125352782102580) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690018385) (lf 1130493676355878932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 8559955859918876213260) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 9150611964845915668504) (lf 1302559) (lf 1302559)) (node (lf 15369674957) (lf 12885934144) (lf 15369674957) (lf 15369674957)) (node (lf 13282128667113555558440) (lf 134701180977188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457381) (lf 936830092259754004) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 1008900883591462956) (lf 1071957877524906022) (lf 872488965)) (node (lf 57727112224777) (lf 981879282806980652) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 14227947604) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 138004682096710) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 1117009265149542484) (lf 1044949469739221062) (lf 647199)) (node (lf 8781505959783715651750) (lf 1116987274044571692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 747672309632122888) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 1026904284635496472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 8412634134196832010298) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 1130531059751780372) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 11543085096) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 1008916274808094792) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609034) (lf 1130517866820010022) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359091) (lf 8560081966206000955414) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 1138740) (lf 101166478835754) (lf 73735)) (node (lf 6862972516324592599178) (lf 105564659515436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322158224) (lf 1035947768177016922) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 134705744511064) (lf 2056379) (lf 2056379))) (node (node (lf 1695919) (lf 15033524320) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 109959619084340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 137997836812296) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 101164197134344) (lf 3424537) (lf 3424537))) (node (node (lf 1261056275853262868) (lf 8265042148516679974936) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581121) (lf 9150593969139103825978) (lf 1581121) (lf 1581121)) (node (lf 130307766132901) (lf 1130531059885998102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490125) (lf 7453340366678639755276) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 1035930175722176552) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 954875278302806092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1103509463463952426) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 828759098794573850) (lf 3473789) (lf 3473789)))) (node (node (node (lf 110511187370117) (lf 12482723851) (lf 8560199074089963962416) (lf 110511187370117)) (node (lf 130303739125925) (lf 8265096202707324796972) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972369429) (lf 15033253984) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 828743704423596040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1450129) (lf 1138794) (lf 1450129) (lf 1450129)) (node (lf 12416606359) (lf 116556688949300) (lf 12416606359) (lf 12416606359)) (node (lf 1826911) (lf 1130496974353940492) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1044909887320686600) (lf 3326247) (lf 3326247))) (node (node (lf 10404369013426501148682) (lf 9150539907251877609496) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 130857454854370) (lf 1130494776941264932) (lf 130857454854370) (lf 130857454854370)) (node (lf 3473755) (lf 6125057704176870785044) (lf 3473755) (lf 3473755))) (node (node (lf 29140078338083) (lf 1008922871206674472) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 1008918475173527628) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 1103509463866605616) (lf 1007735) (lf 1007735)) (node (lf 83569997447175) (lf 828759099465662500) (lf 83569997447175) (lf 83569997447175)))))) (node (node (node (node (node (lf 286725) (lf 10201686040) (lf 792723700276658212) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1008926169741606952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285601153036) (lf 1035940072937799756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007699) (lf 16845832262) (lf 1007699) (lf 1007699))) (node (node (lf 900803497552822404) (lf 1026926277485690944) (lf 8781695110963702595632) (lf 900803497552822404)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879316) (lf 1117015861346893920) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018081) (lf 8191020976244990836744) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 1032199) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 14630469684) (lf 12013854871) (lf 12013854871)) (node (lf 12913153249393756454942) (lf 134699570216972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 14698111123) (lf 119856968712216) (lf 14698111123) (lf 14698111123)) (node (lf 14295834819) (lf 981890278997311552) (lf 14295834819) (lf 14295834819)) (node (lf 1908841) (lf 1130500274499485732) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 828753600833699860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 1138728) (lf 7674638259462424887334) (lf 1204359)) (node (lf 15503515811) (lf 126450951569448) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 1008922871877861460) (lf 6375989323) (lf 6375989323)) (node (lf 1126034062429536434) (lf 1130534361105285182) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 11611021453) (lf 13691347020) (lf 130854232637528) (lf 11611021453)) (node (lf 7449600047) (lf 125355869110316) (lf 7449600047) (lf 7449600047)) (node (lf 48933972287513) (lf 16644030584) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 6493992579054663139336) (lf 3211529) (lf 3211529))) (node (node (lf 10182836929063844724740) (lf 8412490000317058220056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 136347495776308) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212113) (lf 134702523645972) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 675616914617319436) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 83571340296216) (lf 6375596055) (lf 6375596055)) (node (lf 954875284611940484) (lf 8043735289215570313288) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 136904835899593) (lf 1130496976098770982) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309929) (lf 1071938082557329428) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483200005) (lf 11543863340) (lf 1044926379994955814) (lf 2483200005)) (node (lf 58827026571307) (lf 94566456131628) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912858317001) (lf 1117009264277127252) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956185273) (lf 1130525565817438282) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 1026940570868416602) (lf 8560226109981379395658) (lf 1302673)) (node (lf 35737416605713) (lf 981890277923356724) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584816600607743361050) (lf 1130500272620437512) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178773) (lf 8781397851398063046664) (lf 3178773) (lf 3178773))) (node (node (lf 10268893331) (lf 8264979098121896673304) (lf 10268893331) (lf 10268893331)) (node (lf 11732417495893935505438) (lf 8265096210403906191418) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1035953273856082082) (lf 1130494776001740822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 7453250294686092181516) (lf 3547567) (lf 3547567))) (node (node (lf 1253521) (lf 119852807651368) (lf 1253521) (lf 1253521)) (node (lf 57729259986953) (lf 125357748158536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1103478677137915946) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 936831191234428950) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 9329164340) (lf 1044928579018358826) (lf 1237127)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1117012562409242714) (lf 6107586579) (lf 6107586579)) (node (lf 2105595) (lf 1130534363252768862) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 15301959780) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 112157300195380) (lf 1532083) (lf 1532083)) (node (lf 6241820749) (lf 1103512759717183496) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 855758700689211400) (lf 3244315) (lf 3244315))) (node (node (lf 12416393367) (lf 900803496814116888) (lf 12416393367) (lf 12416393367)) (node (lf 12953575609) (lf 1035930175990972474) (lf 12953575609) (lf 12953575609)) (node (lf 61029942616135) (lf 1130500273828397082) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 1044912086343794700) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 8412697194487219961932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538449985582) (lf 1103486374122078256) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408255) (lf 6494001601647080685604) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 94567328481320) (lf 936849888569327652) (lf 286731)) (node (lf 125355869642914) (lf 1117012562409111592) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832771277) (lf 136353133035596) (lf 14832771277) (lf 14832771277)) (node (lf 679987) (lf 16443179096) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 1008916277022687304) (lf 114361557975110) (lf 221195)) (node (lf 1062944631225090188) (lf 8486484153190006341676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832803989) (lf 1117018059967381604) (lf 14832803989) (lf 14832803989)) (node (lf 3187075) (lf 6493929528659879837704) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 837753097467265048) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 15033172020) (lf 101167016493206) (lf 101167016493206)) (node (lf 123710025195727) (lf 1130517865075179532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 828743704692031500) (lf 3440941) (lf 3440941))) (node (node (lf 1269909) (lf 8486511163792654336024) (lf 1269909) (lf 1269909)) (node (lf 15369674947) (lf 1026926275271098432) (lf 15369674947) (lf 15369674947)) (node (lf 66527500755017) (lf 1130507971080994852) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 101165002588180) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 94561490010123) (lf 855785095410728998) (lf 1335435)) (node (lf 22542605918217) (lf 16643981352) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1026937270387376212) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 16442392646) (lf 958517) (lf 958517))) (node (node (lf 7527046280383705464964) (lf 116555346771979) (lf 936853182003937342) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 1103458883646619656) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 7674584199774221926408) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 9150359763266782461976) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 136347898544180) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305041) (lf 137998641971220) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 7010456379322219577356) (lf 3506491) (lf 3506491))) (node (node (lf 1564831) (lf 837764092583575592) (lf 1564831) (lf 1564831)) (node (lf 1026937276964864132) (lf 9150539933640156676168) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 136355080093896) (lf 134702523793446) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457387) (lf 738672806958759958) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122437) (lf 105557411659787) (lf 1044926379995103270) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 8412553061706957799468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724066449) (lf 123159932829786) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410180968632) (lf 1103512764146368586) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1433739) (lf 1117012563415990362) (lf 1044949469739286608) (lf 1433739)) (node (lf 11215908654132681342992) (lf 918844280247222324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 1130507969201946632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 828759097586614280) (lf 3162391) (lf 3162391))) (node (node (lf 1237139) (lf 7527136356769936703512) (lf 1237139) (lf 1237139)) (node (lf 106115691405487) (lf 8265123232001670463546) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604255219359170596) (lf 134702523662358) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260743) (lf 792710504929165324) (lf 3260743) (lf 3260743))) (node (node (lf 1843345) (lf 136347495333928) (lf 1843345) (lf 1843345)) (node (lf 57730333745161) (lf 136352864600136) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 134701583482922) (lf 7315693645) (lf 7315693645)) (node (lf 3539321) (lf 8560199059796312801302) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 954865384644313146) (lf 101166881636400) (lf 40134926016521)) (node (lf 26941055082509) (lf 8265060173910305767468) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1117012562812010586) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 6124949611188743929864) (lf 2105581) (lf 2105581))) (node (node (lf 9731940489) (lf 126453166194790) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 981901273039798324) (lf 12550824083) (lf 12550824083)) (node (lf 1810651) (lf 666609718919331852) (lf 1810651) (lf 1810651)) (node (lf 3195173) (lf 999873890375745544) (lf 3195173) (lf 3195173))) (node (node (lf 101715094446217) (lf 112160387203096) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526449) (lf 136351925076026) (lf 12953526449) (lf 12953526449)) (node (lf 61029808136231) (lf 1130514567479771162) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 1044912086343942156) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 13422362664) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 9150566957436944203852) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 1103492971191943216) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060024331) (lf 747687704002871332) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 936838887815823396) (lf 548899)) (node (lf 125355869642884) (lf 15033172008) (lf 125355869642884) (lf 125355869642884)) (node (lf 15906480269) (lf 8412697198885266473044) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 134702925660222) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 954875276826345483) (lf 936859785516154954) (lf 1269899)) (node (lf 3288719399) (lf 981879285223211052) (lf 3288719399) (lf 3288719399)) (node (lf 14899888278) (lf 15435907174) (lf 14899888278) (lf 14899888278)) (node (lf 3260675) (lf 7674521149379438624776) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 10200875032) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 125351439925300) (lf 16711688377) (lf 16711688377)) (node (lf 14967070879) (lf 1130534357749841932) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 7674512144379207122956) (lf 3211569) (lf 3211569))) (node (node (lf 1810581) (lf 1008889887871205400) (lf 1810581) (lf 1810581)) (node (lf 15369674953) (lf 12885770304) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738601) (lf 1130514568150859812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375461) (lf 999880487445512212) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 864785690750451723) (lf 101166210547750) (lf 1597603)) (node (lf 57727112241161) (lf 900814488306352172) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 1035944469642133588) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 134705744511046) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 14227767307) (lf 1071967769371164742) (lf 385035)) (node (lf 12819226791) (lf 94566456573996) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 1130485978969063432) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 8781388844198808289288) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 954846689523826712) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 7822338323837052616762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 137998642118676) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7010501415318493364236) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106405347334) (lf 9150566955237920948296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930564976683) (lf 134701315047462) (lf 59930564976683) (lf 59930564976683)) (node (lf 3285391) (lf 6494019608349008805910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 125353654517812) (lf 7453277332776530870314) (lf 1220741)) (node (lf 102816082665643) (lf 8043645201829859950636) (lf 102816082665643) (lf 102816082665643)) (node (lf 8265082710607389065360) (lf 1026940568922259546) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007707) (lf 1103509466014089296) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 119855223881739) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 109958276907060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029609626) (lf 1130514566271811592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 792708307113869320) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 105563317338136) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 119859250413626) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 1130514567211335702) (lf 15906676963) (lf 15906676963)) (node (lf 3195211) (lf 909828289194442764) (lf 3195211) (lf 3195211))) (node (node (lf 15101075601) (lf 981886979388424232) (lf 15101075601) (lf 15101075601)) (node (lf 128107132035209) (lf 8265096220299510841420) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 134701583630378) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 1044917583902081046) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605864921497911300) (lf 1026922978950807610) (lf 96762929397808) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 126458870415456) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 6051198663690790535176) (lf 1941725) (lf 1941725))) (node (node (lf 1187977) (lf 126453166358630) (lf 1187977) (lf 1187977)) (node (lf 11363716796102272647188) (lf 116555346772020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832804045) (lf 1130493675819008012) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8191291192222633558024) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 8486457120597125791768) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231119024) (lf 8265060184905422045248) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608643239) (lf 1130531060154433562) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 7010438369321756573716) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 13690830888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 1008918473831350348) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974965) (lf 134701986283568) (lf 974965) (lf 974965)) (node (lf 954846692946640920) (lf 7010528450110397169700) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1204357) (lf 126453166161960) (lf 8781695104366632828964) (lf 1204357)) (node (lf 10847144907794660253702) (lf 125351439925288) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436465223) (lf 9150566961834990714964) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 138001460691006) (lf 2056371) (lf 2056371))) (node (node (lf 9887652990688889487364) (lf 112159515033676) (lf 1044949475108126800) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332425) (lf 1117019159881777254) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 6493947543058389352456) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 7379472332187444281368) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 15435874356) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 1130494775867523092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391797) (lf 8781316788803793485836) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 1026904286380720152) (lf 2080595991) (lf 2080595991)) (node (lf 14295867525) (lf 7822338331533634011208) (lf 14295867525) (lf 14295867525)) (node (lf 13282196222757367775272) (lf 1130525563267301412) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506533) (lf 8191291198819703324692) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 1026915282369413164) (lf 909818389160575014) (lf 1409359877)) (node (lf 57727649128457) (lf 1008900880973856812) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395977) (lf 1117009263874359380) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 1103496271471706186) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 647215) (lf 116557293273172) (lf 122052099637318) (lf 647215)) (node (lf 1450033) (lf 954865381221548084) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1103473177297993736) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 7674593206973476683784) (lf 3244303) (lf 3244303))) (node (node (lf 10256524826167014998022) (lf 83569997676568) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 8486421110491804434490) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 1130534358286712852) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 747674508655378444) (lf 3440961) (lf 3440961))) (node (node (lf 1302681) (lf 1116987273641295912) (lf 1302681) (lf 1302681)) (node (lf 57729796874311) (lf 123158724870216) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609002) (lf 137999850078246) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391859) (lf 936849887629803542) (lf 3391859) (lf 3391859)))) (node (node (node (lf 188423) (lf 136348502523956) (lf 936849888971980842) (lf 188423)) (node (lf 783720904639398026) (lf 7527172396562072010796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229187940496) (lf 126458467762266) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007725) (lf 138004279394392) (lf 1007725) (lf 1007725))) (node (node (lf 7600842271574581133446) (lf 125353654567012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995960976) (lf 954875276826345524) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241869909) (lf 1103503963624030216) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 936849886690279432) (lf 3490073) (lf 3490073))) (node (node (lf 1261056275853246472) (lf 8412616101106624823320) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 8486529196882861523002) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445)) (node (lf 3178833) (lf 909804095509413900) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 102261695397928) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 116561923440716) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130531061228175402) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506557) (lf 936849887898239002) (lf 3506557) (lf 3506557)))) (node (node (node (lf 110511187435657) (lf 12483387450) (lf 936845485422542896) (lf 110511187435657)) (node (lf 130303739125901) (lf 8412670155297269645356) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076821) (lf 1117015860944126048) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544902529118) (lf 7010429355525432049672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1712273) (lf 136348770959466) (lf 1712273) (lf 1712273)) (node (lf 12819308711) (lf 1008926169741606964) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701915) (lf 1103478675124649996) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 1071931485487562760) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 954846692342661144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1728707) (lf 116561118134336) (lf 1728707) (lf 1728707)) (node (lf 1071984270166999206) (lf 1103475378200330276) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490139) (lf 6493992585651732906004) (lf 3490139) (lf 3490139))) (node (node (lf 29140078370853) (lf 1026937269984591912) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140427) (lf 1026932872340865100) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 1103512762401538096) (lf 974947) (lf 974947)) (node (lf 83569997447179) (lf 7010555471708161441828) (lf 83569997447179) (lf 83569997447179)))))) (node (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 8560081973902582349860) (lf 548869)) (node (lf 125905692565667) (lf 1035947767908483112) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027432139) (lf 13691076684) (lf 14027432139) (lf 14027432139)) (node (lf 1007667) (lf 138002266783818) (lf 1007667) (lf 1007667))) (node (node (lf 900803498022609030) (lf 12886007872) (lf 936853188446388286) (lf 900803498022609030)) (node (lf 792728653582860428) (lf 954857687458938924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308438262711230484) (lf 126459138850916) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 17249018049) (lf 8559955857719852957704) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 1032203) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 1117012562409111604) (lf 12819161239) (lf 12819161239)) (node (lf 105785658228184424664121374) (lf 137998105100300) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 14698373275) (lf 9150566928849641881624) (lf 14698373275) (lf 14698373275)) (node (lf 15369576643) (lf 119859653066816) (lf 15369576643) (lf 15369576643)) (node (lf 66527500755045) (lf 134702523777060) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 7674593213570546450452) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 136348502523944) (lf 792724799788285990) (lf 1335431)) (node (lf 15503581351) (lf 15435874344) (lf 15503581351) (lf 15503581351)) (node (lf 7449731147) (lf 123159530176596) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 134703730999366) (lf 991349) (lf 991349))) (node (node (lf 13758505101) (lf 1117004867103031372) (lf 1071984267011932264) (lf 13758505101)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 138001460928574) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 828752500516749320) (lf 3227913) (lf 3227913))) (node (node (lf 10182981044251920580612) (lf 8486276976612030644248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 8456585268) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345490641) (lf 138001058529300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 8559964867118130970636) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878649868420) (lf 8265096218100487585864) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1117020816129425608) (lf 1103478676869480486) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359083) (lf 6125057705276382412822) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 8560199068592405823526) (lf 9463472261)) (node (lf 58826892337187) (lf 7527109346167288709164) (lf 58826892337187) (lf 58826892337187)) (node (lf 123709085573325) (lf 8412724223781565628506) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200461544) (lf 1103509465611436106) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1433745) (lf 119856096428122) (lf 1044946171204403274) (lf 1433745)) (node (lf 35737416572945) (lf 1026926274868150324) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825607806998102042) (lf 134702523547656) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 6494019600652427411464) (lf 3195157) (lf 3195157))) (node (node (lf 10268893331) (lf 8412553050711841521688) (lf 10268893331) (lf 10268893331)) (node (lf 11732696719620923834398) (lf 954865382698156090) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1876069) (lf 1130496975025029142) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 765688908372852748) (lf 3162439) (lf 3162439))) (node (node (lf 1581209) (lf 123151745187880) (lf 1581209) (lf 1581209)) (node (lf 57730333810761) (lf 9150611991234194735176) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742821) (lf 1130500274902138922) (lf 7315742821) (lf 7315742821)) (node (lf 3449251) (lf 82469278236694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 864793387331960843) (lf 855785096081817648) (lf 1368199)) (node (lf 26941055131685) (lf 900814491930394668) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 119855224012890) (lf 1745107) (lf 1745107)) (node (lf 2056429) (lf 1103512766159634536) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 1117018060974129252) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 13690830900) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 1130534357481406472) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 855758701897170952) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 8265060162915189489688) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575601) (lf 126456320278586) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616103) (lf 138001058578458) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 909804096448970764) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 12885426216) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 8486484170782192386124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 1130507971886301232) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 828753601907441700) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 9328558120) (lf 101166076330020) (lf 548875)) (node (lf 1026915284114751620) (lf 119855223881768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906513101) (lf 13691240524) (lf 15906513101) (lf 15906513101)) (node (lf 111830139851395718072385586) (lf 138003608961118) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 352267) (lf 13422878792) (lf 12348751942) (lf 352267)) (node (lf 1062946280693858444) (lf 981879283881033772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269653364884) (lf 125352782151780) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 828744803935240200) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 981868287690604568) (lf 10403094675) (lf 10403094675)) (node (lf 104465954029718) (lf 1117015860944044084) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101321423) (lf 137998105247756) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 7010429357724455305228) (lf 3457325) (lf 3457325))) (node (node (lf 1269901) (lf 1008889886529028120) (lf 1269901) (lf 1269901)) (node (lf 14295867593) (lf 125357211287616) (lf 14295867593) (lf 14295867593)) (node (lf 66527500754985) (lf 134701180829732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490145) (lf 855765298966937620) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 94567328546860) (lf 101166210400294) (lf 1597579)) (node (lf 57727112241189) (lf 1032232) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 125358553464916) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 16845045830) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 116557561544788) (lf 1044939574134636606) (lf 253969)) (node (lf 11745452199) (lf 1035922480751755308) (lf 11745452199) (lf 11745452199)) (node (lf 66526426767385) (lf 1130480481410842632) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 738665111585325064) (lf 3195149) (lf 3195149))) (node (node (lf 10268876933) (lf 774702707247513624) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 8043645209526441345082) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821457) (lf 1130514567077117972) (lf 17248821457) (lf 17248821457)) (node (lf 3522875) (lf 7453178237092054122508) (lf 3522875) (lf 3522875))) (node (node (lf 1826975) (lf 864785690750451752) (lf 1826975) (lf 1826975)) (node (lf 12027628456416746422278) (lf 954873080621727816) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080077512) (lf 101166210834470) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539307) (lf 6494001593950499291158) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 105562444922932) (lf 8781695105466144456742) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 837764095804915756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085556881) (lf 9150593986731289870426) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056315) (lf 1130534361910591562) (lf 2056315) (lf 2056315))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1044957166320730200) (lf 1695883)) (node (lf 11215908654132681310224) (lf 954873077803057204) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410684874907) (lf 134699301781512) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 792708305905909768) (lf 3211543) (lf 3211543))) (node (node (lf 1302679) (lf 8043645190834743672856) (lf 1302679) (lf 1302679)) (node (lf 106115691405471) (lf 8412697184591615311930) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134604257418382426148) (lf 138001058545686) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293511) (lf 792710506137124876) (lf 3293511) (lf 3293511))) (node (node (lf 1843393) (lf 8456142888) (lf 1843393) (lf 1843393)) (node (lf 15638077641) (lf 13422805064) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 138000118366250) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 936831191771381782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 981886982408585274) (lf 1044936280431722544) (lf 40134926082057)) (node (lf 59926403915789) (lf 8412634126500250615852) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794259) (lf 1026943867457142880) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 6272523563778688778248) (lf 2105565) (lf 2105565))) (node (node (lf 1187981) (lf 15436144742) (lf 1187981) (lf 1187981)) (node (lf 29140480991253) (lf 1008922871206674484) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 1044909887320539144) (lf 3309861) (lf 3309861))) (node (node (lf 12416393353) (lf 918817895323631640) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695665) (lf 12483280954) (lf 141300197695665) (lf 141300197695665)) (node (lf 65427854647335) (lf 1130517866014703642) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539285) (lf 6051207677487115059220) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 981896874993221672) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 981896877409255500) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040706222) (lf 1130514568956166192) (lf 16040706222) (lf 16040706222)) (node (lf 83571943735320) (lf 8560036937906308562980) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517800) (lf 90165859631140) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1117015860944044072) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 8486484175180238897236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 138001460543550) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 981896878281670732) (lf 1044946176573243466) (lf 1400971)) (node (lf 4228259887) (lf 8412724198492798189612) (lf 4228259887) (lf 4228259887)) (node (lf 1720470) (lf 126452293779558) (lf 1720470) (lf 1720470)) (node (lf 3318163) (lf 675614716802023432) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 83571339755544) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 15301640244) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926708908190) (lf 1130488178797658132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 666609716570521612) (lf 3244337) (lf 3244337))) (node (node (lf 1810573) (lf 1026904285038542872) (lf 1810573) (lf 1810573)) (node (lf 14295834757) (lf 1116998268758081600) (lf 14295834757) (lf 14295834757)) (node (lf 57731139051561) (lf 1103496268921569316) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391845) (lf 1044916484390305812) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 954857688062918700) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 918828887084269612) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 126458065109076) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 138004279394374) (lf 8121147495) (lf 8121147495))) (node (node (lf 253959) (lf 14228217940) (lf 114355115524166) (lf 253959)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189259) (lf 1130488177992351752) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326221) (lf 6494001586253917896712) (lf 3326221) (lf 3326221))) (node (node (lf 954846693886673028) (lf 981868287690702872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 738667310608580620) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1035922479140667432) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 981894678385999944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 137999849930790) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 8560054944608236683286) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1351813) (lf 1105972) (lf 792726998811541546) (lf 1351813)) (node (lf 102815948431523) (lf 8412580083304722071596) (lf 102815948431523) (lf 102815948431523)) (node (lf 941365585509941392) (lf 125358956118106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 1130531063778312272) (lf 1007675) (lf 1007675))) (node (node (lf 1433759) (lf 15033491552) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 13422362676) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224362949183415074970) (lf 1130517864806744072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 8560081958509419560968) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 7822320290746845429784) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 981886981804605498) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 1130517865746268182) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 936849886958714892) (lf 3244363) (lf 3244363))) (node (node (lf 1008911880251703440) (lf 1008908577555300392) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 127557309112456) (lf 8412670172889455689804) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906480301) (lf 138000118513706) (lf 15906480301) (lf 15906480301)) (node (lf 3416479) (lf 8560289131788860375062) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 102263910383674) (lf 999895880608301104) (lf 79791760605869319544422404)) (node (lf 97318390292621) (lf 918828890439909420) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936815324) (lf 6124985639985762959368) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 11879456905) (lf 1106026) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 14227767348) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810645) (lf 1130494775330652172) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 8560226073697495678984) (lf 3260711) (lf 3260711))) (node (node (lf 10404224882845061103626) (lf 954846691000483864) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 8412634137495366893632) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 1130534358689366042) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 8559964871516177481748) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 1117004865827602472) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 123158993305676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958563) (lf 138000521166896) (lf 958563) (lf 958563)) (node (lf 1008889888743620632) (lf 765702102512386084) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1335429) (lf 9329000488) (lf 828755801064947750) (lf 1335429)) (node (lf 10847144907794593103878) (lf 15301640232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 981901275455766612) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 13690830855) (lf 1071971072872398928) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 1008900882987483180) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 16643981418) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 693629114103578632) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 7527046284777389129752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1117019159478976564) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457348696) (lf 1130496974890811412) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 6051207673089068548108) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (node (lf 15369609349) (lf 112163608428616) (lf 15369609349) (lf 15369609349)) (node (lf 136904835916005) (lf 1103509463061299236) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 8560226080294565445652) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 94565113888779) (lf 936839987327451174) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 94565113954348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101553310987325458780586000) (lf 116556689129556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 1130517869235929162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81605370723245044590002182) (lf 116556688949259) (lf 127550328864838) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 1008908577555300404) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961290) (lf 1130494775062216712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 747672310840082440) (lf 3260687) (lf 3260687))) (node (node (lf 1252013892092182534) (lf 10200973336) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956063) (lf 918836585679126586) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 7453232280287582666764) (lf 3473729) (lf 3473729))) (node (node (lf 1581215) (lf 94566456066088) (lf 1581215) (lf 1581215)) (node (lf 44535120453641) (lf 9150593976835685220424) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 1130525563401519142) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3252619) (lf 101165136805910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 136348770959412) (lf 1044936280029069354) (lf 319495)) (node (lf 837765199746654346) (lf 7822320301741961707564) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 138004682096728) (lf 1007709) (lf 1007709))) (node (node (lf 1187857) (lf 15301640199) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 981896874993221684) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 1130525561388253192) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 101164197281800) (lf 3522841) (lf 3522841))) (node (node (lf 10268893333) (lf 900803495471939608) (lf 10268893333) (lf 10268893333)) (node (lf 21475369022) (lf 1026922976736215098) (lf 21475369022) (lf 21475369022)) (node (lf 15906676901) (lf 1130493676758532122) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 936825693676290060) (lf 3211601) (lf 3211601))) (node (node (lf 3422855203) (lf 12482723880) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 9150539935839179931724) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 1044936278955327514) (lf 3539325) (lf 3539325)))) (node (node (node (lf 684626317392527492) (lf 1116994971229945914) (lf 999895880608448560) (lf 684626317392527492)) (node (lf 97318390243469) (lf 8486457131592242069548) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262711230546) (lf 123153758896224) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 14093884496544902529086) (lf 666607516339306504) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 16644104312) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 1026940568519524404) (lf 12819308695) (lf 12819308695)) (node (lf 69825498701855) (lf 1130500272888872972) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 8781695088973470040072) (lf 3162411) (lf 3162411))) (node (node (lf 12550660251) (lf 8265123213309972791320) (lf 12550660251) (lf 12550660251)) (node (lf 1859779) (lf 9150539929242110165056) (lf 1859779) (lf 1859779)) (node (lf 127558852821158) (lf 1130496975964553252) (lf 127558852821158) (lf 127558852821158)) (node (lf 3539291) (lf 7674584206371291693076) (lf 3539291) (lf 3539291))) (node (node (lf 55528357437477) (lf 14227767336) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162635) (lf 125358016593996) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 1130534360165761072) (lf 974931) (lf 974931)) (node (lf 83572212711448) (lf 792723699068698660) (lf 83572212711448) (lf 83572212711448)))))))
set_option maxRecDepth 524288 in
private def p39495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488e3df874aa4431be43c2874ea43f017c0308db6a43b023c14c865b0cb248742108c9518ba2d9c12482cb0e261a3435c86f1017e486c0ba8d60a43b36ec715921b08561be434b874f0769486e0f0821aa43315b490b440981261964204521786f20eda90ad17f0562484e0188262a423017c32d8219233607646e3920f8562098a906c1cf0a2d482e2158deaa33302548cc51d9955647645585205933e26a4900c5dd134547662ee8ab89a0347648e891ad05fa3724900917b23b20bf48e882b50cb606b41ac8307240a3402904c071000604ea1eac04b07a90b360758421059948166a78269053e023c0339205033a041c9045203a406108466b520980ba038c134829f011e482490580dd0832481a905c6590192075428b8e0f15722a4427e8a9ca413026442085b71c0d48161ad80671ace45fc00e8031038e072c03f820b1b12038c02191e90593027416486af0e2b1f4438a520185fa378a8fac09923d710bc06e51d985fa06b48ec51e78f7e1b428ecc2b501de47ac0f1804f0126479c033917b0cb60d6406e835b060e063c8fa826523f208a49008de30c3215ec0f1806723b248146a75207817e1af434986d10285481602e84190c36480c218849aa4070a648fb82cd817e1b0416687198d2e1c62900cd4f033a359a8ffd1fd1ae6069469f51fd833a06846ac51fb800e0ec28ecd1d9010547e6046808f1ac547de07580e719ad47d60f1804f041547ae15a809323ce019c8bd86670cb60a240d6835906b60bf418380ef01ba063c8f591f51b92353c6f18d67053e06740468419012601748cb80eb01ce382c6648047082202b28facde31b12099c6e451ed8f9e1b328f5c2fd23da011c8f551f3840229028ddc05d237547c60a8807ea327464c35151ef85fa3722373c7b50dcd47b615a80670cb60d6417e80ef038e01fc8f5cd8923d3378c11b8cc893b7196c12489e10bba276a8f3c65b03d6098a8f2c35b2275478e05f91e18d7a477e34986f5233546ae14a805f235602fa8d7d1af0de147760ce813aa3b70ad418651d98b42084289dc2c9227608628ebc7cf0de14756031807ea3a71f4437151d18cce196c145828f012e0ac48e651cf851e47360f28262a3971f3c3a351c9817e1af48e3c693238b1d2c1d751c3835a196c8e0c2ab06ce0d628d5d1ab0d8146fe30e806500ce0c328dec65b035a0d941ac51bb820e46e605f91b78d7a1a4c8dac6d1027946ce0d9917ea36304ec03886cd235f1f3c35146c78fa21b1a8d6c65b042b025c10a440988120fd2893c099224d46ae10c91a98d2e1be28d3c1bb036e126a8d2c16f008e01fa8d1c7e523431f5c3d4519f8df202fc34b86c0a333196c32c9198842b0ac412f420d841a007c10a519d812a466205bc0b9016e466e0f08218a33304540c551978592465605f871323271f3c35c519181d60b24389868d0d7202fc20e8e3aa31f10a471d518d837606dc8c5c61b092902160318084a313019c15a81e30451461e31a867f21b218f28c2c021006a082a87fc04d21fd460e31c867f0d431f8435087d38fa6198a8bdd17b22f1460607a807ea2ff196c32c917d812a062a86dc63521b545ee17f8e12a2f3186c24b515ba2b61c9a324c6330c9145de0f681ef0c491a7e31785a30c8d1906240876d0c821a7c3e5517582920c328b9c6370b1a18f28b8c6350e3d45468a88726a2df1f0c38ec7d70e394586331852122c21f528b6c62f0d0e0c54324516b8f1e1a7c3a0835ea2d344a401b51678d421ce28b2c51d22c71d9c8b0c7d70f15457e319846709ee04c4247471f8ca21a0234ec71f06be1a7439e515d8fc2456e3f1871aa2b30bcc895c66322561c7a8abc6270c811da63e387688dbb1a7c36e51558efa1e4439651538eca1dd63f18774a2a31f8c3e0514f8f8e1c7a8a6c1f3056609728a5c2b104b54526157825ca28f147422ec7c50f8e1e32229c453019211728a2c01d00660e928a1c1e703ca0cd28a0c331066a025c0f282b104b944fe07b807e9dd33ba477983bd1dd53ba689c8ef707823ba289ec2cb22771bc43e78712866b196c19a5139878e0eec777513780c603d40b480808003001c0018001083a0eec1d7813d226b1d34899c7b50da544c606780d5006d44be3148551225b198c3cc912b8f8e1f62894c1e703d21892893c43507f1449621c80dca24713c420b51218c3e1252326c6870c99447e27e8520a23b03d4031816f00fd0f5603183d50105446e317864ca23318bc32451178a524456218845aa227196c5b5511180c603dc041510f80c60f4c041510d81f6442e1b682dca2130ab42f851078a5e14b433b51058a4e149433b51038862116c0628516a203335425d8cdea1f302641bd90f8a1ff018c07c83d1010543f60d785290862145a87dc06301f20f4404050f9880e10bc1f850d58cc60d743ea87d70e751a6e3ec869d0e3e1f5434d87c321a943de27c8676a1eb137c32a83db0b9212fc879c6630eea43c63f187d2a1df0acc12f50ed83d6096a2dfc6550b920f6c2df50eb8c4e18fc2a590e98f861e5e3eb8796a1cf195426f85d121cb09c4331870f0f721f6a871c4f10ced131e32a8501098e109c33e50e18caa137c1ed84c4a1bf136c26050dd8892114406e50db8c7e19fc86cc7c121af1f8c3f0446b88d611b401b50d58c82180417850d38b9628a231ec6270c79) (ReplayFast.packedGroup 6 0x2b2493c836d1b8d0d06308809503ee06a40c7917f006235d432c865b00d228a48cc869104761a0431392a30f821f8c3f087c30fae1ddc3948635007e016c3278a3f151e20fc52781f905c6131c191832714b20d0c1a0824d0626118c03589288d0328a411b81f70c22466404a80690c9e196c0d4917f031e00c4348868103fa35d455a8a4f1566131c18a8a589aeb199c32d828f051a1c9e15382628d0318448cc864f0cb62c9c5928ac125360c54564836106761cec3a187d70e8a1ca43f583230c021a02348c61d0616470c8f444c786761c9a232c65b2569118e38187010f7e1f4434886bb017e131c2318465002d1c9e1719247064608dc3934d178fae1ca2382c0c505b918466ba87051a2e184465b806300924602308c6111aca28a430d82311ace3584927c301092d35d651487051a2e18446b2924f196e08dc11e82311abe35d46b0805303c64abe2ae8210a49f05b46b346118e0a345c30d861100c6012407b807f02c2125a308ccb70c22459c308861d249e0db4185524f8c221874927929d86da0c22927c3011acd469e07d82dc934b1d8c35bc7370d6d1846308865b0c360aac8d383588c2318446ba87051a2e28a46b480fb227e358411682a11abe014c2ae820d0422099413f827503b233c46b191f901c200ec126809d0fff1c1c35ac7850d6918463828d170c2219942c286471ace05ac18d47059452048438281511ace0c4c0b2816f1a7e32dc6b8805d007a1ffc6b492870346493c36687cf0d4626946b280fb227f0aa416e49a581ce01cc1e18d6a8fff0bf48e192b08ff7470c6b247059ace048438287fb196d1ff694b873c8e0b1ff4382865b15822c9c564893d0676054c94e8d688ffb1ffc3fe8cb68fff1ffc382895302b235c24a9c64f0cb626944a489530676491a3ffc7051452196c6b387fd196e08b46b082fd060235a469f8153134a252419d89528ffb04843fdc0630cd206648fd92588e0b28a46b387050ff624f2382cd6714521c143fdc7fb1abe0db46b2822b1ac20c0469f81551ae11fee9598cb7255e359a382d2b3196e359c3828d610ff64abc6af47fb80c628a41158d65009a44fa382c7fd0cb625243ff87fb134a4acc65b8d67024228a418082fd1a7e35a40d1924f06821b4c3da8705255e357c0fc81fd049a358c95ac1eb055e098a957d2af22394ace6b38a291346054c69f830106da4ac66b082311ac94abe0908669255b013c0cc518ba332462a955c63f2553198c3e187d70fa91bf63dc86fca54f186c2495193817e464c03946418c4e118425384dd0c814a9622e851ea54718d431f52a1a38646cc0c78031003a474410551a5a34a36a294fc7d70eed4a7617f8d3ea537186c27d8494a533055c0aa8cb0a52f1f1c3e252958d8202fa949cd6923323542948d1c323a1353e6a7928fa332359a3b3c7d70ecd4a3631682e305e54a2e32d8b68a513196c5278ab506762962943c61d0621459e1b18d668e4f0d748b38726a50b486c941c5630bd14a0617182f0a4ff38642138e24a4fb025432d826104be00c406b917ea4f70764130527984860db40c7924119fe09ac6c2469b8d36198a8ccc1b1233149de01d803d1a06064469452758572496e21985eea3b31f8c3f09170a31b358c2db8d6c8a070af42818d0123b245ea880c0f502c601fa281d25b0c3a0ae493a830d0a0636c411582311b123324025816324c1202e8808cb68a0746b48c6861d0572196c92d9275061a46648fc926d06b20d6c32c89bf135a26cc40585ef083210dc21984390a06465c0758e531c7e12ec6b7450382ea140c6b9527585720c1c939c61b24e3126c21c85eea4df10cc06e526d85260a546d2526b8872145a934c4291b6d499e11b8d7aa4cb0ae42f75263821e46ca923c62d248d4986031807f019217ba92fc0d90bdd497620c85eea48f0b8c923524f8276041c0818d168dff1f3c37f5241a49e490467d525b85fe45e292cc0ed00fd476630c858323b1478e02f829923c546ae04b82b10cb6098c0ec91aa843f07842b6821ea4af041c903525582a604ea929c0e701c632ba928c22b046232ea927c26d04d235fa921c16700fd48fe3df86a6a42b017c118923ea34b0bfc6809215234a45ec32c8d452486066c0ce8d61237a02548bf818f01b60ac401991d119ee36941fc82691b7216dc55852158cb60224046808f1ac236940d99214a34b037c0738cbf00c64692921cd011a8a490c8bd924b0532481a926c05d0279492e2158db6a40f017490351a581ce038c65f91a519ed490e08081072485492607580bea48f0bc48ad8322a48b1f8c3935243a36635828b7c62d05e245bc31f47158e021c54165524184ce33d289bc049226d48fe01e8070a47b18748de830ca47736e42b68e28a4731f443575195a32a0b2a91bcd610ada35aa878c65901d643f46dd47bb8c1e198c87887ba8d431a8434052358c4e1a848b84693817e1af434986f5043948ce37992318fa21c02917c05f243548b66dc8cd52436039c89e522b8d721f3c35651fb8cd2011c02481988d1b00ec34b807504361a8c00a868d0e8e0ec2204c42f08111bc6213842b1c511a663a880bf0d321b0a34bc6f10df21a3434b86a30e9e47ea914c6bd017d489e8fb82990cb619648fc8d631b9e33042158c5d16ce05d4912c0bf0d721af434686930d461d2c8fdd1fb00e9)) (q (ReplayFast.packedGroup 6 0x67c0468db7054a016c05f80970d7a1efc37a86b90f9e1c4c152805b0cb637ac118934f054a0b2a9b3c23105954d96152808d033e016c05f86bd0f7e1bd43a593511b7248ec6f78231043600541db5351811a016c05f86bd0f7e1d2c1bc92c926a20eba9b1c0970d721f3c351805b0cb6098c0f28d7b007e08dc03a9351878636f2964c37900b602fc35e87bf0e964d4267ac097011a016c05f865b054e35fc951825f04c609940ec8cf50d721f3c356808d1b22341c01f809c99eb023402d80bf0d721f3c3568cf5007e4b24967c05b0ada08b48cf4cf58d721f3c356808d259e33d290cc2a5011a067c02d80bf0d7a1efc3a58dd11b4a373c02d9218a6c34a9c9898e4f0de2377c04b846506724b8c0cf808d00b602fc35e87bf0e9638ec9adc37926b64d7e1e18e5ea6b7016c1d752cb8d7a1efc37a8ddf012e11946e1833925c6016c965822d03b60862989c43926264d6615b85eea6274c049ab931326b238a46e7841b262e38aa9acc423083a374498b8e3ea6af0a5c1508da8a6274c0421c819f011a016c05f86bd0f7e1d2c37a93131b9e4cb415992cca65b016c32d8db71b9e37ac04b82b304c608c40ec821aa62710e402d930f06f20edc1d78563078617cc1598dd6a61f374498b9312a60310e49444d9d9cca4c0414f842b011a016c0f0932d0ada4d648cf43499b3a02340cf831f0691367607080e9261d0d26732829f26ae38cc215805b017e1af43df874b26b60d246fc8d9d1cc7196c5b785dd16d1367602d80bf0d7a1efc3a586bb0fa21c0491283b125f208dc00a8e631b3a092c0f1855d00ae09941074349a6ae3994719842b053e016c05f86b90f9e1af43df874b26b6019c35f87b50e661aec3e887010eba4bec15493431ca64d7c99985630452076412885dd06914d7e04c865906ee4d761fb83fb08814d6e7328e330856016c6df856d07694d661188df8a6af196471983bf21f2394a9aac58326a715b45b252a3854e4a8a980d3011b7d4cb697d865b05564cb41ac53518ada0eda9a7c26504c2076410c534984d24d229a5c09900b64d2a9a6c0bf0d721f3c3ae86bd0f7e1d2c04c934b8cb20efc22083fb075e0ddc1fb5349a60e4cf28d2d1a51b614d1e70b835906c638129a2d2fb0cb64cfe6d9933f06b14d0e04c8659085e03fc990d32107f14d06183849aa67f0d8c6d84e25a2f6389299ec03b01414cee06482dca3c708c48f1533985fa381a99bc05b233608c470383631bdd4cd6073842325f14cc620d805b06f24cc2999c05b26630efc1d8532fa3364cac34b532d86c6383a995c5630bd54ca607380e119fd4c4698880bea64f1d74220532580b60efc1da532380260eba990c02901b94c7e1338502a63b10dc2f7531b8cb6025c1598263006a196421b83f8a627016c32d8dd11c7e025c23282b301d24c4a98cc2910bdd4c5e2199315856617ba989c263077e36e40f282a11b2a02fc116803f26231af491f8074a61f34442048e52a61b0c7c0be530b8d8602fa984d2091b960a7c71245098cf61422983c3fb07e94aee06280d705b10d1612592bb06894c161a09303a31a35da1f3c5b707cd482614e9208a6030bf470752ffa47e1d8297ec29d063e004c00a817d07be094297dc61b25e54be611e83c5244b016c91252f78d320ed297ac26714a54bce0d581af09354bc692b8d46a5df094400881768de31bc471d84231c9d4bb635c80bea5d70c0470052e9a58e0a5c6e552e7a3f2358c0f0919ea5cb10a46b552e3a5c60a8c1528db2a5c7370c1508e24a5c3099416552df8cb2372c6e8867b0976318296ec65925b70dec1fc519fa33e086a96cc01302f14b5e06b85ee8f7b16dc6e5460f8fae1ef430746b5813a1ad437c52d583c20c7c132824aa5a7016c116803f00e14b4618f8344a59f00ec04e52cd8ac617ca965cddf1afe368a964c09d19ed4b1e14e82931bcd4b162118e32a58700ec01e8cf703223472904c2a51bbd0d1e0cd80c501ae19ec1a3835b05b946c602d92090f0a1be410c8011000a46c2904c05b0d521b54904518f885a463a960c67b068d4afe3da8732a57b031406b82dca5770d6c13282d4a5731b0412587078f0a1c1a8e6c65b1b0a371c04b91cca56f4adc6bb4d7f83ca35fa95bc31f1bbd49e60cf808d24f14ad60f2828aa5671cdc3a852b186c60b72951c0930cb609dc12f5289855a17ba93cc34502ee1cd43c286e8a45748ac05f5247809e09e48f4c1e5041546066e3831f1bcd362604b84649aff196c04b827504c1346e02d80e11a35350e0a98d269a3702740398a59a47e1ac24a9c31f049520fe32d87e183661f1615583588d23023c12543418c221a441a0423f847e1bf43e44691a332025430e8667031e4a44348830a8e53189c95144c785560a221a0c61123320d043948d4324fa28a430e818f031a346c0a98d890f8a071c0e287e1062236349449241098e36123f0d1c305fa36141188d7a8f8b184493e8d7f127a24a493c89528e531844394820b2332187401881e323660c423bbc2c306c11ca604a86590cb600740d4818a8d230c44232828b01f61a061b6913e898f0aa416a43418c22025451481f7068206a48bf818f006235d459381fd1569118e19d835c868328a411d86810c4e4a8c3e287c70e7a08dc0fb86112332025403481a90d2245fc0c780311aea49f41a081fd06c2) (q (ReplayFast.packedGroup 6 0x4dfc9ac8d011cc54e3600383aea6ff0fbc99c824f05764a9c046805b0cb24dfc712842b1b7a489c3a587bf0d7a02fc0ba90fd0c32160c6dd856d26c9398e32c8e62a6ff0fbc12782bb254e19642f782b91cc743f470d43efa672196495392fb049e145c28c82bb011a016c20e83bf07de36249ac8e251a02372c14f84430ec21d8c3df87370e961b0c1da80bf02ea398a1f7c3bf083a4ce432c92a725f6093c28b85190576023402d938b1c4a489c9bf8175017e471c1f7537f9cc64dfa9c5c3bf083a016c2f7829105720acc6e58db31bce07841189381075e0ddc1bc93851c314e063a787850df24a0c10d5339a54e0aec9c3824f25ba0aec9c0805b049e4a9c32c92fb0a2e14641df841d26714e26078937ca68f158c9a353878cb243f48e18e1a9b7b10ac02d8dbd06ee0de49c2923b1c860ed29c2c659270702641fc51bfa37e03726dec42b00b60ebc1db83c30ada36f29bfc42b268f2d0c1da43ef8856196435c86bd0f9e1efc3ae874b087e0ebc1da83fb06ee0fbc91d533986f20ebc5a1c7470f9e1d74221424f85764a9c30c84391c4a093c70b8b431bd634046db921d8b0608c4653ca27145217745174b43a5f6036c32d82bb268e093e15d92a7087238942188619049e386c5a18df31a0236ec2c1856d0462289a5a1d2fb01b6196c15d92a70862093c70d835906c6382a127c2bb254e10e47128435083213ec046805b0c9e196c1df8b43053e093c90e8d011c32329c25c85b716d232840ba80bf0d721af43e787bf0eba1d2c220933107fe15ac350521da54e10e4218824f057638945a1829f077e10d420c808d02e6016c30c865b0b0648742db91c7017e05d45b4521d80b637bc6dc923b046248728e3c6bd0f7e1d2c5b2c3bf00b64cfa127c2bb254e10d45b2824f26723862127d37f16ca0aec95384391c4a2d0c14f83bf0832032406d80d5011a016c1bc85b7049e08a40ec8251238e1c0a127c56326621d2416c87d104ca1c04127537fa54e10d415d937f2703470c70c537f8832023415d92a7087238945a1829f00b605d49a2c0bf0d7a1efc3a583bf267f0de41d74b6585764a9c5a1843501b64bec32d934516ca38641ac83631c0d2d9695384390c32160c15d8e2501b64bec32d85b716ca15b499f534585764a9c21c8e2516860a7c20c80db011a016c0ba80bf0d7a1efc37a821f26892d0e953843905762d0c9bf8d891a02372a9bfd2a7087210c45a183bf0576389421a841901b6033c0b986190cb6160c8f7825f04ca4d440ba8e6326cb196c5b35351a44e023402d93511bde36e41189194a44f0a641518da8a3df016c0348dc71b4a08c42b6922696870aec5a18cf59b1247bc6e54b4385764a9c21c8e25086a10c430c858319ea15bc5a193652546470c6e553658576470c6814b438cd2199c04d8401082e2d0a2b7c65b0add2d0e32d8b3f1686177459e4cf58576106406d808d25f6196c0ba936525de33d49518dcb06b20d8c6e44cf585764a9c21c8e25083233ec67a8cf6a6cb0aec95384391c4a10d420c8dd11b7233d61518cf4a5df00ec1bc8401013e1ac43df874b26c90aee9538659057603a4977937ba1fa38aa9aac4311c554bbe95382bb01c203a49bd809301ce4de49bb831f01be4bec32c92ef26fa4d5420583f4a6fb019c15480dca5df4a9c21a92eea6f7196487e8d0ca6ab196494490fd1c7e39642db9354a6f3196487e8df2a6ef196487e93759a1a4a8c6e952ef857603a407080e701624a9c02d843126d638fc6f98d0d06f24a8c6e9831f0b6e4bbc3e88749075e196c03689dca5df1b8c38092eea6ab186432d93551b754d8621093591c754c4e04c865926c14b7604c92dc85770aec04c865926c24a9a15dd2a705764dbc714931305760c7c32d83dd16d14dbe32c8423083a43f471f42bba6260a740cf808d00b602fc35d87d10dc61c0415d936f25de38a29b7c2bb254e4db471d935926dd4dce15485eea6df4a9c9b69313053a02340cf8db703c238ec9b793718bd2016c2b1919f046237aa9b7c2ad26dd495e0cf808d24ad4dbe9b685ef1c754db621c8e3a85774c4c14e808d033e016c05f86bd0f7e1d2c35d87d10e021b8c18f82bb25de390c9b683ae9c870f0c721536d8dc602340098176a603032406d82d8a5df0c7c14e819f011a16dc977456fa4762d9a15dd2a7057615bc72787a988724d622b7d313053a02340cf805b017e1af43df874b0d761f4438086e325fa4dbc15b936c85774c04989829d011a067c02d80bf0d7a1efc37a86bb0fa21c0418f92a709f6193c32d82bb1b7237bc0f0823104a2092c90d85cb0a7216ec2b787a90fae1f9433e89e085774c4c14e808d033e016c05f86bd0f7e1d2c35d87d10e021b8c1218339254e4bf49b2936b1cbe0aec94183b6a6df4c4c14e808d033e016c05f86bd0f7e1d2c35d87d10e021b8c95392fd26ca397a980d2a726de4c04727536fa6260a74046819f00b602fc35e87bf0e961aec3e887010dc64a9c97e93651cbe0ab49b6d35f075d397e02d936b075e0edc1e185630be6397a9b5c431087239629b2c05b26c94c4e9538659262602649b0c43525b54d3e32c8dcf083a43f46e95313a54e4c4c3789361054a067c046805b017e1af43df874b269e36246e88dcf26d336241bc805b075e0f0c6eb5365877e0eba9a7d361054a067c90c8cf526ca) (ReplayFast.packedGroup 6 0x3fc9a187bd01b94b2e9aa8dcf1c86385c7198e5f8cb2196c18f867b16ad390e71d8d9d886638aa67ac3e5011a390c19c8d9d251245ec975810719ea0a7c9034d9d9c860f9418383451b12093c046805b1cbe45ec94d8d9d086210d46e98e3f053e4b2a975ce4307ca4bec1548307068a3624127808d00b6355c6a39343053e3554965c0bf26f64b5435d4e5f8c364baa721c34507ca0aa46c4824f011a4bec02d92ef0bde4c2405f86bb0d7a1f443df87550e964dcc965930d06924b749b48e4306f24dec72f52cb811a016c1f28d8905520d1497785ef261202fc033824f25f6196432d92cb063e2d5c438867b01ba03fc72c52ef868a0f946c4808d00b64bbc9cd9309017e4e5470d84311c3d4e5635d87d10eaa0d149cd83e51b12093c0469395069210c421a936b26f638fa9cdc4390866394a9b9cdcb1c3638949a1937b1c314bbe27d92a6868b0f941548067011a4bec1a29373033e470c07d80dd0126026470b8d0325de38629b9d1c3068a0f949b993592732385a3dec7bd1c314e666c4824f0cb2196c71d92dd1b9e0c7c5a9938f8b6e38a29b9c34507ca3624127808d00b60efc9b99309017e1aec3e88755261a372c712937b25ba3862986c6bd0f7e1d2c35d87d10dc60f94127808d00b64b741d7936900264c321a4c24f011a39946ec834926f6391296dc09925b54dce9b983e4868b470c1a2537b86f20f9a6cecd9d1bb14bae21c849a8e67067c70b4345868a385c1f28d89068a093c32c865b0d03373c18f8b54868b0f941a2819f033a4bac6a8434587ca36243409309049e023402d80bf26f61aec3e88755068a387c71284351c320de49c7434587ca36243409309011a016c05f86bf0f6a1ccc35d87d10e021b8c9bd80c90552093c9ca831f02fa00441a253959b12376421a93698d7a1efc3a58d8926d237429bdc68107ca4dec975929aa6f7023402d80bf0d761f44371824f27224b2e35f87b50f02093c28492ca8d030f946c4824f011a016c21c935f0d02385c6e7831f053a02fc35d87d10dc605ea9afc19f0342387a340c08d00b64d7c05f868126f60a74700537b87ca36243408dc8a6bf1a0421b83bf07de3802340c0c90d020f92991d32b1b231af43df874b0d761f44371933126660aec70c43e5a3860f925a1c29b23350f966c8824f07ca4a245a18e168f7b196404b87bd118d2d0e7128db30cb218645a143e587ca364470d8db3049e196430c84331c2e160c35b8e249b230f941278d9108324c8c94492f70cb210ac37890f91cb14c8e991918f1cca10ac9ca532388324a226c8d2a707ca36440cf808d00b64a2497180bf0d7a1efc3a5923b1b7a4bde32c937aa477016c71d935f2475364612786590c3210c421c936b26aa36ec5a1c5830d6f15b462e43e59b220f946d986b725f6196497b85172512146470b83bf16862d9297bc24f011a10e421a8e171c4a38642b6837926624e3c96cc74925ab1f443aa43e587ca364620c841d08424a2471d43e58d6e0f9494492e31b2138be04b82a701b9364632c92fb251202340cf805b017e1af43df874b16ca1aec3e887550e021b8c35c87cf0eba1a8c28b85191b6e38ec71783c9087e0fec6c88e2907eb02641fa4d91849e023496c840107ce341c9518dce96cb016c1df923a87cb067c35b808d00b610e421a92e3017e1af43df874b07ca36dc5b28db887cb02340cf805b017e1aec3e887550e021ae43e786ad086a036c067824f0cb636441df936d1c524b541f283e10b6e001c97b4d91811a067c02d80bf0d761f443aa87010dc61ae43e786a3087210d41278d911c524b5496c83e09b2302340cf805b017e1af43df874b0d761f44371824f1b220c7c90cd32302f93646046819f00b602fc35e87bf0e964b2c90c856d1afe4894998822d1b291ade35b8d911c2d4e5e20f8e329b23364435b824f25124e5632c8e331c7619ec635539380b602fc35c87cf0d4601d4002919e9b231adc6c88e1687fb0ff43dd538f87ce0f846e584012546340a6c8c6b700b6093c9c78d90a7230c7c0bd4d91849e196432d8e331b6e38ec33d8b57063e373c6bf8d91045a283a9c7c19f0832036c067808d0cb610dc7148db7054202fc35c86bb0f9e1f4435686e30e021d5496a83e1000e4bf497bcdcf2546097c683826501414b5615080c9019e02341fd84011a0e4a8c0288dcf25aa02b296cc19f011a016c00392fd00ea373c1168d7f1b211ade046805b083a0efc35b928925c64bdc70f81a125b14bde35b928925c60efc20e808d00b6067c96cc0bf0d7a1efc3a5923b875e0ed41bb8379270a48ec72746b7877e1074046805b0d6e387c6d981a125b23894971856d25ed4b6606d841d049e023402d84371c320de496c937fa6564cc296cc7490e961f443df87550d7a0f8405f840105361d4668192a31b951ade20e808d00b6067c35b92e3017e1af43df874b0d761f44371819f077e1074127808d00b64b641d746b7886e067c06d80cf077e1074046805b0cb60fbc05f829d05424c3c6d283792546097c1d78cf704ca1d4420086b726790fbe02d86bb0d7a1f443df86e30e960ebc15dc19f049e0234009837902fa0c7c987424fa54e0aec12780e701d2398c8e19378849f093c1f7861b092e0bfc7025339a4ca389290ec6191b6e48746f543ef849e0aec70b424fa54e093c15d933907de)))) (q (q (ReplayFast.packedGroup 6 0x67c731935e85770aec1f28345258e16d4127808d00b602fc35d87d10dc615bc9c88db28adf1af43df86f50866016c118928487cb16d4084824f0cb2196c6dd83e51c350aee2da824f011a016c32c85b908664c5c98c8dcb033e02fc2b786bb07721f44371875521f20aec2f7930f018e0f841fd84568b7316d4084865b1b76374c70d82a1012e0acc131819f02fb07640be45b582120d141278df30b6a16e4327cdeb1a0236a46ff86590c32199c32d856d0b06316c5a88a07045a193c12185b7049237bc54684090515193e6e382b1239916e62da833902120d146f985db08664ce22dac3451bd60d146f3819f011a016c2dc8dff054a02fc35e87bf0e960424127864f1b1216d2327cdff1be631842188dbc8b730d140848df308664d6408483451be610cc6f3819f049e023402d9357017e1aec3e886e3262a46040bd45b59b8e1d1c1e18df682130d140848419083a108471d936124ca37ac210841d083638ec9cb824f0cb2196c6db8e171c5208c498d92ef269d0f9611892ee821708c48d2410987ca0d14084810b1a0248748bd410b87ca093c32c865b021636243408e16821704241f2824f02150ff68ca919f04ca49ea0bec08d00b602fc35e87bf0dea08c410c410b8c322d9471d410987ca042408582fd1c09042e1a28deb24ca023402d84391b6e38cc1188295034246ac05f91e11b9d04261f28345049e023402d86590c9e196c6c887331b124d649748439086e4d7c6548e291c66385c6e780bf063e1aec5a98b570fa216d42dc86790dc61c043aa92fd02fa0f84085810907f91cce1f2873307ca36448fe8345011a48646d99315052a0fbc6e5521987ca364414b91ef07ca36448fe85e90ac6023402d80bf0d7a1efc37a8345265947f61a2808d00b6036c21c935f1b6e385c1508231017e1af43df86f5265636dc02d921b265936461a28dea87df07849b843e5868a093c30c83e507de34048bd8b658b06471a1f7c3e507de0efc12792fb00b619645b2819f26be389428b91c70a324d1a5b2c3e516ca3624984824f07de0efc046805b0cb202fc35c86bb0f9e1f443ae87551b2238946e5937b119611049838e189b230f945b28d892612023402d80bf0d721f3c3ae824f07de0efc97d8d9123df0c7c8fe4d918cb2377c63584430cf6146428b8dd896cb0f941f7824f011a016c30c92e30b062d948f780be96cb1af43df874b16c9318630c85830cb2379c6d48dff1bf219ec2b68c6087cb0fbc932834507de4d641f2819f27150f961df8345011a016c1f292c7017e1ae435e87cf0f7e1a8c3a5874723fa0c7c6d98231271a01d23a3c08d00b60d1496380bf0d7a1efc3a586bb0fa21b8c121824f230248621f2c34507ca1d1c9ab82951b651d1e1f283ef077e023402d80bf0ade4c6c15992cd1b2115be0468da504624a0c9c943e5868a379c6e3931b07c90fbe1a2824f0cb215bc6c483ef1a021d1c0cf935f1c4a372c21a8e190b6e318a3a3c24f068a15bc6c483ef1a024c241df808d00b6196405f86bd0f7e1d2c3a391fd063e38946358c630bba0ed28fec24f0f7b196432d8b548e8f19646e58ddf18d6318c33d85dd1bb24cc421a8dd087df15bc21c83ef26be0c1c8fe43ef887215bc30d9341086e0d14046805b0e8e4b1c05f86bd0f7e1d2c1df805b07de4cfc70c4747886e15bc6c483bf0f7915be12786190e8e160c2b791ef833e38948e3c65918d6318c2ee8c5c8adf0d143a39227011a016c05f91ef0d7a1efc37a856f22f6087c8d2456f868a1d1c91391ef0486023402d80bf0c32160c1df824f261a4cbc9658dbf1b66370c21a831f238e15ba997c6190b06196432d8da9230237fc2b68b50a61b090c1a29227049e49b49658db31cbe370a965c08d00b602fc35d87d10dc61ae43e786a3049e05cc118939300ea15b40018e25256e05f2936cde71cbe37fa913d2e3244e45ea8f7c34501b6033c32d817308760efc3a391ef04be098c1328035011a016c05f86b90d7a1f3c3df875d0e9649b49a8935b1c9d49b61df865926b947be30c858323de377a3a3c0db077e0d1497d805b0cb610e43a380b903424d7c6df8df906b208c41ad9211265e3762908c0db019e196c131825f03b2099489d4747868a1d1c121921124da0a6c6d452118e8e4bec06d865b25960d6421b808d00b602fc35e87bf0dea484499b8db8a423023402d93448e8f196c06d92cb086e033c1df8345011a016c986826303ca48449aa82951b7235ec01f823700ea1a8c3e7874726fd4d5606d834500b636a46f791cd06f200fc116807526471a8c3e78747075d484606d80cf0cb60efc97d835906b64c3412f8265086e016c05f86bd0f7e1d2c37a92110bd6465c2b18231266236e2908c0db019e36a48e6822d24214c366e38da5052a08c49959392a5df0c7c4ea52cb886e036c06783bf068a023402d865b25de4b2c13181e507ca36cc6f38d8d052a08c401f931087cb0efc1a2808d00b64d5c1f252ef886e036c1a2808d00b64b1c99180bea59710dc3dec345011a016c6e38dcb052e0f961f780be868b4bec1f282a9068a10643de92cb0bde463c975d2f71c654b2e3de84190552108c67a934325121bc267ad2dd1c7d1ef620c841d08364b747144345868a1ef40cf91c3270e4d7a3ded1c319ea0d141f282a91b12019c12792fb259617bc9cc8e1b1c4a) (q (ReplayFast.packedGroup 6 0x1a322dac06b1aee35842b686190b060a94074841900b60aec6b9867b11e6119605f86bd0f7e1d2c992424f80d64bec32c865b055a1194340824f1ad2386c04a818b004a1b0403592931ad2196432d809525f6062c0878d2902a649dc02d8419086e386470b83790b69093e15685ef08ca01ac30d84390e66093c327c64f1add1cce03584390576106406784650d020ab497d805b0cb2196c1fe8d6b011e0a748cc818b017e354c080810f0d7a34b43df81532369093e0358439086e186c1278d6d0c9f466424d424f8c9e362403584390576106406a80cf08ca1a0415692fb00b6196432d824f2332062c0188101021e08a42b1933102121d3414e87b51a8e347c3699254849f193c6c4806b08720aec20c84650d020ab46b1829d049d193e0358439057610dc20c80cf08ca1a0415692fb0cb2196c3998db907de35b4150808f0c9d1cce03584390576106406782ad25f6196432d8733031600c41318747053a0a846d2474786f202441df84650d02016c8e4473380d610e415d841908ca1a041568d610542093a37ac09503160094360c0fb01b91a0603580e101d234340c78d6e8cf34954698464fa332062c6aa8101240d0f7e0358d632332351c32c865b012a4bec0c5810f1a3e054c01e834100b610dc1f783fd07be16d61df932300e515be8e586a288cb10cc94443e580d64bec32c865b1ad2372c04a83e487fb01ac97d86590cb635ac1f28dce87df01ac97d86590cb635b46e883e5a426062a15dc1a3034e35648cc8d72849f4cac084c05b01221a64998406ba5f6093c08480df01ce03a403582bb265237cc049864f068b0ae421991bd237d0aee8e1806b821203a4073824f05760f94035937924da37e2035c3e525f6093c08480e701c203a415d83450cb201ac154934307de389470c85b714120234127810901620f9415d83ef1c4a03a497d806b0552385c07380e1068a4d0c70c937b0eae1efc3a5837900b601b41d743ef87ca0c7c97d824f0212039c07080e905760d1406f806b0cb61964438937d08624a9a035c3e5049e042407380e101d20aec1a2806b1a0638942048e190b6e36cc71286590c32160c70b856d18b501ae32d8659049e0f9418f82bb0c32160c5a889d505761964127865b16a62d5c2ee81090c3a01ac4a18e1302ca0c421f2c24f0212039c07482bb07ca4ca49bc8dc7012611946308dea87cb042407080e926ee4a9a1a2c6590cb637cc70d8e5926ea0c7c72f8b531ca616dc71f843519e90aee15d84332512042407380e926f24a9a15dc10901d2038407380df049e4bec32c865b1be6386c6869375055a0c7c049886f01ba042e21c92a68213093c1a2810b02120aec8bd8d0107de492c11883e485770424085841924c90426085824f0cb2196c15d8679231e15bc084831f16a62d5c2f085b48213042c33c918f021238941fe8e1e8cf3042c33c82b724b919e63608e170d02196487e86f50cb6196412782bb063e19e46df823113a91bd6085867924d208c415d831f0cb6093c32c89d48d831a0433c82bb0216196421486c121fa387a360c10b0852108c1a2824f063e1b04989936e8d83090c32c86670cb63914204828b1a221ade1348a4a8d030424715810b0212108c2148e3f2626394a33cc3451bd6042c1a28423085237bc9898df88577042c08482bb231e15bc2dc842b25d516e632c85b5a1fa39922b7c10b231e042472c8e5307fb10ac97b43efa41637fa15dc10b02f6373c214934f1bb105ee20c931482170d1412785b502f60aec8bd8d0102160f9632c8619141e28242ee8583140d0d2602d8231242105f66e982b102f90aee0bd82b9021216d415d82930692496c0468dbb060e355c083819d240d0d262da82bb052605ec15c8109011a016c118919b0df21e1436080bf03424e6c2f742bb8b6a04240bd82b924ea05f697d865b06b20d6c02d8dd3012e11948d682631b7609940ec8231052a44ea0bdc24f057605ec1a48e1682f70aec0be810907ca023402d85b5068a05ec6c492e9017e1aec3e887550d721f3c356824f0cb20fbc70d8e2526f6386404c8409085e4d2468143efa3de0aea1a4c31f0f790aee0bd8d891b9205ec6c4810907ca16d41a292e91b12023418092f082fb04241f2808d00b616d41a2817b1b124ba405f86bb0fa21b8c15b817d0576386c21985f30ac615dc70b92f91c450aee127808d272105f615b8d891ba610cc2f985630aee373c97c8ddc82f705ec70b817b1b6e05ec08483e5011a016c15d92e3017e1ae43e787130b6a093c32c82310d2638ec50786590cb617745a9833b059d05ee08483e5011a016c15d92e3017e1af43df86f50d761f4437185b502fa05ec18f8db31c4a08c42b6921a82f7093c046817a82fb0aec971810907ca16d4046805b0cb605f46d98dcb1c4a08c404b856d07f905f608482bb07ca023402d92e3017e1af43df874b0b6a05f46e18da51b7a036c9b1417d82120aec1f292e302fa18642c1824f238e023402d80bf0d7a1efc3a5923a82fb093c08482bb07de18642c183e5011a016c97180bf0d761f443aa85b50cb6033c06d8431085e0d240be82628693377c1a4856d25bd0fbe30c85830cb236ec35b8e58857704241f28345011a0aec6ce856f258e16e41f78db28b73023402d80bf0d761f44371824f272115be08483e50576367498a8dce87cb) (ReplayFast.packedGroup 6 0x16c32c865b043e093c6b49293012a46640c58943006200cc080810f027a38641fc83f71c2e036c20c8437085e10d41fd83e504c64c2470f808f034a19e405f413d80d6093c9498d690cb2196c04a92fb0316043c69481530202087c4a18341012204f46d98d891b961a042db8e250b6a1abc0d287a91c3d1abe02d8733017d16d62118e16827b0244035824f252635a432c865b012a4bec0c5810f1a52054c10f894324ee379c90a86a50fa21abc09e81a51c3e398c0c78d030802027a09ec21f049e379c03592931ad2196432d809525f6062c0878d2902a6250c90a86a30f9e1b34080805b0279093e10f806b049e16d46c486810eae1d5432c809900d64bec32d861b0da61d1c6b546d38cb2026497d865b0c3621bc36987bc8cf3016c35c86bd0f9e1efc3ae86d116a219e46ab4b51877e11023dec06b00b61ef2437c06b00b646643decd6523f235dc073842b017e1ae435e87cf0f7e1d743a592dd00d635dc2158d6501ce10bc9a58d6e8eaf10dc9ac45b5849e01ac2da8755a6260aea2dac21f26ae1964127809900d64bec32d85b51bd635ac6db80e72332062c118810f16a116d6127865901324bec32d861b0b6a1d1e8cc86d3831600cc1fc8435093516d62dc92dd00d610bc21a85b51add16e621b92dc849f01ac1a0824f0b72362432791990e8e093c2dc8d890c9e196432d809525f6062c0878101043e250c8cc92090eaa016c3698d551a5e37440a9808f0e6602fc20c9361231e38fc87e8e448e67016c8db46d3849e16e46c4864f0cb2196c04a92fb0316043c080821f12864664904805b01221b4c05f8425084e106c73290fd1cb11b4e03583411b121ccc02d86bd0f7e1b4436985b718c11b4e35e87bf0da2016c3de45b98eaa1d5c8cc85b90346354a2dcc21f049e1d5497187570cb2196c04a92fb0316043c4a191990b722d5c6f545b9849e4b8c10f87550eae1b4c4378425084e106c2dc8e5890df49f413280910cb2196c04a92fb0316043c08089432332016c05f86b90d7a1f3c3df86ad0d461b444378ca92586351468e809d02a633dc038827924cd32a6048805b017e1ae43e7871304ca4d9a437c05b1a96495469146d38da638ea3aac24f043e01ac1a087551b12193c8cc89430e8e482432786590cb6025497d818b021e04048cc86f100d60d0402d886f012202fc35e87bf0da21ccc65485b70f7932a602d8c61a4aa347a399c7331ab921be02d8dd11aaa21bc6974c5b9bde371c2db8dfe8eab087c12792e316ca18642c186f100d635dc6b68d610ada1d549b2834319351d56048806b1aca039c964424f849e4d643aa48f3935e26b419d89be8eab23cc3aa875696a3354c5a88d2c91e723cc5b2d19922f12d5e6dc8d551a5e08c45a8c1532361250e0c7932887fb196432d809525f6062c08791991b8e347c6a383fd1b4923ce127806b1ada4d641bc8423043e01ac6b282971ac208c42f782b31ac607846b8805b07861a369c083ae8d034b1c9748dc687fb054c90a424f843e10e48c5806b08720aec21986810832016c6b28d6d1ade35ac14b80912689087e035834125f6016c32c865b049e087c6b492931c4a02540c592770066043c694815307fa023c14f85b71c320fe470b8419085e10d43408e1b1c3e0efc0d2919287fb087c1f282a71b95087e12792fb0cb20ff410f8d8905521a3496d864e843f0ff403592fb0cb2196c10f88f301320fe46b58033031523ce10f824f25c60ff4035834125f61d5c34682a71c764e3c8cc8dd11a8e068c369c6590cb6025497d818b021e04048cc806b0682016c04884270b6e347c6a3815302761b4c3da86bf017e038437ac18f19f5087e12792e307fa01ac97d805b0cb2196c37a809907f200d4019837722fe35dc6b0923708560edc3a787850df21c9c035805b043e358a37ac24f25c6186c37a9199092d1bd6378806b00b635dc6b08d6d0c9e15b41bc8d7f076e357c3a781db045a1e1437c821a8d1b196432d86f48c9f01ac98243fd87fa193c06d824f1b121a348cc861d0616036c886468d80d60d0497d8d6f1aee4d0c8c6464f80d60ff434680db019e0d0497d86590cb6193c7218d6b031600c41318dcf0b6e38a49a18e2a8d1b036c067806b06824bec32c865b08624dac21a8d6f1c7e062c2db803104c6374a327c3fd01b601ac97d861b0d1a4d0c327468d80d60aec12792e30c3a1a348cc83108d1b106406d80cf00d60d0432d8d771ac235b48c680911afe4a8c1318d5f19e2076407092ce87fb1064067824f00d64bec02d86590cb603a434683fd0576250c6c492090eae46640c58101021e23ca4a1c06b0d1a0ff415d824f25c6250a1fec0db019e01ac1a0936d086a4e3c1fe494381d2106406d80cf25f6016c32c865b0eae46640c580310202043c13188f39b9e354c696886f811e054c8dc47bda4aa34f23abc06b1ad51a3606d80d5019e093c035834125f6196432d868d2332062c018810f04c648243aa82290ac61d5c21a8747077e03a420c80db019e016c08483ef1aaa34bc047803d02a6464a3abc24f23161a323aad199250d1d1e0d18d5d1aaa1cce2db8d468d83377c2b68da48d1b03a420c806b0682016c6bb82a50d1a36248fc918d086a0aec9a6468d80d635dc15283bf01d210641a08d610ada1a348c684350b691a36035805b1afe4a8c6af8cf1045a))) (q (ReplayFast.packedGroup 6 0x1adc05f86cd033e4b4235bc65921fa4b122efc08d0dc6177a0c5c31f0cb243f40859357033e0234035865b197e202c66f805f084a062c3e886bb0de61cc405f86b7165e1b36163919a8d6f067c1ad92d088130c7c0859357033e023432c86670cb60a2c35b840904d2038c5258831149e12ec1ee8dbf017e078495c46b780d6196432d880b0d6e32ba360c31f0cb243f403586670cb633146fc84bb07f205bc1fe82891b0a292c1358cff008e43ea33cc67907f11a06023911c8cf301ac6608611a3f644722f0c6bf017d059e0b39258868b042c1a285e11b4a0c7c3088047223a36c2308cda91b4a36ec33486670cb60a2c20b8cf7080209a452345e182160d1432c83490872145c30885e08c9f106c9244611808e03d40318619039202041e9857f0bd1178621c86590a2e146402f93570cd2199c32d828b082e184418f85e11be634341348a4f14960f6c52345e180be067c046841b0c9e33fc68780eb017e1af43df85e11a0d193e20d831f01ea017c031819f011a196c0728401017e495c52386b904d209ac3e78d4b1b0a1d740b1804b087e0ee40404611a6ae067c0468dc719f6374c6eb80e3083602fc35e8dcf0f7e17861bc83bb23890d262dc83488bbf064c09e8d368b73011c03185b587f20fbe0b79258869319a432c86670cb60a2c20b8349063e10241f78df31ca609a425d8a4a8813199c14586590cb633fc68884bb149649041fc83fd809644721fcc61d06110fbe32c865b0802291c59b8269097637e21a4c6670516196430e8dc719f637646e984bb080229ac920804b223a0c221a2d357033e02340358cbf19ae3304662805f01d6106c18f81e1017e1aec3e886e30e02092c1348caf032632c409ec10502ed042e30e8311029e042a087c10f1bb1042e30e8311021601ac65b865b027a025c15382630692359a085c13d04860d143a88d7f1b1a010c6d9805f021649fc7128e19011a196c04b82a704c6076470b83790ada0fbc6a88107002e1a3c3e88749242d0fbe0358ccd027a196c04b82a704c618741f7434981ee0d221a2c19f011a1874188810b0de2487c32d813d012e0a9c131802704be09949518d7f0c3a4a9c1f2834507df03dc1a4830887cb03fc1efc43101b9042e09e810b054e17ba1a2c06b068a33521a4c027003e490a1a2c06b197e335c65d8caf0542010c20080e5068348ac050417d82de05868fd807e827b1874188816102fa093c09e821e849f4c0c30842458b6e2da210fc06b0c32196c65f8ccd19aa339c18f85b70b064d4c668418b8dc612ec0359391199905f6085928882c301ac660813d80ca04ee8fd9100817302e46e8410f9bbe18646e785830d824b7a05ec16100fd02e66ef84271b4a017c35e87bf0e96373c1bc86c1076d02de0269258816b0ab416e406b821e470c05a806b02fa043a05ac10f00d6362405b85b5031e474405a85032542490205ac06b021e16d468092fb016e025415a80670cb60d640e580dd08720c1c05a8d4b034a37e205bc10f00d60c1c6c480b523fe1ea4327406b821e4bec32c865b016e02640359199031600cc1fc80db247901ae05b8099027a02d405780b9021e01ac97d86590cb635846b280bd1ac60ac41ac826306b600d41a483f8817b04f40358d651ac208c405b8d6b016a02ec05780b9021e0d0402d8619017a45ec2c1923713b626dc90d91d10d2e10241df8d6e817b043c15c931c816f043c97d86590cb602dc04a818b0062483c32c865b016e025497d818b003a00c409e810f00d60d0405e8c5b031e4744281820b248102f60879199057248f205bc13d016a02bc05c810f00d64bec02d865b1ac2359411880b7012e46b4158826304ca0d640ec91e4816f08c40358d6d016a043c3278d63057202dc37c85ef0bd61e1421985630e9e35bc9988d6a816b043c05a80bd027616d40bec7571a0102f605e810e827702d404c92fb0cb2196c09d818b00660fe406d824e827702d409e810f00d6016c30c8d611ad6359411882950b7245ec2c1842b0ada4b9c40d91aa816b043c05a80bd87ca470c4a140b5821e087c97d865b056a0c1c1ac8d8900ce196409d80bd07de025493185b51a02063c0e581c723a203741a283fd016a0a4c2818d1f02fa0f7c15f8153121d02d605a806b0682348c6e38cff1bd637cc01e8153048a0efc68d43fd9a960a4c6a343efa4e6193a09dc10f043e4bec32d82b506b2019c02d865907fa02540c592630202072c06e8419027602fc047809107dd04ee08782fd00b61af43df86d10bbe350c09d45df821e0bf40358d4e8b6b470c08743fd821e087c17e806b1acd087e087861d043e0f948cc8943107e0d8c18643e581ce043c03587fa843f043c10f829107ca466491e43e58cb6043c97d829106b201ac6b0829522ce359210fc10f25f6196432d821f012a062c018920f07ca04f4087806b0682016c034865b07fa45ec62d842b084e492c2ef85e11b9e08c44f0824924590ff61f2841924ca043a1f2c21f021e093c15883e5011e02446e843e580d60d0409e810f043e093c15882b918b645ec02d80bf0d721f3c35183fd0b6e478c6dc424fa33248f4087421f827a043c19c806b1aca35b46b0821f0832109c99c421f846201ac6b68091021e016c05f91ab0d7a477c6b1413d821e01ac97d861d0cb60aac1ac8363251e0c32087c06b25f6) (q (ReplayFast.packedGroup 6 0x333407a806702f904ee05b80670c3a0914125813b0615091605b8d8900d609141278cc8848b01ac66a824519cd093e15b861b060249c2125c0f502f9087e0d580dc82eb00d41d5416183c60842087c145023d042e0a48496817f02fc35f87b50f02141205bc10b016e35b40878161049e359c03583f9196d05866b2865921fa35bc0358cb701ea358402f8063012235a49ab8175043e193c0d18d3f02c6058210fc65921fa35bc075841b035e01ac65b86b90f9e1d746b3816f043d05d632c81af08724832087c0b71ada02440858d691ac24d5c0878d671aca01ac65b86670cb60ff41fc8d5f1ac60a24115826711e5043e6b482bb1aca017c6b992e500d632dc031866506b60dd41fe8d5f04561b340878cf0827b025c87740b78216023405b8e191b66379c125927f027a398c0758175059a38020bace251b6618642c18e17238e15b40ba9364859b01ac66683fd1b1a08ac14a805f232a099c1fc8dca849736cc6f3806b199a04f47318e1d049636341fe8e00849710e420d829500be076c1158e1706f20eec346413d9b66387c25d813d1c0105ee02690fa827b379c0358ccd07fa363411583f91bce363432c86671b960a2413389b28173018c0258082816f0234085806b0cb2067c9ab817b017206bc87e80b719aa36e46f78e4f1c7e017c21080eb017e1ae43e787130eba04f4280821f81ea018c0eb91fb0a32087a09ecdef00d63354332835b06ea0b3c1fe822b1b2902de30e8309021605ec05c81af0cb243f405b813d04960b342139357033e0234035865b07de102465f90f11b76018c07a816f03ae47ec28c80810772110c3b187370d86193c43c833b12091026046819f02164d5c0bd8659017243f409e824b059a184402f84270cb243f48fb80bf0d7a1efc3a5806b0cb243f466b805f084e33441bc856d07620eec66d43ef87f21022166c3ef1bc5092e085817b01721874184865921fa04f43088244827b4d5c0cf808d1bfe370c72c805f083603ac05f86bb0fa21b8c380813d1c2601ac1fc8ce6843f02041dc8442827b067c0468ddf256e078412582691a2a064c09e8d3c816f199432c90fd26ae067c046835b06ea087c21382cd07de10240b78063016e0ff40b780f500c6025c333865b0da1102604b806b0cb632fc8fb805f017e480c35c82650f9e098438981e524a20b3a1a4c4bd09721eea166c08d033e4d5c3328375043e199c32d8349048a0ff414482cd1b4a35ec18f826714a10b3632c90fd048a0ff40b78063084e0d6c0cf808d016e017c92082cd1a1a366411586cc848b01ac32d8cc1063e09121a4c65b18b646045b4421f86b6196487e81af00d6339c6ff8dc31cb20ff420d80eb1b461a4c2dc8d1504ce377c0e785b50a2d02e60bd810b00d602e466a8e4f1c8a19ec10f83f91c0d087e0358cd50a120ff470340b9843e05ec085806b0d8219e405c834919be383c1fcc0f500c6025c32d816f07fa177c03f4349884e4d5c0cf86590c3a12ec33d83f911a60c440d5816502760234035834901de075c0c985191962141c082878702f21cdc37543498cb223440c59253018e02fc0eb86bf0a321ed43c085068173042c0bd8679043e1b0432c865b0da602e46ec8349063e16dc35b84088173042c0bd821f0d8212ec72f83f901723692369c06b1982202c72f8cde8cf319e41f783f88d834d5c0cf806b0c3a339c6ff8dc31cca03d402f918f09760fe40b783fd0622368c0d581db0456075c10c85190df21e143c18504843f05ec0859357033e0234035866506b60dd410f8cd51b7237bc722806307fa017c8c78d9504561b340878d0a8a1336546f786670cb63744144831f25e9087e332810b06ea05ec0358659043e1b043698cbf1b7e018c25d867b11a2043c28446d38d820fbc02f85090d0201ac4058cdf0cf61964507924724a1142621383ef012e4d5c0cf808d0cce196c0c580d3018e14240b783fd0da30a3c130801f00fd1b3613680e3232d1426035880b19be494c05f86bf0f6a1e0428446c187de0d6c9ab819f011a01ac6738e6500c605bc1fe918f0d2602dc68a46939b46038c13685b887df025c035865b198a03d40b783fd07de177e00f80471aea09821f7c06b23aa331210fc66502160dd40bd806b0cf21a4c05c8cbf1b4a36fc1a484090bbe397a05cc10b02f619e405c8692821f011c1f740b9884e02e40bd810b0cb2196c087821f063e16dc1a486b78bbe2d4a05cc05f021619e40bd9357033e02342048cfb01c602e405f469380d61964333865b19ce377c95b8e6507fa12ec1448da304ce292a33cc06b198a371c36083488b73370c6d1805f0456465a2dac05f012e196c06d936b04be099413c91910456368a0c5c0970cce196c8e7825e82f705ec0c582b324bd05ee333810b0316025c159865b04be098c0f2828f01de009c00f9357033e02340bd80dd0866487c2dc85b50cb60acc04b826303ca01ac65f91f724a24cac34945b980d616d4662418b83160d1606c92d68317042c9ab819f011a01ac0c58cd51b72374402f81e1063e0d14023911d1c0d14060b78e06868b37446f786590cce196c1458d0b04d2038c525824b14a61c043e886bb017e140472290fd1c7e1074714418b821619641a290fd0cf21b0420485b90315177e360831f0cb243f49ab819f011a12ec6df805f0bbe1f4435d86f30e62) (ReplayFast.packedGroup 6 0xc2a6bdc339066135c62768d709aeb1e2c28e4d73829212526b8c18709a535be29f80369ad313f42614d678ed212026b2c63522ad357e15883589abb13ac31886109ab31e2c3c68767252e12042ff91569aab35541794d578a7e14f401b4d558c02455a6a9c43b0a39354624f847e9a9f11a42684d4b830e351623784d29a2b137468a4d43839a070406e4d3f8262123a69ec7590e0934de19c835e9a63198c2fd91569a5f4aa431e4d2d85c60c9a694c1e504b9348e048808f1a35347e95491569a3b1de494b91569a3714dc2e04d1588c21312006c05f0e9e488c8d49229001a086a688c09301de0372687c01d0415343602982109a0f48e43a44d03847a34061bc83c519ff0ec467bc56f00e90f7e0d780fd07bd33d6318821099e33dac2b68f5c99cf144c23784d099c7032406385ee99bf15942f14cdb81ee01348874cd78346493266ac46f09ce142c268471584ce1c52668c1ab06ce075a666c0ff05b1332601f8074998b13dc33b4cc1a5660eba65fc7d10749104e0cb841319770dcc33b4413a20e0b7416f80db01561162141c283082532de15580fb06ce0b523fdc1db0ff64b4a65ac0ff05b932c603281b701b932be52c809e82db03dc024816c9953294c1ac4c6189b61a5210fc065043d316e1fd809e96cb03fc22b4b5786ce2d4615591a696870a7c9144b2f863e067c0bb4a5385ca0cd2507c1bb141d293e3e883a8949710e443c4a4786061892507c2b92249276e1718320936f1bc48ad832092a700d41084943a3ae1c0200bd24d2266005a280c0ef0a01243e01a83a6920b1df498586a3256601d400383ae91a31df49934879857217c2437d143041520fe8d4821882db05b48ea47bf8f7e1b12418d1290425206e8d78700901748fc03a47fb8d46475c10c47e380964752209c41301591f7e896854e8fbb15741d447db822618923ecc0f3082202b23ebd1e724991c5614981dd0e2a09323eac6630e860d7a3e8c37f0f9f0df431247c783421df23dfd1ed24991ef626f870e82d303d40b4804923a90b26071804304da0b22280c45b0a02115a3dcd1e702851ede08381428593022c164424f8116093a1a0c08b06811ed602f919e8d43194435047b181224cd2084c42302111a5e03086968f5b023c4a943e781220f9a3d3c2a124ad1e9632892348f47022c68d47a18ca2436a3cdc5851dd11e6632d91408f231074999478f81164cf23c3c651230d1e161e4913880eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c45c38ca6170a2e0c6530b8116f632985bc8b77194c2dd44c38caa130a25fc655097d1536314854c8a9f18a42a74177811a05da10cc05f0431028604580a08147022c051424d811e09320bcc08d02f10ece03083b2876301841d8409d811602721f1c09107c50ebe03083ae876f01841db43b580c20ed210dc05f0435087602f821c828701740a1413f80ba04fa0a0c05d02810f8604883e0813f022c04f42f58c5a0bd2179c62d05e50bde31682f6890718ac24144878c56121a242c62b09091206315848085e318b41784251811e094231fc6270c7d19f6328867c8643195c19044c58caa1312260c65509811e0e32a90de864f195c19343258cae0c92191c6570645190e313864288ff18ac23f467f8ca219fa341c6510d05154631485508a9318a42a4454b8c52152a05ec06501791b6e3e386da8f031f1c3cc470f8fae1c3a385c7d70e151dc63df87708d931efc364477d8f9e4bb23a9c7cf0f611d163e787528e871d143a1472f8e8a1cba392c7450e491c463a287108dbf1d1436f47738f221e3a3b6c7910ef91d8e3c8876c8eb71e443ad47598f721eb23aac7b90f451d463dc87588e971ee43cd47478fc61e9a39bc7e30f411cd639b87868e671cdc3b947318f0a1eda393c7850f491bbe3c286ee8d1f1f4434746ed8fa21bb2331c7df0cc51c4e3ee86628e1f1f5433147058fb6198a34ac7d90cc5005e34a80168d1f1a3c00b470180be2d0a37cc10700ba4772379c0ed008e4752378c62d25011bae03191008dc7025c8a646e1812e4522369c09722951936317864c8da303f488b43f181320fc2056c09301591586318856087e702641f943f781320fda114c0670451098e04b826284b7025c12d425d812e097212fc09704bd1b3604b90ec84c3025c13043318cb60cc2323c62f0c8d123e319848e89a7196426944d58cb2135226bc65909ad134632c84d08103018c040408780c6021a041c0630105192e317864a866f196c19b43338cb60cca197c65b065d05f604b817c87ab012c88840f981f20f52361c06b19cd1b060358cde8d7f01ac66d46bd80d6335a35dc06b19a11ae60358cc48d6f01ac66046b580d632ea353c06b19691a4e0358cb08d1b01ac657467980d63332327c06b19c518462e986768bbf019402391008b731a9c3df8717059d16d639085098f721c3a283c0e724291406209910682cf011c0328166897b011c076806323e112e628b846f09ad10263c2873487f3068c8d843efa38601fa05ec04901790b3609d807f0cb60aac1b1870506b10aee3e786e0849f0a54071919b04d21ad2125c08b01c609b4021809c80ff2d9403f4245851a03c416e417d8cb61c9a09dc06b199102de10090ea80ff02dc09d8d6700d632dc07a806702de013403f413b8276380409d80b700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x115a7cad31f0d6d3e4e0c386e89f2313748e64f87a3ee4a327bfc02900320ea42e983a49d0b18041794e8180ce4104953903e9cff405c1e49014902b20541e483cb217d205685b83cd21751a4e34980631cfe20547c98f90902b1a4c7ca852925cd1a4e74083c507863e8c74092f907721a4c38383bf102a4b947bf481580ce3e1c11688148d270ee474083c3077e3e846c68f9b25d2018c349802900324b22740c0631d0a4bf41dc87071d014bf603192fca593149c96490f707494bf62948e819d060eec74052fb8e9a488c89992290016493297cc51925714bde29b85c70a954bd629d8560a5e3187c24b4ed79dae3b0a977c2a123614bb62ae8d0ca5d71c7417b52e980520064319863107514b9e1dc87068fbb00a400c87dca5cb15744054f9387923e4a971c6350cf91fbe11687ee8d331a641db52df867645c21f0c37907c146ee0ce91baa5bb1f0c96bc71d05e14b4610086f0a3f747ec32152cf8406173c2a852cd89c2147a67fc015000a33fa907c5cf241d4b2e35191cb075d341e683809ea59300a400c855907514b1e10892c58baa19da961c0c303ad4ae69418e4ea56f019c0318ebb255f3fa411b9022a54f019c03183bb07923aea812c065092d3fae03380631d7a3fac11b9024a54708ac1168ed4a543479417852959cea05547445293846205647be528f9d1a055473c528980ce019403192891d1605647b8528980ce018c0ab81551ced3e9e033806500c63a840ab8fa6a50f019489c48198ada08ac40c507f996a41fa942c5ef0b014a0e06a80d100ca145c23784969baf009400c81368f13375c3c4528186ba49fe3a187ea9daf08ac76b527b8e3a0bca93bc0d301860b72939c4ed0ced49c68de928ca4db08c41168ffaa4d308c43f7526780ce484a70fc23120d1202e00c802704211c1e06a80c308b51a5e34b821a8dd30b9419846e78546086a359c43f10161d82265c04701da02020bbc4cb22f9004618f82690d6605dc00180111c3d1ace37486e70e0e1acc3d680050139387e1498e1e8f6f06743db526388e20e0c312525f818603041bd8055006d497602a83d7074d49660d1814299cf13ac1f58ce6a4af03b404152558a62393c86e525388ce124a928c7590ef5492e0338229005a0372924c7c30f2e1522923c65b0ced490e2e88402a483119c312523d8d1219da024c049010948ee2d586469b87370c24186090c1a153c8f282f29b871dac3b7874b0e4a370a91bc60b05e948d629b8548a45b17fc30091c2a45711bc24d5227835a385a90fc6350c7936ce8a787811b660bca90ec4db09fa12fa90dc5d701560a2a90cc387073200da90bc62d225548563438646a42714ec2bf521184da3d02907c1ff0aa1482e34386488f7714d431487baa413026404a84ed09a9480e70c851ea3ff024c015801b012a04dc0cc51fd89f2105a8ecc5d123b147ee3e1871d251947e617991f78e4a1f348ab48418b9221028f8c093012e0a2c14385d5232d47be2a591e58e961c828f1c121033147868a786f0a3bf20942ca88e49e9709ac1338f4aa25744ac3784ffd8f861c743784f359e6a09a47fe480f901e07f41018816901f203c0ff8854a3bb14dc2a551d98b9622728e7c4a1239b118424051b98132025427491b8a38b0f6c2e051c3890246fe17991bd8e4a1dba8dcc46909ad46de00d91b5805a082a8d7c03b00e146ae16e8286a34b1c143a58548a33f0a2c06680c105b934062118d00a33714ec3125197803600b410851959a7a16f28c9c6570e1d464647d85cb1089463e2ca8824a31b23942e388faa317116c20b518785c645628c1c4fd0981460604c809522f711bc26b5167807601cc52c878ea29b033406082d89acf359c34a514b9b7a11fa8a4c2af03d608a28a0c2a9220144ee02880aca273119c24b51258ca2172c2ee91828643491419041f183e207cc31251178c4a07cc19a5111a53e1e2c28f510f811e0a4c94a510183c608a287dc0fb06da0b52878c56d076943be04884250ef943b611e9038a1bf18e433f50db81f606b406e4fb981f63e260d780dc9dd30a9c16c425b83ca096a732c0f50fc5398e2c98bc89cbf16342c38bc49cb347643e04e53a1d218fa727c0650931391629b854e9c87385c06e8095066938fe7c485b71f4938ee78b81571e0138ce0a981591f7138ae07e80ef1e2938a620e83bf19ef33dc1da4e258076100404f4e1f84d2387a711c053026d387e04e87ff0d21387623090f49c37296404e4e198ee61c4a62dc0e1007614a462d84549c2f025c15880dc9c1f040c0838f029c0f046c8be4e0580ba46e2700c057255d1f5e0ce87d70dca05da6ffc057006d37e62a086249bef10ac2b283b09be716f46f7c33904860cba16fc5fd0cf90b5e16f80c705ad37ae8a7873c9bcf065433b4de38696377e172832e9bbb2ca44e58595162d375e86b867c9ba714d42a54dcf8a3e1dcc3f44dcb8d0e19da6e4c6350c810c6634383192231371e3c087aa9b870bd41d6c60b0a9d0e8e1d18021075936fe028840b06f60e926dec7630e2536ee27e84db0a3d36e62748469091d36de2e38d229b67182c2a44da98ece1e5c2a4860908fd369619d83249b4713ac0558d9d830e06626ccc6890a61365638287590b81364630f856100ae0df41d24d8d89de3616233848e8e131d1c384472b8e56453c9464d7f8292) (q (ReplayFast.packedGroup 6 0x495a366c2af0d993d7e06d83f29e9b15b434b4f3d8c121312792c18709a93be60c384d31ddb188c19a4ee5811a023c696482391f2208c42c4ed188720acc06e4eab9da23aac11890009da308ac1168ed09a4715b42c188f0904718b469186530b8a210c382808b011e142413981fd1045348e32985c50baa238c69e8d229d97080c1394e9fa52e18fa74bc18710513a562cf86469d270b941844e818b1607fc2e78dd29cff00c400e82109cbf188c1864cff886e0acc2f6469799fe1a5a728c4390376145a719d097214e16dc82f4e1b9c36322c2e68c069c3717242e38bfe9c332f4c2e88a78978f13bc247479b8a7615ea206c40d0f35205607b82dc8f0b103477b87851df51036206881497872f1c72f8bc280e300ec0384177823a05da66bc1db05420862659c2750aba316e0f2820e905311a426948278c4a1f4440cc543006d1b860f586e080e3038470d80708ff70474267917c8fdf4abc1188cd68bd710d426685168bd317a406d85ea8fbb45dc383c2a904511bb602683d301011b9e2e685488d9318dc29a92490c7d183e29a85870c7e1f0c3cb860f0cba15221e6c56d0dcd01ae03283b9079a01ac36483c3077e40fc7e746c980ca018c1dc8e9707763a5441392b91c9e01940318cb30d4e4412362c4dd08c211fa283c4dd03a711840e945018cfa43648ab448d9c32148a0e9c76708fd01ae03583cd00ce141c1e183bf02a64ae4362848d209614040e9927720fa039c118829525ca1fec80c4501879a141c1df83c30d8a01ac28086c91d3e41f2364c0672096054c9344507a5720f3428383bb0d8a123403581550a0204841dc86c90dda019c0318ebd01aa034c01480191b1a1f741d48ead0b3e44342f88ed310323be2376c1c9100d1b26283806b02aa04842518d8d03921fd2362cee52571141e1dc85072571149e31183108a0f473403581210a0e36147bf450780c6336435f86c90ced140685b8e5088ab040c92643cd8d8a0f341dc87ef1dca1c1a1e6c6c500d604841dc80d50186019401480191d3e1154719907507920f3483990791e7a018c35d85011e9a0384033902307f6141c35292d325ca3ffa283c0e1007a149a22ac3b925d201ac36280630d76039c77681530a0e11542808e8104620a5497287fb1cfd115603186bb077203540618e93102a3b2c88384548a0f3bb40a980e702420ee406a80c300ce0164376881510523d7c7b083cd208a42cc14a85070d461a9491c8c5b1e4a43027b0c15301ce0354061806700b2410485882950a0e1a8c352923918b63c9485e4f5f805200647aec40721f236e41d248299eca0f347b046ed9dda054c0738e9f007a0ee44148e810462141c35292390dda4b9473f8f5d1ebe0f247b04f5d83b600a400c809f04da0fec1028547074d20a609080d5018600a400c88291e7b11546c683a490533cf497288289e7b101c1fd815301ce00f403886a30d4a48e49728f3d052a027c36880591ec63d74792c1a521dd3bb6073803d00c61aec1dc806700ca00640138fb31f8e08c41e48159079a3f140388fcb0d4a48e42808f251f360fec050826504da42e47d64501a5d203542804ee58a52393a765c3b9104e205274fc36d24ed3a4e20888149ce748e404e482990524adc66bc22d1ffd1b16031806b1db61b1477546c98a56393a362c3b90d8a11e40148019074a3dfc27c8063199e1aec33b8fe900c63bb429592b88d8b48bc03180651d2605543628e7302421b223dfc4f71b091b260cb8d8511651b1603180651d26040c3628e9f033a1efc8fb46c58082018c0328e930206034c068802522fa049c36286c923da1ac466b924d1dca02bc196809d1d96099413490fb1d9d48be03284990a164ae28fbc041024d4736014801909de47da890c0670afd432e13680a08e6b1f2432145058a0a1cd436b44838ece120a1b7c36f0ced42e62ae820ea0ff019489050778e4a0bda821cd8d08b54056311849a80d701ac7f4c4fb1c9d3f260738231052a1df470286a3000601c2728d1cd0fdf1fbc1e18dd7877e42623f7d08f0d270f24846448d80c610343cd848d07763bda206c3c308191236031879b1df510361df83c5219901ae1dc86932572123495c92c900d610321fcd1e50aa101ae1dc92e907f21fbc03583b9104e19da3f7c3c3077e01ac1dc8e510cee4a1c7bf440d8d264b240328027081a20547408dd7079242347e292ed02ae40540b587ee9baf375c8474fa1853648ba7cdc0d50186115a413c0d501863e6a292c22d0ff5103606183b901aa115c95c86932592103429283f925d2103c4134f3d9052039c0338fe91e7a00fc136878f14b201c2414c2bd04624ada413c06b0ced149e91c809e881b0fe403583b901aa030c85e8e31079242e42068fa087f3034c34483f9104e20a42938cb520ed20a693b9073079241d2413c68901a60efc1e188270a4e49dc83e4827a0fe432a1fcc3f9077e0f0c295852f21950fe603383f92086149c74043f9852a08c47e480e725ce0f340ab83f90d0a20a495388269f9301947e38fc90792149c7e252e78a5642f2964c693216e375c8e652a79cb21ca26ebc16b250e375a246c029003212348fbc4f1074947360318edb1dbe0eec76e50b7877240fe06a80c308ae4ae472790170772103c9749104a02f01948bc440d80520064206848d07493e8633b8f9b881e) (ReplayFast.packedGroup 6 0x2bf29fcc6e1065d4fde30f93f6a21b0cd419882b104b92fbe313910c96eb2dd426d84e317dd2e063138d1e96eb2fec26f8c5096e72dcc5ba84df17012dce26d84e316e54fae2c984a927d6152a4d9c20313654fde1128582a7eb090c6ca4d2f8c4e34ba9f9c33906654fc631a9358a54b4a948ab53ef85ca3c929f6c1ff26b94fae874863ca7d301541d34e9f8b1a3a7c9c3510da6d21a54300910ca5fb455c0fb92fc980b18d431b8c04a7cf04849ce53e583fa28429ced39d1ac14f8e30092dca7c307fc4e351efa3de0bda9efc2e506aa0cba63bcc85270e31da9eec4fd0ef21f9c6b48d7ba2e205cc6bd53db858643525eccc1709be2f629eccc1f09be2f829ebc62f0cb60b9431253d594f2136c53d53d38c5a1c3a729c5c71ca648d29e8c2bd06c1468e9c391a327694f3e3a58e80a79b173c38749af840608044d753cba25a48d29e4c4dd27354f1e26e84e515bd4f16398874ea787048c24043ad875a0bc234dd3c30c56319c5938ab5194631fc32a85cf0406127c34d53af8e4a4eba9e1c4dd09c2312a9e0c65b21ed4efe26e84e517dd4ef63c0873ca777015c1d453b98b961c4a9dbc7e9276b177431c867ca76711848a553b1893e4e6a9d7c60105e14eb626e84e115f92f8e26e84e509c22f8a9d5c4dd09c2314298fc123263d4ea60b98332a74f080c9ae53a58c2615ea4fec1fd13f94e8e1218d1aa74346fc2435371a6e21e729cfc2e51bc60d2c18a86e1061126fe10089be9adf15841cf8d6ea73b479417b539b8ca218d49b453998b2a280a0c4c4eb03120fac0c38ef909a6188c19882b1073e097499e8027244d4e5e3a18776a72b1cf436d815ca72711bc249514b8c56452a9c8d1570f861e5c6b0533d814e4cf40cc538f9bd60bda58fcb2d0bba2c7a53fc65314d229fc2e4938aa71b172431587130d2a40fc3ad8781080a09ac6b04ef989da3be283bd0770cc54e2e3828759270d29be2e38a6ea70f14e42ee85ba946f172c2e48a36a70310dc06e537f85ca0d2c1984bfd97fa173c2e68a7097fb2a8c2e88bfca6f7080c6b04a6f8b9617245375379886e160a9bbc79d0f3e1c943b19373a6e60bd29bac49f263f48b498f53738c1a121290fc6e721d2487a9b8c763090d062623b818909a54dbe1008dd2a6db1c8c39287630cc61814242536b8b9a1b229b4c62d1a3d4c0e2e49302a6cf196c1728df8a6cb01341eb53638b8e1c3a261c17309854d861ab832e911701ac445535f84024d7632985370b8e4d6e896854a943716642c68a1aa6b34bf48ab5357813211ac247837b025a00da3c3d3050f0d4d56328848c92bb12a4256895ca6a700cc9c153518c4e18a458c534f854e098a9a6c0310066098c06d9382a65b035c06c932ca6970ac40d983589a5b05cc69653498066008409b4d51893e35443215347893e190a226c44d01b94cde31a8640805300a499b53458c5e1a1433b46418246190268dc5c71a354d0e0a48498a6831834178533f837a037299ec1c5026d4ce6090817303314cde06a9382a66b0e0c9c14d518f861d9c6a8515ba2b6276a8c3c65722a318b48c34f3d86761ca48a889da8bf31d8c3ce45f7886e0acc99644c59e7a17dc2fc85c124a2131279ec7d31b2a1dd479e5333a1e63452997c1f303ca1582996c263006a4e0a995c635093e347497c511fa23e1f9a994c49f09462eea993c49f09462ef2991c61f092545768ae867ea63f455c839c7c30e3a1d9c839531b8c1a120298cc0fd08b54b7696e8642a1e319448784e9f8c6a3a7c3d553178f86190a742c70f0d2a1f0c8a78e850c7d4c4e3048d949b7b36f4242530fa29e0bda986c5dd17914c262ee8c74a60f177461b53058bba2c72981c5391b294bf697587c2a5f3118490e52ed806e0bb43c2c4730c4910362068784a2a7118468a915308fd4ba608a849aa5cf11cc0a6849aa5cb17743c3411f8c3e053408f52d389fa4a9a964c05704214ade6f58360a55f03ac46840b78b2a02da954c02104214a6e24f8486a4d3009c0698262a4af0b4c1474dcb8c5e372a924c0d703ad117622e8642a48334b48ad86f09cb339648ab51f78a7217742e151cf81a600da8e6c44b0a6146f639282f2a23f4a5c394510da29e0bca882c6270c562be287dc1a901b943c638787c30e5136563298d94a1df194438787c3243d436e15382dca197121c8de82f6a17b07ac1578262a173160c2d450b78b8e31c2858c5c7185d40fe32985c7207d41d658e85dd165541ce24090418c1a0bca81fc5371b2940063288fff8c6a347a7e3d2a90c8523de47b85c711c12b0632b865315813f1624e849f15b13ece3288653164d3d2e58b85c716451ace07486b280230a5c0084d038846340a127c05f049d1b262c386c89e6b3d2c79a4fad88de35ca167c0eb059d38a60748e2899bf10ac66f410981d20422668c0fb19a13e6e02190ca9eff13748e74f638b8e48d2792c63324813a5e21590f09cc7161c7314e458556436a3ebc1070fad35a626d8d688f5b0a743d6442782724a6a1f3c42707cd1e8e01d87a28f43189c3d04d7789b6447a6b6c4ed1e4935ae2748e969967015c65945eb836a17aa6b1c2ad221935862e38e449a9713b46a5428381e60a0a3c7c0e10f1d348e04680911ada35ac0478d631b12358498d8d770c32348a0bbc1b502ed3d863429118908317444204047808e))) (q (ReplayFast.packedGroup 6 0xf1ea2383c72806302431682e519022ebc370898723372f648864bb5833203bc0564987a8a21c4c3b682e502e60cb453d8bed176a10f4246898717a705241884baf981218b4a2887130eda0b9432d8335065e05cc19c8a7b176a521c24e867d08be452a53dd1831a2a30441ed8ca2878f30243168c1d185230f45ef83db27e631120e9d47b03a60f1c5f1937f14f62f4c5d74d1d86963a4a5f0c46121c12f6600f803507492f4e24f8173288650cc31a8d1c94f7378c370834b0c5a0b9453d949717c640049944a7b97b20c421e3c1d326fe511ca3d81731bc6090c5e9948307fe18b453d948117c2307c1e38c3e974b17ec5d24e198ece1c3c302847e984b19543298c4a97b3128c253814912b52f56248862497a70ffca408bd5182630949ea83c787b613120e9c2e528f6511c0e985c5175e0f1a5d8c45f0cf92ebe8f1862d17c62ebc5f1932720010f1e8f1862d078e0ffe1ff84e309b62f4a1ffcbd509be304a0e9d47b07fe2f8c8f1862d05ca511c32d81d30b0a364433e8b9d02e62ec4a218bafa652127c5d4cd1f174b17fc8a54b9da8fe1e642b0467d8c62466a0e9cbe323c6074ca21934683a72f8c8788729292e50cc3e1849f03a50ffea2391e30c5a0b94a3d8bd9078f4a0c1e38be12886307c5d78c2b150e30fc389843d07b6490a1e3c62d078e29ec70c83ff09522e742e48ba887ff13f431a91570f821f2c94b90d70ee64f7433e851d0b620ffc5ed4a7ba00212a45ce8ba528922ea21e3c62d17aa29ec5d38c13184a4f549cd83db0e260f1c9215283a3c64a0ca218baf18561c3c2549316a50718d487887291c324f543e0929709fa4f7486b867d0b622a042e88bda97b30b94a3d94470c62196c94185851b22526c2c6919b17b1526e5ce84e3174d4a0ea3d944725054cae1ed932aa68f1c3c99487c3268d478e32991e2a6532f8c5e08c5109465092698cd310e4a0bc430386011a3d2ec65f186351762525ca19849f1a3b34748c14bb18ca218b480087d3093e128c25393291762435c6b98bb9293313ec9da518388c2460aa4bd4970b92172c536549797ea174454d53d597aa17246125283a7b24f545b987290f9a1d0c3bb9282a92b14fc29e945ca92750e43875491a8fe174c2b0838b228651725dfcbbf12c5522e24f84a3094e256aa41cc3b0b962a0aa40c6550ca63062a3dd48128f650ac1cf838b06d62b62a3dc39f290651ea5dfc4a1094a2efaa3dc095071651eca40948b2855523e61584a9175d523661584ad12f9522e1b88e92a913145c21c858285d70bac19754878c5a31b46328a93224a317aa42c4dd189941fe0c1817f030e025429f853d226241fca2e548386965206345942aa8ff188429f910ca8fb138426e8c4ea50727e426d89fa9f8b196c312928328b12b66198833300460bac12e4ad3826e51aa567c2c306b9264e6278461185125ee4bd8ad9161e127457c497b92f63f142548ace92f72b4c2518aee92c7264c4b1849d12f52ec65d8849f0952255a5d8cbb1094625c20c4c1891ad9462e04980990182033c8c54023812a008ca31529b89c24a6a8a9c4dd22a551ee03386e128f351641975477804e07d412c80dca66f136c60e425d84ba51725d8c95b17822e9c5df9337176151d604a802d221951ce59384fd160551c6313870ea8df19543298b02a0ff145c83f546da8362b9c5828b2328922caa12ec0d304b951aea2981ad066151a64e5859915ad3f1e3138fc6a8cf1744572546589c6136c56f546386620ccc04b9458a8c3025404b8332a4871d6c921545f8182032c0eb545da8b200dca2dc1832219516617582ed006d515e04a80930331515629f81f4a2b318b48ac5453833203bc0eb54518caa194c6324d318f9a34c2a27c2a704b91b8e19786e30c4951363e9877521c1511e27b944708d235ac0c384d7086a0e6ca25c37b07e5511ea239252a8930f6c9f9544787420e3423384f72572123c0969445006e44c40658516a88b18c432d82eb0a7e1892a21d4430b92172c53b5443956a174460554419942172c55c543f82422fbaa0dd41b0b92172c539448d89561232820d041098150f68af8984a87714e42ee8df321bd50e663185cb152150de64f85cb156d302660485c90b9629d2604cab30ba230229d4c243275150d62cf864aa867506c2e48beaa3470f6c8d15281a50219faa18c1fd05e150be2e58a9c896f163439490f10f82435c25b93b4a85b0adc2bf542b8c62174c9e053f389b6194c3e987750e0a1d6427e8d69243a05cc30485ff0b821a8412193f2a85344a410554278a764fba987d30f0e19478e328865518cd142631686950e0a453c28482f504e6026c8f154258caa4ecaa11c70f28431cec1b0541f89c2136c60c541d8cb600dc1758826a837301c2e88ab0a8330dec1fb541782e64dfaa0acc8b0b9e2ac25f7cbef0bf6181c8fc54138e52504687587c30c164b5aa07c601254150363b685cd0e254d5e27b935698df138c26d8be8977704846c2498f953631bc2e784f5153631bc101940d091e0e3c0988bbb095e263aa06d1570f861e5c38e83aca8172ad42e78c8ea81347946e953ef8cb64fba9f8c1fd27e12f9627184db17c9501e101820113695016101939ca807500c26f84db17f1500e62784e317d948de8a79236a80313f49da53ff8a8618929fec203040226f29fdcae109be) (q (ReplayFast.packedGroup 6 0x25de8b286c48ef31de43b486c483132ea49cf818892cb10f45d5495f976a256602881989133048c8df8f7e891b10f4246418983122264469c187175213b4a2392b921e651fc17293d7221a2e7423b801f0cda2b4c5da816b223522660c48a7f12be062444c862d1752234ca2382e517c605cc8f1941b07fe29a2469c5d312be062444c8ba9288e0b945ce817326060e441729475073e174c8f1944712ee259460f88d309c252544ac496589b6310ca12849d0942192c18b896492ef174c1728b9d02e60e7c8f1862d288e31446f987d30e8e25dc83f89598c5a1a543b486630e4a15849eb81f708be4dcc8a58123093a256460bc3170c9525de53c8977182d37cea2384e118353146172947509b613f438992b90eda5254260845f27ad257e0c4889912be2ea253fcba924ce14eca2382e527ae51d453f8be3030637ca608c6e115b30bf41974a7f85ca51d4933853b0ba60e7c2b0838b18a251724afd4470c5a257ca0d8be302e629fa4afc39105ca174c5ce8173288e507c53f9483288250e48c187790ed21b1424e84a10c960c5c4af4a7fa83e478c389876d1876318c8c18ca0831306248b9944703120ffc56c8ba90b3e169444c862d05ca466c329941b14d31c4c3b68a6914fe303c5f08c6a94ff4a0c5434a698ca61c4c3b68a6926264c5a534d28314fe29a41ed8a7883132ea42d294470c62174c27c918b1822061c0c4947f073e0e2c2378fc498230e7c5d4942b0c8a13e456c859f0b4a2264a2382e5182205cc8924c1198224c0e3309483288250e42e5918309fa2aac3b693b69823194c316930309c21c4c3b68c1115724c5e27091831521304631682d726262e6c5178c11179d4c4e32984e10fa61d1c389876d12ee460c62e53038c5a3bb454192839886194c3e9874712ee30da776c4db18352b667768ad922e7061ca238ba90b4a45ca56ccba90b4a3bb4a0d88990c5a511c61d8ad9233705cc8cd5243803e00c4569519ba88e45ce172919a9ddb2264a238ba92856191461d85a51dd944961728335221a1b84018830d02922b4a776c2d715622e545148bcb18230b0c24e906c95b3478c27087130eda3284270918318c522666418ad9113218b45d48c7b18222f8e7768be298231944a4b8ba90b3e304438787d30fca1d1c8928d4b09f64ed463a5125989a2fdc63a83db270d3046a238bfb9822309a56ccc830ba6226456c8be385ca2e7256cc39f175222643168be318f6194ca17870f0fca167c984838b15b20ce486f8c7497c72ea444c8be317f65212879c4f90ba60e441cf918b292131de2f4900897f751fc23793d69133061c612818302e602543168ba9288e31dca4b83ff0e261f4c3b6874718f6309c5fd8c4d05ca18b432d846121c229b444c897717e6167c33e8df39be63bb633686469be7167c29d85611b224864628c1e30afd2fee5fd8be118a131de5d4839f18ee31ec316809511ae525454e8c83030e3094a1787d30e8e0b949eb897708e231d4a2e859f193b08942bf4c77830e52145f14c1189ca2fda5d4cba903a52ebe328865319452ea60c382e5221a11bca224af588de189253dc43507e5261e2718bdc83a7074c4c38b0494eb4004584498783a62ca4a3d81d3161a511c6f98af692cf2bd4593849f2001130e0918f7e83a751ec0e984c318d2511c1ff945112ce3274230862d130e514460487130eda29ec0b982e5066a090c5d48baf14e92ea623083db21ea4be498184fb17512ebe172833106ae0cd4370947f28a230243e98747182225dc6019489175d261ea2383ff28a230243e987470e261db45fc898707b643d40b98c7709f62eba64ecc090c5a1a548a787d321ae1c4c3b68c7d194629ec27e8c1382e62acc172833106721c7c30082f103fa28aa5d4cbaf1939259ea238c40898751ec0e984c3288e0ffca1989671826127ca19862d288e0ffc63186531751313e0f2944e9827511c60d496792ce31424bfc4a7263d259e3168c2515121f4c3a390d71896511c609862d05ca25dc62485a12736129c4bf8149189d130ea3d84c312ce37cea2383ff2836127ca124d7589f64d0a5d7d47f0b4215fc24986e11dd9259e172944707fe195431694970fa61d1c86b87130eda31ec230896707b643840b98335048636542fe860b221a007c3168695252e18fc8ac858502422ebc5ce496785ca18b45368bfb273643c4253858512ce05244bb8bf3189f1e6c24c85db09f64b8a4bbd1250bba14e46f944c39aea2f8ca2389930caa18b41ff82e512ee0f6c87987130eda313c256897d029245cc22f94451ae6443427d84c2a2e718b48a3d0f5220b13ec24c4c4f8c5a1954389876d07b644140b98c4f21c14416172862d066a090c9b485fd1b2943ce31693f292ef0b943168c3f0c6a13f43508339065e1b841888149200212b44bb4d75a88e2f725f1d447184d0ffe5f183fe8807118421e84030d8a0f6c3b394731ae91d4624e8403887a11fc20187510ed5313e2ff9368880b0f6c20184050a3609ac98984be95a3451c8ab4993932617442e48a8093272f6c2e58a6892f743cc4c941d3a88e074c4bd947b078e44149e38a3728de0b9432d870f0f862ec45688b06976328dca124baf8cea2ed2568d3c715a245cc8a58bb1160128de51b9467147d0f1ea238af683a751ec0e983c6932711843c1498797f2264c62790e118f9) (ReplayFast.packedGroup 6 0x13843e98747066a090c2de85db0e1e1f94198833903e650ec27c88d109fa1a8430085090b062c7a468c58318bd1c461628b1509c218a40c384ed05ca0cd43888243156640fc1ec917a8e230b145d7862921d22c5427086630e22061c19a824322e62c945cb88d1145545ce0c3910d003e0cc419c82c521d218a45d78b1509c21a543b484ed22e647746a58bb509f6048435085ff09094776a3a89f3030e0cc419a910d003e07cc370879909da4cf41ab8ce728ed45ce596820314fd4586385873aa1d3173c2e38ab29d2706246e7c2c51921314624f84e1284930ae0758440983f18842bd4b91840634c25c1c4fb24051cd63a5873496ef12b44bc47838f06190a58ac2c518812bf69c8847d27391e0e87491dc8d07090c2e042c5858a062463882c518f62ddc8b982c50f062a7427b8afd0d064fea57ec5c70ca618a4382874b162a35823c1ca9d0c52194c2e383ff0e0a1d2c6138afd0f062fda57ed37b15f91e0e329878296ef0b1454e82c509f245cc586820316ee4c4c6134b77840631342e386530c5213744694b1584064f82572c2e527f23a4a538d3ab185527ce018945a937f026499049b3a612320a162d39f05890cf6101833c92f7138457b48df840226ca458c4e109b6307a44fc4fb07bb373c38f433d937e2912162c18922e6478c1628a6f067a2f941ee8c5719262ffc44f8b15154618b43e9877505ca1d941218a1d03fa0b0c873489fa89218b458b43dd971a2e445bb8b83289218b4563433d83120b14537917323c618a445888df12f60cf4a2484db0c52478c3e987750cc61c44558946d05ca1d9412188d114510cf626d86290fa61dd43318711067a2b9453882e50eca27cc12188d0867b29cc31493f307ba13f426d86290fa61d1c6db8ae7113e4e9c19e8585182e25b24bdc2c5031229bc8b9897a91bf062416288b10c5229bc5cd8b7b28922e52468c203058609c2458d173152245cc6319173058a06245378beb09c618a48f187050e964dec582478387b64e323b2c4fd09b60cbc19a833902e61a842ff87828d07080c98942c5a2e6478c0c483fb24a20b146498b8f18ae2a9447188df191613f426d8b170c5a2e749f9876d07ba0cf44cc915f261e1d94617433d8c5a1c3c39d835f240645841b0833d067e12ac95742df89fa18ac38786830fca0b7a162c18909f249448b991e30c5225ec94184db058a457c45888d1187522c68af84db0c5222c4468c7d30eea460c0b9930e916318a457b931b15050b168b984f9031249444bd91e3250613f426d8629058a268c90184a1095630ec1c78bca858b45cc8f184f9031249444bd9283268e517c27e92b909b618a416288b11256128490148b188f2136c3148b9d0eda460c0b982e518a10b1627e84db0c520b144958a83071e480c2558a64858b13f426d862909f20fec317870f0e0a4fcc3f2874b01220f749da82c508ce3614096813507123584a0e820316390b16387873b12f222c41af833d067e480c8b0836109560b14468534789b618a45658b9514b64ca610188d2a50718a45488c63160a080c9418985287a3bb498dd3a7262f161460b52838c524c4c776928318354c4e9f38d8492f718a48f18c6b09b625ea987c2e5062e45d43708334a6071284091869522b21da498d468389fa136c38787d30fca1dd43a38683230616f419c93a8a59f1384941c12320ed4946a0a85cb0b8e2a92921c7970a9d1e263c4851e8a13080c2844f7f97222aa462c8f7f144546fe2ee8aaaa337080c9878272a2e7061c317846f05ca445e32d91172219454e18b9118a24b194c9e550f384064b3c13987110f3d3bb62708eeca1b3138426d8c14a0ff138426d8aec921707fc48549b1a2be26c27e2d2a123b91b7e36f87929eff136c4284e9f86be37ce6f582f298a3490c886444d803e00c409b4445888a11325fed2510b752a068af8a80927b457c49e4be3830e51aa5d8c0f5010d1dae1ed86c522a61dac0b9875927460cd25d6caff14764fb44e24a6f94de2ff24f1ca5503fe278a5d4c62926b929fe329862b11a744b46b046e382464e821e3c0570415074e32d86e28313074c0c483c683a7062458681891646074c0c381891752234ca1592b921e619142cf85a50bd22b5c24e8b2b260a4292469c1d314fe45cc4694a7fa88e352c5d4818728fe13b4318865b063211bc289862509ae0bb453f4b9d8ca64ee2570d15721b219fa56ac4ab17592b4e07e81d701b21162566c06b111d1d46313900083a7074c0c48b0c83a7074c1c8875092f72e6c5178ab910a34e5c33147518312511c3a88af6880710d41fa41d38806074a3b2c173230512de25b8e9e88070624a238ad30806167c0c49447161a2bdc5958b2305ae17a49828ad7093a420c5208acb0586272a201c189161a0624a238af70806478c0c48b0509c21184428849d08fe1d943ba897b23064ae40b990f292f75104a12485189c218ac0c48851146a2b6c56a90f30b9613f40b9897a8807100c0c48acd15c12b7e3ba84c0959b511c201818915ba100c0c48adf288e0ffc2018189159a12745d84acd83122b32201c189288e2c341fd840315da1d46315946c88070fec1ff8af707f628dc201875115a92b4e343942b161a2b9c51b83ff160a2b5c57b8403893a100a3a8c3db0c5611849f9875115b529fe1f98021026e2ed2534c43d093a)))) (q (q (ReplayFast.packedGroup 6 0x30544b98b9d0c6a13f40a4876d0d421d9419c869a8f33189c7ff862716362aa469881fd1445130e26d8c56896f06246e781d385ca074a202c2a5020a49e216fc4df17e9074e16f840503a60b140c48711096e30946258c7d1536173c233879909be2fd44c7863518fd12de26185c705be1c4420281d309ee18cca3a86290cb6119c488863511162a2441d89290c1a445c0b9893114da0e3c1ce8a63096e29e454c49318ca6137ca2649298b8e194c494488b8b8e130c29b8405122218d405b82df0ca61c440e982030f3243ac2c38593140a137c4f884670c6651d432d838f073a222c53c8bb89223074c4888a9e925324a4531838f14da361426f812122b124a62c98e5292230b7c26185370b8e194c388840503a6080c3cc89110b2643ac493d40f0a9524465ba838f178120662a088188987074c1628c8085bf10140e984c31536080c2e782df18fe18d4a09859514251fc62e3865312cd130e0e9840505be29fc48889270b8e14dc31a80b7280e130c50289fb136a2bf46ba87f0924f171c3298629153e29c4994491183a6101416f85c714fe24442e385370c6a02dca0389fb15fa4e6a488c629153e29c45c847118c6611a40c391168d9349ac2bd44c393f6129c4884405961a074e38881d309b6101449884ad093e130c36484fd0fe22a0449447f18c6a195431485cf124d1b2649984c38e2224c424f84ad080a074c26d85c70a6e130c31a84fd016e260c4d889f328ea196c3f889210c6613dc2338d85026a1b224c1c6350b8e1954314892784061a8434a87130672453c3b6833105e205cc30684c08987171c3888931095a10140e984db0caa27cca3a865b098618cc27b89831b0a119c8af81350fe21b2641386c9124d260e2e389678c524ca2498c40503a61c440c4893112ce49444c184fd0c6a136c8ab875b0c1202dc4dc498389b618a45354967926224ce20281d309b6195455a85cf0f3124c620281d30e2224cc498493d8eb6455a499c5c709b64e6a498c4c309ee171c20281d309b61c44a1f8d8491bf11843adc7c30f824a7c86b8d7b098110160e984db0e2218a446f84ad093e1d6c2e78405127a259a3adca3922be2462202c5370b8e1c4446f84ad0952074c26d86550c52260c8af8931173a0e3c3ad876d0d2a24cc3c084050a9d260e38888df126f127c57b48df83a6136c32a87110c52237c51f85cf1ffe2c9a46fc5c703a6136c32a87110c523ffc59548d38c6a39620e9c71113120d3c46984f722be24dc0e984ad1b0a248c4c181212809074e49b8989031249441a7871103a62a3c63382030c6a504c2ca8a0883a724dc0c488d30c6626249288467069e1c4429b834b1bc6237c0e986e1138a16142ca8581140d271639a854a926f234c4c4818924a2457c1a7871114762c0c49b84ad138929ae2e79000938b27140ff85950f05281e2c38a0694ab13844fc49898e2251d4314865b11a618cc27b915f08ce445c0c38a7523c6262431a8ab3151e295449185c7095a347c8ab84e30f861f043e68a6b2342435c3a1839d28760d7c5568a8c9567080c55984ad1b0a4f9c4c14ab38c6a173c32d8f250a662a56101915724861f0a4c4c8d308ce18cc88b818723c61c4453a865b1e4a14cc8af9439152a26241018799095a2dd41c78bb727d6164c9f14a7588ce18cc88b818722be51d4314865b14762b1458189370b9e12b45848a750c6a51948ab839d0f861f043e691a121ae1d0ca1d835f16022ab619c8df927fe097419748d38e22130c53f8aad11a618d42e78b07093e2acc60c4b078b9e18d43149001283e1384559c537016e27e2556c62914762bb483f85cf093e29d253fc9f3030e11bc6a584ed0662443426b85150a260d5400f8027006a0fcc99e8e4294f337e49ff945c91a72a3c53c85c709c24ec23ccc62904061dd61d686948e231c4426d8655058a2ca487486290d2a4ff41d6c781229e0eb2388c2df0c660b1487489f328ea18a432d87110ca2119c88b8187160e2a4c63288cd040635843ca874b21ae1d1c382943b2806317c1ce88268e230b7c31982c508ce445c0c38c6c8d371b84188434fa8ea0d3a261c2df0c4e0b1426191e311621c4434d85c70e0a1d2c6288a9526f62c22388c8b10c4e2a1c61f8afb27324e9a261c2df0c4e062462184e1093e130c55a940b17222c9a261c2df1886127c2708187066a090c31386530b8e40fc1ec8b831ad90b7e74982c519020b1416f8ab6869f061c19a8799221a1b840c3833503e60cc41a78d4b0a26072ca3b42df85be2c5427082c521d218a45d7850909861c4463287d30eea505c8c14711858a43a45d78b29040618a427088d2898713843148baf165a31b434a87690986071c4d54509830e4dfa16fcb1509c20b148748629175e1c442848abb15662a4c3e982df0eea176c2ee9183155a05cc1728335221a1b840f985828a130b9416290e90c522ebc58a84e10fa61dd433187250e1e1f94388850919462c9463284fd1826460a284c629058a2ebc8748b1509c21f4c3a387750e1e1f943888ca5287629fc2848bed15d2300c16f91830eca4e9c2ed81730dc216142be81f3221914261628b1521d21c446528629175e13843e987050e961dd4284817323064dec5834509858a2c543888ca521d22ebc19a910d0dc2142253fc4e10c525124468ca7f04062c1a284c5370c52) (q (ReplayFast.packedGroup 6 0x2cde59b8b4d09be2ce259bc4db09c62cda601c24313b52fee0d68a9903ad2fb604a809706692fa619d8ad497cb0cec5674bd197a230a42718bde97a313842728bf8978341449088ff2977f3cd48298f4304da3fd25c1c09917052ee62708a02972f19645cb4bb7975e415c7a7826b20092ebe5d7826704da3d1a5d7cf3704d23fda5d6c33b06452e9e35c807f042a1ad24e8c9d109ca274a16ac0c1019a0b525cec30917a60c6a5cbca8d15e926d60c289b484bf0a9c12f46b789721352281d1ad0a0609a435b4b9183ce0f1a5c2c0311a1d2e0e1bd8036965b189c8774941893e2502593c2b104c5085610a8f94964b16dc1264b1f806a00c432c917d2366036458ad38500fd2c261c083f08d3b1a741784b079dbe41b41189034960743d464b4b01829245d41858afd856a08a2570ca7b09252b7e19d835e95ab2b3c6f586f089a313b42684ac9a112428433d90a489a311dc0c284d114f6135a268c4ed09a2134c1f98185226128e651c8f8e958b2a343124ab3807a01ca246c4e309192ab60fe92409427284c753926d1fcd29c60fe86f0916322c45384a9b8376126254cc0c7018a0d6254ac2fb092d2a4e1de83cb1db52a361738a8c8fb301443ec4a81a2be0c6a2f9c0c7019217ca509ca8114252a3e86890af0cf6433a546c2e9006d256e15b822892af256c4ab84ad174d256e253849f12b52a2e31a8ae08a0318d4280405f80be3f22544c1af28a5258e5df896315aa30a2540c23704563ae253fcee120de08c481c4a79a432045e2398116947f13dc2358037025a123a51dca3f1476523a53ac0ab23f929b60a4830e94d7124c531c623061128fe5e88c45093a321251dc4a3093e2f0251ccfc302a63b9a509d02124da3b32504c055026d281e27993448fb704443ed49f3819203640eb49e385d20c220e2c1c5267d259e4b39021046a3b32268c4ed09a127167fe8728930f2fec2708986822f189408b8496936b11dc2694997829e126a4b3c233047a3ae23f8cae7087a2b5a3b2d11f25c51a869df93d883e723444b386a1156207cc35081890eca30ec25381c913451d963509251069e478c314818918761d9463184dd0cc64e5c514476595922e5c5c282030d0a191c26e8585225d1a8692881f30a6e1a843b28a41157218d405b89ba8ecb0d3c0c48765094e265c31a87f1039224fa3f8c20315fa1fc24cbcb2b132e31aa3b2c53718862bdc31a8711816e27fa350c34f03121a845418ab70c521a14323858514822a444dd84dd26bd1a8635081f324a214dc1a791e305ca18a40c487650e221374382874b1652080c2a747658c521a1432385850eca13749d3935d03fe272a3b2c76508fa501458246a18d4231024c7c20323dd0d3e1728187066a44344c78259069d26c61ec912287d3448c96d83e9224d265e26e87f09243248425184a71239248652f84af1241263e0e0818887f30fe417849898b0e2c724c1c5af214525a6136807083e707cc4b3c63303120b946c68467031a445a4aec31b0619253e29b85ba926710dc4df45898b123262488c5930b2a27b2468c1cf0311231626e84e517d107ce0f99251118a478c48888d112662c8c65093c918c5234655c863511a124ce3148933040634c426e8afd127b18d46354933960a24a626e94249223310c61d8a8315ee18d429b8a9491a3290454884dd26d1231641d8188911719443298c3e8f33306c26f8bdc8ed716544f341f385ca18a40c481f30f3220ec12e888b28a21dac63286c50ed229bc34a476b831207cc3cc883b04ba222c0c4883b14de23143b58c0c918b2344549488b83e61e64620483b8a16352a3ccc18909e6196c2ec934483e707cc3cc479d956e080c594479998822ebc87487990e2329fc63441f38312073c53f91e30e2207cc9288c630f3313749d941f383123d84106865b09e60c5c34286470b0a49449a2840f03e51d9631493a7175907ce0c484f30a6207340e0850f03e6063491a879d0f3e1d8c3a186c50f321d94548479993c62b144a781231f011d963bb8a0a83e751d4198910d066a0bf40f994768e230b5c1068a8316fa2bdc4ff820305864012350c1890d0a191c541858524a248d43cf874316fa1ddc4ff469b8e4a4d02261cadf0fa512de93f867e889f1a1434f434fa8ea06240c3910d039a009c06e83eb0a1a35b212ec25d09ba137c5ef425d983a13945f641d3889e111c06e418983a609740c48c70858b13dc247425d83a60b140c4825d191a130c25b84db09c231541a78c2c8987127c2568c2d22be265a25bc18903a609741628c8d0c4e323c9289000869f0b94388425d85ca1a840e98189069e130c0c4869b0d4249441a79475096e074c32d8de322be3c940f9876512ba0e141cb825c8ecb194c3b287990c6a13f495247998c4e2c6c5548a230cc6347c0fe93ae8ecb189c8008c588d371a840e981890d360d3c86c46a185ca12dc0e981890cb651d4350866109b61d94319871108ce457c5f28c59118a26041ce8635095a455c3e187c12342435ca1d8a7918a51d960e9818914fe4362350c4b703a6062434d871122be1a842e58aa91516249431a84fd095a4a92350c6270ca61a84256895d130226741c7944912d11a863138fff0c4e3dfa34dc4b703a6062453f869b0b9629f45548a8b093e118431a84fd12791a6e31386530f32127c2568a7d1866) (ReplayFast.packedGroup 6 0x9b476348cfa372233a6b7c5d31add35367b18e530f3e18048de4c6f851a0a3c9348e2e98971984618c59525c50b7e63782df189512de19d84b715bd2c2e19d90cf15bd2a5e670899d1ca921e621b8878947b29643c7499d877e38d24c4c989162d262e3cb92d70c1615320dcc1b908a12606081813e92e710741da41b9829206e24a9c9c7161607fc51e495180ae254c1d44947a80e4f9454b475b8c160bc223dc6310c5e16a2228c615092d06e60dc82ef81ea23a20dcc62f05de0564663831b06da06e422884a7095a18c431981cf184227ec5778201128d11460ac81550c6218bc319847b24aa280457c8c3104021d6c0e5845106da23a44a3ccb9041a015c108803503ca486c1d548e9809a47523adc62f0636353497c8cc688f718bc0e7831b1c22331c0e686ec88a3384466381cb0dd90bbe177862f134d0bbe49f863312f2128c4b0849f132226a44748451204a0a440dc93b7094611ec3ad82ef0c6a13ec31781cf0a520c6c72987651c12380c20e924307691d6e0dc86310c2e18cc4b9847b08fa127c4c5899d0e524edc27d850b254e26043ad89470676073c4a853b78c2a124a9d8c56f22b94e862e793a0a04b40940e68c228c1f14544cb42ef8a6a18dc31f860f0f860bbc3cb854c984719cc3358c2301b94eae0ed9399852a086a979c40b0755341e072915d0802341a892c5c72249495631784a102462c3a812c61525e5308e287925492eb308c2568974931b127c253898c9633127c253899093371854249843107ad23a6090867328ad114630a902483734ea40dc88e9094e245430a849700ca048433994570b0a18c4317845126bd23a60dc862f14591146309861508a2124a0dcd3a90c6218bc0dc859511ce377409189a691cf185408541b9a75218c431781b9094632420dcd3a90b0a18c4309862f0c2a06e458c88e711d2048c4cd8493276611462bd857f08720adc0e241b9a752127c3188bc50c2a124c24b81b90b0a18c430993ab08a210c49d89399276718c4317935e88a3114463853b180ca0484339945701b94eae1eb93650dd54ea63188633275230bc31786330b2a31029d4c63313fd4e9e10089c4998b18cc66253a3870213249c153a18406249a9cfc25706694e66a16857a921f007c487539180aa3612971c201124d40a62ea85609ae735cc01b4f4f88723d3a584c46f16113fbe3188197082a175489d4ed79fde3b5c7594fef9fde08c411690069fdf3fbc11b90289faf06740d08fd6946313f497149ad949a28c410089aca71b2c541bd807ea6f701546c65373862e3d1a932c43924c944f613680e322793dfe04b82b31efd0876150821c9e9b10ac7a650c981c201d285ac2b304c5412632984db0989411e07e8530a07b40f482390b30ada432281ed0b5207a159482450b58ad2159c85a535f8b0e4d7c51649bd9442273410189bca6d307f40ff8b188b0f4da450f8587144d4da62c78595190d4d7e648858b19314d762cb8c90a6a345dc114534780760272686d1291a194d060838178a67f04ec99ec2ff00fd4cbe21a84cd07e94ca68948560a6430de421183b0a63700ec0395311885e512a97dc01d25f54c3e047808d1e514c262ab9234a5f700cc1d352f981ea06ac0eb52af8a76167c2b052a581ee44fa949c1ab28a54a0e07a81d68f6b003c00a87b4a4f30ab499d91088bc7172c2f1526d89ae134c92bc37b14f5490e9e285e2924f490c2fe8926a487504431f417580ae05d4109523580ae084a910c5410afd0e0e30f84d309ae0e0c53d5211886a0fc2901c473092d449e8938492a3df015c5c151eb8d0a191a8eec56d0ace42428e7ca29239b17244fa51bb87be124a8d9c1a9012a03f48f54197832e19da8d6c05b2621203604b8093050e20328b9c097055e03728aec42306f20eba896c36b0ced447e0d28142a19f433c39d482989d220a2877c0e700e943ae2709374a1d3138c3874be389da2f8a868c1870661433e68b832385c60c8a850d12d0dcd4226270849f254941fe310830ca0df3ae42b68edaa0af0c443118496a0a713c48e642cf85320b3a4a7c5c7129d34fe27b8d3e9f37038c7cd468d89ce1a324dac4ed136931b62ea8c6c9673194459c503f8c5a4d4258fc65b163d40063429152868f0a941a3460f8c52183a209c0f308253ffe02e92fa9fef08b49494ff5a44208727e4c08d23753f0e95b928c9f7f18a49e64f9585a60b4406e4f8f89be1a527c6d14514113e0602a83a49eff03f49374f4f855a3ee26f9cdf315bd3d1e0a481709e6f327c2e48c0c9e6b3e3476f81531f7d3a4e147828d05a2098a72cc0a524ad390e0a692f09b9f053424b4d7b829a0c326b9ca8d0f0935b60a48d731ac3188c1854d1f85c60cec34e4023812a025c06580cd1952008a087d459006e04a40c18473021d004607180109a1f158429e83a4911b03348e747f78fee12a425687f28fef1fdc257888c98a713b46294ca388c2121264bc1bb06b111b6234846d22f932360d68d5e98fb13dca2b813128bd31b629f82070ac1319e089819898cb4cbc1314c5fa52201fa62cc0c7249131560d4917c98a74604268803698a300dc0c19462985b0b948ba4c258a7a1f3a60cc129021d1de63bc92f8982b082c0f1917498270cec8ae86f0969b0924138468d8a163512281c6b90a061a3256ac1fd15a92ce632b865316d5))) (q (ReplayFast.packedGroup 6 0x3c1401f807524d23c04498911e88cb023c14f842b00c205042324a9b80c2050498592b325c5243614f8b248f4f158c3d38f0705520b7416c89e50baa16a418a8f0c8f4f158c2b68f1d0872442236acd631e191abe8a48f0688130f2478b414181d2443a007cf111536050478a841d001e3c1c7df81a9035a39a47818f0f01d21e9a0cdc5691e2105069df8141035a3c3a0a0ca9b2746066c0a0800f1e0e035c36a91a9081208c48b38f0a8813003c783819b01ae4bbc66b870101ce3c147848f0b04ea33321a3c1f104c50cde203845683db039c887400f99d23efc7808e692746003a036c3c31e21003e0d68f0f035e3c640d48f03001e4ee478e86f9085a0a9436a86af0812039c1a3400f835a3c3c0d48f03001e036406b80d1019607b40f58f09066e0c7c0e2890c801f3efc73493a30336035c734800f2202452478293251e1208dc8c88f1d011e0a7c7858f0100da32d478a924301d206a47078e04801f2a6c8858f1b0aee3c74788842b001e39a2036ce691e1a08dc1b68f0a801f3c4478e85630336050436b92b3076a0edc036800f0026381415292fea21739a406280d7047a3c348858f0aa77f43fc73453b99e2e4ee40d78f18a7733c4421493b91537053c78041b7836e2a6a992cf0504764c9478d53b98336035c11485630aee3c4478d814107821b5c95983b4a74706ac71d4347868e3c2a992c0d901ae4c462bb85ec8d5f041c046819b0d5d4bce24092f325ff1c9c78752f3852e0a947858f1d01fe10cc9be52e38ac64c9296bc1a3053949a68a091911e0949561bc83b085970a4c13382caa487107478852358e4e3c1a8efc74d226605028ecc06301ee037214ec08f053a48a28c8c22d1e1a0c047834dff8fa237fa41fc22b03b60a5421b8f130f6620fc8ae518f9e1608dc075829922920b2c1338f08a31703d47158e690f6608dc01f90f6a2e30d8c786483f907e1d3a8b3d1a722570db4786510f9f7e39a287bc0e900e93efe026911d1e191ece1dd8f168e631c5c78380eb0f66488c398842b00c2337c2b1914922023c2415a910f1e1e068c676cf0119d30c047864cdf877e30ae21583b48f4b10d49d1472785fa3c3207cc233045608c478d8f051cd21c5c07c8f148e2f178c73483fd1e19178e07582a304620efc7a6459d880e4c422cdc2ff1e1913fe7808e3b23610cfe78783071e010b3e38b833f09fe0b3a19fc33f09ff08f411c8e691e1a0ff4782433f8e2e15941de829901d610740308ce919da0b2c3d283b10e9e488c39387310ec2166c2ce8cdf0bce178c615844309c63efc3e987e50e8e36dc914833f09fe45c23d2c29901d61c5c1658565077a1074030800f076a1d3c91187270e621d84914859d0bce178c6158443067e13fc27187a48e2f15941de841d0e2e415691183b4a02339a47ffc3c31e2d2d4e18e869092e32b3c6f5943092c7194c5a9495792c6255ca4584af095225c2791c23d046e406a55dcabb153e127c5434f1f9e3e09ac1338f229e3f3c7c1348faa9de32a341854b538caa195c5a94ed7817a2fbe5f78e0c9d8f18c40b04ea1811e462a704c0570755380e07091669a570144318863306f64bca5fec0e90792110c97f807297df06e46924a7f837234aa220c9a5088127968a491410519270618d830a92cf38147ff893180260eba47dc8fb202240e41168ee091f723ec11a822f1d4d23ee7f3823b1d7123964b38a7e91b708bc11a8eb49187145c35b80dc91833b5c4618ec711823b5c4618ec71d49233e4e089af13c9230e76b8239047608bc75b48c184663a8245bc04d0105227607b808691370ea401a923490fb007c01a83a8908b11843b7c5c91261120677891df1136120406680c10132024c04b889d0ede23ec42283db114a38247a2885b10fa09b482a81c705b521f644e84810ede226c452887d09be464432a8ef10c4e44aa452c1c903111dbe45283910edd227644e80cd01820b74701489d838e12023b7c8910ede3bc244dc099012a232c276917a90d7195c329887690830cec467480590d6092444e44819de22104240839111221dbe2cc88248903210477888e50b262244240838f116d1206778885b100a2ff446584dd094e118409184810ede1c9494688c09083216c42084f311360484a2b489b97fa226c45288cb09be195447285cd22b20b8c460ce6b10f9226e5fe88cb114a201426f88fb1de217245f784a7095e22dc1ca88909083210487b88e49083032c06081d71082216c5fe889b0132024c04b85d505160dcc1f78cc510fa201446588db231e22da44dc0cb0182075c04a937e908321045fe88971de2216c46d880500360254256875117de04840918bb509ee230244bc8c31136136c44b48c389be138c461518f85c62262420d1d9108229ca87bd18f1de12ff62769180897f0f6c2e48bfd097d3bc677889028d6f196406780cb0132025435b4ef1a1ee3bc42c2945f0c8e192c337816b28ad46f604980970cda0a328c5c29d1c0943de2c291eb120522ee27284df117540962eb90f69be70b8c6f94fe584220a1a778c58524293b1e11a823d04763f92751c4f91ce3174c1c8918a90e321c412488c69cdf15a47784e6b812e02545294e038126025c2ea828a977f380c5df8e6b04ce39c25dfc26904d63a92467c093012e2efa45dc8cf1175382642288fb049221f2701ce6f1d46) (q (ReplayFast.packedGroup 6 0x3e478382950462086437d91d70d462a6c0038cc081f33efc734806903da050414882b71e3a0abc78480f91e2a3c44210808f12863c3207cc14100d23efc73480f9041e08f41e78f1a841f0a4415b8f1d055e3c2415a8f0f041e0ee406d81ed1f7e39a411182510d4601e42f08f0c84a3023c0f68fbf1cd2016c00786ff0e8a1d4c3be85e5034e067c1a18f191e0614a428b82510bd612d400a83e71e25088e15b8ccd1e39066e01f823700ea1aa438c82ca81f305041578f09056e3c7403481ed1f7e39a407c8f1b047a066c7828715041f16dc937419b81f23c6c033913503c647bc0348fbf1cd208f40a082af1e120adc78e8f130b6e3c441e289ea81f33c447df8e690336050415b8f1d00d203e4786419b82820adc15780db00d2088c1d88f1d1e120af42db819b1c023c1414382671371066e7df8e69046e3804782414180ce01a40f68fbf1cd2016c007819b1e2a47d478980911e2205042118379047a08dc0368f051e1a3c7488082fd06020a642b18f0f1e02068c34c414183363c54033800f041e3c64218917301ba3c24240806d0281083e7df8e691ffe108c048819b1e2a019c03481ed1f7e39a4107806d1e3a0a6419f9225235a158c01f91011e09083e0348fbf1cd2003c24080dd08663c742b282990b361ec20cdc06700d23efc734800f03363c6c240823d0796037478882cf1e3a10e421b8f191e260cfc676910b22ba000c95986ab0545066e0348fbf1cd2003c6778ceb1e2210740cd85630aee15d478e82990832083c11b8f051e1a1cc417e83010bce3c3c17c8f010cf618940d18f1902123c4c21a84c9137d083e0f68fbf1cd20a8c01c8007007e1e44782874f0aba078c38c92e1041d10667df8e690d46472c66f419b9e2201a415e8fbf1cd2003c8808f05007e08dc15186a90e32463c1149043249501a60348f0a82833c742db881e80d301a478d84650282066c1e784572486103c20c419b89fe01a478d814108ca066c1d8cf13079e0cda0cdcf1100d205040368f1d0856066c1bc854107621d2491882dd05ae0a9c1328f0903c224322a0cfbf202113fe89f8f0682833c4478a841d1f7e39a41df814108ca066c02d912b09fe3c2416e8f0d05563c3c5929055053913fe00792771c5d119606d9166883333bc675836f1e190a8e1df90f685434ec403a419b83363c1c2b18f110ada17a478e4205845a076c01f90f7040a1bbc354419b8ac60aa48a0914903363c5465a82d9051a17548b68d628337158c0348f1b22923c242f48f1d1e223efc73484650f4e3c62034cfbf1cd2120403485630a82066c7838a4f228224c4782803f1e2215941e28f1d00ea10dc35192031e25066e0cd80699e1a0a8c03480d3256101a67df8e6900ce3c1c11a806500d23c3c15084fe854712047df8e69226a33bc67582a3046a08ec7838f051e1a078c17c8dfe85471b542c282a30b020a8c36a8f1d09021614007937d08323c4460f87171e2a10bc21892f31e263c647df8e6906f246443a692bf01220f14154833f244a01a418391df234d1c5e240913519de33ac0a087171e0a33de0f18dfe854712041518f07149e450478289310e2e3c42498cfbf1cd233a403447179f7e39a41e2803f083233da151c6d51e3a12047df8e69001e0a8c38b80dd1d2e3c44215883e8e2f0a8c7df8e6901b6106438b8f11107f0f1434b47179f7e39a47fa89308a833efc734823504763c1c8a08f04879b15042bd40059e223c1c0028f05107e3c742f183cd1cd1001614a81410e2e3c7421b8f130f663efc734915d0e9e4acc8d486ab0009410e78e84371e2610e478c87b306f202440308141083207ac784829323920cfe0d281a7067d293e00780fb26f9259e01f80df00ea08dc357c0fb1e1513fe78081a309fd03e62158f17053207b41e186af1e12023c4a18f0701f23d324a1cf1707860bf478783011e0238ec0d189668d5f0a640f686af229203e478346af87863d34357406d9e363c349348f0b0866003c7df80fd1cd201b41188f07056e15dc925406d9e2e07b421992c100da3c2435189431e0e0adc988406d9f7e39a407e843319de33ac036807900ea38ec01c803f1e0a0bec1e7855d2086293a960cfbf1cd203f4219800f012e0acc7bf821f00d63c4471d80790ade4574937c59d1e2549a678d843319de33ac07f82ad079e115c9218f0d01fe32d41b785d705b1490e22b84f108b5477e787835b258101a671d8f0100d23a5c78883c5016202bc8ef8931076a019c2b48f069d2f39a40f68f0b055a0aa41538f1d1e0e3c242b382351f421bec9598f11078a3a5a498c00f01be050478a848103da3c2c4988f1d01ba3c44217919106f23c4a901d1cb22b946461e28df6a2e303fc49847b58ada03e4006c00d0f6a0eda89ac14d2405447e1968f08800b001403a510f84622a6c002c0050431442e0a1913522b9383e2bc86248b3706940d38f010b363c3a5fec51b083e2ff26b1c5a926be3c6a66bc2e727ee4ffa666c42b1e212d462048072964b3c3c0d38f1901f63c3c0d18f01033e3c0c08a800f02ca0db417d81d7065e142c8be4a9b846243ba1e6cf0703b63c441e686fb256610ac2b683b521fe1ecc78a4931855a49ba2f0c3011c75119623281a71e1e45c45a84465877e05042158061053e023c2f0877d261644cc35192b3153611942b68f072282) (ReplayFast.packedGroup 6 0x381624b8d61056a397a212c0cd151a381205fc08d0976109405f4e05a3b63bc26ffc0e1235d35561af873b0e7a1c7494b8d549ad749c47c84d678a1648aa675cceb1b19358e86b90de8d5318843544af585c6080457a4d4f988613846414d3185d24862697cc8109423102681c67d0d51051e0a392f099ff32842e38c9299df26642e389a282573614943812a99db0cec4694ceb831a1a32099c6170c3a188c1a3412b825604cc01b45738c7215ca5a6c5cb169933a62ca93a689a300c426841f38a8e07ca008c19f0021337e11890ec87c3108c1f04503a3a2140a666c093271133060f493089967038498d4c298076432260fc16325f1006e017801a982b1a148294be389d2353a5e1c08b261d2e9e0d8919c96a318642bf85e8964b45fc80b80950066391458a44c58caa131257ac5c71f892a6e3168d3094eb18ac9b644d1803a1342534c5cf21e5293e2e78eca9497173c8cd4a1b89c229a24f5c0e71a05008e32d8ba68037006c01149bf8cb22bd210ac65b0429263626e918292eb0b9c9ff45058a0a1152029c05322d1259e13493468427014c01b8e23071a084a19bc42f066d250e1b4867692630acc694490d826a04b440c490595be1ff42c948db89f635aa41fc5e70c91207e0c487ed8bae4f023dac1e521691ece1728be28f63452419747a99d024ef43bb47a78a76484c3d4857a8f2312849664789844a07d23a9c5d719891d3e31390f08e8b175c92347318c624b12393c1730d191c662d1864a8e2f167c90a4715a08e115c29846ff9932177464f46fb845644f237bc16f010d15ce29c85dd0ae51bbe0fe81ff162d1b562a182628a83150478f8f208d5f03ec0eb46a986160c3415a93508d3314d437346978c56359a2f3c4671b0a01541d3837f06f6125c17f82fb00fe3c922f2c2e51afd178e31392aa8bc305248c28251151a30522dcc2010a9718b438286630e961c942a5459b8b9e080c3cb871d0a971d6c2a54593895a35922c4c62d259d16067fe8d648a9b1384316930287f30b8c1fc43a980aa4d241d4454181363c7c7d4826d1f691496018803517b235bc1d444ff8d12491a058c7490d4a0ebc0588072899310bc1f844c180a64ab2232c6950c061522215c50f0931106627e87888813136c27e91110981001600284090b26286a204c58919210b3e10082cf05ed0f9e24f8d2e8767012c04243b184020b8c8b743438c5a435219fc33f209e40741168efe867f236c762823b1fe10b3e8f2854c8597190c0ad86dd0f950946029804b02e1088e04c8067056e4e0210ec98d12e9086e04c84351f11002e0058f511e72099c7a4420f8cda0dd20f6c2e51c0d050679a81411ee60564747414182ae055473d40f985320b2205dc5b505e102ce06180fd23de105a03cc5d7031101b6a3e9337185101a632d8cc480bf175c53a40158c420c22007c41f034e1df2006c40b2831002e005905904d6401a005c26d04d23fe2002cbc31cc62f32001c00501f63c2c00182971e1e0a5491a400380063c44002841d1c55000e0058f070e4e000a005c00d1f7e39a471d800b000a037c00a8f0b001e0d6c2dc800b00d9003e0058003001a3c0400280c7001e01a402f819d1e0601b435191d706b21c0488f406d800a38ac06f8fbf1cd2102403c405f802a3c2c0068f011f7e017c7344069801a3c0400280df1f7e39a405991b0801700147df8e6904621aba001cf0f00063c1c0369135011e3c240f580911e26001406191ef1e0a002c0068f01002a3c2c03486a323da4962034c069000901b60068f0103463efc734805b000a037c3be86a30186030489a8cef19d600547858f0d05f233dc7828069a3163c4200ac0fb0009000e0068f011e1e068c00280df1f7e39a402d801525de149411a82311e0a3c6c78580ff1e2a01a43be8e050d46000c5a84069811e32cc78440159f7e39a471d800d800a03ec7888f0b19d23c1c14a8fbf1cd208c400686a32396475c2a0806900da086c00a83b280d3003435191cb0a823c2c6748f07052a3efc734823123ae3c5420e83af002a0862006cfbf1cd23c2c6748f07000a030c060913519de33ac0348f1909223c5c1e189671e0a00348948dfe80d30a547df8e69046200142148e2b0f660a8c887800719821bea002c0051e21003617d8f0c800b001405d800c800b03e478380051e2a01b403482951f7e39a411881ed1ffe1a5a036c56d00d900360a08065001a108c1078f12801b001478a806901f23c1c14a8fbf1cd208c40f6800d0f6a01b62b4806d1e39083e0028f151f7e39a400791f51ffe001478a806901f23c1c14a8fbf1cd208c40f68f4d1e3a01b415985691e123e8437d91d725661a8c1d98007153505060028f1500d203e478382951f7e39a411881ed1e0205042b1820f1e3a01b42c28481078a20fc2148f19043a3c3c50792f122410876118821d0dee475c89986a324b2000c54d420f80d203e4783829503da083a0a0c06901f23c1c14a81ed02823c74107c42b0f6905060028f1500d203e478382951f7e39a411881ed00da15a41e287b11e2633fc7848fa123ae1a8c71d8078800b01a407c8f07052a3efc734823103da003c2f18005077e107478e86970ac605047848097056603740328f0104461fb4107422383463c3c0d28a4b1e31083e02d8904828303e478381e1083a3efc73483bf00d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0680b8019004e33d4963414385ca0d2c18840d38caa178a061c06700c63dec73a82311ef901ae7c18e79045a3df2014c0c300522084031806b1d5e238493b8ed480d701ac410823124ee202a035c0291042034c0338fed234e238481340299ee6208406980c3234e00a44058231046e3e9a014c0d31042030c8d3806700ca018c0148e8d00b33a2c1158e888053034c41080c31142469c0c9818d111e3dcc443806700c601640148eb71d763a6c7368fa7058e0b04046819d04961ab43be841d11fe14a47f5402981a6208406188a1234e06340318acd04563a74083819d00c63b3c410806b0286442c3678eab23a605e425a8028959b034c41080c31142469c0c6888f110e018c7548ea51d320b1c160808d033a041c9038429083a3ac42948eac91433dcc41080d300ca018c9448acd234e22841159294959b05640ab822d1edd22860328063251d030e0138acd0032084406188a11d42169418d488f91420344961480b9ee62084033880b02ae401411690269017019c0328fab045a3eba2a0cbbf176e055c2a040c39042034c061806700c60b74460880b1d4201ac44780630186228406a831b07ae47ac7934f73914220027b2c5a523d53c1619c90d09d8310741d74e3b896a0fc247fc06700c63b042148eba91ef175466248ef8c62175488348a191422082470c06700c608dc1158ebe9143009c00c8ea111420844470831701a6030c033806305ba38ea450cea1062e23fc47088ef159a208478287cb0ee601941ca83911166228427281c911ae127c882851e91c32b3447085a124cd238675083171042215c47b88e1186223fa7afc6551f1d3cd605585d7051d3cbe2ea8a069e4f0e4422c40af815e01ca78fc5cd0a6a4282750c06700ca39ce72f84969caf019c0328e379cbe126a707c2371d7d256602a89589b7b2ccc21e8b4094eb29d417986070c1a36f25dac11d1769371e33090ca9b1318cc3ed848b00a5254e29f81e30ac1253e6e3894e928f251c4a94d73812a43ea488cd7312222f142cc8a1e9ae72f349ae8a2c9ab732049938c2680bb078c025805d01060304763806312e601740a483b299ef022c0488f2e94f307b4197917c934b2ae41618b9a92e7125c978861b0c461d5a3b5c2c3156d106e20d8401087e269405047578f9e35ca383c6590c4a1b5e23b8475006d058624f89fe80bb058402591d5018e44040f1870707a6012c0b091d5018e440402e806303c6120436b87571d8e045c67b4757a3aa031c30c92610af51c1e29d82108daf0ba47ba416187a60174240804b1d8e078c031816104522bf460b80db26be4e343ab41618096078c03183d300ba120436b870702c248642bc8ec722f2045a383c1e30f36084236bc3d300ba12040f1804b00c608440a292188a0b2e3c3b58b9880bb43fc02e85051fa643fc180909c8a0b012c0f1821112e6078c4ad857900963b1c0318505012e362453c450583c625cc4ad85630dae1c1c1dc816900ba141420e8d5b0126383c7bb8fcd1f763edc793925501d601041348e730e91383e02580c1029247526adc38712e6078c4ad85790e0e01740258ec700c648646ad8307023201fc5624d5ba432256c2bc8d5b022d25ce0258ec703c6018c7b9822915fa033406d938d04221d5e2ab8a788e0f1d5c1bd81e300963dcc11480db04220e441f946d780960aa440a836d06ce1bac6b084968a0b3f2c1809090827f1084221405d82d243fc1dc804b1d8e078c031805d1f3e433485d8e5702aa260410886d7070e0e44959915d218a02645c18d311c1e1e6c7af822880bb0ee40f1804b00c61414383914904522bf44ad80cd018e036c8ea815104220e1c1c8921907e6040402e90c320f24184854842101d6068c750405d827e107402e86d723ce4acc8ae906320f642ac07592d68a0b0ee42b185051c6e1b5c95989729c6f3dcc2bc816900963b1c0f180630f6e39940a88211130234ec7d08f788a0b3dcc2bc82270ac605a41dc804b1d8e078c0318e37217e3e5c07a83fd02aa08441c383911e3e3e847f08f35033a1be436b92b32166106c2824f35813210dc1f88d311e69141608190bf02aa018c8598505218210e493281af1a223e240728f648a0b05542824fa1870e025490c811d15893c7e1c8838702aa38dc09c80971e3e34c490c8ac521660c2c08e841b141e3f847eb90c10a0b12ec28d85049f1325cc83090a92166106c7504f75a43208427b9c79b02c13d46025821082c3012c0b04f17996a036c78b4f4d835e14c2126c04f042107860f0829b04993d2633d89069e73169432549b3936631ea79ac067006e08a423b867c9c1f10dc4ad83f508ee383a790c5a10f353c7e21b83f29da3025c76847c7811a1f1a19ec33d139e07fc1008a449e3b31142508c849e370b5c8354f1980ae058278bc0ff08b51bfe37f8ca49e2b0f8496c915c9e2713949b886e6836b06d421a917f00664e12788c20125a2162ca044e9782e63a5a787c63909fa1c7a786c62922493c2e8aa8d689d0b189c7424f098c0249ea783c0f501713c1631b858f0c7d3c0e2d092f49e030cec3fe4ef1987617245ee4ecba01e41b411590349d2f433c1af4e8f8a22265a73ece7d02ae3dd23fec35f0ffa1ca273dc5c915cd39a657b84a515ad398e5b485c91681047e310811e9c7716a44604e2b98da48621fcc20107f1) (q (ReplayFast.packedGroup 6 0x4cac62e4f758c6e326a7b9cbb70b1e30dc2708c74976f285427089fe946b434c4dd491d992a172c55547a7818e036c22c46e18dc227b42c78bc88dc316642c68a26878f019c1e383cd890216149098225110e1e9c97343c7878e019c2c2853b205208246368481079a1036233838d1b9e00da1e6c3c700ce161429d90290412175463686310c7612042068bb112ae0f3435f838b146910361e380670b0a14ec814820918da18c4240814912e50f1e20680670b0a484c11283c6881b019c29d84810b0a1584333840d071a3c941738f76881b3dd40338585176214ec2b085d31ee618ec4ab879b24261e9c9c9840d19c6089c37082d922762edc48e8a6693e327c44ff4f778a760e847274f7580ce16140a487a709313c1e02b8f069ab712a46ad4f7380ce16147b98f750b0a3dcc98c4f7587221164671879a9ee710cc3cd4f6f81fa1162747c4671d1d3d3e5c085ff0c6e452c61c4f27829a0c42783c20b12a6484a77cd497093e264a768c8b91e4915e6310857897230c4c76886211721224e1c5889297232e442b041719e0e05c22bcc30d0af20c2a768cb0112a645d22bcc95315f90f3631883a51b2248841e6857909253af62e483db27153ade69b8f929d630e1445e4eab8b9a43a23d8c2e50f613a8627386768f631ec45e94e9d9ac24d4274dc4e51841183e237860e93df137427289ee93e3138427289f09d33031406485168cd318cc3128669091d3a2e319865908d21892575caeb09c62c42736d391006d393e319846b158939161aa835701b92d46311830509352b46379828c8d9313dc30f890d091d0936144824d051515e62bc8497029e0c144df926a8b0f18cc2479391009204ec56245118c6a136c27e8ad08907187c2bf40678c764d7c2c385950c7612042c286c91222120c4ff93a908ce4dec89c8385029a22e401b8827103208945a880668907161c2ca86c90c7628bc31a8511122a129c2418ddc8d9318ec2c385951222285436489ff1bba127c24085851c9e391448a44838246455c8fc87c30c1a120a2c3c63b26be18ec48885871cae315c03e84811d1630bc9bd8e6d1d1b0e1411288bc9d17266426e897f162d3a260a689729cdb161491084810c66119c6c6937b121a2b142becb510af9395e28593928a23244403ec1490902161424b861f268615fc288850f044e0374405807d07ad38be09c815a9bd71bc46f584628b0f161c638490589fa352c62b45878c762c5c48885870d9230bc24f8905171e071c71789988d9312042c2863309ee119c6c2849709260e5c1c2890d029e233436449059cae26644828c929caf12042c28e4582924d0c978857f1c8a15ea727c4e1263d24164828d6516c21f2c3e687730e8636ec1af8c5706723e4a722c22708720712717c4e112fd2f5e27184e117ad297e3288653191d28d645c875688e311c4413491d8c6a28d448e8a5f0c822982715cbcb0a6e02dc4f64063894e018a70bc7431ab120a627d8173105136260f882609ae731540cc4d6f83e21fd26acd3d11e691e0e3c18b22848b09141444d57a2524b2200cc0191b11350e00c8ed09a6300646b94973803225ca383c0190e0d1d5e00c875680a70064029442580321092688c0191c5532f600c8d308bc300642f0490d80322432109c0190425086e00c821a8a4b0064292481980322062633c01923e9314e00c91ee98a300648b84c238032308a562c01915892efe00c8d56918700644614b9780324bb25c1c0191efd2b3600c9478951b00647ca4a3f803246ca507c019237523fe00c8f4e91c3006462948d780323142087c019021d071600c81c491a700645c148cd80322e5a45ec019147d074e00c81d291730064546444580321112459c01928b1228600c9462912700646b7488f80324d5a413c019104d221e00c921890ff0064913486d803238ba430c0191f71217600c8e1690af006472248538032344241bc0191a850f7e00c83de9043006450743e580320f9206ec01901b9202e00c90dc806f006401b446b803211aa404c74503e5201e2e38bca86bb0d7412182bd243520062eb8dca8fff0c644b047f58bae02ac14647ad8c6e178a36bca6728622b6a356c651179d164e2d6856089d313a41c142c7a2d6148a160c25709f202ac1be801918a200dc1968c668287006477c8d7104ae1b5a06ac04304d6077404e87ff0f590346018825718a9030e07d90da80cf08942be402981fe4df200cc019257200a418a8f60803300644104065a11e40d42b690a480c7048c7c340198032018c18980288033200442b82c7245e0194943801909b2235c45984a102464dd443f8d6b11990196014806700ca050a031c2c7003213b406a80d10a2e395a00cd2870031009e1158cbc804b3af4756822b1da500661638019005203540688e4f0a12145a00cc029038e0b1c46b8019004a1fd40318808804b006416388d70052019c03284ad004a22f443685930f861f2c38e87731fd2234c28f833909c60c3c449836d06e2009c4298f3505c650c441b4025858e235c00c802500c718d47f49088804b235c27084ad1fd2147c6ac812310c1006601481c700c60db41b888b9100e009400c8137004e217409180c280c700a4033806500c60c3c1b3836b1426009e00c80270582082a061c06700c6030c3568e77045639e2356c22d046e3e0a163c1cf0051) (ReplayFast.packedGroup 6 0x30ca78ecc43093e320a4cac4a7132926ae78e89aa9a5f34bc4d34e759cea24aa73bc5cf192139d62e78998950b17a480890a6903320642c14a2b8862115a4fbcfa31f323bea3c2c9f7145511c63c28471006d24b673a822b1ced24864908a85094a24b2823c5c7143d410e0fa8d430b05375e3498dd69d8b3b144c84fed9fda3ae2808d01117953b1621e896c8acf40d40ab8fb08acb15942b38569212515968178565207539be7378ebb0aca3b126ebd08f1bae3b7a7f6d02f077e40ca707ce0f25463abc11890049c1f409c7078fec9cdf159c737489b8aba226a80bcfe71e7609ac80f4c4f84ea313a4a7c94f25ed28365468286878b0f1450646938d263b741dd8eda8d270f0c3494a0d9dc242741df909093ef27dc1ed8a0ca0234c345e74fff887a30327fed093207615a48534ff995fa0c327fac6fd04811b7e36f815c9ab718ac382874b0a9218248a54be7a64e2f9a5f9c1491acd2f9e6ad8baa8f3319642768730879b0f343cc4a93977e3b42491ca9317ce136c5f9491f9246137c48f4ff186f6135a7f7c6370c6a31e27f5cf350fea0a9c1a34fe9830a00da364c6c927dd02ce31f87c3252e1e5c0594fe1812e3f5e049919e9fab18242424fd389da061c1c14fcd812e024c1464c479de21c3a610cc2121b213746234897a372225a7e5c5cb14813f1607480729f7f011c66d828e9f7716b46364abf957a138455f4fb98ca6189c9b149399f3e258249ac935093e24e27dbcacf15613ed629d8f249f5f3cd406187f49b3b0a349a7828e9467234c02f49af935e233c0ff8a3294b7172c52d4d518b9225b24cec0db1339050e9048142901313e4404413f81d604fa4b3c0e112cd149601685248917168490941138916044a67bc4ed1b39134601984d0972f023467b417d8cce0a3c0be828c941f13846a846fb852a1bea232c653232902ce3148464814f029c05945958cb62e5a1d8c5950761106626d841887cf13841f3499d819e283a292c01f0a490f2e1e5899c897f137c25f4fab81de3fba7d4c657242d2b36a308acc9f4f019c4b183ff1f8d3e9631287d109163e027d0c8971f8d356e31d8d5a9f3f128c25789789f33054c7ea4cbd8cb2460465e4f9796723f1a610d0d918412ed633a86670c4a1f6c5da4f9590da0cba7c7c243066928462708a109f1319b414443cd89ba0f327c3c8f91b6e238a7c1c1850d193de683a8b229eef42c461d4f7384ae07d27a7cbeb1e0f17246314e9b98f617245fb479b8f36484c15b925a926f24dc5864c398ade4c825f8c183006d2f5e5eb8e9b17e1268661c84a7134131fe329888b093e31fa63ccc39093e31e2624c74728752a4e26f84e3189129862ea8f35051e02a46874a5d94ba137c53048db91b6282a1e2ca931dba0f148464e3f9796172c5324cbd88de209a281c50327192e468a48f4e96ef27fc2c78c36963304641854a9b9cf62c8a545c037177e1f3a4b9cc950b923002470c9750ea30e347bb46e183fa2a0a320c631137e14fc470459989e648f22c3c2e5287515f64d185cb12550f1e58c8b77184d01f65738b2307b62c12033c3c700fa13bc0338631090216141ca846726f61b841cd853b071a2334562941900fe457c2c382fd0af9120e03f83ef0a050f362728bea80fb0f1c03386270906163c03e8c37163a326c32883cd0b8a174c2ea8c01155613940fe8a9b242e129c5b3899f039e1ec45c983390fa90f3631a858f163a1b840338585079a267c25381230c82018c5458c5d16ce187c2738187072249b21e6c6510dc2163c58e80670c4e16140a48d6718ba118426e839118020f342cc84fb21ea32522ccc4810b0a12542398d10879b2e445558b9303fa1744161921706862d9c19c87b080fb120c2cc806700fa1d442ea89730b32019c1e68bab12c22f3c53284a702464fc23a8c48300ce16643a88973879a2b5a3a8c0670b0a14ec241807d0b320f345d58961179e129c0918635151501f62418599078e019c313807d02922eac6b38bb308c21d442e98bcb228e2e7a3a8c1490c6212042c292f500ae3de4636897289070f1c033863b090627fc7b98915094e1d442f48ca70c3218c4852831b0d1213cc2aa867695174bf42b047518906272c4ff8f73122a048c25380670c621d4433381170bd2282465e475180ce120c370839907221d4431889bf139627fc7b989150246129c24085850ac217a4514941915160ce403f81170eae388c0f28e3f1f3132f66538fa493d30524978475189061b8403384810b030b9c65e448380ce1d442af84830ea2019c24085851e0e44d46884483878e18ec7b98483039e0c6a241cf73122a1d441d989e903ee019c29d863109060df49b385808907120402b88b90b0a04ec56284831eff08943ab4f798b0a3c1a7b9c1c9078d1d4603384810b0a4bd4333875107320e1c45c853b0c6212042c28757044a484a089c113141127a625384af13d11d463a889ed094627fa3a8c0670b0a4bd42e985c528d227d451789ff09ca4e6a1e3c751078e1b841ca80668ea30f1c3708067070e0e641c8863109021d447bc88cd1c862efa3a8c067078e1b841c88f7f1ee628a432991cd0ea13dfe7bf816182c228527bfc58f18ea127c61b4581939628bc2c089de951728bc6538a8a9efb22e48ba4f4f84520aa414447518ea23d3a7bcc58f192a300461b8c9b18ea))) (q (ReplayFast.packedGroup 6 0x190c3e18767130e2ce42bccf4f1f8d122631885990d1227da23fc21d018a39ac6f18257222108760e781891672071c033941b130e08721bec399070e0df2236d41b07df06247cb436f8c3e1864354425f87a61582127cf210f360e6467191d483db04b41b140c5818a18ec0f681cf04be448c56683a1071a093c0498277117a00c4236425f818a07b431d81cf00ce18c40c4825f17ce13dc0e387f71b0a0e841c6812d117222f45df87891f490d962338dcf06c70e841c68a9283db07b427b83630baa0a3c0c98d8486c713dc06281c7039e1fdc6c283a1071a04b445c8bbf15263a2ca0c8bb1004507b6062863b039e448a062c0c500ce18ec1b284f703da17541698acd116e0e841c683ef2832093c0498277117211b40a6836f06c63ed21b7c6310b5a193c1b7857888db43dc01b90290f1216b2127c5d505a622dc168828d049e16b463243ef871a0e8456686310cb213448dc846921ee2b120f6c1cf06ca0314980847f07ea07b4078913a83db4aec98081890c620db41f78ba708da07b45928d0287df453427b863106e606641f78d891bcd11fe8a6838d07420df645c864086c701fc1b1813a86cb019c0e7898708fe2ce47e3863b018a0d942ea8bd908fe3a4c05483a506fa18c468782d3116e073c03384891e8e1afc6fc898708a63bc454d897f1d8a24547799019045a426417c904a89132ce44c381211f8e3bc48398a9a88ff18ec0628365039e019c32d82e506964dfc2848173091219f422f89870c861f0c3b3929f08fe30ec5ee90e1183512262ea8bd9172216b4814836d00290d96a0d8067039e06244c38f96859b261c7e3424f8baa0a3404b853b0c620e841c6889711723a4c85e8e8b28320b340f8848912850316318824f0a7603142ea8289051e47c4054804712460e3445c8e8b28320d9409d8f2486cb0dc41b2807f11ed248e5ec83a506fa4d9c85e90b50b05031612780c5039e062403381c710d604f65d8813c90d7506c435413d87420e3429d863111723a2ca0c80230ea204f43c442c980ce43b44f889e0818b506c03381cf03122ce406281cb116e3f1c87689f0818b18c412781cf031218eca0d853b06b6019c1898bb10d7e248c1b883651f4e41542ac80c51df6406c8408f6d052e08dc1644923a27601446718cbf05f2160a44bc65b04ae393a435d1b910d63e823c4c2e70f11098680a8470827b098409e8cd6849f18ec12788970baa0a2414780a91245397685e902918da2c9c00a4923812e0e3445c8acd217a16b48148c6d21ee2c9c79342df85be2dd49728922912f397431d824f09ee16b444b866d0ac215e41d081c720ca04b408a895e912f18ec12785ad039e062459c941b09ee019c3138a790c861f0c38788971b11397631d824f039e062459c941b09ee019c31386430b5a1f0c38788971b120dc453c4d898cce0e341d085551da129e631885610c3219da4fbd41900fd093e31d824f0b5a2982127c63b049e16b403390a2849f073c0c480670c760c4c22985ad219a3b142d6824f17b2098433a8631228a3e342aa8bb113ee257c17f82fb029e26fc53c424f8b5a39743188d0f0ac236445d88f8d25e23624180824e9a1f16b40288d0ea24b0d2c59345798af215824a1c94306de0c22891c1c712ad3d1e1898f46a2430b944df4bd597aa0c2a4e3c5d11571270e4e383e713852b362ea84f70c62196c566511f89c61d3a888c399070e235a566ccc5237a0e341d088bd04ae0a244a18acca21f442c8e785e2a217285427189f4881b0e842065105946e2c147af8ae6a1f70f3c29850aba1562faa7a7cef10d8a3d3a87bc5d50a7e2efc0548e92a1eb172465050f387320e1c0875073a45a41cc31e50f18c0a3f1a07bc0f7051d43b68078edf046e41b24f0c74f1f8e195c4f04dff961a12a456b4a3d947a37fa874c04719b60a1a596c47f13262cb46214995893e265286ed14904420912867c625267a125a7cfc6430f861d9c8d0848720c23bc42de87a1187d268633b81c90d1524e649c8f9f094e2eaa3cdc5a10f360f5a3d6c9a10d421eb27d2c5ad0092193c7d250658aa6433c5df4ad9a2922b623d6c63720c90b561d0838d1e4a2a4c2a980cb05aa1eb2344c6891d41436e25186c4a0cb178c5c0858f1341409e11a9026849f3db477d8fa320ca413484080410462093a86cca9d09c22a0a3b5c76b1459087610e8fc6a19f032c3d6c09701820334067924b23aa1eb2823d04714511eb62408093219d08763d6821ca1a7025c04980c1019a46aa867c00b1182203265ac02d005e1512380c7a719690786380923303c1432e026911ca1931fbc75d822b1d9d1dae3b58b9884e309c48b08acea0930f6c8244941895a2502861d0c3143d25162538944a18b17345ee50c38b9a27d2860c9bb0ba227d285fc92b0ba225b2264c44b099142ee0e99122a167327c2e38c90a16316147cc47df8c521f7a262c3db098942be2e88c0ca1571b145ee50a998e217345fb4ec59d8a2582151c03f054542963d6874f134142865a084e51691424e5ac84e116913bb67768c4d09ba309a844c5cd0cc539de73b8ab6818b255c85740ad9ae602b4062917ca0f7310426e8c68a0eb06b49415063a0c213844d95061988641669838c3aa0ab196493950538b9a3032827c96d0b9a2662750c6591d413e66314935a98ff194463f4c33893e) (q (ReplayFast.packedGroup 6 0x14dc38843058e521f0c32882c918750b7e00a8bd7185e1ca43e5877318e20b6c24f851e85b713ec4828c708593139416442d593ea33a410092f7167d0b262e693d2828b2cac00a863b1bba051212fc7c3049f1e5c7b14145828a089e394821d8f861e5c7b18b22829710ec2884145802a2c5a09ec2010aa102d63e18797241d02b659182011449005631d80ad002a04f405a853b07420e342ea90d311723c0c8148fb51f7e2a0409d40b5828a005429d813d0baa3c0c056863117b2367402889230512029416e80b5044e160a0a2c015027a175478180ad139d030e061828c827b05141ca80ad00ce00540a2814b0c760c6ca0d821d284e08148f182d7027a025c04987f71b1a0484127825f178221c426f880484bf2974257891e849f1d3c7428864843b02b431d8015028a052c18d82d70a764fbc09e8bb121da41b404b8093175e2032102c6310cb246e423488e08297457c0a2c015028a052c127414580ce00540a58939028a18c429d83cd1762087410289be843b18c403380ad002a14ec0a5863b0636506c49c8145079a448416b82c8840b3354285837b07e62d449bc41d189ca128c31e414b83a2052ca0d806703920b543a78f1c83a3052ca0d8067114a2ce40e889e117cd0746313874f0d2a178c8a786011886128c36b89ec828b506c0a2414b80ce052c4f089868297506c1f7941b1cae478c7e341458c861f0c3b390f1165905064e38a76802b07441ca8014823f02a41464015843a175405688ef03a20504869811f002a0f1c89a8399070e22e44438bbf0295050610e8e6b015a05040e8411f843a02b431d811f0baa0744318839921a6097c102902918da051212fc0ad023e08742ea81d10732434c318863b04be14fc0a2c145177d097e0e88399070e02b410e85d521a622e4318825f0d7e1d5c0e8821d0baa02b44778399070e047c86988b9029707d412981490932325c5e9411f802a0874056863b0d161e641ff8e6b05ca0744033879b0062060c88883350672090c0a58205205214cc7cf8121023d052e056821d1cd607443cd803121e50516310861f17221aa40a28c1906221f840a5421d83a20e5410e42cd83fa3fea10ec0150312019c166898704390b561be83fe859b2ce4a0d82cc8187030c14741d1802a02b431d868b03a20b6c182863b002a074427b80670c620b543fb8d8507420e34096847e85ab18ec056801503a20b54033846d06de2cdc16f8b7306762dd21b7c067002a18ec05681d105aa1344435865906c50c168af81d085b713dc2ea85ad14f10b5616a818883a318ec00a80ad00ce1a2c0e8879907fe2f9c32187c30ece478c2bc41d1a836062459c8be70599005600a83950c7600548af80ad00ce074486983a108ce36346e7859285ab006c1d0838d1f7622f20e8c63b002a457c05680671d1e36349bd8e57071a506409681d122fa0dbc2c98097018203340678ca901020b6c22b913900fe0b5417d83050d26284c4094593871a18c423fc8b9177e3e921b7c63b00ce1e1a0e8c65b00362a4a00ac4f3015a18ec23f8015039247fc0e88387073222e42ea88ef06360c240db87c51abe0a220e8c015039211fc05684f323fe0506318865b0f36390c08b4015802a019ca0d8141167207444f090a483a3050459c941b00ce395c6ba8627079a1d3c2f185ff0c6e3014581893c828311fc1cc80ad00360b9431881410c3e2efc0c19116828313cc0e8865b0c62045c504895f02fe11fc1c38399015a006c2ca8e5723c60b94a0d80150c760c6c572833906aa0cb44059455060e050433685310a1e20da0a0c63b015a0c6c033825f0282126427d92a70f5a245a0e8c0ad0036052421587b103a239120a5cb270511005644b8593015a18ec23f84f3073207248ff820520522efc81485d50c620c6c1b788ef1cba00540a58640840b175413283b90a8e0f4c1e7831b201e3b7c84c8205206a23be86e8b90912f164c03389f08f3717541728399110e2efc86e8f728b2702b400d847f00ce18ec72b8593112d106e072841a8b27072432d83b9070e0e640e688ef0baa0994318854706364754851900f21323b7c2a982050b2a437481a447f8c76019c3cd89f708fe164c49c447f9cae11fc59c941b12724d0c27d87650d423dd42f149f78f36019c31d89f10baa395c27991450b2628246878d7293e32ce4a0d8fc713c3395c1e6479b8f3602b42ea89cf8cb60b943188cbf128702a4146828f04aa469a44bd1e328360f347e3479b90760b9432d80670c6232fca0c8051039224e4321879b0f86117c3b386250aa6155488390c71eda433420090aa8f37190c3e187670f351fbe5a084df16a91e6e1e68b2c8f0f16b418d90a28d5305341b7c31b06dd18f63138e190f862e9431e46898cae194c5a345938baa27a42c946418f8a0a22244c33b16cd08767f78ef9043911fe83084a32021087663f85e2818b1fbc8648ea8815b031410e853b0b420e647819029039e062433a8667070e0e5429d8631038e47fc56288b902262ed44af8cbd01590da61128310843b03141ca81c7039e0f1c10e847f0912073c1b487990696019c3204489843a11fc1a583390baa071c14782890de6090c8a481cf078e019c3218e0f0f86345c4ef89db16461e1c4e7447f843a175424481c7078e031410e85d500ce11fc244864106fb13b435b837c8c83) (ReplayFast.packedGroup 6 0x15cc2f28b328ae72f3c2b9873915bd15ce0f68961096e2f3c39b8a6d0c9650d410b8585179215cc5e5489989f62f3c3428bbd09fa4e4c5d947ff8ffe07b656b8bcf11322ccc5dd8bbd22da2dc40f6833906be1ce486b8ad90a762f2480890de83db2eec5de889916660b9425b8bcf112207b45d58123094228148688bb29a97352c5d94bbb896e3d8244cc4b71ec20b8c25b862f0d5a2ef45a28b710d0e2eec5d5812309c222648ac8bb30b8a41525ddcb4524162dc25a2cbcf05c60cec74f8123175613dc5dd44b7979e2b5c18a831716e2258425b8b33067635841718bab02463a7a25bc4b70a760c5c4b08ad7168a2b645de4b459ac612da4dcc1fd271d12de56b84b7062a2dc44f68a6503fa0c5c4b086fb0e761c7417b812102461efc5d544b78baa2f2456b862d179e18bc25b8bbd0d0a343c7508b331766196c5a28b9f060a2f2a25bc5d5179e2f2431c831516e20c5c4b08ad70c5a18bc4dc86451796404429c84b716660b9492384d915b24bc417f832f048611942e487ed173d2b661728bcf0c5e4fbc4df8bab1766048c2508a049373175418b8bb118da2f3c5e48639062a2dc44f6862f112217a480884b70d862ccc1728ad913720cfc29e8295029a0c4419c835f24fe437a65ec71d0ece32f26b1c59f23d5358627b8bcf22da2dc45ddcbbb1be5343e7b08d0f062a2dc2687cad71a1e13bc6c28bcf024237ca687cbcf15ae40044b08bab024637ca681cbcf0c6a2f1456b88071c55335e2ee85c707dd32fe0fb80b6997b0bcc30693c28b6b0b0c2da47518c62196c3a882e5197d2ebe6f790e48b6b07f45a685b514e12bbe5778b8e86d3188c1b449ab95220b0c50546fb975e27b22ffc5c9270d0a561048207006d08d62ff89aa846708d414a8eef04663aea14ac23d0462411211ad0791d9e08d4811422b8c4a44a408d8c528433018404884232451076e0ed822b0df60a5410c4c978b0a192a563c58523d5295e0ed86fb04564e62467c15115e11e263c488cf158e07f452b4c85892e12642378e98854f0a3414782a710292bc61e98bb094fb167c81449fd94fa27f45784783924e1e0a3cdc65b1cd61e6a60cc0930132105a602c0670c6a178a182c4df06092d163188b4497af18b483b4bc18656381a5dacbb51782246a2f8c9f30be649242f84bd382b23fdc0ab8f7097830b0c4954bb995060b0c5be4bb585862552138c2c304e12ebe3bb8a64974b036c99d4a39947239f40ac81551d21285e50b819897174af43574b7f84663b521f8d26307e12dce37980f7010d2d9e4f99318968b174c8714b2d80b6018476d4b258cde06640d492829633019c3d046c18cf61b02587c0f523a92c0e8a0828a95df287c1618aa4959b095c1be4a778bd21b0a52ec399070e10944434a5b85ce31b410385d50b3e23bca2a830d0612095c129814f06b1295658082e502924dcc02381710baa3672512d14915fa0cba50cc38b226a224e63680370412224a212c14d120a1094114446b874211aa400c4fd22ca3e42275c65909d62002502ca051b75285e0d486ae940b458c7c849fb963218924fbc48b044a168431893651d12221a4f8cc99194a31a46068305193d04e609c830a897f14e425f43dd8c720f724f0c65906c911a623486590c66015ca1449cf8b4a305a0f6c64909ee361433281ec938f296c5ca49b98ac2015c3ab461189f2184210ac2150d6926be315862d15ed26561c5839f117125ee3148eaa929332044a2c4e11881250650b84e11401102623084088b7b173c2de477980be0f643bc45898406162249ec93d13f61374502493d89b6295249cc97b161924d65c484e116f9248e1618a4092172c8c100890a923f07fc8f989ba83ff07fc10189ca92330b9c9c88eb0922f173c4dd490b9646080c4dc49098c5e3a74187435386a6053c18747b18f6224241008918920b0ba46bd48e1829e06bc6b0849a91bf498c1fb48a585160a3c0f29124912f0e5c7584871990a1384622486b8cae194c4a448138c52139478f439d87120e7445e480b961e138457c480596fe13845c547f789f63eb23e5cc811ffe2f322dec6510b791ec6101890a8b7b080c31485bc8f5b2ee450c479b85ca209a3c4c547135d1e1e9828b228e2313dc6c28135121a3a342bf46d7812e024c14542eb84ae0baa35ccb27217a0c22354c6230ead1a4e1af8b7c8c83060c19a463d94b230a22ffc995291916f634a92371f3116569a9917c842b085435c459388da014a1a2c34518a24c7402f4579926a129c2568aee8a234eb457b447f8b5e396a236c0352551115e4a0894516890ffe2e78a4087df374c6b187948167173431380b30bfa17ec8d242db85b62c5a1bec5430f110dbe32887d48643137446f43058ca63af205fc1a1017d029e27c80a68583025c160419b81ce066a16fc24906410b6e2e68ae685ab4e844dd4145a34216f209ec1fd154902de033813d016e051416a8c31145d0b562e68c0e827b02dc00a8c92816f051400a87290f861e5c0e780b71c360b6c09e911f05a90b6e70d8c71223e2ffa09ecb5919d2285205bc1cf028a005470d82df05b618d4328813d0a6e02dc887413d8e521f0c3cb813d14510b6e8af8bff0e521f2c3b98c7113320b6c27184ad0a3d0b7e00a81cf028a0b7c70d87290f861e5c182813d13e90c1670d87290f8618d432882c9060a)))) (q (q (ReplayFast.packedGroup 6 0x89e15890d9044e08d449a46fb9a9a3d8c23e8734844f1ed437d8e6b044e07dc79a8eed1f26339c42b45118a2230c449e42278cc2249c1138b10846b43643da8661046a2afc61889d6846b0ac486c86fb1e0208d44498b10846b22c411a894188de042a449c2e30c864b744de87cc8f6b03440de46fb80ce25221c5cbd100da368c7c9812106720d7c39d871d05ee08044a042b1a1b23bb432c862f09b2261c06886b70562061c6d182e51f5e0cd42368e7f09820b0402942b18562261a1a2cc6d0b4a2f62158c4d9126a424c15884e119060c8c58642b195ee0c8c62141bd985e1384638418b830a0ab41a241859e6a1ed490d4171873e2332094c20d05ae401a088c8b90611034613a80ab09f2175406881bd02220e7c8fe8c19071604a40cc8faf040e0a540c181850df64d3406d8143a34e486a094c0d10baa04441c584f9183204a4158411184ea27b41c580d103923a8c636889301a20e2c05584f90baa04a40cc8115030636741c8817101a2072427c8e7104ea02ac2ea816b03323ebc14a855d03060e4498c8f1701b6319490d40d18716044405585d50c620344223910725222c52068c0ab0baa47f4088839f09f230640a183eb01b618c413a80d1141e155c5d2921b03164d341608ac4941f09d47d740d1815617548fe8111073e13e460c814307d60e6c14a913114121fd40688198828707340e085d50c624b6c82a852b136a050c14a8c6e822309d44f98a0f07160442507c05f01fa283a088c4f91ce20ac413a89f327064e1408849ed8aba3eba158c275052a3eba088c275015613e4318818508ee26d40cc81af02221abc31285571e6909d613a855d05611bee2ca838b1fd10b4632d932d22fd0ac627c80ab1e6a0e6c2ea8631038e32ec0be8b1f006228240cc4275856202ac27c85d518da0e2c4498275003a3a4c53c836b11ad0ac604c80c1019e073c5074275838e13e431885d51cca09d490d82d119760dcc1b683450c32193c361911b0af61bea13ac0ab0716224c1048c6d09f218c42ea827513da036c15882af162a18441b88904941f017c1c8845a93db18c40c58c65225a235a4edc25703e526f60fb8e1686bb26f4090928d0e361c74922873b06ba276a4dec4f901563a5c0cc4323867602ac56f873b0e3a345c9469339064511163158a74872711141c98a3292c3111402f42f585ea4ddc391854f121f1d8c7ea4899a6be429a448c71d253e410241fc62d23250cde20390f9066e243c1d192fb24be36e2403c1231b8e370a3ffc5f3010d1bde07a86f68ffb412c83e82311de51e1626692108e6f023c5a146fb80ce1bfa356c9bd0d5a4da49fe8a428d5b28849b48aa68d3b02dc3c24683871600520f6c1bb10b9018e0f68bcd00ce018c5e745e58c622a2a031c1ed179a340c2f28b7115ae07b45e687290f861c7494b86270c62018c0fb86f11666196c34e8b9f0d0616642e28f5f0a122eca341cbbd0d3a2e7c2f28b7115ae07b45e687290f861c7403181f70de22ccc5e586830d5a2eca341c5c90e521f0c8d0929f09fa0f6c953921d1ad20ce430481730d060cca356cad703ee1bc42848b328d3b17945b88ad703da2f3439487c30e3a018c0fb86f1166618c431a84f90ba613fc5de818907362eac5f38a0f26b211840908da31765018e2f28b7115ae07b45e68635002a1ab4599839b1756018c34e46ad83da2f342f28b710e521f0c3b386ac8b87090c2e146ad8c6207b45e6801509f2174c27f8bbd15ae0e6c5d5929b02461a760e389608bcb07b45e687290f9a1d0c448869d0bca1ab419c833b16660b947c9832f06622ecc0c1817f0df6005439b839b175638fc3f5c4dd0e9d1cde12a8257073e074c51946fb86762ccc19c82e50662060c197865b0c6222440f286fb04122a2a356c1ed0ffa2f3234ec1ed179a1ca43e68743177a1f0c2f28ad713da18c40f6835b0d161f0486b871d179a1a7453285d50f322ecc27e92df16660b94034832117551a760f6835b0d162f3431381fd05862b3c5f2943106722ccc170881f1f260cbc5cf8bb30486439a2f2c1ed1a062f3225bc663275e178a1b7d15b251907b656b869d12c212dc5b8873706de07b45e28891168a179459981f7040629943fa8257073912de1b7873703da2f14317868715ae20246b08b3286df2eac1b78bbd0fd62dc427084b703da2f1431486ad100e1f523f5c36f177a138439b869d12c207b45e2862f0d5a1a1c56b8809100e048c8a88b328e6f45b45cf836f177a2dc427181ed178a173425b86290d5a1f5234ecad703da2f144f6831706de2ef4356915f0c962eac2c284e1100e16e22f2cbcf06de2ef425b835f0d3a1ce430082e321ae2ccc38f84fb09fa352a1b7c62f0d0a0dbc0f68bc5101217921b7c36f0bcb343c599436fa2da2dc40f68bc5173e17342798685096e2f3c41f883b079a18a41b7457389ee20fa25bc33903da2f1425b8b330ae6258456b89ed040217945d58123273a2f2a2f2c1ed178a2b5c4f6820127de14cc0f68bc50d5a2f2c40393130cde136485886468ae70b9418b8d7e896f2f3c19d916d16e107b62b9833903da258425b8bcf1afe0c641728b7106762cca2b9cbcf03da258425b857322a60c64a1a8b7113da2f2444c86390e3e1f943f5871d0e862b3c5328a5b15ae2bf452a8c2d02424a34599457383da258425b87ff16e2) (q (ReplayFast.packedGroup 6 0xab481a8011001e36b4233838f205e34fc09a86ed070a3ae40c9818d1e760354818809907ee13a446642ad8262044c15683d68457003c1a841138226003c1158351885e1162115c22b07a23ae4817903520620044184c0d50527064c79d422b88a6044e089902e832b1be47ec4113a06a0044208838f080e3cec818913701aa3ae207ccfc91f6103561e180bf86f2108c9658cb28023003c0a8811320660c2475c90350ace06ac00880bf03ae45b44ab8467133a4c6205fcdb1022640cc1848eb90ace40d40ac8f85002205440868dad220e282402dc52d0a5e14a4233840f133a1c52008c3091d7240d40ac8f85031a035481083091d72159c0d5811320660044224800f01f2217480f82930a5240dc28c822b1e76038402d8fd90d1a02fc818837b099103e60899033087600460078151022640cc1158f3b06123ae42b381ab206a05647c280d5204204340eb818d06b63f640ca902d14c600444ce901f1ede2e0c1c7903b1c463f9c50980f8832b0c2475c903502b23e1400781510ace06ac0c6819503ae0434089903306a2319c8bd90fd24a6282206ac0d516ae044c819843b8a5229aa06ac3091d72159c81a81591f0a04340d5822b1e760384089903302a2003c668818d205a298c7ec899d10da3dbc80f838f01aa388c7f3422b897a08aa089c11302a21bcc089822b8456064c7c241138612044c2b38eb886130544156c00f11d1044e0898b57087e3cec089843b1f0a0104482830905ce40e4240800f205e0ef4683903111a6314c02688fb1d7238a42b2821f855a10dc10f443f88763e140a8800f0dda08ae1158eb88877044c79d8151001e10fc3768441083602648188eb901ca10ec71286b1244640bc7f6915c88833ae401d843b06f640c48178fed1a0d10fe02a890502263cec0a890390902019c20d803506f640c48178a0908020ef43258eb107122e8220dc05516ae0442089cf3b02a2003c4748eb9007640d41e4811307170dec08ad0311a0e40ba089c00f02a223a475c903502b23e142b3810d07923cec01d902f1a0e40c40898053813240bc6d68db10926014c08a83fb24ad0c568cb8592860701bc03142bf83ae0f1c3268d2e85470f1c697425b81ca110404f40df8db20572007c0df001d08ae0ac903481bf03f4819822701bd069603384b281bf037c0d28623092e0c0c0d240df834a1884311831501fa40cc06480c7018236b46d8902d01de3cec07a88611d72408414b903501be067c7ec902f04b632cc35191cb1d8245741bb90310f0a08ac1fd811484b705640c68f8481bf3ae401d90210116069418a80df235a337c50981e71c01089e20e902e834b06940778f3a834b069406080c9001e031c430902101ea3ae418a82271c06099413682691fce34a480f4227834a0304064800f018e218407a8eb9206a03f48198dad1b62159c0ac8f85021a12443e88053022a40ba0d2c00f01fa40cc1fd840124ae40c208ad0211fce096c52c8f9a801f03f48199037001e146c81a400f81fa40cc81b841f062a40bc0778f3b01ea03ec75c9021007604548188401001e106c15f86b2822b03d475c803b01f6408408a80fd2066107c18a80df034a10fc359875f142648e43c7826504d2089a0d2c0c907f6512a08ad03b022a03ec810413fa44630aa08ac08b00c203f4819841f062a037c0648dad1b620af414c813f0ec21d7c3ae923f24721df43e380f504b606947ec8eb9001e3ec401d9031022a027c1fd8b092252314a12dceb914260a8c7f3400f9d7200ec02d9021011603f4819841f062a037c0638401083610fc359826504d21d74509901f0f8e003c12d8fd9065a40b218ac0fd056340cc81a8275877640ba138cc5b203d089e498901e837b34ec69c8676830b4ef474040bb83fa2fa2036c93900da09940c480bb00da24d484981850b6a2eda0b8d3970f99051617281871f260cd419c824304e102ee4c381450176019c03682650312197c3308171044e1eb431a89c32742271450889fc82e306f40a2c1451dda09d40368265230a14ec31884d90d6e05c213aceed028a14ec26c86310d6e02ec3418170841f18c43084145828a2eda0dec0bb037a312c49c414580da09940c490931a9e02ec036814518ea163c39487c30e3a29c449c41459a9e418c03680bb0cc213845bb8c370e5206143e182490a72051205dc9390176252477686590c621a1c3088986817706f477684d90cb202ec6e5894881772524036820304ca062484982e3030a092405d8339136d02ee05d82bd062a083a113c9d709c2274a05dc2e300da080c05d8b4c83172d348f0870c830b30ec2708c7a80db0ac40c2806d044e261c86c8275071630820c2c2270a12261c86c82750562136435b818b0cd6184c288836d2436061485e86b92172418c9af8e668d73184c2c145118156175c0df851119ce2a32288c8a506e9062e11385090cb2261c86c85d720aa0dc40c5861f0c423fac89486b906e6486a0c5c98719ce136411390d9130e175c82a83710d6e14240c582750562183c546921b217a160c85c9063113113ae10d83df00bd0ac686c8987044e13ac7764227844e261a11ac199048634b2113c2b1046a25141134235844e08d486c438b8cc2144211ac7b509c2198457b8c31176d089e15890d90f6a089c402823516b60e2c405423590e2201426c83231015) (ReplayFast.packedGroup 6 0xe544d789f0808301040228eff046e4072022c23d04723ad2020d0851db208ec8044017801a005c1c880150082002e04b809300161754146400b8902024c04b914d0016211a020c01705de01ec0208561028e2efa020c3d113ee005c177807b0aaa0e1c1c88015001a18c464c88cd02164d0c22f84fb0dfe010200bc05d009639942af8017012e46d47eb83130216052472f4017870e399400b829502de1782020cc9f181a12fc6344017809618c4009c02b00623a22008c001001f47747fe400da26a47ac325800d001e321418b88e8801f47ac323800d0d0e307a006c6470cca19b4343864b23d60f5c1c8800d09320594569400d87320e441eb8631086211640608c85110e2efc248932880133afc5bf8efa800f318c63d84fd194100060008009000e058c0bd4007a05e3ae40af80071f0a00f4004800d206240bc1bc8061012200446d68db1017e45740588f3b25661b1c0c786ab1fb201dc559810501ce1a3c092902103f2104c7f3804f0505002615880091e7640cc000801301d2003a009c00d206240bc8ae92b30d56002479d8001000e3e140088ab3001f177c75c40018002001c7c28fb102060034818902f06f2108c030809100a61b3c96a923907c20f8c007903709763f640c78f3b0082027c07180a30d1e408413281d9048e513c80f400fa05e00348188fb10002014c36792d507c212d491c91d3002606bc0078d43203e001c7c28103008a3f645978017205a073c7284045800e3e1404a818f11fe3cec810804101c6027a00bc1af001e350c80f80071f0a040c00887d7165e0c7481682b906b1004e817800d20620de42118fb10002005c1db80530d9e4b541f1853907c245741dc8013000e3e1408180610122003c6d58daf207615ac2d880b91fce011434781df015e0d247ec40af80c200348188091000e3e140818379008a1a3c0038f85008a1b1c91c8011031e049479d81fb014501c61968b2680a73ec40038f850022260200bc0071f0a00443a691331301004e7d8902f001a40c40038f8500223ae401e80170026457200bceb902be40ba009c74d256644cc35580af08a900067d8800120660fec817800f00263cec00b8eb907a228ac24c4017801a40c400880d52069004e7d8800120660034818902f0846001c7c280111b5a36c40c78fd9033a005c81090ff1d7200f40739035078601cc00986a2802f0144141841280030fec0038f8502060034818902f06f201840488011001e100479d913b031e3f640ce805301d6408413b827f206a407c7f3800103ba005a029c19d000e3e14081902f001a40c402986cf23ce474c10c8179052212ec81b81af10a610e481d8299053e408413b901e80a706740038f8500221152026c4b527050036026800d1e75013681a80990022014c75c902f078632cc0268fd902260654004404d80a60f640269037099a43e40044053800e089c004404da06a40c40038f851d7200f4008859d17fa40ca004c011009a015c0938eb90012408402988e500e209940d24053801240840938eb9009a015c008855d1fda1e8c132826904e100260938fed024e04541328eb9009a015c0038f8501f204147ec809502063ec40048101206603940208011001e014c65983fb080248fc818837b11a61e140f29037203e107c10f8cb7207640b40d38736824f013402b80f9000e05d47c2404d800e3e14093804d01f205d608186eb1f61049e0d081159d7200447f687a281f340cc0038f850082004481a811506f609d407c8eb900a632cc3d183fb0d4a0994363812708f2068402b8175074a15741eb41a584d247a480f41a184ca026c00781a11dd2405a07cd033206a045413a80071f0a0104008822b07f603e409386cb0e66495c81b851b096103e681980e5022a0dec817841d04560fec0268479074a0f4c07c9039206640bc20e903504ea039400884430ec21dc40d240f988f20fec81a8011001e146428d9037043606bc3c28291057e3f640b180f8845740cc817841d206a09d40038f850082096a08ad0352066001c7c280410022003c818840104563ae408a83b9116d04560038f8500820454819422b8792014a0d0ceb91fce00448108a1312d1003600387bf00a2102c1bd83ab013206840068dad136a2efc46641a18816495a089c0071f0a041435186a5057648e40bc800f0342067c81b902d086a21fc42b8112844f0dec02683d11eb9065625a90f8800f001c149415f878640d2089d01f12ce4082003c1691d7200ec0038011031a1a34089903308823fb402983fb08020fdc8184113802243e481a903101aa40ba029ccb301c232ba003c15f000e0ee400883d11d7240bc0298fb1022640c405f915d1e761d3489981910329044e75c902f206a0e2c115405380a6044a0afd03300a6044c7d88227205e057c0ce835082bf40d481980070772004400080130d4605a47e28eb88027472c8f683af00264932089c10d00aa057c09b4007a05e004481a82ad1d720f0c184838b20661074074800725661aac089400787f640bc029801122ba0ebc81880071b7e01cc6578f3a8717004420884071e7603548184309a05e014c0088f8106f60c2481842ad80aa003c041411399660a4a029d02f055a40d4089903300220eec2339139021a44dc0c9815f1d723cec3f9803b01aa0e2c818841b00a50d460c68fd8855b))) (q (ReplayFast.packedGroup 6 0xa4e0d688e08523139424242838a86327213fc53b14f909de26e8ca284eb06749a04271817e2ca20d9c1b3178106a60c792910cb6196462a801d0c3a4664185911d0cf200cc58a80db019206a403f89330d8606d4360425d8a86410a115c3d321d1089e1dc8920843f015c44d4219843e086411389ff039224540e789e7145e08ac0338dc9141620ec78089de8457048c4e542278392089c031822b145a087c48a84af00ce09741cd90a30aba005212ec22b145a089c0318915095e087c0338982844f08ac1138a2c8457087c7b042279396019c6c683950242287c6a68a28843f073c4f3821f13fe089c4dd822b139609745168685062e24540918a2f145209c44ef82e3251a0cec16f871a84e307cca158a1e84bb073c31d823583920c6a115c9cb043e27fc4fa8227218208d45168317122a27d4860822a848f0034031423589ca019c3a78a2e844f087c4ff8227145a019c11a80d113ea28bc27291cf0e9d08d61138a2d00ce087c4e58a1f145a27fc51486fb1e19089e10f89ff09e6073c4f3862f0d0a0c5c48a89cb1452048c1139047045627d43f689df064628ba115c12309ca1112113c65309e603442ea8799239a491c1e6915113bd087e1138317043e089c4e584671452287c82391eb0b0a18cc2798bc7272204840968db31ec61eac3f3879f0e4a4a3417989df05c21e6c513943b145d089e0e78a80843f47ac2d28bb10b3e20941b28ca714ed0876316870f0f8607748b68a2c84333d8451641fb8cb614ec31885d518da051c172847083f3189c25b41df97da2fc488641dd80ce1ca20d2c5c9238906864d28a2e833f2ed448a41958022289a0bdce451f2905e65d28b6482eb329419d8b9882cb0c6c7fc416387360052006c5a50019057e2788744828f015c2b041458c724a02095cec920a208dc7f94127a0e2404c11b8ee2824b174434a411584b24f7a089c33d14462aa40fe8b1a820b1ab46c340458f620112080c3891cd903e64ed80e584aa0e4a069c0670c7d02fe59180bf01ca39ea05fc0bf160a006457b84dd1656019c31a80d2817f02fc54d806700322bdc57384e50e9e2caa05fc01915ee02fc49b84a717e624fa05fc0bf020203e2081c255069a0cca080c0d1069d03e603386430f86468468b8ac31646194c05f801915ee03440728a41049203e41ec85c10bfa182c1f383270e4e2c3207ccb230ca6006466a8b2b00da3012075c33b1585006603380f9162e03ac5738019161a138c0818a37020a2b0c32b8100820b040c00c8188820703ac07c8b17002a18cc42d8207041211ac081865b05ca22f429e8624820703e458b80eb15ce006458684e31586195c54d81019f8e0e546ff40f980ce0064586915f127e12b410e86428033006405fcb17165618d403ecb2300ce394a00cc0bf01d6216c00a853b1b1a0e342ae80190cb2019c03e94191c9102fe58e80eb15ce216c05f936b13c22c5a05fcb1d0c6e03e427780eb0c4e216c58280bf002a0e541c68ad7095e163449f863f02564a5c1039104817f03ac57384df0caa18ec58e863705b602fc2f140f981f22c14080820501d62b9c07c8b05165635943e191a10f82435c58e810317c65264591410387b217fc5914101962e019c0808acb0c861f0c68b8b2b00ce03e458280eb15ce487c299860b1d160b945618ced10522eb2080c067162e03ac16d80b703ee1e0a07cc0eb15ce195426f8b2b0c6a03e416d8b8081f303ac00a8b2b096a189c42d8d65252e4414103840c81d72cac033863516460e6c7298b1681cb2c8c7a580d11f95035627c80ab046a1fd205fc989165102e62789344816b3b8c1189070816341bc77140af87662dca051c1f7255d027e10485e480ef0cec58c40539ba61e7c39282f10c0e152a022c925127607f4489404180a6010410682d700ee2bbc5528a1f162e07f4022831b200a49448af8c2f093e05246388d6718ae1fac649407780a6010448f80771482494449340778082014c03b809f016a1ca4595409f8082014c9d0407785aa272a029c0670081011616b8aef059a287a020cab705ae1dac10686ad1ff60c6c0208ddd1b0639dc81f8505145a01146528deb16da457c0a2907a808b28b487293db1f52090c19c8ddf16d901066488ab716522e64516859b0e761dda007d42f18f5002e020848b001a0004007807700ce32642b4800b00a63d4c0208017091601dc033800d000232642b48edb00ee0104000800d0916019c64c85690772011482d4077801e0104000801707723b84029800b1eb2011482f400f802e010400789051a221f641eb400b8082122c005800f03ca2972029c0530082005c472800f00ee007c01a8c6d02224c041558cb101fe0f5a03bc0410916003c52e40538082003c2c0830c808b206c614400f802e010424580450002003c06780cd0082122c2f64045813212040678097103a23b447291091c65010600b83b90082158c5968045012a025c049809909023d64770905f212e42447ef80e12642108c3a6922322661edc7e083072116067c14e40458c62010429d800b03c6005c09d8117110d01060059101019a078c52e400b872200540068a2d0082122c7818667073218c429d800d072200540058387158a188c7bf40418722005400b800d008201141ca825c808318c432c846f0dfe17a419f87dd008101161c88015001a) (q (ReplayFast.packedGroup 6 0x3dc2338d851a1a4e4401787d122da434c45e81f10fea4fa49a28677051219140b6870107ad03de01786330fa23c946c28467272204b48b68f610c920d34a2f866d03d207c40f7811105120a3483f82ab0322053c654402f805e016e27b9390805f0ba430e8633005e1d4c07b81331b1a13bc48c913706c619dc02d85e706a1001600285a7150904ce17380f704c20a048af88970baa1874017875318b204cc2b9831a826700bc324826105020b9c07b915f112e18743a98ad313e6175409985ef061e00142d3909d214e1f2c7629011095e428a187c2e916a22062099c2810baa0b9c172813304c203dc8af89f3035e214c4308fe4850318740178cc484c318740178cc5061e09848b680f70c3a00bc3a982e7112e114c18a8281016e16bc488834e862b1874017830f0c42119c3198375148e125a187d16d04c20b9c17480f7006e0be41b6911d08da225c2d782d084c3187401788f681ef03dc8dc80cf0196119c28b849281ef18740178d8d09de1cc40e782e90c3a119c319831521a500be233802f0a56124a017c66d005e22e436b837318f900be3378467091e18cc337866d0c3a00bc65d81bf05ce0b942338193031a0a2c1a380db24a6223c25c402f85ce00bc8af83710cda0b94310861d0c660e2c07b8193067a035c0a781af035a04cc1878261160503de337915f06e219b4172846701ee0a4c0c7833d83ae1abc063833c871719bc173915f0cda0b94233839886e30ba4173837118fa0e2c01b43999b3a064c0c780f687170b9c017866f112e0ba430e838906c6179a1a8cdd700c503de544899728a5020626580f701010d3e3e5909c869b517c01b4349923e2a920b2c14d05d200c40b289c086873f2c591433d82660a2a15fc2bf16190c9ea41897f0af90c66175818885070adc2f640178c6216841c88013070e0e6414180172262221c1eb80c108b1097600f825d19c62062186d0b31e6e0344a1b43099a4a349c33b4307933e162c4cc42f59c462e140688e7e850b0a140cb42ef8792018a16fc3c300c50b6e27282010b9a0bd202cc0591c1d0b5637987e3051d05565d886be80d739fc711405980d62f4c16a815500b101ae035892d046e08c47bd42d597a64a3a168c8c101450b36392875a8597181c40942bf8de22d6215dc5c90ca6137c1ed85bf1c9634f215cc60101a50ac60688014830b061456742ad84020bdc167890f0e450a7e0a5893e843b18b41a18fa90cc60af40fb872f18060a220b0c59f03f5052e10080a2827312ac2528c268263284c05140f989e61cc2051c131145e028c8618651043204d44ef910b13ea03e409089cb0c5a209417291590e0a1f4c389860d0eb2435c3b1829113fe28a4a1d86c9144d028e10c813513be0624098813513be28a48e685d5145e194410c910b01f204844e5862d22b2301438287d30d2a0b84516875921ae453ca1d82f70146289a09ac2190262442c07c81211396195c17191cf22b104c64e5813513be03e4090928d0e3a1cec0988a2d02721a1c4f38adf145d04e609a8131145a454c09a8131145a18bc4e580f90242277c17186570432245409c814b13fe01b46b58a0b0cb2409451a91588297245409c8135026228b407c84f9104a04b4317846707360e3c323810115e216ac35f89748273086450a84a1095608744ff413193be03e409089cb04322854875806713fe47ec09884ad122904d610c8135027228b451789cb00f203e40908a1505ca05844ff806d053e48b4502814b14160ce4237889f1ae10a7e07c81211396086450a84a1093a24540318149062e273c32587191c0a45d450f8585220216f447789ba82c3086409a8a2f13ce03e450a8131122a0584255821d871e018a0b0c219142a03e44e5812102960ce41af8e9f0e721d0430090d70ee61c7c6dd88da82970b9407c81211396086450a8f930662282c0b984db09fa36ec448878a8273272c4f380f90242086450a863b21d627fc0988915063612b46aa833905ca019c09c82ca826b086403c865b09f2372c5168a2f026a27fc0b08d650f861d9c14f4135843201e432d84f91b9628b407c8a15026204b409a8915095a14246f181891416095c0a58a32818719b406140f981f213dc6c280f9843201b407c8a2d13fe0ab44f3816100ce190c3e187cd0ece1d0c1588eb704390ac651680670c861f0c38e89cb13be20fc37881f70562005486142b1939628b403389df13ce224c51a42ad939603e4516821913fe01b44bf81c712290a7e284821d8d8a282a07cc0f90632087407c8687145e18bc10c806d13fe272c50a89150246128400686470d3e287c69a8585144e14d478985bd13ea40944dd40f99396279c51789ff0432285407c8915024612845028df314161ecc4ef40f9843a03e451385a3182d03e610e80f9001a287a07cc9cb145e194410c821d00da27fc50a82ad01f226ec48b891f0b120a7c2a542ad8a8e272c10c8a1513ea430c409854d053f161460b891481f3151c4e589e7104a13e40558faf0646066473f89df02fe03e490d93df234d0876517821d043228544ff8063093a2504505840909fa05cc50d89f526e613e40238198843b086450a89ff00c612744e58915024628bc5028a0b00da194431789cb0c1e0a7c34390550b8a087214fc9cb0432279c0eb8df301de33dc4ef4013803a004a14ec65905a1) (ReplayFast.packedGroup 6 0x17dc0618d5f027704ec03c8071021a0294046809101163cc47998f2d0cf600140b640c380e204349964079835e043403880a500f2100c31780910116342c5cb917d1c0e05dc01886250a2e022c048808f1e8a036c21c86d5030223c203cc5d70a2e10d421891fc80e30434052815700f201c406c92da80f30294086815700e213e4046808b011e01e4794819900aa0b04046808b27ae3cac99a816b13e501e60ab80a500f20cb490d81b50d5d01e61758183014a04340ab862f103e01e45198057018501e6203807180f20224048808b011e47f47a28b9704ae09540bf807124b625847ad8f6b220606420abc0a50122022c0ca8157062e3d520dac08b011e0c5c7a04195821a50644f980a5011602445cb808f1e8a0cb47ad817f021a022c048808f1e8a4c5428b8f6b03233d247b4418199e208a479f4157a83204360528089011a022c0478157030e33dc5cb8f2904ae095408684d1032227cc0028089030e2e5c046808f01163ca412b8255021a01b40448cf7030e2e5c046808f01163ca412b825509a20644411934914f606020c8c1c5025e0fb4898410d89da33dc03c83eb038a00140c087a5035e230c92f810d092d0606276818719ee26d42698e230c460a3c42b833082f305e44444157814a0234045808f1112055c7948c8d02f23cb20abc889014a0244045808f0302055c7a28d5f1eb605e6483833b10f505b644188d5117e34543bf872f1dca218a052c18f014a023404888d9120e23240b68d690ef61db43ac87e905ca1ba419a833904f23e1c787827f11e102960c788d909da241c44480a501120234047817910f636943968773000a3514289860f116a13ec06e879110060c5c0a48e0482f3063c05584ed01520224268802f08ea3fc20b6c08d0122023c444890710f623247858da482af17ac267849282672e9c317901509360fc406c87fa8007000c0998685000a055a09dd32d269a45f2099c0910116023c32d86591a4604cc67d816d1a1504ce6918b1f0cb2196c055813300e2098c03f80db07e904ce69191990122023c6a38dd1084e06d46ec40038116023c0018d2324fa1bd2001c4f30d0a05e40998a07104604ec2988003031a064c92b8b96800713cc0e686850a6213cc048808b12be44ec99780031ece11f40c8889509be33544544191872a176209dc17909e61a1429490fb23d504ce42c817903920fec342862f140e174c1c7813b0266202447141338266200a09dc13b107105e642c8a0723d615648f58585140e208c342808b011e05e41fd84e50ae622ac534883882f3228c342862f11c62024421887b011a023c92081fd043104ce0918133106621a4107808b011e048c525813310e505b69a6829c82af18bc5039025104622d427288a28277083c45688ab0116023c6db8709149d04ce3958ee4822345b448040f78c76019c9d08270817b15b452b40939f7a3b740ab909881034ad4147402b805a00ac1a6402f806e22cc9cf400588ce00148af802f00ae125c5878110805f0014319808508ce355a008c3b30c9d00168af8085005e119c3198081000a00b40498cb502fa1892002c081000a0e1423383970f7e04b400880f70c6600dc05e914922ee0c6c3338ad1027502f62338493002203dc017895d000a0e3c92b8467072e0e143df812d006e0204008808501ee00bc319814f017a07c418d8b9d02660cd408a8191050e16a440a83e524b904ce54c87c511d2284c2d48132817b196c088807f153202f2040c005070a119c1cb87bf025a00bc24b9253029e020401b822504b90206869801188ce0b140408085005e05b47928cb5000a0e3c233863309ee225c0f880110c1e0e0c99181910a262832008c467092e18cc0b68005071e00bc46f8081010a3c9465a889703de03dc0e580bd0b520e3c05b801082db00bc23386670c3219a472c8497017a0442040c005071e00bc233849724a6020430c86590cd2100c99f80f50179020600284670c6625d444b8467092e053c92980cf23724832002c4f708ce123c042802f08ce18cc04086671e4a00148bb816d0fa215120b6c02f0102199c2eb808508ce18cc0b640058102175c3338085005e119c319800502db37e49f44005810a020407b85d70b4e19d400280491182179c099c5e903290016042802f0102199c07b85d70b4e19d40998ceb08a601242f38004826718cc46f85a70092004405b831b02f200161e28004802317a464c86ff002240f419f869d0635020689c8fcd010a00bc2338633029a015404081110fa20e9c6b780368223196499f837b224d021609983950742034432c802f2832119c319915f0222021409d41118c32433a07bc02f08ce18cc07b839b02da199430c8659022219220b6c0f7026717540178f250aae3f341b240f7a2be119c01780f70cca186432c864902660e24055912718bd04ce23386330223506486740f789ee36142339391005e04b4090916d0c663c943e8853301ee34348698827117a07c43fa8e1b022219b432385852646125c27d82ff065e04cc6758193050e0af40b681e90c5a098459d8b5f169e2d8c1828b5c84c33f0c5c741e996462c6c5898aff23462b8a0b6ce1b0a921e7c3a1816d15862b2c2318b2a82db0b3c0514133805e119c31984f7272236143e8916d1a1a434c45e81f10266064c1434133a2da2e2a088c4f70c66))))) (q (q (q (ReplayFast.packedGroup 6 0x399a056c63100ce17a473380f1189e367c05681e100221f0c3cb8f631646080465341e19916177464940ad8c62321c0338c4f1b3e00443e187971ec602b2078c63300ce17a4733906104d603c464a8631190e03fe033825f002103c60338ddb0c6203c42ee85b319262cac00887c30f2e023c05140f18c6e019c65586311646322c00887c30ece0b2412d80ff01e2301c6738c63064e436c6f18063102a266a07fc06716464e846ed93df055237040f083b116d103c606e80ff01e2344a12dc61726c2183c19340ff81ba476407f8ce11caa00ec1e5842104b50c9e3188c8b18c613745918631002633fc5b48ce9014509ae33986310c2e18bc319809701320334067848123022fb46558ddb1c8e17b48c68e670b6e23b447e88af164621dc46388dd0c6e0b8c13543258d5a346218dc4a101110c5619d87d485b713cc16d408989fa0222187c2e518910aee70982bb0d850bae32d8a0703110b6e32d934485831984047820125410aee18b8bb085731fc4586426b88c209aa158c2d71ff50a7636986cd0a4d07e6387865d0ca607e459141f1894607c2148c0110f8601b4a38428d94e2028a00cc01914a10a1e00887c30ece019c1938fc70c0a1a249e1886a850318ec1388cef12fe3dda13fc4f3039247fa13cc963292509ce54d86f11cc509ae26e87ba84d300140c442638caa130a130c00f093e520a0eac06d0af23ea422b41c383aa070c27881d32176086c6cc425d88ba147a102c06d17ad04d6737813483f3019c0fc41438caa318208fc10f023e196c172867d0dd21f0c00885d50286167c62041438a7615fc6c882fd0369047e172833504861ba419c810f0f8600443f2865b023e01b47789061188619fc86f85f50bfa119461a411f9e5e418464c90df1889043e1728631021e3f4c4df410f8baa043c104811f0486043c104801500420fdc102865b0bd241840a18f2f17be30f415d8c1c82873bc4a408260821f043c735825d177e14cc17294812342196c0c183350486050c797806d04c618b4623426395ba2c8c0d28aec84c301b44d7870e821f39ac12e8bbf0a7a14fc102863b021e059212ec2e51cd6196c318825d002a081c3ab425d840a468494f82e51cd6196c318862504ba18b41318bdf187a194c1308c1d08ee11d40c3802e84c70b94735865b0c620d143ab42618b921ef212ec6310cb6189422f8af915ba2bcc59183450a721c1c57690e1034a05cc7c742058baa08141048942840b196c17280d30a7639ac318847082872f7c61e81a51839005e069853b05ca39ac32d8631002e1d5a0a0d1590c1a1a5a004c1430011034e1038acc80f313cc27f40198b962da2009c0110f86019c313870f0e9e1954635401180ce034c31b87290026001400c88f5155e2c849d08c89072a058c1b2915f0aba004200cc013000a019c3948ab900f2004c033872900324e84649407980260014033872907360e540b1820503ee31ac0a08ba314ce2b6c26f80788283004c00280670c861ca4257826104ba29140a081f884bb004c00c807981a617ec03387290c4e01e412e426189be457c4b7425d824a303a009c0670c861ca40098c430946018a00bc209073e0052009c0bf002e004c0338729014633fc61840178026019c3948c928027005c13086310baa035400983871fc20a5200bc0670c86034c31b87290c76005c033872904ba395c63584dd188509760338729288202fc06985fb0c4e1a548a7806701a618043948ab92862028a00bca3b18f22aec00b80f718660972130c1c7039e019c1e3864284bb31cc07b8a9e84332a649c64079a29e4a5c03c41f983f217ec303916e83e312a46134003800646b20f4c55d201907766de8b58836b168400541b39fb6414418f9066832b18649c6937900fd06464468228830308042e682db0c1618342a785f9052105e64d58b8682db07dc06a416b824632f20abc15704d609b46e241579afa09a46c04143828608c411e904c8287409c840413b8776018a09cc0811ea104d67618eef0ada3bfa06ac391002902462528062811f162c9b7408d82420352044c5070ef21e2c6a9407985720bc2001c8f900f2000c0338db70f561e047b1407991f2000c03c87ab252e04d203cc00301120d6c04788f1011a0244471890703ba1f0c68b929f00f2196c172867d08de232468a8fb51169023e048808f23ee241a044c089000604d60ee890681170be4608408991121f0c8d08f87026a1f0c385865b0c6202241728de30696216447c808b1086095c09c8209184a235a09cc2b10005022e045808f0b9604cc139413590f61f0c68b8ee5017e000a099c1fd0145044616180a2821b18a484440d989ce4d1203cc08d011e21ec6d288888007000c480407184aa4f7a001c111000601c40c48078818704e403140a58246309a03cc07900e2023406180a510662c2c41640c380e220d4433808d011e030a052c079014a21ea061c84d248207f440840a58676023404783251a2e1cec5f2813480f301c44248883011a023c4318aad105501c60868071014a030c5cb8ba700f21262061c071021a030c06d80d9086e0d6409d8156818701e4038810d014a030c5e1816b0286023c0458bc319f604ca0b5c0d70b29055e0528bc30116023c67d8071021a18bc0ab87e10366486c46f415781160294047807102f23d0a061c071021a) (q (ReplayFast.packedGroup 6 0x185c4108310808701840dc804300a2000c1e98e5a80870184021803f000602b4317863300ea37d46cd823914022734091816f134d01d60dc8061800605a433880ad00c20a3c02186310c5e0c92030c8e70de6000a028c03f0dee000a021d3b70bb613ec02180670ec9010e0568671007e000c1fe80f5035e350c144816f0c66010c028868100e9014649784a7150d010e021800302d234ca021c03f00060ff407a81af1a8613ec0b780430bb606e42804043815a19c41448633037237d46cd8dd504ce24bc5438123148900fe00180f50c2a3b5c24b403b9352009e0918c428007028c01d8671015a18c40018027041a0a2c23686330156382201dc03b03ca015c67a403b8006028c013c03b004e32e41188d78804f08dc013403b815a330c6c0822d1b4d000e05686310c5e19c400185a926be45246708dfb007600fc6cf8289046e26ea01fc0ad0c6219c40f1825a807718c4132820d015a37ec6cf82671bb5000e318862f0006083401d8cb9007b09c4051891f027900ee00180430c62083430a80a3046e493c6c340038c2a000c9278cc68007010c00180a3046e00ec6c74003808600f42b18003015a19c402885771caa2a5c01d828f1b3e34ac01f80e700c2391a028c0430ac6000c31886130c5e15ec2d783b9015a19c401d828f1a5601446cb8e3d007e30e4073405180a23684726803f01ce01862b7933080a30a6405182371b26361c08482fd0602362c0d18d40808700f42b18003015a37ec6f88cc30aee37a46fe805119fa378417e83011bca352415281a30212010a028c0ad1be203a401d8d81007e0efc33986310c5e18cc338809b051e010435680b702260fec60c805104de055c3a782af038601b2028c0a1027e1ac201ec03b015a00f46618d810476028a021cd2b1bd900f608280a3047232e401dc0571d8d000e0018043033600ec0d38e41007633640568df5042e366c01f8e2d000627ac2b180608077038c028803b05a603ca01dc2170076000c02880e3007a00fc0de819314fd00f66c781bd007a064c68c403b80a2038c10b800301e209fc07982231b1e33cc01d81bc84470ee401f80e70d4a48e40de824b1a0906f6318862f04be27aa079c217000602b4318862f1bd2360411d803f04be3402028c0e301e20ee410b80ad00a20fec20384111b2637b41518d0880a3038c10b800301e2010c0cd83b9090202b43188633044603cc69580511c4e364c6f683ab007e039c1bb86a32396464472684330379088e0718217000603c4021819b077209fc05681a71b2637b468482391992296412541a78ce6069a071c0030086066c33980e319a6069e1118a3f12b1066e2c28613056e15ec9d940e38336000c0718481034e03cc0dec83708b1069e0788ccf042e32e40568cc30772000c318862f195a092c358922304be4c820cdc0f1199e0de40718217197202b466180430772000c1fd8411195a3e6c35892231bee4c846728563050503c611f800280eb02b40ab8cfd19e6099c67c4061a766000a021c0030b0a18c4309862f01e1000e02180610006010c10b819b079e01d2073c23721dd01d61dc80ad1bf6367c71a823701ce00fc03a86a323964c842ce8e468337000c02183b9042e02b4339866b0ce2066c6fd8d9f1c6a08dc073803f03720a840de8e4700aa088a0cdc56308f5038e30a899c8007000c30a849705fe331a021c2170c6218bc2d78ce11b3e089c72d4003842e010c00183cf1b3d000e0218003079e3382001c043077209ac2b180ad007e000c6f48e351c2a08dc073829700ea1a8c8eb93ab1b6a15dc71c819b055637347188097055e0f7a001c03f04d6010c03083b90ac602b430983cf1bf638842bf93a5046e039c14b82b700ea000c07e86a31cc2472c10d93211c8d000e0d3800280c30f3c72d4043842e18c4317806305b211fc10b80ad0c6218cc1138cc31996333c14b80610746101c20883fb19a632b4211804301c609b41a081a70da23372113c063015a18c431786330ce20f0c6f483a3082208dc1fd828f1a0a09b451e8151044d0b6665c8d8f0786366a135c26b042e11ec7308e21034e33846cf803f015a37ec11b829701ce396c71a8003878610a400142d3815a039c13f819303723482155c1a7085a000a151c2370c7a3e6a13fc0ad01ce038467e426b8ce618cc218826b0182032c066827f118509ae318862f04d60f3c2d3426b842e02b46708dfb1b3e039c11b803f0da20f7c29483b90f4e01d41fd84110d4a344c91c8f9a84bf158c9af425b849a083211fc6310c5e2442111c6310c660dec20383aa842f015c05686310c6619c4106846d19ea0eac2088080820b08f405140f18afe4d7a056c0f10c2e02b494e836701e102b630a8497015a05443198301029a04146c38e2317dd041608286310c5e07dc2d7830101f6053c0568151055218bc319867105b23f3461182a31c1902b60828585015a0894154821701e20af4318862f08a205240a7814d134e24fc0518223040207dc02287f9016e0e4c2d74223934e028c11f8010820b04141808450820b02b407886730c62184c335862f0c6619c430a8e110902019c08282d31bba31042bd810b134e048c1849349037e088c628805f02d24972082c6310c5e083408240f18c2e18bc8d382ab05522e72056c6310c5e16a4317863126be02b431785e90dfe) (ReplayFast.packedGroup 6 0x175c2a384f902f6128c5be815f277635620bdc63b0a8e189c0bd823f050105ee6d4888b0e1d05e60a5816702c2196c07d806300221f0c3b3879700ce03dc0bc81f10a12014486d8c271ec6097427e8c3e82cf03dc00280bf00ce198449381f709b2058432d80fb00c600443e687430f861d9c38e879701ee175c2a4860b05e604840b38da300a2436c14b41679e6a03da0b0c0ff017e059c0338661124e00443e18d170e3a03dc046816082cf02fc00887c31a2e1c7403380f702ce02340b0898a82cf00447dc87c28297001407b40fb81f602fc00887c31a2e1c743cb806701ee175c31d84f9015602340a58199038e059c0fb92f7047e06a48894167838e13e405581990bae08fc58f817c829702fc00887c30242052c97540fb871e02fc00887cd0e861f0c3b380f70bae13e48ff826b0cb603ec09092eb03ee1fd479a825502ce1ba41ab8857052e25841f5827700a1059e0c18a0881f70b9432d838f09f247fc05580110f9a1d0c3e1929f0bae06646d1817302fe014407280fb02ce0a5c0bd81d71a2a111c4d840e582fe060c05585d724360204072426b81ee0e3c05f80110f86345c38e808d00ce252c13586351ca60a2c9758123168d0a5e15e816706c22df2145c0110f86019c07b80bf1a2e1c74046826b0c6a394c0b0426b817e00443e18d170e3a03dc046894b071e019c5a581231e12394c5b54161840227720a3d19721a503de07b80110f861e5c033891f25ee2ac208fc4b509ba004a087c62d0fa5036605585d701020a3c02b8e7f1465034e05c8005185d02e614582e5010a02e41dc80d9184e034c61b8539021e310403380110c6e1f0c3e487c1188641848d0875521ae1e84a1d857114620ce42e48f150b860cba087c08501a630dc73585a5135e310c068826b0531034e73582e50cb619f40698017072231044438717023a047a06cc0851eca310400b8085186e0b9462080110f861f0462191a121ae50ec1c88ef081730a2c04285d50cb626bc14b8161028e30dc05c8c4100221f0c068810e817302e406c8c4305332f741828050828f1754735865b002e310405c814682c30a2c04282970ca639ac14c8161184e018c61b82891886418431c82a112f212ac20c805101a2061c08f42a185ca0c5c5804299984e01b432d8c4100ce004400b8be71f8e1f0462190610d163bc486b8a311aba014214bc0851cd60b948b68c410022005c3e187c1186e16b462191a121ae50ec50c8ef08513175417282888517322c0428c3a8513081c12b94551bc623ba142c1bf0cb605e4197831901c905e62eb84f102f10a0e7af805084ff15d40864279954a29041fc8a5084df19d4147426b89a234420a3c5d50a76167c63681470ea1097e028865903f50236378928d03ee023203ccf9300a1000e001807884b7000c142424b800627ea123c00317a908fe00189a08477000c86742318006498a116c0030b31089e00188088447000c3ab421d8006207a10bc00309fd0816001935083f7000c81241978006065a08bc003022d077e00187ce8387000c4df41bd800623320dcc0030fb5069e00193c08347000c923419b8006209a0bcc003247905be001917682cf000c65d415f80061f420abc003225104fe0019106827b000c33b410d80061892084c0030c3e1aa2082c003152a1892050d4830e1d01be001805710610146028916d014101465c38b0501420144800806f020a457c0368f0d18c5041698b80a080a301bc02881050406173c3bb83ad0e7904160288265020a146463582031a3e06244ea410580de3134050805104ca0d6c8f5858502f2166ca1040f388f2048c102405180a201bc6268985152200146358651183615342e38c6280c312ac0314051952231ac328898500de0144001806301421a1427991eb000a161460d84a502aa19dc81280610b8a03cc6ad405180de0284635844f020a47ac2c2800500a1041605585d7182a112c1f440f393de27e2078cad5014503b619d821c80df01bc54880ed18ae02847978f650d0a3a542f491c7057503b662b80a1048e01bc54880d117d63c1c03780a1152203441dc8453189a2fac21e8c6b0ca218b42468985062e001460d849d213101be0378c6b04ca0d6c0bc80a303fa37ac0c48b5480df31ac13280a106b6400462b89851eca05e416b80a300c607f40378deb16aa0b6c5d88ea50ab647aa074c1fd058618b45d790d481cf062459b40a198c6039c63480a101a200443e186270ca62fac2e4870f000a0f32073cc6900221f0c3cb806718c63d8c62b40a198d202840088b870f9a1d0c0bc8360814331a4050806718d618d47298c628143315c0738c6918d6189c03387290f861c74074831d160a27140fb80b702c60284036827881d3315c07388d116a9039e6348c6b00ce318c0688beb0b9200540fb8b05138a2d5439487c323421f0486b858718ba31a4068801503ee2c146358067138a2d54465855d03f5038e2e686510fbe0b3408640ad8f721b92050c00309e2174c54880a309fe29c45aa409b8006057a03ac16b0f150186100880680a319445f58c5d1026306a021c5c70b0d00fe29e853f0742077a001c051007e000c318862f07a64e949af90cb1c2100fe0018671007e010c318820d009633d430a80ad0102059c24a8003007e19c40218631041a012c67a80ad0102059c076919700ba))) (q (ReplayFast.packedGroup 6 0x2202050c0031881027e0919186810b000c0f9942b192101f6001830c80ef000c64f406780062ada00ec32d269500664da8050802b078464340118cb60b94086400b808e0f5409c400795560b0c5c94003800602dc02880b30006058c0fb800b000e0e6c00887c30e3a0afc94b862704e6050a003c003001609a2001c0bf0166002c0368003000e0c4c00e8015050e005459c80188067252c378893e802b196c0c482e51bc64dfc5f680d104ae060c04f8014803b000c003831300160f1a003c00b00221f0c38e80b3000e07c463f8063036a021400e846f0066034400a81f704e6042c0ea403380da189c130870e803b02cc005800703e2018c0da808518fe00443e1871d00da189c00e839f002a07dc1048032803b02cc005800718fe07c403181b5010a019c1c3801c80cf07c403180110f861c74036862701aa07dc1038033857e127c050401d800e02cc00581f100c606d400b8003032244c41a985171c6e05241e34017806200740198424800f002c001835b0166019c03b8051002e021403e816d000d006600887c30e3a01b400c40858006002c059818905ca0a245128d1c802f002c05981b500fa005c0c4407d80a200443e1876700060d6c00580b300ce02fc00381f7002a03440a54007817e00443e1871d057e1bc45b78007169101de001800b00221f0c38e806d0166019c051850900ee14ec0da81c300fa005422981f7017e09cc41f81dd03d2427203ec4ed00161adc4ca80b280ef14240368077167200443e090d70f861c740368627017e01f43878287288224743fb93b480ef142459c80110f861c7400cc62701a200540fb82730e1d001e24f80110f82435c3e1929f0ece3e449698a31080a2632001c00b0166006400185d50c761a2c00887c30e3a4a5c313879901a2014400a81f7000e01a40a182be800f18ec345879923c60a42001c01900221f0c38e800b0166000c068801503ee09ca001c63b0d1600443e090d70006005c06982e5000e172410e879912e6303c5fb940100a1001e650879900a2001c19040198c76002c051808501ce09c44e380770312006203bc0110f9a1d0c0338be500ee3cf42d98ab081cf18ec13880b300ce0214005874f01f6005403681f7138a02dc07340fb801601b41cd80b2810b002c00887c30e3a02cc051862728820214092870f073601b2042d44100221f0c313801503ee07e400a81f715d602145ba40138192196c10c400b8166004c1c8801301660e7c031801301660e6c00580ff09e2174c05180110f861c743b3811f0d0603ec02890db150e2bec0b08a71042e2d2a07dd1811f0603ea0b0c0110f861d9c02890db02ce2a1a08fc0110f9a1d0c00980b30736002c07f9441014618ec8db9185170a082c5df88b903c606f402881cf173a047c19c8a87159e2df2092c6070ca62ad4a188fb281ff004c06880b28027395c009408580221f0c3e687430e3a1bc45cd8eb716dd004e05980ff001602143508c0f001643d400940ff8016004494b944300a2189c7af8c0e81f722e45df81c280fb2ac45388b68801702cc31d80fb002a01f42ea81cf040e08247f0800b00c603fc32d82e5002e088c2f289e902c903fe059801503ee019c05f89c50e521f0c38e86350ca209cc5a081d10bc62d2405b87ee801702cc07d80150c76073c2ae8235001501f603e80fb81660e4405980d1017e395c028839b0ba613cc03387290146049407d821701fe05840b3c17116f9058603387290f9a1d0c08f8777138d03fe031805101a20e6c3e1876701fd052e03180a303fa03fa092c06300ce1ca43e187670e3a028c53880ffa1b62a0a07dc019023e2d2203ec0b3017e019c39492970146189c00a941b03ee271403e805101f63d7c53940fb80a2506c0338729252e18d432886270bc63d7c0b887ef11a22dea03ec0bf00ce02cc00a81f7138a1ca494b86510c4e02dc03e8b412142049452840b78166021423481628167019c00180b701f61ca43e1929f039e02cc07f937f0a1205cc0288c71131a034a07fc0b3016e03ec0338003017e2d8439487c31a2e1c744e2808d197d02ce05180b701f6073c03387290f861c74001818901662c5c5388aa481f7000c64940f79e0a014205bc63b008202dc07b80510bae00443e18d170e3a000c31d8b17011a02cc0d380d30d1611e408f84dd03920a0207bc0110f9a1d0c3e18d170e3a000c58b8b8f011a3adc05940b78006324c05b8e1b00ce000c5ff8f010e9e02cc27280d2816f000c5c740b380062d8203ec4ed030e130443740038296058400887c30f2e03ec2a38e1b00ce03fc001854900fa03ec2a38e1b00221f343a186030a6e2cfc6058b79180a3adc462407d80221f0c3cb80670dce17f4301807c8007058403380b301fe00443e1879700ce03ec07b80b703ee000c97b827b1bc62cfa001c0fb00ce00443e1879702c203fc94f81f725ee2cfc605937f02e6000c5fa898d0a12014207fc65702c203ec0b3863500fa03fc603407d80221f0c164807c82cf03ec033816101fe302c059c4e50165058607d8bdd01f6431400887cd0e864a5c3138161050614247c98d3716f9058607d90c500221f0c31386890e1e2bdc61889d100ce00443e1868912f6309c0e78b7d01f6431457b8c311e02280a07dc14b02f2059c0b082e501ee196c07d806300221f343a187c300ce) (q (ReplayFast.packedGroup 6 0x10601e860b1b0a048400282f30e421d2c29b92511216154201ec005041a00f46c2802f22da119c16b804122be017c02a8619121a0dfc2a2816f00d201242d582d080d300f4002805f03122b041ff838f00d2247c3ef4069961a138c5734055805e119c02a838f070a2464086866503ba192412e823a80ab457c49f8b0d1b0a0154233804900c21afc08682e711720e7414b82b90bce426202fc0051b0a00bc8b6820d008204840518201059e4e742c2826b0b161c4464a404185ae0484240885b059e245c020403d9b0a00bc02a916d024200142338685200247ac7b0858515e204b4106803d0bce064c1c290fb05ae29bc0c682090a1e125c71d850305fe0bec11d813d11420a84020805e807b00140178685041a3614800812d23d62bc42c28e8f00aa45b40908467071e089c91d82d7007a025404b80cd1952017c8c6804080bf20bc427884b10822192020c2cf131e203201ec389020222e40cd8225042a0652017cd850242001403b800304e200f49ce40218a8e02e200cc07d005e0284315804109ba1954172802106620ce400c937f023e058c86a402180420b9432d81df00d100860c18173003202240108bbf073e017a034c18302fe05cc01780a10c56010432a80190112008432d8069041e2344345807d019e0f641cf8037022a063c85d406982e6017e03b8041005e0284230862b0ede03ea017c271005e04cc060403f8c4200fa017c0c1005e01a40b6402f8032196c02f802e8197195431686630d36098a017c04100d200bc26f80fa80d30e6c010402f80d21a2c02086551b1a04845eb8270804300bc0108085019602fa010c65b045a0082067c4dd2665032e00c80cb0bb20102065c0cb01fe030400180cb00ee19442e782030522137408593e71b19032e03b84df000603040ff85370ca2173c3ef40858cda006404240c18032019a04cc0e9014501060c380408113196c00d805f845a0622020c65b03e6010404c80c101960334067801b047e08b44614041805e196c0f9813d008214ac0284041805e010400c8623066a443412c8836808307cc10c8088805f00640c440218032010200ec2691251006603b802f0006008402f832b0032073c00e818702fe05cc32d801b0c520d5400280d501f6211405040d5839e175c055921b02be42ec5d2804c80bf0014172832f0486095401780030032073c01081870296035403b817f02e6006c314876f00be1374050405f8a6e18a46ca83d901f6074c02f40d588c20282010c6e9000a008400c84f30cb600bc00180d50bae02ac09f8199039247f40908a0907b205ec12180771a361eac3b480e681ab00640e781c902f200bc19c802100060b9419a824300ee14dc06a87ab0f5e1da43a180dd01cf09dc05040dd84e2048c34940d5834a03ea010c01909e60084044c1f100a1008600c81cf003602240e68020811313cc199833104aa188c41b821900a1008600c821903da035200cc0890032175c10e868b06e61b5c06e4019811207cc0c3820b011207cc0c3801b0d16068c00c83330662095413e862305da066411a805114f610d401081c5000a04da00cc08903e6061c32d80d504ae09f41948199035a006411f823503aa081c0fc80e6803308c453d83f30032039e4f9812f226103560c38a52811300bc00180770a6e03540b380e7011218a407d83db05ca4fd419a40d58112087434581250205022606a802f000602240de80bf0ca2136c314940c837b02240b980bf037a01da044c00505ca060c04a80bf01f60874345834b050a028426d8269011106f61ed8d6917c20014613410389f202ac10e85d703320dcc0e3836b01020cc4176839d141103760df81870206072c27580dd044608fa017c02f037a09c431680770ca6034403e821701f6137c3318743017e047c00282a5048b19ec1af421784e2175407d84df07b618b43298f5f0e261f4c8a7876d0e8e16ec2df86090c16090c87082f102e607dc19984c7048900be0de865b03e600bc398852b0d1506f60e781bd030e07cc105c02f0206072c1058217118506f66f1937f01a201dc03e80fb048605cc0de42ab8606028a152ce1d014100be0f98187047e0064028809907022564017423f830e07cc11f42a389ca024424342a1977e176214ccf5720d609b480640638d76018c35e4297870a0e2422942918c521dd2145c58523d64d7a144c2730145039e26d84df01cd01ce1dc8072850f0ee41d7428387720ed2031c3bd00c50a061df806284f70f0403142738b22018a135c59700c509a624e806284c312d428b425d896a0fda125c4b522f901462698050847f1354028423589ae0142111c3eb00a108662868050842f144c028420b8a2a0142104c50b00a1061e0c38050840f11d402841f988ee01420f9c4ed00a107c6237805083bb196402841db89f20c8a072c09501c9042630d810883ab45ec28b41d189ba2002080c4f50201070e174824a837b137c26241a7808e0a3a0c8ca4d03fa27620bec1db000105ee17686408007000c64841798006269a0bac00302e905c6001879c82db000c85741678006414a0b2c0031811058e001876a82c3000c45d414b800642ca0a1c003114d04e6001885e824b000c481411f80062e62085c00317bd03fe0018ae881f7000c60640e780062fe206ac003190102fe0018ca4816f000c5b640b38006) (ReplayFast.packedGroup 6 0x2b0c172833102e626340c34069802e0bfc001807d009e146400b809d062e01a40c38bfa80d3000c03e804f0a32025400b8317127e27cc034409d80fa02540278519013a24fc059806903e607c4544805080d3146427e8069015902ce03e89f2815b01f47ce8fd102a641d477a409d80060c5c00b40958006005c04a8017013a013c05b82ff02423f3c57b81d1031a02b47f1409d809e027405980b789422bda059c07d0242013c28c806d016613f40e8851d16fa1e4c3a18adf157a063437440ad833a041c0568274816702740c68121009e146403690ad1fc6148c3c686db02b6041c13a86e523ce496204ec003002e025618b893e81271b7c291404f961a000c342804f0d3e3d9458b828b00062c7434284f30a6213ec59193b5049e1f92027caf70006005c18b804e80e747ac001404f927e02445d882ab1de5012e03e8aca802f000c05e80390b4a005c80680a30096013c1008c92809f2cac025c003017a00e42d1804b0bd2427a025c003017a00e42d18017201a028c02582010f0d012e00180bd007216942d1804b002a427a025c003017a00e42d185e88073192c0014017800602f438c8003002e025405e8039213a169473f820d04ca012c84d908d00ae12642498429042206c40f881d903ca078c125905d00020c74059829b0d221c0c911828705060de42b6909510f2427a025c003017a3d842d280170bd642541068265002e02f4705908d00ae108c1bc8211050e07640f281e302ae1d2482e800102ee48c414d8b528073325c00140178006192c0518003002e403405e85a50e3217a484f801504023de201bc07d11dd005e00180bd0b4a465c73f846d00ae00dc0f181e722ea000c05e8093127e028c05c80bb04ca005c2d280b7040240348a18211009600e40278edd1eae038404e8a5900e502de0498998802f005c067909d0902024c05180bd016e344418340cf80061c6405e4017800602f438c801681733f7404980a3129602e4067906b002e000c05e85a3036a427473f82392019033e03e82e91c164af43e290870616070c4f1831f02320aa482e86d5040902e6001807d014602f47058097000a4464325866f0b4602e462c8b8b17f63b74484906b046e4a4c711900c817b000c03e80bd286a446433680cf008e002c153800300fa02f4a1a80cf223219b4005900d008e3d8484c82d7128e0a6413480051505002e005820c819f426476e82df211902f684c908d05be3b74023909904f60b7c76e8f57116e01f484e8cdb20d617cc2d5909f03d2157413680bd0002452411581a1237e2ac2060c00512a102fe20a8196817702dc049c09301760aac76e409380fa000c05d8edd02a2024c0d580051ec2192c0a689f318b22e2c84c85a310a641ac0ac8f571f161134711822902fa4032049c0930177382c0a88097017301f40018bb102d21bcc62c9283183e2c940d6911b0b46242205bc07d033e3c6a059c0351166095c19740a580fa068415840a180fa083408981a105ae401204fc0911dcd026609d80c4812f3d84001402b89f613f40f9802a811b092c23992e881130a2458e4085814a2c3203ed16d0005018e031864e80df061c1984067824605ac06f405f8372282200cc07f086a2c52001c00500ce006405b865700de01b403380a10c5601f433187250e5e000c0468270800701bc02f8003016e01b403e827102e23ea202fc07d014218ac03380b700de01b4068865700be09c2037c1cf00dd019e051806700de099405080fb09ca01f413880c1016e027c0e3817880cf09c405080fb09ca18ac03e80bf0ca2198c392806f00ce29c446880b680ef194418a406f80de02fa00cc085003101be138811f014201f403780b702ea01dc07d835d01e2019a03bc6510c56139418a406f8ca2030400c82e5010a03ec272809880d306ec130405f8d2a453c146806680b70014036405585ae067c0d9894a80931afc30c859f0b461aec09d86bd066e01fc17e92750b05010612681e31f1100fe11a8a7b00a100f60f88209092900be0f882090057061c0284023a01e0bbc753401b85de3a92008c1af04c100168af8011005e006c5789135000a45b416b839b08ce0e841c685530aba2b840118a93020a3d84015402f803600448b691eb182e191c332866f071a4e4401583648023016c23382c5025a006c1cd801b000a119c017803f002100be002801b005e0594090838d00822a4c09c80b3007a461a020c1dd032644dc12e8482807b05840a1402f872a006e27b8005005e45b401e804110aa20f444288eb0036205c4078be910e9010601e8d85005e45b4090800508ce01042c2804923d62434660837f0a8a062416b8aef0bd200540f790092056017c11789c8808300f458b803d1b0a00bc8b68121000a01040c4805505ae2bbc02f820d200d01566c2802f22be00140208189007a45b40908055041a2bc402f86b480ab0104233800500de36140178189007a45b409082d715de017c7fd8645020a04f4486805480bf2bbc3c48fc3032101066c2802f0082186448691eb000a281c02ac5ab071e1762020c005005e08347b090cb007a36148b6812108ce004402081050d6a1e2408980551be626b202ac1fd13b209241b7833b0f122bbc0c54041991e2a8c5af8b8d0176287201ec467005e00f429980490a6e010459140498b0a192c32386650209)))) (q (q (ReplayFast.packedGroup 6 0x5a40a640098dde0d22003c00701450006149800b017219bc332866d012e001401680290002026410282290c3e188c0f8802315ca35fc123808d089a042a000c0290002054c1068016800300a40168293001602e4332866d0072025c0028001229217a410282290b5607c40268009222a008c5728ac91ada02340618048802f00a404b801f002e00c40a48166803f054c05e801f027641a4041900a805300b400580b90cda00e401a80cf005204cc02e81a6806b440401b4029817219b40a18293001600d40b1802906a100d600280b90cda002c01c804f006e054c79a83a2805b025c702814902ed008e15a918901e200dc0bc400b801606dc0a790568017025c005811f1ce5002e0118137001602e4336802d0286028c509846d0082002c0518a13000a008c09b803503ee2c1c04c80390b0a025c0008651008e31c461784a11331011e0368f990b7214d458e4035804604dc00580a3142611b473f8b07017219b40168143012e001402080352152413c25090c5185d01068ba814904a222e201ac0ab0102029c070402d804604dc00580568047025c01188b701922ec2011c039000a002c02781308017025c016816480030004005809902b2058c05e8023017219b401a8097000a320c01689a90942310a01acccd13c900b65368c2d2381008e00580991936000409280b9026e19b401a80648017028c05a8b2b0016054c64982010182403a005c0970002052c00b80b5024a008c64d812d00c900060008039019e02e407f80050cda054c051802d0016011a000cc9b0072018c05d80a50082028406d80d7018e000405c866d05aa01ec0588f8910ba29b2058c0cd08da3df2000c0630176028c02080a11426000415980a5243611b40028e0880c7018c020c0a1056e452406d80c7012e088405c866d0082116c058801702e2008c02e8b90808319b405d8041014902c683880e520d9028605880a12202025c01c85e902e241c48368ffb022602ec072cc83000a09a483040b1807202c41e980638146018c76580b5800a025c01640b18bd2028c000c001016a02c42b68e1e814b083408980a4818b301c60785dd180102868a491011f1202e204cc0cf0071011e5838f1921d9007e05c866d0072033c0a9801f001741b4023800b201e0a3c041c91f02d900d68a480a1006e45040204031990a445424c402d990609a46214011892e126400881f08047026400fcedf0502423a00cc11d02360432004c023017a0064026801f010600b40518009046604ec13d80c4805b006401180bd003e0134041855d0049008e00c804d003e020c29f8035006200b414a88b903ea094c07280248033013400f808317b2174c01a802d12a6078c0f580d304420394011810105fa03bc2e984f11e9a14c400c821b1f5642ea077cbd90ba6254c069801f009a020c0f181eb044203940118103060212640d780e0804717a404b80170172028c0118f89024e43b4095906101de099c1348a9c81df005c1778ecc81930524642409985de04ec76d40638aba16aa02bc20d0261013607a80fd01de013402880050cde19b443e852517b2015c20b404d819203f4002887d0ab2007c0168031177e2f640778013006a22e408681f1009a47f2012c0a3004a0264707405786f6015c2ae855700c600e4039811711a6055c0f8804d020602ca062c2df1ded00963fe80c505be00920bec2f904fd017e1d4855300bd01f60b7804520050156154822902061132024c07d00a9000e0248002802701f4009414780fa051a003c07d000d05ee16d800282f30bac001417780fa31620bac07d142d05c603e81a082df01f40cf416d80fa2bba0b3c07d16cd059603e8b8a825301f4094416380fa2e920b0c07d0be1057e03e8bb882b701f45da415980fa4af20a9d4350005053603e8b24829701f478b414380fa3f8209fc07d1f5d04e67978002826f3ce4001413380fa2052097c07d11e504b603e92a4824b01f493c411f80fa307a08cca070005045603e946a821701f4a294107982a000a082d23b0005040e18b80028203191400140ff8d0a000a07dc07d16f903e603e8b7a81e301f41ac40e780fa2e3a072c07d05b9038603e81d681bf01f44a640dd80fa255206ac07d1729034e2cf8002819f168c00140bd80fa0b5a05dc5a5000502e688c8002816f01f448d40ad80fa2e2204ec07d173501a603e8b3080a3191c001404f8aba2542006c00d000500ae0158c27009e014403480958b8e30ea034c0690056309c0278051800601f400b8317185e028c4bc8f65060601445dc82d715063b4c0fe83b320050146001868500a203e2034c0030056309c00b804f0146080418b89790a8e01a41818bb112a23ab2034c0030ca201842dc844f186e3c4404782c116921e5417090d70e8e50ec61d4061958e000a028cbb10d7900ae03e8b7d009e014419c802b06bd014603e80510a3201b40278b7d0c5a0b1c291935506761e4c3a18361014601f45dc8b491876171c0694051802e013c001831712f201f45be806100562b7c1b080a300fa0af45dc8b490dd20394172832f187605cc0c38ef117ba090c824402b80fa14640368b7d0e821dcc6bb852103e207cc27d802b00a205cc5858b48809f2bdc0018017062e24fc034804f094242b403e804f00d214640368acb0006005c18b893f09420cec291878b253e) (q (ReplayFast.packedGroup 6 0x17340294031804626a200fc0130146162c29a82ce8027028c009800b006e034c58e40138062004c0068b168027004c0008b2a8027001401c856300622c5c57b80130046007c49f40398ac600e45958001004624fc022c303007f00fc092889d1df900fe84187ff1da900f62d5800a8073002c01b80050176008c734893e806f2c5c018c003009600c452087a9163900c6002800b00322bdc01b803109ba097a018c00b0b0a00c201bc00515ee002c2c28ae709ca00c67868b22804f033c005402189fa25da00fc00b017617541818091015e00762f48efc8023007c467800b804601cc010800b127e26a4008892b014605bc0fe8deb0312252a008c0050022175400589a90ca226444bc806d127e00844d180d11aa203b44a5803f001a0072010c00b01b90046002800b127e26a44bc8999053e00444b684e501c50046002800b133224fc4d4829f0ca200440b78e75025201840368290802300140058999127e26a414f865101ba175c0ed894b02f601b4007812119de2f5a007c5d7015613e409f819902ea05dc0598e7f0102029c698400b80e6001400886510016003c091862d00da0084a41803680430014007800b024603ec042806d002219440138c2f0baa03440108b491de203b2013c005014601b432880fb0c5a080468f8b4905ca009c3ea8339066201bc0b984fd0195009e0028094802300140058027001d002e0028af70016004459580eb009500460398b0d0942002c19c82e5066200e4595400b800a05440398b0d15ee028c25080110606002c00180888023000c002807300da2c345958af70942003458b815101462c742c583dd02c20042005c05100163bea007c005001e028c5958af7009600c4561803d060602449ca8ade807b0014595804b067619444d7807300da1f540068f4a806300140078af7165600f41728073161a12845028030807b0014039806d001e00145958651009626bc52080a306862142018c1f3006200f201fc1f305ca00f632d81f1030e08d4118803e8063001403681510636061c01e8114801f0014022865100e601b40078031014600340238c2f04023ddc5eb404789420134502816b09f607c436c8e2f092900c600780730146009600280c300da0c0c033815d01261b6436e89650e3a1d040188bdd05ee07dc09f400f80e601143288025008e003a012c0050146309c036802501e6030c100800d18e1011e00280730146309c0368047009e31c413582ac809f01cc0688e9a808f01cc00690b718f50116002809d00e601b40a880a31886320c250816b00ce1cec1818361001a3c8c11e8044804b050430286072385006e07f809a8027248c0254001800200642c285dd0ac6194459180130176028c06a801504021ea45588d1f25160152009c01b0bba2c8c00980010b0a03540518ab106060b0c0fe82410dfa1cfc1b0401b80464802009c0230ac648142b18001008e004c00d80230bba028c00280248037158c0008047002617740518303009e006c8a4832f01aa0cec5b440138046006404386f307662274009826f0e620412027c0570ada013c75f40579dd6013e00280910ac64162023c0470bba00040518339003216142b1865101aa4a2c02780bb002a06145588055800a30ec40981fb0189013e002802313460c0c59180d5067230ec091804f156226e47db404f8246024400c8563020a008c2ea80af00be3a0a023c5dd0002028c19c8b2300460b8c06a89a312e22ac41ae8c07008e078405d80051876139404886e2808f17347884001808e028c0278273000a17742b185db004630ec3c389a302460c0c00081f707660bdc743872305ea1d8c1518c06800330ec4d180a30606048c139856317623acc09a8e8703fa00045308ab0809f0034023401189f613f40f88a8f00221252026c4a100ea4b32023c0050146011c2ee8563002a30ec011878700e6268c100812313664bac250873b0f16091496640478146001407d804704e60124011830301222ec477d404980460372023c04b000a01cc056802301ba03ec2508123001a039c2c58201203601160358fa2805300340484025934630ec181809e80030154000401b85f2000200cc1010001004617f80008007001400180290021000e0008011019e1bdc0018001000a004406780d3020207ec10f80bd008e1bdc081805f0036006418080248037000408180bd02de011403e801b2009011e002801101a6033c02383a2803f007c00040478002004406781030dee000c080816709e2103c09e40038006000201bc0fb006e508a020d38d03f500f6068806b027d00e60b98409030d00de07d803582222a0a015c02b12f900c607d8a8302220d82008c00100a203fc08180b302ee00441809284805b0c0c7418e790122057a00cc02d0062034c00c820d017a1614311803514720c441b48037053a1504097925104f100de0458000806b000400c80d3041a02f417e8034805b006400080bd01a60834016817d006b01640514031800200b408080bf0f7e00a2016c6bf25321a9a00cc497005a034c0a38019085601c441b40198c3e186c01684f30062066400c81c1049600f2018c001005a186c08c80d30202051c12d80a904fa0df4084402d8002033c069810302ca059c06c80050053033c06983a28047040c000401f820605ba00bc0ff0b8a13cc0d1400b8de6) (ReplayFast.packedGroup 5 0x55402f4001804600040098009001e158c005803d0bd2005400e80111925007600c81fb07a61b0a008ce1b002200742728bfe803b0014617401194be18b403b870f021e322c5b087e5061d00060028009001a0004008801d01a23b14229802b04d2264200ec5d5001a02bc2b181390bd248143614011800a000400485d5001a158c04880c3015e04e48308a76800300242ea800d0022028c00680130012007c1818563004200040068bb100390086002806d001a0c0c0338c42803f26a40028019003e01b40068979132203440aa87311d8a00840f9401f8baa0034008c0af0d7e04e2004c0091572004c00780090146008c0b881fd000a002c2c2803b192600c417b800d0e420c0c7fa40098146006400f80010ca2158c009802d001200340118011028a0ce419d8029129650ac1728079217e1374074892a805302440224011801a158c0ad801100520c0c00e4009805a007c0078013004605b40198123001100ce00789988013004c00492b705ed00b6019801f0002004c011802d02460372016c005017a00342b18013006a07dc0fe80b701220c0c01f8011005a3bf4707844d12b500d606e8005017a00342b18091060600fc008802d1d5e11345c291b7042500ce00780e6803f028c0028033003e2d2400c800501f600040078563285608344fe80bd006a31da019c00501f6004c19d8ad51505007e009801f006e00cc0028992806f001437080128067001407d80010c72304c3288035028a0ce45a48a8305ca03a426f806e803f00145ee400f800a003c01990c5000a003c07d801f0002004c31c80a30402304c2c580330ca2023c2dc87950582435c3a382e1006e2f6c0218b34806f001485085cd0002014c1f784df01ed00ce0518019000a003c07d801f000218e4009858b0402304c019822703f62d1c66b894f06720f6403f40338032001400780fb003e000400986390402304c113800501f61ea4524401f801e0014621400f8032151c00980a3003e04840918023006600e4497803712de13e4113800f03f602ac09f819903ba39fc0e0824a806f004c05182010b16139401b40398032008c100858b0b9e3a04788879f12961c9411382f1059625ba019c0190046004c00f81230146162c3288033044e204c4b640338072000431c80230026007c09180a30402252c0198c130e424f3c05b40398032007c090803909f207ec05581a9033100e600086390046004c00f8123014608042c58039129600cc609872101be1d2c34c403980021944009801f0246028c100858b05ca00e40bd85c507de44bc19c84dd00dd00e6002806d0ca2008c4098ba912d5006600c800a806f))) (q (ReplayFast.packedGroup 3 0x8240178107167900660008005000231d400c805b002a004c09180468033000400840158002326a007c003000e041c225801b035e143c06c91c1001d0046011899e801b122464d4007801a000e01180030016034c000899f0022000c00580d3014600041818005012205545d88139000e02f476a40118006002c069800118ea000c011800b01a6004c0518001000a267c09180248007000c01e400f80320102002c005186d002600980e70012028c00580190b0a089c0348af501a9002600280e701f6004c07c80a30302048c0244001801e00040738005000203ec051800d0016004c01180491762048c18180911d06) (q (ReplayFast.packedGroup 1 0x161400a8651002600240918df30036003c39d835f001a321c00b85b8801f001c00980a30e3a1c3c17b8e1b040207f40078aa08037000c27984dd09ca) (ReplayFast.packedGroup 0 0x18027000200140088007000218ac00c800b0146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39495 : (runProg 6 (evenMask 217) (s39495,get4 s39495 0) p39495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4038 u56 56) u120 120),Z7516,(R u1 Z3 1)⟩,⟨Z879,(R Z5155 u84 84),Z879,Z879⟩,⟨Z1928,(R (R Z5744 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6536 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z189,Z4416,(R Z7728 u108 108),Z189⟩,⟨Z1115,(R Z5273 u117 117),Z1115,Z1115⟩,⟨Z2159,(R (R Z5850 u56 56) u120 120),Z2159,Z2159⟩,⟨(R Z3234 u64 64),Z6743,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4723 u56 56) u120 120),Z387,Z387⟩,⟨(R u91 Z1375 91),(R Z5392 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,(R Z6064 u28 28),Z2415,Z2415⟩,⟨Z3519,Z6884,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z629 78),Z4877,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1703 65),Z5625,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2664 u99 99) u123 123),Z6358,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3754,(R Z7091 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨(R u91 Z954 91),(R Z5181 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1987 7),Z5768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6594,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,(R (R Z4542 u56 56) u120 120),(R (R Z7763 u28 28) u108 108),Z270⟩,⟨(R u7 Z1146 7),Z5298,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2255,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2255,Z2255⟩,⟨Z3341,Z6793,Z3341,Z3341⟩⟩,⟨⟨Z440,Z4774,Z440,Z440⟩,⟨(R Z1469 u30 30),(R (R Z5411 u90 90) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6126,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3568,Z6905,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R Z4897 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1758 98),Z5661,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2695,Z6398,Z2695,Z2695⟩,⟨Z3784,(R Z7167 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),(R (R Z7614 u99 99) u108 108),(R u1 Z40 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2053 u56 56),(R (R Z5786 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6658 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4588 u127 127),(R Z7830 u99 99),(R u71 Z318 71)⟩,⟨Z1187,(R (R Z5336 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2318,Z5984,Z2318,Z2318⟩,⟨Z3388,Z6815,Z3388,Z3388⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4816,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1568,(R (R Z5539 u56 56) u120 120),Z1568,Z1568⟩,⟨(R u121 Z2547 121),Z6178,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z6972 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z5075 u84 84) u90 90),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1826,(R Z5692 u127 127),Z1826,Z1826⟩,⟨Z2744,Z6442,Z2744,Z2744⟩,⟨Z3858,(R Z7255 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4310 u90 90) u127 127),(R Z7671 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),Z5250,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2089 57),(R Z5831 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),Z6702,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4682 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5366 u90 90),Z1235,Z1235⟩,⟨(R u62 Z2360 62),Z6022,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,(R Z6846 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z574,(R (R Z4846 u56 56) u120 120),Z574,Z574⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5574 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6244,Z2608,Z2608⟩,⟨Z3691,(R (R Z7018 u99 99) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5114 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z5716 u127 127),Z1893,Z1893⟩,⟨Z2839,(R Z6494 u28 28),Z2839,Z2839⟩,⟨Z3880,(R Z7381 u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4046 u127 127),Z7521,(R u1 Z9 1)⟩,⟨Z909,(R (R Z5168 u84 84) u117 117),Z909,Z909⟩,⟨Z1954,(R Z5748 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R Z6550 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,(R (R Z4459 u56 56) u120 120),(R (R Z7737 u28 28) u108 108),Z194⟩,⟨(R Z1124 u94 94),Z5285,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u98 Z2167 98),(R Z5856 u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3306 126),Z6750,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4751 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5396 u90 90) u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2427 u43 43),Z6078,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3527,Z6889,Z3527,Z3527⟩⟩,⟨⟨Z644,(R Z4882 u127 127),Z644,Z644⟩,⟨(R u98 Z1743 98),(R (R Z5635 u56 56) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2669,(R Z6364 u28 28),Z2669,Z2669⟩,⟨Z3758,(R Z7114 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4186 u84 84) u127 127),Z7586,(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6632 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4559,(R Z7780 u99 99),(R u78 Z290 78)⟩,⟨(R u71 Z1161 71),(R Z5302 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,(R Z5926 u99 99),Z2259,Z2259⟩,⟨Z3357,(R Z6799 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z467 78),(R Z4780 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1484,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1484,Z1484⟩,⟨(R u80 Z2489 80),Z6136,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3591,Z6920,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u98 Z1762 98),(R Z5668 u117 117),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6408,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,Z7203,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4251 u127 127),Z7622,(R u65 Z63 65)⟩,⟨Z1032,Z5225,Z1032,Z1032⟩,⟨Z2061,Z5818,Z2061,Z2061⟩,⟨(R (R Z3120 u108 108) u123 123),Z6668,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4639 u56 56) u120 120),Z7842,(R u71 Z322 71)⟩,⟨Z1203,(R (R Z5348 u90 90) u117 117),Z1203,Z1203⟩,⟨Z2332,(R Z5992 u28 28),Z2332,Z2332⟩,⟨Z3415,(R Z6819 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4822 u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1579 u27 27),(R (R Z5548 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2581 u34 34),Z6190,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3644,Z6980,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1836,(R (R Z5699 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u62 Z2780 62),(R Z6456 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3862,(R Z7275 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4379,(R (R Z7690 u28 28) u99 99),Z141⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z6713,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4688,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5371 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2380 126),Z6029,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R Z6864 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z583 80),Z4853,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1641,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1641,Z1641⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,⟨Z3710,Z7024,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R Z5128 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z5728 u117 117),Z1898,Z1898⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6506 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3885,(R Z7494 u99 99),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4139 u84 84),(R Z7529 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5172 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1963 98),(R Z5752 u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2950 121),(R Z6562 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4504 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5289 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u107 Z2228 107),(R (R Z5860 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,Z6755,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4761 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5402 u90 90) u127 127),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u107 Z2434 107),Z6092,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,(R Z6894 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4886 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u98 Z1750 98),(R Z5642 u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2676,(R Z6376 u99 99),Z2676,Z2676⟩,⟨Z3763,(R Z7153 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4197,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨Z976,(R Z5194 u90 90),Z976,Z976⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6642 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4577 u56 56) u120 120),(R (R Z7819 u99 99) u108 108),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2264 u43 43),Z5960,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3375,Z6803,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z479 78),(R Z4787 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1496 u94 94),(R (R Z5518 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2501 u108 108),Z6152,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3608,Z6929,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5680,Z1788,Z1788⟩,⟨Z2722,(R Z6412 u28 28),Z2722,Z2722⟩,⟨Z3818,(R Z7217 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4266 u90 90),(R Z7633 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1049,(R (R Z5232 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2074,(R Z5822 u127 127),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6674 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4645 u127 127),(R Z7851 u108 108),(R u71 Z327 71)⟩,⟨Z1210,(R Z5355 u90 90),Z1210,Z1210⟩,⟨Z2342,(R Z6004 u99 99),Z2342,Z2342⟩,⟨Z3425,Z6833,Z3425,Z3425⟩⟩,⟨⟨Z546,Z4832,Z546,Z546⟩,⟨(R u91 Z1584 91),Z5561,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2586 u34 34),Z6200,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3651,Z6990,Z3651,Z3651⟩⟩,⟨⟨(R u80 Z802 80),(R Z5104 u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u98 Z1857 98),(R Z5707 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2792 62),Z6472,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,Z7284,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,Z4392,(R Z7696 u28 28),Z162⟩,⟨(R Z1098 u30 30),(R Z5264 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5840 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),Z6720,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4699 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5376 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z6040,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z6868 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z596 u108 108),Z4861,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u80 Z1651 80),(R (R Z5595 u56 56) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2634,(R Z6280 u108 108),Z2634,Z2634⟩,⟨Z3727,Z7040,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z854 65),(R Z5141 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5732,Z1919,Z1919⟩,⟨(R (R Z2876 u120 120) u127 127),Z6514,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3982,Z7500,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4170 u84 84),(R Z7557 u108 108),(R u65 Z19 65)⟩,⟨(R Z938 u27 27),(R (R Z5177 u84 84) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1977,(R Z5764 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4526,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5293,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R Z5866 u56 56) u120 120),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3328,Z6765,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R Z4768 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1439,(R Z5406 u90 90),Z1439,Z1439⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3550,Z6898,Z3550,Z3550⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4891 u56 56) u120 120),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u98 Z1754 98),(R (R Z5650 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2686,Z6384,Z2686,Z2686⟩,⟨Z3778,(R Z7159 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,Z4215,(R Z7595 u28 28),Z35⟩,⟨Z983,(R Z5198 u90 90),Z983,Z983⟩,⟨(R u71 Z2023 71),(R Z5782 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z6650 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4582,(R Z7824 u99 99),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2304,Z5974,Z2304,Z2304⟩,⟨Z3382,(R Z6808 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4792 u90 90),Z493,Z493⟩,⟨Z1553,Z5535,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6162,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z6957,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5069 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨Z2738,Z6428,Z2738,Z2738⟩,⟨Z3830,(R Z7244 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7641,Z88⟩,⟨Z1060,(R Z5243 u117 117),Z1060,Z1060⟩,⟨(R Z2080 u120 120),(R Z5827 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6688,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4663 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5361 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2348,(R Z6014 u108 108),Z2348,Z2348⟩,⟨Z3433,Z6838,Z3433,Z3433⟩⟩,⟨⟨Z561,Z4841,Z561,Z561⟩,⟨(R Z1603 u127 127),(R (R Z5569 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u98 Z2598 98),Z6224,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3675,(R Z6999 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z811,(R Z5109 u84 84),Z811,Z811⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R (R Z2821 u117 117) u120 120),Z6484,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3876,(R Z7322 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4409 u56 56) u120 120),(R Z7716 u99 99),Z166⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨Z2136,(R Z5846 u127 127),Z2136,Z2136⟩,⟨Z3230,Z6737,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1369 91),(R Z5380 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6054,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4865 u56 56) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5604 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z6350,Z2652,Z2652⟩,⟨Z3737,Z7066,Z3737,Z3737⟩⟩,⟨⟨Z866,(R Z5149 u84 84),Z866,Z866⟩,⟨(R Z1923 u117 117),Z5736,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),Z6524,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4028,Z7510,Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4039 u56 56) u120 120),Z7517,(R u1 Z5 1)⟩,⟨Z882,(R (R Z5156 u84 84) u127 127),Z882,Z882⟩,⟨(R Z1945 u34 34),Z5745,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2942 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4419 u127 127),(R Z7729 u108 108),(R Z190 u84 84)⟩,⟨Z1118,(R (R Z5274 u56 56) u120 120),Z1118,Z1118⟩,⟨(R Z2160 u34 34),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R Z3235 u64 64),(R Z6744 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4724 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R (R Z5393 u90 90) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2417,Z6068,Z2417,Z2417⟩,⟨Z3521,Z6885,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z631 78),(R Z4879 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6359,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3755,Z7096,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7581 u99 99),(R u65 Z24 65)⟩,⟨Z956,(R (R Z5182 u84 84) u127 127),Z956,Z956⟩,⟨(R u7 Z1990 7),Z5769,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6596,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4543 u56 56) u120 120),(R (R Z7764 u28 28) u108 108),(R Z272 u14 14)⟩,⟨(R u7 Z1148 7),(R Z5299 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,(R (R Z5871 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3351,Z6794,Z3351,Z3351⟩⟩,⟨⟨Z456,Z4776,Z456,Z456⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6128,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3569,Z6906,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1759 98),(R Z5662 u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2700,Z6400,Z2700,Z2700⟩,⟨Z3789,(R Z7168 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4243 u56 56) u120 120),(R Z7615 u99 99),(R u1 Z41 1)⟩,⟨Z1023,(R Z5206 u90 90),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6660 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4624,(R Z7832 u99 99),(R u71 Z319 71)⟩,⟨Z1193,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨Z2319,Z5986,Z2319,Z2319⟩,⟨Z3390,Z6816,Z3390,Z3390⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4818,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1569,(R Z5541 u127 127),Z1569,Z1569⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,Z6973,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5078 u84 84) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1827,Z5693,Z1827,Z1827⟩,⟨Z2745,Z6448,Z2745,Z2745⟩,⟨Z3859,(R Z7261 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4311 u90 90) u127 127),Z7676,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),Z5251,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2100 57),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6704,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4683 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5367 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2362 62),Z6024,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z6847 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z577 80),Z4847,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1637,(R Z5576 u127 127),Z1637,Z1637⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3696,(R Z7019 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R Z5119 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5725,Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R Z6496 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3881,(R Z7388 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4121 u84 84),(R (R Z7524 u28 28) u99 99),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1957 98),(R (R Z5749 u117 117) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2946 57),(R Z6552 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R Z7739 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5286,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u98 Z2171 98),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6751,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4752 u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5397 u90 90),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u107 Z2428 107),Z6080,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3528,Z6890,Z3528,Z3528⟩⟩,⟨⟨Z651,Z4883,Z651,Z651⟩,⟨(R u98 Z1744 98),Z5636,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2670,Z6366,Z2670,Z2670⟩,⟨Z3759,(R Z7132 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4187 u84 84) u127 127),Z7587,(R u65 Z28 65)⟩,⟨Z971,(R (R Z5188 u84 84) u117 117),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z5773 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6636 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z293 78),Z4567,Z7785,(R u78 Z293 78)⟩,⟨(R u71 Z1163 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2260,Z5947,Z2260,Z2260⟩,⟨Z3359,Z6800,Z3359,Z3359⟩⟩,⟨⟨Z470,(R (R Z4781 u56 56) u120 120),Z470,Z470⟩,⟨Z1485,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1485,Z1485⟩,⟨(R u80 Z2490 80),(R Z6142 u99 99),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3593,(R Z6922 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4903 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u98 Z1763 98),(R (R Z5669 u56 56) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6409 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,Z7204,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4260 u90 90),(R Z7623 u108 108),(R u65 Z64 65)⟩,⟨Z1044,Z5227,Z1044,Z1044⟩,⟨Z2067,(R Z5819 u117 117),Z2067,Z2067⟩,⟨(R (R Z3121 u108 108) u123 123),Z6669,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4640 u56 56) u120 120),(R Z7843 u108 108),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2334,Z5994,Z2334,Z2334⟩,⟨Z3420,(R Z6822 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4823 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1580 91),(R Z5550 u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,Z6192,Z2582,Z2582⟩,⟨Z3645,Z6983,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1837,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1837,Z1837⟩,⟨(R u62 Z2781 62),Z6460,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,(R Z7276 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z158,Z4380,(R Z7692 u28 28),Z158⟩,⟨Z1082,Z5260,Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z6717,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4692 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5372 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2382 126),Z6030,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,(R (R Z6865 u99 99) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u80 Z584 80),(R Z4855 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1642 80),(R (R Z5583 u117 117) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2630,(R Z6268 u99 99),Z2630,Z2630⟩,⟨Z3712,Z7026,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5134 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R (R Z5729 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6508 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3886,Z7496,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4144 u84 84),(R Z7530 u28 28),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R (R Z5174 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1966,Z5761,Z1966,Z1966⟩,⟨(R u121 Z2951 121),(R Z6568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4514,(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3322,(R Z6757 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4762 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1426 91),(R Z5403 u90 90),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u107 Z2438 107),Z6094,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4887,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u98 Z1751 98),(R (R Z5644 u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2680,Z6378,Z2680,Z2680⟩,⟨Z3764,(R (R Z7154 u99 99) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨Z977,(R Z5195 u90 90),Z977,Z977⟩,⟨(R u71 Z2013 71),(R Z5778 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6644 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4578 u56 56) u120 120),(R Z7821 u99 99),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5308 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u43 43),Z5962,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3376,Z6804,Z3376,Z3376⟩⟩,⟨⟨Z481,(R Z4788 u90 90),Z481,Z481⟩,⟨(R Z1497 u94 94),(R (R Z5529 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2507,(R Z6154 u108 108),Z2507,Z2507⟩,⟨Z3610,Z6931,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u43 43),(R (R Z5684 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2723,Z6416,Z2723,Z2723⟩,⟨Z3821,(R Z7220 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u90 90),Z7634,(R u65 Z69 65)⟩,⟨Z1050,(R Z5234 u127 127),Z1050,Z1050⟩,⟨(R Z2077 u120 120),Z5823,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6680,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4646 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5356 u90 90),Z1222,Z1222⟩,⟨Z2344,Z6006,Z2344,Z2344⟩,⟨Z3427,Z6834,Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z4834 u117 117),Z548,Z548⟩,⟨(R u91 Z1585 91),(R Z5562 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2589 98),(R Z6208 u99 99),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3661,(R (R Z6994 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u80 Z803 80),(R Z5105 u84 84),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u98 Z1860 98),Z5709,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u126 Z2815 126),Z6476,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3873,Z7285,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z163,Z4399,(R Z7713 u99 99),Z163⟩,⟨(R Z1101 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5842 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z6724 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4707 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6046,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3500,(R Z6874 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4862,Z599,Z599⟩,⟨(R u80 Z1652 80),Z5600,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2635,Z6284,Z2635,Z2635⟩,⟨Z3732,(R Z7043 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5144 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5733,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6516,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4004,(R Z7502 u28 28),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4171 u84 84),(R Z7562 u108 108),(R u65 Z20 65)⟩,⟨Z940,(R Z5178 u84 84),Z940,Z940⟩,⟨(R u7 Z1981 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,Z4528,(R Z7760 u28 28),Z247⟩,⟨(R u7 Z1141 7),(R Z5294 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3331,Z6766,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z430 65),Z4771,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2459,Z6116,Z2459,Z2459⟩,⟨Z3563,Z6899,Z3563,Z3563⟩⟩,⟨⟨Z705,Z4892,Z705,Z705⟩,⟨(R u98 Z1755 98),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2689 u56 56),(R Z6386 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3780,(R Z7163 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4226,(R Z7596 u28 28),(R u1 Z36 1)⟩,⟨Z986,(R Z5200 u90 90),Z986,Z986⟩,⟨Z2030,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2030,Z2030⟩,⟨Z3071,(R Z6652 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4584,(R Z7825 u99 99),(R u7 Z315 7)⟩,⟨Z1177,(R Z5312 u127 127),Z1177,Z1177⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3384,(R Z6811 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u27 27),(R Z4793 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1557,Z5536,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z6164,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R Z5689 u117 117),Z1823,Z1823⟩,⟨Z2740,Z6432,Z2740,Z2740⟩,⟨Z3833,Z7246,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7645 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R (R Z5244 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z2081 u120 120),(R Z5828 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6694 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4664 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R (R Z5362 u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2351 62),(R Z6016 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,(R (R Z6841 u28 28) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4842,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1606,Z5570,Z1606,Z1606⟩,⟨Z2599,Z6228,Z2599,Z2599⟩,⟨Z3677,Z7003,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),(R Z5110 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5713 u117 117),Z1879,Z1879⟩,⟨Z2825,Z6486,Z2825,Z2825⟩,⟨Z3877,(R Z7343 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4411 u56 56) u120 120),Z7721,Z182⟩,⟨Z1109,Z5270,Z1109,Z1109⟩,⟨Z2140,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2140,Z2140⟩,⟨Z3231,(R Z6738 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1370 91),(R (R Z5381 u90 90) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2401,Z6056,Z2401,Z2401⟩,⟨Z3506,(R Z6879 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z623 u14 14),Z4866,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5605 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2660 u99 99) u123 123),Z6352,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3738,Z7082,Z3738,Z3738⟩⟩,⟨⟨Z869,(R Z5150 u84 84),Z869,Z869⟩,⟨Z1924,(R Z5737 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6526,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4033 u117 117),(R Z7512 u28 28),(R Z4033 u117 117),(R Z4033 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4040 u56 56) u120 120),(R Z7518 u108 108),(R u1 Z6 1)⟩,⟨Z887,(R Z5165 u84 84),Z887,Z887⟩,⟨(R Z1949 u34 34),(R Z5746 u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2943 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4448,Z7732,(R Z191 u84 84)⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨(R Z2161 u34 34),(R Z5852 u127 127),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 Z3302 126),Z6745,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4725 u56 56) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2423 u43 43),(R Z6074 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4880 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u98 Z1740 98),(R Z5628 u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2666,Z6360,Z2666,Z2666⟩,⟨Z3756,(R Z7097 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7583,(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R (R Z5183 u84 84) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1992 7),(R Z5770 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6600,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4544 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),(R u78 Z287 78)⟩,⟨(R u7 Z1149 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2257,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2257,Z2257⟩,⟨Z3352,Z6795,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u14 14),Z4778,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R (R Z5413 u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2482,(R Z6130 u28 28),Z2482,Z2482⟩,⟨Z3570,(R Z6910 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4900 u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1760 98),Z5664,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2706,Z6404,Z2706,Z2706⟩,⟨Z3799,(R Z7169 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4244 u56 56) u120 120),(R Z7616 u99 99),(R u1 Z43 1)⟩,⟨Z1027,(R (R Z5207 u90 90) u127 127),Z1027,Z1027⟩,⟨Z2057,(R Z5788 u127 127),Z2057,Z2057⟩,⟨Z3115,Z6664,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),Z4626,Z7835,(R u71 Z320 71)⟩,⟨Z1196,(R Z5344 u90 90),Z1196,Z1196⟩,⟨Z2320,Z5988,Z2320,Z2320⟩,⟨Z3412,Z6817,Z3412,Z3412⟩⟩,⟨⟨(R u91 Z522 91),Z4819,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1574 u27 27),Z5544,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2556 u117 117),Z6184,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,Z6976,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z5080 u84 84) u90 90),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1828,(R (R Z5695 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2772,Z6450,Z2772,Z2772⟩,⟨Z3860,(R Z7273 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4312 u90 90) u127 127),(R Z7683 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5255 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z5833 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3195 126),Z6708,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4684 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5369 u90 90) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 Z2365 62),Z6026,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,(R Z6849 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z578 80),(R Z4848 u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1638 80),(R Z5577 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2619,Z6252,Z2619,Z2619⟩,⟨Z3707,(R Z7020 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z5726,Z1895,Z1895⟩,⟨(R Z2849 u56 56),Z6498,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3882,Z7490,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4124 u84 84),(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5170 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1961 98),(R (R Z5750 u56 56) u120 120),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z2947 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4488,(R (R Z7749 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5287,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u98 Z2180 98),(R Z5858 u117 117),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3318,Z6753,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4754 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2429,Z6084,Z2429,Z2429⟩,⟨Z3530,(R Z6891 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4884,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u98 Z1746 98),(R Z5639 u117 117),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2674,Z6368,Z2674,Z2674⟩,⟨Z3760,(R (R Z7133 u28 28) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4191 u90 90),(R Z7588 u28 28),(R u65 Z29 65)⟩,⟨Z973,(R (R (R Z5190 u56 56) u84 84) u120 120),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z5775 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6638 u99 99) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z296,(R Z4575 u117 117),(R Z7787 u108 108),Z296⟩,⟨(R u71 Z1165 71),Z5305,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,Z5954,Z2261,Z2261⟩,⟨Z3372,Z6801,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z473 78),Z4782,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1487,(R (R Z5417 u90 90) u127 127),Z1487,Z1487⟩,⟨(R u80 Z2495 80),(R Z6144 u99 99),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3595,Z6923,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5059 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u98 Z1764 98),Z5670,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6410 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3806,(R Z7208 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4263 u90 90),(R Z7628 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1046,Z5229,Z1046,Z1046⟩,⟨Z2069,(R (R Z5820 u56 56) u120 120),Z2069,Z2069⟩,⟨(R Z3123 u108 108),Z6670,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),Z4642,(R Z7844 u108 108),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R Z5352 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2336,Z5996,Z2336,Z2336⟩,⟨Z3422,(R Z6829 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4827,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1581,Z5559,Z1581,Z1581⟩,⟨(R Z2584 u34 34),(R Z6194 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3647,(R Z6985 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z5086 u84 84) u90 90),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1838,(R (R Z5705 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u62 Z2789 62),(R Z6466 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3864,Z7281,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,Z4382,(R (R Z7693 u28 28) u108 108),Z160⟩,⟨Z1088,Z5261,Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z5837 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),Z6718,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5374 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6031,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3489,(R Z6866 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z586,(R (R Z4856 u56 56) u120 120),Z586,Z586⟩,⟨(R u80 Z1649 80),(R (R Z5584 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2632,Z6272,Z2632,Z2632⟩,⟨Z3713,(R Z7032 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z5730,Z1908,Z1908⟩,⟨(R (R Z2874 u117 117) u120 120),Z6510,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z3903 u84 84),(R Z7497 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),(R Z7547 u99 99),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1969 98),Z5762,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2952 121),(R Z6574 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4515,(R Z7754 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5291 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3323,Z6759,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1427 91),(R (R Z5404 u90 90) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u107 Z2440 107),Z6100,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3546,Z6896,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4888 u127 127),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u98 Z1752 98),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2681,Z6380,Z2681,Z2681⟩,⟨Z3775,(R Z7155 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4203,(R (R Z7593 u28 28) u108 108),(R u65 Z33 65)⟩,⟨Z980,(R Z5196 u90 90),Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z5779 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6646 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4579 u56 56) u120 120),(R Z7822 u99 99),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z5964,Z2295,Z2295⟩,⟨Z3378,Z6805,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z484 78),(R Z4789 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1498 u94 94),Z5532,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6156 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z6950,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u43 43),Z5685,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2729,(R Z6422 u99 99),Z2729,Z2729⟩,⟨Z3823,Z7227,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4292 u90 90),Z7637,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1051,Z5239,Z1051,Z1051⟩,⟨Z2078,(R Z5824 u117 117),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6682,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4647 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z5359 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3428,(R Z6835 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z550,(R (R Z4835 u56 56) u120 120),Z550,Z550⟩,⟨(R u91 Z1590 91),(R (R Z5563 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2592 98),Z6212,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3663,(R Z6995 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z804 80),(R Z5107 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨(R u126 Z2816 126),(R Z6478 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3874,(R Z7288 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z164,Z4400,(R (R Z7714 u99 99) u108 108),Z164⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z6734,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4708 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1312 u28 28),(R (R Z5378 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2391 126),Z6048,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6875,Z3501,Z3501⟩⟩,⟨⟨Z615,Z4863,Z615,Z615⟩,⟨(R Z1654 u94 94),Z5601,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2643,Z6288,Z2643,Z2643⟩,⟨Z3733,Z7044,Z3733,Z3733⟩⟩,⟨⟨Z859,(R (R (R Z5145 u56 56) u84 84) u120 120),Z859,Z859⟩,⟨(R Z1921 u117 117),(R Z5734 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2933 57),(R Z6518 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4010,Z7503,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u84 84),Z7566,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R (R Z5179 u84 84) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1984 7),Z5766,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),(R Z6588 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4540 u117 117),(R Z7761 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2253,(R Z5868 u127 127),Z2253,Z2253⟩,⟨Z3333,Z6768,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),Z4772,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨(R Z2475 u64 64),Z6120,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3564,Z6900,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4893 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1756 98),Z5653,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2691 u56 56),Z6392,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3782,Z7164,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R Z7612 u99 99),(R u1 Z37 1)⟩,⟨Z989,(R Z5201 u90 90),Z989,Z989⟩,⟨Z2041,(R Z5784 u117 117),Z2041,Z2041⟩,⟨(R Z3092 u64 64),Z6654,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4586 u127 127),(R (R Z7827 u99 99) u108 108),(R u7 Z316 7)⟩,⟨Z1182,(R Z5330 u90 90),Z1182,Z1182⟩,⟨Z2313,Z5978,Z2313,Z2313⟩,⟨Z3385,Z6813,Z3385,Z3385⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4795 u90 90) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1562,Z5537,Z1562,Z1562⟩,⟨(R u121 Z2541 121),Z6168,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z6964 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5071 u84 84),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1824,(R (R Z5690 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2741,(R Z6436 u108 108),Z2741,Z2741⟩,⟨Z3835,(R Z7252 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u90 90),(R Z7647 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),Z5247,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2082 u120 120),(R (R Z5829 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3181 62),(R Z6696 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4680 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5363 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),Z6018,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z6843 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4843,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5572,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2602 98),Z6232,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3689,(R Z7016 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5111 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R (R Z5714 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2836,Z6488,Z2836,Z2836⟩,⟨Z3878,(R Z7357 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4412 u56 56) u120 120),(R Z7723 u108 108),Z185⟩,⟨Z1112,Z5271,Z1112,Z1112⟩,⟨Z2149,(R Z5848 u117 117),Z2149,Z2149⟩,⟨(R Z3232 u64 64),Z6739,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4716 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1372 91),(R Z5390 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2404,Z6058,Z2404,Z2404⟩,⟨Z3512,(R Z6880 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z625,(R Z4867 u127 127),Z625,Z625⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5614 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2661 u123 123),Z6354,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3739,Z7084,Z3739,Z3739⟩⟩,⟨⟨Z875,(R Z5151 u84 84),Z875,Z875⟩,⟨Z1926,(R Z5739 u117 117),Z1926,Z1926⟩,⟨(R u57 Z2939 57),Z6530,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4035 u117 117),Z7513,(R Z4035 u117 117),(R Z4035 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4042,Z7520,(R u1 Z7 1)⟩,⟨Z897,(R Z5167 u84 84),Z897,Z897⟩,⟨(R u98 Z1951 98),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2944 57),(R Z6548 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4458 u56 56) u120 120),(R Z7736 u28 28),(R Z192 u84 84)⟩,⟨(R Z1123 u94 94),(R Z5276 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2162 u34 34),(R (R Z5854 u56 56) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u126 Z3303 126),Z6746,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5395 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2425,(R Z6076 u99 99),Z2425,Z2425⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z635 78),Z4881,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u98 Z1741 98),(R (R Z5629 u56 56) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2668,(R Z6362 u28 28),Z2668,Z2668⟩,⟨Z3757,Z7102,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4182 u84 84),(R Z7584 u108 108),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1993 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6630 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z288 78),Z4548,(R Z7768 u28 28),(R u78 Z288 78)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z5918,Z2258,Z2258⟩,⟨Z3353,(R Z6796 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z462 u14 14),Z4779,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2488,(R Z6132 u28 28),Z2488,Z2488⟩,⟨Z3589,Z6915,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4901 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1761 98),Z5665,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2713 u120 120),Z6406,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3801,Z7202,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,Z7621,(R u65 Z62 65)⟩,⟨Z1030,Z5224,Z1030,Z1030⟩,⟨Z2058,Z5817,Z2058,Z2058⟩,⟨(R (R Z3118 u108 108) u123 123),Z6666,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4636 u117 117),(R Z7838 u108 108),(R u71 Z321 71)⟩,⟨Z1199,(R Z5346 u90 90),Z1199,Z1199⟩,⟨Z2321,(R Z5990 u28 28),Z2321,Z2321⟩,⟨Z3413,Z6818,Z3413,Z3413⟩⟩,⟨⟨(R u107 Z523 107),Z4820,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1578 u27 27),(R Z5547 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2560,Z6188,Z2560,Z2560⟩,⟨Z3642,(R Z6978 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1835,Z5696,Z1835,Z1835⟩,⟨(R u62 Z2777 62),Z6452,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3861,(R (R Z7274 u99 99) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4371,(R Z7688 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5257 u127 127),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5834 u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3197 126),Z6710,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4686,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2377 126),Z6028,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z6852 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z580,Z4852,Z580,Z580⟩,⟨(R u80 Z1640 80),(R (R Z5578 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2620,(R Z6256 u28 28),Z2620,Z2620⟩,⟨Z3708,(R Z7023 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5727,Z1897,Z1897⟩,⟨(R Z2850 u56 56),Z6500,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3883,(R Z7491 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4128 u84 84) u90 90),(R (R Z7527 u28 28) u108 108),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R (R Z5171 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1962 98),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2948 57),(R Z6560 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4502 u56 56) u120 120),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5288 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2185 u108 108),(R (R Z5859 u117 117) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R Z6754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4760 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5401 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u107 Z2432 107),(R Z6088 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z4885 u117 117),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u98 Z1749 98),(R (R Z5640 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2675,(R Z6374 u99 99),Z2675,Z2675⟩,⟨Z3762,(R Z7141 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4192 u90 90),(R (R Z7590 u28 28) u99 99),(R u65 Z30 65)⟩,⟨Z974,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z974,Z974⟩,⟨(R u71 Z2007 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6640 u99 99) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4576 u117 117),(R Z7792 u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5306 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2262,Z5956,Z2262,Z2262⟩,⟨Z3373,(R Z6802 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z477 78),(R Z4783 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1495 u94 94),Z5513,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u80 Z2500 80),Z6148,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3596,Z6926,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1787 u43 43),(R Z5671 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6411 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3809,Z7216,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4264 u90 90),Z7632,(R u65 Z67 65)⟩,⟨Z1047,(R Z5231 u117 117),Z1047,Z1047⟩,⟨Z2071,Z5821,Z2071,Z2071⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R Z7849 u108 108),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R Z5353 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2339,(R Z6002 u99 99),Z2339,Z2339⟩,⟨Z3424,(R Z6832 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4830,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1582,Z5560,Z1582,Z1582⟩,⟨(R Z2585 u34 34),(R Z6196 u28 28),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3649,(R Z6988 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u98 Z1856 98),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2790 62),(R Z6468 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,(R Z7283 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,Z4390,(R Z7695 u28 28),Z161⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5839 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),Z6719,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4698 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1296,(R Z5375 u90 90),Z1296,Z1296⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R Z6867 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z589 80),(R Z4858 u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1650,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2633,Z6276,Z2633,Z2633⟩,⟨Z3715,Z7039,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R Z5140 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1918 u117 117),(R Z5731 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6512,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3978 u84 84),Z7499,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u84 84),(R (R Z7548 u99 99) u108 108),(R u1 Z18 1)⟩,⟨Z917,(R Z5176 u84 84),Z917,Z917⟩,⟨Z1974,Z5763,Z1974,Z1974⟩,⟨(R u121 Z2953 121),(R Z6576 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R Z7757 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R Z5865 u117 117) u127 127),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3326,(R Z6760 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4767 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1430 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2451 u127 127),Z6108,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,(R Z6897 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4890 u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u98 Z1753 98),(R Z5648 u117 117),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2682,Z6382,Z2682,Z2682⟩,⟨Z3776,(R Z7156 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4214,(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨Z982,(R Z5197 u90 90),Z982,Z982⟩,⟨(R u71 Z2019 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6648 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4580 u56 56) u120 120),(R (R Z7823 u99 99) u108 108),(R u7 Z311 7)⟩,⟨(R u71 Z1174 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2297,Z5968,Z2297,Z2297⟩,⟨Z3380,Z6807,Z3380,Z3380⟩⟩,⟨⟨(R Z490 u90 90),(R Z4791 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1499,Z5534,Z1499,Z1499⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z6955 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z5068 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),(R Z5686 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z6424 u99 99),Z2735,Z2735⟩,⟨Z3824,Z7236,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7639 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1054,Z5241,Z1054,Z1054⟩,⟨(R Z2079 u120 120),(R (R Z5825 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6684,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4662 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2346,Z6012,Z2346,Z2346⟩,⟨Z3430,Z6837,Z3430,Z3430⟩⟩,⟨⟨Z555,Z4839,Z555,Z555⟩,⟨(R u91 Z1591 91),(R Z5565 u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2596 98),Z6216,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3665,(R Z6996 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u80 Z809 80),(R Z5108 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5711,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u126 Z2818 126),(R Z6480 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3875,Z7290,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z165,(R Z4408 u117 117),(R Z7715 u99 99),Z165⟩,⟨Z1105,(R Z5267 u127 127),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6735,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6052,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3503,Z6876,Z3503,Z3503⟩⟩,⟨⟨(R Z620 u14 14),(R Z4864 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,Z5602,Z1659,Z1659⟩,⟨Z2646,Z6292,Z2646,Z2646⟩,⟨Z3735,Z7051,Z3735,Z3735⟩⟩,⟨⟨Z864,(R Z5146 u84 84),Z864,Z864⟩,⟨(R Z1922 u117 117),(R (R Z5735 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2935 57),(R Z6520 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4024,(R Z7508 u108 108),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u84 84) u117 117),(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1986 7),(R Z5767 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4541 u56 56) u120 120),(R Z7762 u28 28),(R Z269 u14 14)⟩,⟨(R u7 Z1145 7),(R Z5297 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2254,Z2254⟩,⟨Z3337,(R Z6772 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z436,Z4773,Z436,Z436⟩,⟨Z1461,(R Z5410 u90 90),Z1461,Z1461⟩,⟨(R (R Z2477 u16 16) u64 64),Z6124,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3566,Z6903,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4895 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1757 98),(R (R Z5660 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2694,Z6394,Z2694,Z2694⟩,⟨Z3783,Z7165,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4239 u117 117),(R Z7613 u99 99),(R u1 Z38 1)⟩,⟨(R Z992 u28 28),(R (R Z5204 u90 90) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2052,(R (R Z5785 u117 117) u127 127),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),Z6656,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4587 u127 127),(R (R Z7828 u99 99) u108 108),(R u7 Z317 7)⟩,⟨Z1183,(R Z5333 u90 90),Z1183,Z1183⟩,⟨Z2316,Z5980,Z2316,Z2316⟩,⟨Z3386,(R Z6814 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z4796 u56 56) u90 90) u120 120),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1563,(R Z5538 u117 117),Z1563,Z1563⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z6965,Z3617,Z3617⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z5072 u84 84) u127 127),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1825,Z5691,Z1825,Z1825⟩,⟨Z2743,Z6440,Z2743,Z2743⟩,⟨Z3854,(R (R Z7253 u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u90 90),(R Z7650 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),Z5248,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z6700 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z334,(R (R Z4681 u56 56) u120 120),Z334,Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5365 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6020,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,(R (R Z6844 u28 28) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z573 80),(R Z4845 u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5573 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),Z6240,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3690,(R Z7017 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,Z5715,Z1888,Z1888⟩,⟨Z2837,Z6492,Z2837,Z2837⟩,⟨Z3879,(R Z7360 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4414,(R Z7727 u108 108),(R Z188 u84 84)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨(R Z2157 u34 34),(R (R Z5849 u117 117) u127 127),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3233 u64 64),(R Z6741 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4722 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1373 91),(R Z5391 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2411,Z6060,Z2411,Z2411⟩,⟨Z3517,Z6883,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z628 78),Z4876,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5615,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2663 u99 99) u123 123),Z6356,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3741,Z7090,Z3741,Z3741⟩⟩,⟨⟨Z877,(R (R (R Z5154 u56 56) u84 84) u120 120),Z877,Z877⟩,⟨Z1927,(R (R Z5740 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u57 Z2940 57),Z6532,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4036 u117 117),(R Z7515 u99 99),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39495 ok39495)
