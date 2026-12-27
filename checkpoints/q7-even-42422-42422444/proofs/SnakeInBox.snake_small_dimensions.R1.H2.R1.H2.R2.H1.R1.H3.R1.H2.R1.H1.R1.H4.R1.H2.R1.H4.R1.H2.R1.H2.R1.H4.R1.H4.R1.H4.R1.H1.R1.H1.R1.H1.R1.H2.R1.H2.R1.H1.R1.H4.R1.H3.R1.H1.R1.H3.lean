import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s38774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 1044926379994955814) (lf 57349)) (node (lf 253975) (lf 1117015861950873696) (lf 253975) (lf 253975)) (node (lf 55531042086981) (lf 8265042165009354391606) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 7453250294686092181516) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9740205152083120300038) (lf 3408241) (lf 936856480001867844) (lf 9740205152083120300038)) (node (lf 94569074278532) (lf 8265096193911231774748) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 123152013983808) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7674638249566820237332) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731785) (lf 4295294987) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059277) (lf 954875276826345512) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085524113) (lf 6493920521460625080328) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 720660607472500762) (lf 2039929) (lf 2039929))) (node (node (lf 10805747849) (lf 1035927978913873974) (lf 10805747849) (lf 10805747849)) (node (lf 11363716796102272647188) (lf 954863182198259764) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 936823494653034504) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 936836689329520672) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335429) (lf 3195211) (lf 999892582073565226) (lf 1335429)) (node (lf 53330676293649) (lf 981870486713860124) (lf 53330676293649) (lf 53330676293649)) (node (lf 954875284410613892) (lf 900822184887844922) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 936825693676290060) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 3187075) (lf 999913472794493008) (lf 42334217805837)) (node (lf 1035927981061849222) (lf 981879282806915112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 981896875664425036) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944113) (lf 8560226080294565445652) (lf 7449944113) (lf 7449944113))) (node (node (lf 7674638256168252833928) (lf 837764092583575563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 693629115311538184) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 792718202718519322) (lf 2105565) (lf 2105565))) (node (node (lf 102815008792731) (lf 1116994971498381370) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 112155286831156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 6493920523659648335884) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 765702101304426532) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7674755358550294872112) (lf 2483101701)) (node (lf 2617548835) (lf 954848888547082268) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 9150503897146556252218) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 675621312663830548) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 9060024331) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 837769590141796392) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 666609718516678668) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 6494001593950499291158) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 9328656436) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 819749696892747820) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 738665110377365512) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 6125057710773940551712) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635348) (lf 126452897726528) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 1117004865827602484) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 6493947545257412608012) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 90165859631140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 12348751942) (lf 13221666949)) (node (lf 55528894275619) (lf 837755299309240348) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035209) (lf 1117002666804314176) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906463915) (lf 7674566191972782178324) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695889) (lf 918820090991050763) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 102261292744744) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 7674728322658879438870) (lf 958517) (lf 958517))) (node (node (lf 1252030385236402182) (lf 136347495333899) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11879678096) (lf 918828888695078956) (lf 11879678096) (lf 11879678096)) (node (lf 66526963769417) (lf 792708305905909768) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 8560081971703559094304) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 1117004867103031372) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 7379535399074901999670) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430625952) (lf 7453205258689818394636) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375413) (lf 8781442903887011250214) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 999890383050309670) (lf 548869)) (node (lf 10805829783) (lf 136347495727115) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 9150503894947532996662) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616135) (lf 828759097855049740) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900799099506311300) (lf 3539313) (lf 909834882774548548) (lf 900799099506311300)) (node (lf 56628540153895) (lf 1008892085149630492) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 136347495727168) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 101165002588180) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 123154362794024) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577765) (lf 1035940071326973992) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 666607517547266056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988130267224) (lf 738675007189975066) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 87970997764232) (lf 102263641604154) (lf 87970997764232) (lf 87970997764232)) (node (lf 3691307031) (lf 1035927976698888244) (lf 3691307031) (lf 3691307031)) (node (lf 999920078253867162) (lf 8560199052099731406856) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 999887084515426336) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3490125) (lf 909828291610361904) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 1116978477548240924) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 1008908577555349562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 8781559983183671934988) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 8781650092559614853200) (lf 81000834017453136196747268)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 981901273710936148) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 8781695095570539806740) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812127763) (lf 954857688062918700) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 819749693805723692) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 6493974564656153624584) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 101165405241370) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 112159514787904) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959775259) (lf 6711410740) (lf 3959775259) (lf 3959775259)) (node (lf 12913153249393756454942) (lf 7453151215494289850380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 7231916400593078714404) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 11476967587) (lf 6863008536317934354460) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 9150539925943575281722) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032745) (lf 6125012668180596998164) (lf 8121032745) (lf 8121032745))) (node (node (lf 253969) (lf 85770966990876) (lf 253969) (lf 253969)) (node (lf 10994520702000933650442) (lf 954863182198259752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 909811794976522266) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 747680007421476886) (lf 2007219) (lf 2007219))) (node (node (lf 10182981059645083369476) (lf 112155286732811) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362477615) (lf 837764095402262572) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 6494001586253917896712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326211) (lf 738678305724858400) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 136348770959424) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362526767) (lf 1117009263874179124) (lf 4362526767) (lf 4362526767)) (node (lf 1585320401054597152) (lf 7453178237092054122508) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309867) (lf 936838888352776228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3539297) (lf 936859785516154954) (lf 188423)) (node (lf 29139809902597) (lf 918820090991345692) (lf 29139809902597) (lf 29139809902597)) (node (lf 127557309112456) (lf 112156897542208) (lf 127557309112456) (lf 127557309112456)) (node (lf 15235375275) (lf 7674584206371291693076) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302663) (lf 1035913683047514123) (lf 1302663) (lf 1302663)) (node (lf 59926672416805) (lf 112155286831144) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 6272523563778688778248) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 999881586957139990) (lf 991351) (lf 991351))) (node (node (lf 12282224791) (lf 100064618348598) (lf 12282224791) (lf 12282224791)) (node (lf 3557187619) (lf 954857685714108460) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987481672) (lf 8781442887394336833544) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162383) (lf 936849888300892192) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615939732) (lf 1008922871206674443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 8264979114614571089974) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 828752500785184780) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 8560081977201117233194) (lf 548875)) (node (lf 14966579351) (lf 774704900767809564) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 8560081960708442816524) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 3252619) (lf 1044942872669519940) (lf 352267)) (node (lf 88859811120685952419553286) (lf 9150620974244193681436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386436) (lf 954873078876897352) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909359) (lf 882786896731209748) (lf 909359) (lf 909359))) (node (node (lf 11879456909) (lf 9328951336) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 1035944469373550632) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185273) (lf 828755800259641370) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808386184) (lf 918836583665713163) (lf 101165808386184) (lf 101165808386184)) (node (lf 101717107859607) (lf 918836583665713204) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 999873890375893000) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 6494001601647080685604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3260753) (lf 1044936280431722544) (lf 1597579)) (node (lf 123705863954589) (lf 7822194192156302082076) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 8781587004781436207116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241161) (lf 109955995041832) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 1117012562409193562) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657385142991847472) (lf 7674566193072293806102) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14161191059) (lf 94564711235591) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 7674566185375712411656) (lf 48933972369429) (lf 48933972369429)) (node (lf 974959) (lf 909811793030365210) (lf 974959) (lf 974959))) (node (node (lf 8043618172539944263818) (lf 119852807749639) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 954873077803057204) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321375) (lf 8559955859918876213260) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 1071953475720118320) (lf 9463472261)) (node (lf 12013854883) (lf 819740900799725596) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 1008908577824047162) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 7674539170375017906196) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385055) (lf 819740903148535836) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 1035927976698888232) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 101166210785318) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7674638250666331865110) (lf 1859795) (lf 1859795))) (node (node (lf 10537312389) (lf 123154362794036) (lf 10537312389) (lf 10537312389)) (node (lf 4362477609) (lf 981879282807078956) (lf 4362477609) (lf 4362477609)) (node (lf 14899888278) (lf 7674593206973476683784) (lf 14899888278) (lf 14899888278)) (node (lf 3178761) (lf 7674593220167616217120) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 1117002667811340360) (lf 103914386186389) (lf 103914386186389)) (node (lf 483383) (lf 1117012562409111604) (lf 483383) (lf 483383)) (node (lf 123710025113761) (lf 8559982881516640485388) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3457381) (lf 999913478834339920) (lf 1237127)) (node (lf 55528894341157) (lf 85768618377244) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 1008922871206674496) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 129757540335786) (lf 747678906701889556) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695903) (lf 94560953106443) (lf 1695903) (lf 1695903)) (node (lf 11068532857727317475340) (lf 6711410728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223433) (lf 7453115184498247565320) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 999881586957287446) (lf 974903) (lf 974903))) (node (node (lf 12282159251) (lf 918834388602028086) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 1008900881242652716) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 101164197281800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 1071957877122252832) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 1117009263874179083) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 918834384642506806) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 747674508655378444) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 1071957877524906022) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 999900283755282474) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 85766202261532) (lf 53328528793629) (lf 53328528793629)) (node (lf 954875284611965122) (lf 1008906378800791606) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805324288167) (lf 1044936278015803404) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1400971) (lf 3449251) (lf 122052099637318) (lf 1400971)) (node (lf 127005875298467) (lf 94562295316520) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531337228) (lf 9150593976835685220424) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407076245678) (lf 7674755343157132083220) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 136347495235595) (lf 14026940553) (lf 14026940553)) (node (lf 8707709976289488486540) (lf 1035947767908483112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 675614716802023432) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410180968632) (lf 8191120065332397817882) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50031738724379) (lf 102261292744715) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986675685277862) (lf 102261292744756) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305045) (lf 5903624713299868942348) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 747687704002871332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 882802289893998640) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 837755296490618908) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 9150485882748046737466) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 8781650055176219508748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 123151745187880) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132620) (lf 1103489669972656136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 738672806958759958) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 100064618266676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 1116987273641361452) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 6272631650169745866760) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249009888) (lf 8781587012478017601562) (lf 17249009888) (lf 17249009888))) (node (node (lf 18143888236565) (lf 123151745286155) (lf 18143888236565) (lf 18143888236565)) (node (lf 846779546229620890) (lf 1117002666804314164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 5903651734897633214476) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 1044936279626416164) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 107764488273988) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7527109337371195686940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745161) (lf 9150620990736868098106) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093896) (lf 6493974571253223391252) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 837755296490422283) (lf 1187979) (lf 1187979)) (node (lf 12550758563) (lf 918836583665713192) (lf 12550758563) (lf 12550758563)) (node (lf 16040730831) (lf 134701986283568) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 936849887629803542) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 126452897726516) (lf 1237015) (lf 1237015)) (node (lf 11879694508) (lf 1116987273641459756) (lf 11879694508) (lf 11879694508)) (node (lf 135254830104726) (lf 7674611221371986198536) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293449) (lf 828759099197227040) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 1008918473160097803) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 126450683117620) (lf 4362477601) (lf 4362477601)) (node (lf 1153045214564942032) (lf 6493974566855176880140) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 792724798580326438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3424615) (lf 127555697705048) (lf 9740061023700435124228)) (node (lf 94569074278532) (lf 900805694092541980) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698520779) (lf 1008926169741606976) (lf 14698520779) (lf 14698520779)) (node (lf 893005) (lf 7674611227969055965204) (lf 893005) (lf 893005))) (node (node (lf 1140957193) (lf 102263641554984) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 954873077803057192) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 5682263782215928414216) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130743) (lf 6125039693076896153626) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 1008906378532012043) (lf 12416376981) (lf 12416376981)) (node (lf 837769598262853778) (lf 837769590141796404) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350171) (lf 7453367386077380771848) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 936836688792567840) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 100062269538358) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 8191102043237306908684) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8781532975879558823974) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 1071947978161831974) (lf 90117)) (node (lf 6375596055) (lf 1117015860944044043) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 900819987743703094) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 765688908372852748) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731907717) (lf 3441009) (lf 107758045675588) (lf 9731907717)) (node (lf 11544076420) (lf 954848889621086236) (lf 11544076420) (lf 11544076420)) (node (lf 44535388921925) (lf 1035951066443415616) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 792714904183635988) (lf 1941709) (lf 1941709))) (node (node (lf 3288473609) (lf 109960223064104) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 981896874993221672) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322191048) (lf 7231790284410349322248) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13872496543863466164312) (lf 7674566195271317061658) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416458901) (lf 1116992772206690358) (lf 12416458901) (lf 12416458901)) (node (lf 1387172460461588500) (lf 981884780365135924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 74772696842248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597573) (lf 3375437) (lf 1044928579018358826) (lf 1597573)) (node (lf 10625612834976808796176) (lf 1008892084880736284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954875284611965060) (lf 918836583665762362) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1071984270166999206) (lf 76971720097804) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 1044949469739286608) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 1008900880973791272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1008918473428697164) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 8781587009179482718228) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 94567060209708) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 126450683117608) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 8559982879317617229832) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 8191147086930162090010) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 109955995140103) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 116553870213172) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 828743704692031500) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 7674611236765148987428) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 909823887658270768) (lf 4630585349)) (node (lf 2885984291) (lf 981870486713958428) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 8043735281518988918842) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 7674521155976508391444) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046286980775231620) (lf 9060220939) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 100059853537320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 828753600967917590) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 46732801122309) (lf 109960223064116) (lf 46732801122309) (lf 46732801122309)) (node (lf 26941189365801) (lf 9150404810258172526636) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 7674584199774221926408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 6493992592248802672672) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635340) (lf 126450682822667) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916332482716) (lf 981901273039798324) (lf 103916332482716) (lf 103916332482716)) (node (lf 1585320401457315920) (lf 828747003226963980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 1044925280483328036) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 122058139484230) (lf 13221798021)) (node (lf 29140078370853) (lf 8486340029205837201436) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557309112516) (lf 954875276826345536) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040878283) (lf 720657310145576980) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302667) (lf 954848891969896476) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1035930175722176552) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 5682227753418909384712) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 882787996242837526) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 837769595309211702) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 1549291054346960968) (lf 7674638242969750470664) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3260685) (lf 8781442900588476366880) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 981901276059746388) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644342851) (lf 7527109351664846848054) (lf 6644342851) (lf 6644342851)) (node (lf 1859683) (lf 7674566187574735667212) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 828759099868315690) (lf 155655)) (node (lf 14966595743) (lf 136348770959460) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342723) (lf 8043735279319965663286) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 792710504929165324) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 3359091) (lf 936856480538820676) (lf 1138699)) (node (lf 88858040197222780681601030) (lf 9150593952646429409308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 1117019159478976576) (lf 59928551710733) (lf 59928551710733)) (node (lf 909415) (lf 1044936278552674324) (lf 909415) (lf 909415))) (node (node (lf 5436219409) (lf 123151745089547) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511117) (lf 981901273039798312) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 8191020976244990836744) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956300009) (lf 828753601236353050) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101165808402580) (lf 102258876825611) (lf 101165808402580) (lf 101165808402580)) (node (lf 7986405399) (lf 1116992771199516724) (lf 7986405399) (lf 7986405399)) (node (lf 999920078253801626) (lf 936823495189987336) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 1044923081460219936) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3178833) (lf 936849889374634032) (lf 1597575)) (node (lf 10625756967207516225552) (lf 774704901304713244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12027736542807803314182) (lf 102261292793914) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 936825694213242892) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3441021) (lf 1071984262045827160) (lf 95117487743109)) (node (lf 57727112241189) (lf 100059182432296) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 1008922871475208276) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 693636811892932630) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10134659219) (lf 954857684640038923) (lf 10134659219) (lf 10134659219)) (node (lf 385067) (lf 94562295382060) (lf 385067) (lf 385067)) (node (lf 14698569875) (lf 828750301493461000) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 1044936278955327514) (lf 1941693) (lf 1941693))) (node (node (lf 120409073901723) (lf 116557292929088) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414162721943142426) (lf 126450682822708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 7674512144379207122956) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 792723699068698660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 8781587024572645507120) (lf 2483200005)) (node (lf 12013838499) (lf 819740898383806492) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 8265123232001670463546) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 828747003763834900) (lf 7047028777) (lf 7047028777))) (node (node (lf 385041) (lf 85764591550475) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 981884780365135912) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 936833392740794394) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 765694405930991638) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 116557292929076) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 9150422824656682041388) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005335) (lf 828753600028393480) (lf 14967005335) (lf 14967005335)) (node (lf 3350935) (lf 6494001599448057430048) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 109960223293512) (lf 88521223397517) (lf 88521223397517)) (node (lf 532535) (lf 1008926169741606964) (lf 532535) (lf 532535)) (node (lf 123710025212113) (lf 7674539165976971395084) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375405) (lf 8560226089090658467876) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3375461) (lf 111063023157322) (lf 319495)) (node (lf 55528894308389) (lf 954848888547180572) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249731208) (lf 1035940071326974016) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857723248842) (lf 738671708655091732) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433735) (lf 1116978477548142599) (lf 1433735) (lf 1433735)) (node (lf 11068532859376786292772) (lf 116553870213160) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448841) (lf 6493884492663606050824) (lf 5436448841) (lf 5436448841)) (node (lf 8121147495) (lf 1044917583901933590) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302679) (lf 100059853537291) (lf 1302679) (lf 1302679)) (node (lf 3557187603) (lf 8486457131592242069548) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 882806691161735176) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 101165807894560) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939724) (lf 116554944118795) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 837769592960401462) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 738667309400621068) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 101166210547750) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 909828291207708714) (lf 286739)) (node (lf 999887088878043286) (lf 85765396955164) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 112713432342661) (lf 8265123229802647207990) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 909828289194442764) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 3375481) (lf 114355115524166) (lf 614411)) (node (lf 88859811120685952352403462) (lf 94561490010152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12248998395249496195084) (lf 9150539933640156676168) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927759) (lf 936830091722801172) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 126452897726504) (lf 14026940557) (lf 14026940557)) (node (lf 6936768500368374268044) (lf 1117009263874179112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 7231799291609604079624) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284712) (lf 7453250302382673575962) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 918836587893719098) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 954865381221548084) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1044909887320686600) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1071957878195994672) (lf 1335443)) (node (lf 15100813471) (lf 774704904525938716) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032807) (lf 999876089399148556) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 112155286732840) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 1035951066443448416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657384043480219696) (lf 720658409657204758) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10403111059) (lf 94564711235595) (lf 10403111059) (lf 10403111059)) (node (lf 909359) (lf 1008900880973856812) (lf 909359) (lf 909359)) (node (lf 48933972254741) (lf 720650713075810312) (lf 48933972254741) (lf 48933972254741)) (node (lf 909407) (lf 936833390794637338) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 119852807749643) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643826858) (lf 981894675969933364) (lf 103366643826858) (lf 103366643826858)) (node (lf 14967070927) (lf 8781316788803793485836) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 882806693040783396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 8560289146082511536176) (lf 10000343173)) (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 57730333810761) (lf 9150593969139103825978) (lf 57730333810761) (lf 57730333810761)) (node (lf 16644907238) (lf 693635712381304852) (lf 16644907238) (lf 16644907238))) (node (node (lf 647199) (lf 819740897712504843) (lf 647199) (lf 647199)) (node (lf 12550774955) (lf 1116992771199516712) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 792716003695263766) (lf 1859763) (lf 1859763))) (node (node (lf 14295474325) (lf 123151745187851) (lf 14295474325) (lf 14295474325)) (node (lf 3288670225) (lf 1008900880973955116) (lf 3288670225) (lf 3288670225)) (node (lf 135254830104726) (lf 747672310840082440) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211529) (lf 747685504979615776) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 1117002666804314123) (lf 121506572230805) (lf 121506572230805)) (node (lf 483375) (lf 123152013983796) (lf 483375) (lf 483375)) (node (lf 141302345490593) (lf 8781343810401557757964) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506477) (lf 7674611237864660615206) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3506533) (lf 1044949475108126800) (lf 1368199)) (node (lf 55528894275589) (lf 1035913683047809052) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416455883) (lf 116554944118848) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857051963562) (lf 7674593213570546450452) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695919) (lf 3489988619) (lf 1695919) (lf 1695919)) (node (lf 11068532859376786243596) (lf 126450682822696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 7674476113383164837896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 1044917583902081046) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 1044936277747367944) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 882793492593016864) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 1008926169741606923) (lf 2214846491) (lf 2214846491)) (node (lf 1017928978064244931) (lf 954863182198341686) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859779) (lf 7453232280287582666764) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 882796791127900198) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1044936280029069354) (lf 1106053)) (node (lf 53330676293663) (lf 900805692213231644) (lf 53330676293663) (lf 53330676293663)) (node (lf 7822338331541218279556) (lf 9150593966940080570422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 7674728317161321299980) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3473785) (lf 127550328864838) (lf 1663115)) (node (lf 127005875364007) (lf 900814488306286632) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 1117002666804543560) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976913) (lf 909808494495481876) (lf 7449976913) (lf 7449976913))) (node (node (lf 11879587985) (lf 136348770959400) (lf 11879587985) (lf 11879587985)) (node (lf 8707709974640019669132) (lf 1117012562409111592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 8559964864919107715080) (lf 1745107) (lf 1745107)) (node (lf 25502318700) (lf 828759098794573850) (lf 25502318700) (lf 25502318700))) (node (node (lf 85231410240267290920763402) (lf 102263910334522) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986675685277846) (lf 1035930175722176564) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 8560036937906308562980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3539285) (lf 936845484885590064) (lf 1089541)) (node (lf 15100813457) (lf 85766202359836) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852103) (lf 7822338323837052616762) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 5682272796012252938260) (lf 8121032805) (lf 8121032805))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920940892388331929636) (lf 6711312424) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8707854107422429315212) (lf 134699301781512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 7674584207470803320854) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 100059182432267) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 6863008545114027376684) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486509076) (lf 6493992579054663139336) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162371) (lf 1044919782925336602) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 9060515904) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 1008918473160097844) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018385) (lf 6051225687487578062860) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424553) (lf 1071957877390688292) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 1044942878038360132) (lf 11074117765)) (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 954873077803057216) (lf 128107132035269) (lf 128107132035269)) (node (lf 16644907208) (lf 828750302298767380) (lf 16644907208) (lf 16644907208))) (node (node (lf 1187975) (lf 837755301926486044) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 954865381221548072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 114361558278224) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 101165136805910) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 126450682724363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97318457409680) (lf 7822320301741961707564) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287332425) (lf 765686709349597192) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 792721500045443104) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 112156897542155) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 136347495727156) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714698912) (lf 828750301761896460) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244337) (lf 7674638259462424887334) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3457383) (lf 130854232637528) (lf 9740205138888510980100)) (node (lf 11544076450) (lf 9150485866255372320796) (lf 11544076450) (lf 11544076450)) (node (lf 14698537163) (lf 119853479051328) (lf 14698537163) (lf 14698537163)) (node (lf 892973) (lf 765693306419363860) (lf 892973) (lf 892973))) (node (node (lf 2214731789) (lf 102258474024971) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577771) (lf 109957874253864) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 5903624711100845686792) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023655) (lf 6493974574551758274586) (lf 2023655) (lf 2023655))) (node (node (lf 10805764233) (lf 100064618643510) (lf 10805764233) (lf 10805764233)) (node (lf 29140480991253) (lf 100059853537332) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 7674728314962298044424) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326229) (lf 87966836375584) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 123154362826848) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1035927976698970166) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 828755799320117260) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 936839987327451174) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7674755353052736733222) (lf 155653)) (node (lf 778271) (lf 126450683117579) (lf 778271) (lf 778271)) (node (lf 97926681079912863791333380) (lf 9150485880549023481910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304034852) (lf 8191120057635816423436) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13490004101) (lf 3457393) (lf 999906875724578884) (lf 13490004101)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1117015860944044096) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941677) (lf 8560081965106489327636) (lf 1941677) (lf 1941677))) (node (node (lf 5435957257) (lf 109960491499560) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511141) (lf 1008918473160097832) (lf 103915728511141) (lf 103915728511141)) (node (lf 8265082710607389065360) (lf 666607516339306504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583272) (lf 720660608680460314) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416360585) (lf 1116992771199516683) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 1008906378532012084) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1044909887320539144) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 8560226086891635212320) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3440973) (lf 882806693846089776) (lf 1138823)) (node (lf 10625756950164884652048) (lf 85768618180636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151028807) (lf 954865381221597242) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108013067185963174) (lf 999876089399001100) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 1071971067906162768) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 94564711235624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 9150593979034708475980) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315726385) (lf 999880487445659668) (lf 7315726385) (lf 7315726385))) (node (node (lf 1543675923) (lf 94562295316491) (lf 1543675923) (lf 1543675923)) (node (lf 401455) (lf 136347495727144) (lf 401455) (lf 401455)) (node (lf 1728707) (lf 6051252706886319079432) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 909828290133966874) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 109960223064128) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513974) (lf 119852807749684) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 765702102512386084) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 936845485422542896) (lf 1409392645)) (node (lf 2886000675) (lf 85768618278940) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 8265096210403906191418) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 675621313871790100) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 139275) (lf 109960223064075) (lf 139275) (lf 139275)) (node (lf 10994466657705893576714) (lf 900819985864507432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 765688910319009804) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 747680006213517334) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 109955995041803) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416622121) (lf 837764092986343468) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 738665111585325064) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 738678304516898848) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 136348502523968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362559543) (lf 1008922871206674484) (lf 4362559543) (lf 4362559543)) (node (lf 1585320401457315872) (lf 7231817308207136849932) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244331) (lf 1071946878650204196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3490145) (lf 127555697705030) (lf 1105927)) (node (lf 24741763391493) (lf 9150422815860589019164) (lf 24741763391493) (lf 24741763391493)) (node (lf 114362699776136) (lf 981896874993221696) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040878251) (lf 6125057704176870785044) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433739) (lf 1008892084880637963) (lf 1433739) (lf 1433739)) (node (lf 59926403964965) (lf 1116994970222805032) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 5903588682303826657288) (lf 5436465225) (lf 5436465225)) (node (lf 2007253) (lf 936831191234428950) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 837769590141796363) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 8043735273822407524396) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248486494280) (lf 792708307113869320) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293453) (lf 101165807747104) (lf 3293453) (lf 3293453))) (node (node (lf 6936696433977169445004) (lf 981901273039798283) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 7822257256844736544822) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 720652912099065868) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 101166210400294) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 792726997603581994) (lf 155659)) (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 8265096208204882935862) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 792710506137124876) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 3424627) (lf 8560226106682844512324) (lf 106507)) (node (lf 88859811084653856798556166) (lf 1035913683048103964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 9150503904843137646664) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 882786895523250196) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940489) (lf 9060515880) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 1008922871206674472) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 8559955857719852957704) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956299961) (lf 7674593216869081333786) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101165137297544) (lf 102263910039610) (lf 101165137297544) (lf 101165137297544)) (node (lf 11437512780695877238806) (lf 102258876825652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 8560226073697495678984) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244315) (lf 1071944679627096096) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3211601) (lf 101166881636400) (lf 1204363)) (node (lf 10625756967207516209168) (lf 6715389547731715719196) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12027736546106405347334) (lf 1035930175722225722) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274597) (lf 8191291194421656813580) (lf 7047274597) (lf 7047274597))) (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 102258474123304) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479536) (lf 6493974572352735019030) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 900814488306352172) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7231844327605877866504) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7674728324857902694426) (lf 1810621) (lf 1810621))) (node (node (lf 6862900449933387776138) (lf 116553870213131) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399648923) (lf 136347495432244) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195679) (lf 666609716570521612) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 7674638258362913259556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 999895880608448560) (lf 4630683653)) (node (lf 15235063971) (lf 8043600157037493141532) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 981886980059775034) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 7231817312605183361044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 774704900767711243) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 1008906378532012072) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 87968782680096) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7231916392896497319958) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 116553870114827) (lf 14295408787) (lf 14295408787)) (node (lf 3288703017) (lf 900814488306450476) (lf 3288703017) (lf 3288703017)) (node (lf 16577716375) (lf 7231871349203642138632) (lf 16577716375) (lf 16577716375)) (node (lf 3482023) (lf 828753601639006240) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 1035937874518523976) (lf 103914654638235) (lf 103914654638235)) (node (lf 532527) (lf 119853479051316) (lf 532527) (lf 532527)) (node (lf 123710025212065) (lf 693631314334793740) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391789) (lf 8781587017975575740452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3391845) (lf 1044946176573243466) (lf 581639)) (node (lf 55528088969221) (lf 981870486714056732) (lf 55528088969221) (lf 55528088969221)) (node (lf 1663051) (lf 1117004865827602496) (lf 1663051) (lf 1663051)) (node (lf 130857723248810) (lf 6494001592850987663380) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695879) (lf 1116978477548142603) (lf 1695879) (lf 1695879)) (node (lf 90673421184014633310388236) (lf 119852807749672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6510223437) (lf 7231754255613330292744) (lf 6510223437) (lf 6510223437)) (node (lf 8121147447) (lf 909809594007109654) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 100064886784054) (lf 1499287) (lf 1499287)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 101164197134344) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 999900283084193824) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 1035944469373550603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 8486340043499488362550) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 738667310608580620) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 999900283486847014) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 936849888971980842) (lf 548883)) (node (lf 1318945) (lf 819740897712603164) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 981884781036519478) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 936849886958714892) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 3408249) (lf 999913472794427462) (lf 1155211)) (node (lf 100617059360931) (lf 819749693805658152) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124497688531386380) (lf 981894676641169480) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911055) (lf 81369766608916) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 126450682626059) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486564) (lf 1008926169741606952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 675614715594063880) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315284664) (lf 7674611231267590848538) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50029859676187) (lf 954865384644313146) (lf 50029859676187) (lf 50029859676187)) (node (lf 100617327796375) (lf 981886979388424244) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 5534689831825006821388) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 747687702794911780) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3391829) (lf 882802288686039088) (lf 1597587)) (node (lf 10805813393) (lf 9150359765465805717532) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 8265042167208377647162) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 1044912086343942156) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128485) (lf 116553870114856) (lf 57727649128485) (lf 57727649128485)) (node (lf 8117504253868195217548) (lf 1117015860944076896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 6493992586751244533782) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 94564711301164) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 8560009900915381501960) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 210014640652382) (lf 8191291202118238208026) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8043618172539877081226) (lf 119856096297024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103366643826842) (lf 1008916274136809524) (lf 103366643826842) (lf 103366643826842)) (node (lf 14967070879) (lf 675616914617319436) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 936849888569327652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3244383) (lf 107764488126532) (lf 11074084997)) (node (lf 12013887651) (lf 837755296893321244) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1035930175722520634) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249672) (lf 6051252713483388846100) (lf 15638249672) (lf 15638249672))) (node (node (lf 647215) (lf 837755296490422279) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 102258876825640) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 101166881873968) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 8560081966206000955414) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 9060515892) (lf 14295408773) (lf 14295408773)) (node (lf 91880723694654925561987088) (lf 94564711399468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16510501014) (lf 8560036922513145774088) (lf 16510501014) (lf 16510501014)) (node (lf 3227913) (lf 828755800662294560) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 954875276826345483) (lf 103914386186381) (lf 103914386186381)) (node (lf 450607) (lf 1035951066443415604) (lf 450607) (lf 450607)) (node (lf 123709890896033) (lf 6051252709085342334988) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3539301) (lf 1071971072872398928) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 1116978477548437532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1035944469373550656) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 747678907909849108) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581133446) (lf 100064618266664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 136347495432232) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 630578720528236552) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130791) (lf 1071939182068957206) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764245) (lf 981884780365135883) (lf 10805764245) (lf 10805764245)) (node (lf 12550824099) (lf 1035922479141126188) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 1071957875511640072) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178773) (lf 7674728328156437577760) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 119853479051275) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 981884780365217846) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 7674593209172499939340) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 7674728331454972461094) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 909820589123387434) (lf 1138821)) (node (lf 53328528777233) (lf 918820090991149084) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 1035927976699265078) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805726941351) (lf 882782498684698636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3506553) (lf 936859779073704010) (lf 1155085)) (node (lf 819750800901554310) (lf 918828887084204072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 954875277900152908) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976881) (lf 936830092259754004) (lf 7449976881) (lf 7449976881))) (node (node (lf 14027071633) (lf 94561490010123) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488437388) (lf 123152013983784) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 5903651732698609958920) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 792718201510559770) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 1035930175722176523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1116994970222805044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 6494019616045590200356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3178841) (lf 96762929397808) (lf 872488965)) (node (lf 1008894837821505680) (lf 900805692213329948) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874311) (lf 8265060181606887161914) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 5903633724897170210836) (lf 7047258185) (lf 7047258185))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920940892388331929608) (lf 126450682724392) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8707854109071898083468) (lf 936823497136144392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 738672808166719510) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 102258474123275) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 819749694476828716) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 828752500516749320) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 1071941381092212762) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 6711410699) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 112156897542196) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 6125012663782550487052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 7674728330355460833316) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1071964475802632260) (lf 13221601413)) (node (lf 29139809902627) (lf 8043618171436002656284) (lf 29139809902627) (lf 29139809902627)) (node (lf 114912455598217) (lf 981894675969933376) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960227) (lf 7231844334202947633172) (lf 16040960227) (lf 16040960227))) (node (node (lf 1302673) (lf 85766202163211) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 981886979388424232) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 134705745166440) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 1044936278686892054) (lf 958565) (lf 958565))) (node (node (lf 1252017190627065862) (lf 136347495333895) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 97318457409680) (lf 900814490185564204) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769429) (lf 828759097586614280) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 7674638256163890004000) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 1035940071326973963) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1117019159478976564) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 7231844329804901122060) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260721) (lf 792724799788285990) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 1044957171689521246) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 918820092602056732) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 1035947767908483136) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7231916391796985692180) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 4295294983) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059301) (lf 1035937872303685672) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724066449) (lf 6051198663690790535176) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 828750302701420570) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458903) (lf 100062269456395) (lf 12416458903) (lf 12416458903)) (node (lf 1387172460461703204) (lf 900819985864507444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 882780299661443080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 1044923081460072480) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 123152013983755) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 1116992771199598646) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 7231889365801174908940) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 91265371258918) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 936839987864404006) (lf 286725)) (node (lf 10805829787) (lf 136347495727111) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 918834386253217846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 8781415867995595816972) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3482023) (lf 1044942872669372484) (lf 13490069641)) (node (lf 56627600613411) (lf 981870487385358364) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921869) (lf 126450683117632) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 936849887495585812) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 116553870016523) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 112156897542184) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 7674512142180183867400) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583256) (lf 7453223280784909303834) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458889) (lf 102258876825607) (lf 12416458889) (lf 12416458889)) (node (lf 3691405335) (lf 100062269456436) (lf 3691405335) (lf 3691405335)) (node (lf 999920078253867210) (lf 909801897425715208) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 8781587015776552484896) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3457357) (lf 101166881488944) (lf 1204359)) (node (lf 10625756967207516225564) (lf 1035913683047612444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027628456416746422278) (lf 981886979388473402) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365787996326) (lf 909804096448970764) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 8560289163674697580624) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 1035922479140667432) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301381) (lf 1117004865827799116) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315529777) (lf 1044916484390453268) (lf 7315529777) (lf 7315529777))) (node (node (lf 1812111379) (lf 918828887084204043) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1117019159478976552) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 6125039683181291503624) (lf 1728659) (lf 1728659)) (node (lf 2007229) (lf 936849887898239002) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 112155286831115) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 123151745286196) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 666609715362562060) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 828759099465662500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8191291214212866113584) (lf 2483134469)) (node (lf 11208532131) (lf 1116978477548339228) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 954865382295502906) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032777) (lf 6051225691885624573972) (lf 8121032777) (lf 8121032777))) (node (node (lf 139271) (lf 85764591550471) (lf 139271) (lf 139271)) (node (lf 10994520702001000833034) (lf 918834384642424872) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449747535) (lf 936830094205911060) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 7674593214670058078230) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 112159246352436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3288719401) (lf 7822257251347178405932) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 8560027915313891016712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7674584212968361459744) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 136347495432203) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 532539) (lf 116554944118836) (lf 532539) (lf 532539)) (node (lf 1585320401457250336) (lf 693631313126834188) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 909817290588504100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3514795) (lf 130854232637510) (lf 73735)) (node (lf 55528357437477) (lf 900805692213428252) (lf 55528357437477) (lf 55528357437477)) (node (lf 127556839309448) (lf 1008918473160097856) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040681643) (lf 6493992585651732906004) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695883) (lf 85768618082315) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 109955995140136) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 6051162634893771505672) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 82469278236694) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 837769595577647158) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 8265096202707324796972) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248956297288) (lf 8560081958509419560968) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326221) (lf 909828290536620064) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 1008922873824018516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6644359235) (lf 8043618185729653817398) (lf 6644359235) (lf 6644359235)) (node (lf 6778806339) (lf 8781370831999322030092) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3227973) (lf 792726998811541546) (lf 286731)) (node (lf 14966579355) (lf 1117019159478976523) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 954863183272247350) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 8191147079233580695564) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3473779) (lf 999906875724726340) (lf 221195)) (node (lf 88859811120682653817520134) (lf 1116978477548732444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 909391) (lf 7674728321559367811092) (lf 909391) (lf 909391))) (node (node (lf 10805715085) (lf 6711214091) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 116554944118824) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 747682206444732442) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165808402568) (lf 900822189384204346) (lf 101165808402568) (lf 101165808402568)) (node (lf 101717107957927) (lf 900822184887795764) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 8781587002582412951560) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 8781695102167609573408) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3244369) (lf 999900284157935664) (lf 1335435)) (node (lf 10805829789) (lf 774704902110019612) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106338197510) (lf 1116994970222854202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 8560226075896518934540) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128487) (lf 4295393320) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 1008926170010091610) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260282928) (lf 720658408449245206) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013707411) (lf 1008900880973791243) (lf 12013707411) (lf 12013707411)) (node (lf 385063) (lf 954857684640104492) (lf 385063) (lf 385063)) (node (lf 48933972369477) (lf 720650711867850760) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153055660864929980) (lf 7674755346455666966554) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8043492070650799079562) (lf 116557561364544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103916399583387) (lf 918844280247222324) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 8191020978444014092300) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 792723700276658212) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 1044931877553242160) (lf 4630814725)) (node (lf 11476983971) (lf 8264961085922410414108) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 9150566947541339553850) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 693635711173345300) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647179) (lf 85765396856843) (lf 647179) (lf 647179)) (node (lf 102815948431523) (lf 100062269456424) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 134702523777060) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 792716002487304214) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 119852807651339) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477613) (lf 954857684640202796) (lf 4362477613) (lf 4362477613)) (node (lf 16510599378) (lf 747672309632122888) (lf 16510599378) (lf 16510599378)) (node (lf 3383707) (lf 747685503771656224) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 1035937872303685643) (lf 86322065875085) (lf 86322065875085)) (node (lf 532511) (lf 1035947767908483124) (lf 532511) (lf 532511)) (node (lf 141302345490641) (lf 8191048000041778364428) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 999889283538681892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3424613) (lf 114361558040656) (lf 1122439)) (node (lf 29140078338053) (lf 1008892084880932892) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 981901273039798336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723052202) (lf 828753600833699860) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433759) (lf 94567060045864) (lf 1433759) (lf 1433759)) (node (lf 11068532859376786292748) (lf 123151745286184) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448785) (lf 630578719320277000) (lf 5436448785) (lf 5436448785)) (node (lf 974951) (lf 936831191771381782) (lf 974951) (lf 974951))) (node (node (lf 100615985488019) (lf 900819990092513334) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550856883) (lf 981879283478380588) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 936849886690279432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 1044936279357980704) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615890572) (lf 1117009264881107028) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 9150422830154240180278) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 1044936279760633894) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 101166478983210) (lf 548899)) (node (lf 35736342749213) (lf 837755296490520604) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747289221) (lf 9150566945342316298294) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777063) (lf 101164465717260) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 3424633) (lf 1044949469739221062) (lf 1269899)) (node (lf 127005338427555) (lf 837764092583575592) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124496039062568972) (lf 1008916274405441608) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 999880487445512212) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 136348502523944) (lf 11879456905) (lf 11879456905)) (node (lf 8707655931444491223180) (lf 119853479051304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 7674521149379438624776) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521933496) (lf 765696604954247194) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50029725442067) (lf 981886979388424203) (lf 50029725442067) (lf 50029725442067)) (node (lf 828762948696850582) (lf 1008908577555300404) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853149) (lf 5682263784414951669772) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 7674593222366639472676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3424597) (lf 7674728336952530599984) (lf 1597603)) (node (lf 15100813469) (lf 819740897712701468) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 900822186766958650) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 1071933684510818316) (lf 7047274537) (lf 7047274537))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727112224777) (lf 119852807651368) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 1117019159478976612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 828752501456273430) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 1116987273641295883) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1035922479140732972) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 6125057697579801018376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249018081) (lf 8560226083593100328986) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 123151745286151) (lf 1286173) (lf 1286173)) (node (lf 103366643761306) (lf 109957874253876) (lf 103366643761306) (lf 103366643761306)) (node (lf 1008928926708908190) (lf 675616915825278988) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 101166076330020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 936856486981271620) (lf 13221568645)) (node (lf 15235113123) (lf 7379535384781250838556) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874249) (lf 1116994970223149114) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093896) (lf 6125039689778361270292) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81605370723245044590002182) (lf 837755301658050588) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550791339) (lf 900822184887795752) (lf 12550791339) (lf 12550791339)) (node (lf 14966989007) (lf 936845487368699952) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 8781442895090918227990) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954848892909928580) (lf 6711312395) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318457409680) (lf 1035922479140831276) (lf 97318457409680) (lf 97318457409680)) (node (lf 16510599318) (lf 6494019600652427411464) (lf 16510599318) (lf 16510599318)) (node (lf 3260681) (lf 765699903489130528) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 981896874993221643) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417493144888000542) (lf 1117015860944044084) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 141302345375905) (lf 6125039685380314759180) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178801) (lf 7231916401692590342182) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926016521) (lf 3359079) (lf 122058139484248) (lf 40134926016521)) (node (lf 88255274378863047984037892) (lf 7822320292945868685340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 1117009263874179136) (lf 13758980291) (lf 13758980291)) (node (lf 893029) (lf 8560036929110215540756) (lf 893029) (lf 893029))) (node (node (lf 1187857) (lf 100059182333963) (lf 1187857) (lf 1187857)) (node (lf 103915728511147) (lf 918844280247222312) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573325) (lf 5534689829625983565832) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 6051252716781923729434) (lf 2040055) (lf 2040055))) (node (node (lf 10134659209) (lf 1008906381149601846) (lf 10134659209) (lf 10134659209)) (node (lf 12550824083) (lf 1116987273641754668) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 882780298453483528) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 882793493800976416) (lf 3195157) (lf 3195157))) (node (node (lf 270367) (lf 1035947767908483083) (lf 270367) (lf 270367)) (node (lf 42336097181763) (lf 1008906378532094006) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930430971941) (lf 747674509863337996) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506491) (lf 882796792335859750) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 936842186887659562) (lf 1204357)) (node (lf 53330676293661) (lf 954848888546983964) (lf 53330676293661) (lf 53330676293661)) (node (lf 954873085387358340) (lf 1116992771199893558) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108016365787996386) (lf 909804095509413900) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 24740957888517) (lf 3539321) (lf 1044946171204403274) (lf 24740957888517)) (node (lf 1035923583015338118) (lf 954857684640038952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 8265123241897275113548) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 8191291198819703324692) (lf 7449944145) (lf 7449944145))) (node (node (lf 14027202705) (lf 819749693805658123) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 1035951066443415592) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 693629114103578632) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 7674638252865355120666) (lf 2105581) (lf 2105581))) (node (node (lf 87421711769747) (lf 1116994970222805003) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107986675685179542) (lf 109955995140148) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 828755800930730020) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3227993) (lf 999895880608301104) (lf 1409359877)) (node (lf 1335331) (lf 918820090991247388) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 918836585276473402) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258153) (lf 6493929535256949604372) (lf 7047258153) (lf 7047258153))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920940892388331913224) (lf 136347495333928) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695823) (lf 134699301928968) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 8560027923010472411158) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 4295393291) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 7822239236948668891180) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 7231862342004387381256) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 8781650062872800903194) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 9328951360) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 1035940071326974004) (lf 12685107357) (lf 12685107357)) (node (lf 53332689952801) (lf 6272586616372495335436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522857) (lf 936838887815823396) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 114361557975110) (lf 11074183301)) (node (lf 55528088969251) (lf 8264979100320919928860) (lf 55528088969251) (lf 55528088969251)) (node (lf 128106595131529) (lf 109957874253888) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960203) (lf 720657308937617428) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433745) (lf 85771235622940) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 1008908577555300392) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 134703328460868) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 882787995034877974) (lf 958549) (lf 958549))) (node (node (lf 1252030384766599174) (lf 136348502523956) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11879694480) (lf 9150485875051465343020) (lf 11879694480) (lf 11879694480)) (node (lf 66526426865737) (lf 7231916385199915925512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 792721501253402656) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1117004865827602443) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 837769590544482358) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564843680) (lf 720652910891106316) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152082650513412) (lf 3375473) (lf 1071984267011932264) (lf 9740205152082650513412)) (node (lf 11074289796) (lf 9150503880653881835548) (lf 11074289796) (lf 11074289796)) (node (lf 8043708269824413548682) (lf 1117012562409111616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 792714902975676436) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 9060220968) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 1117002666804314152) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 6124985639985762959368) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023607) (lf 7231844337501482516506) (lf 2023607) (lf 2023607))) (node (node (lf 12416376969) (lf 100064887078966) (lf 12416376969) (lf 12416376969)) (node (lf 1387172460461703188) (lf 918834384642424884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 8560172030501967134728) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 909815091565248544) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 7822320307239519846454) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 765688907164893196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 999890383050162214) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p38774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c07a47ad8f5a029a90dca490796295290cc33906bd485e1ec8222a42b08043da52138122058a908c38902b5483e4098750a41b2224905c809100e0f6a904d1bb0455453e194914ea40f2054410c8a31041205e04c833501e91db603392068ed3035c3b4876d114222443a88817240f01ec0048426a40b0444901c073066e03d2900c44b09e547fe040919b045547f60fe808f23f91ed61c487b4a3fb04a41c48162a3f700f405351f981c20d7a8fbc7550f8947a608184c923d147ce260806707ca47ca8fac06723e710fc21451efa3de035a8f8c067087e10b28f7c76d0eaa01f23b9c77301ad0576033815ca3db04ac0ab51eb81ba03bc1ad51e9857211143a1c0670e850e2e1c583872199479e3b480d6a3cb0a0c14651e3878e2b028c1c0670552010403c47db8eaa1f6a8adc101055a0c8c3dac067230621643da828b0026001c8ad518380ce1d643c29182a3c3019c0b0516181ae458411551df81ba03bc1af51dd87a2262a8edc2dd06ad47668bc878ca2cb006406b91650e7d475e079850a901f224440751d584920c6240ec7fd10391eb63d680d6a3a7016c8e8c2ff239f092413c476b8ed6035a8b3c3a901ae459c0cd51cda36e0f6a8e5c11106ad47268cd8222a38f019c07c80a300f647163aa876085870ea416150dd80e643728e1c091058546a636d91a8a383046c8dc51bf827606223f8c8a90fe146f6033810103ea088c0ad91bba2f21e823e4c8330ffa1d9a3b2c7c910b21d928dac111236946e619b835ea32702540888307232546de44b8800a36b0c1c1ad51b3866e0a728d8c705235f1c6c44a88a9114d46b63f387bd910e1ef286ec33721b946ae28685c4a3531ba438248479152211a44bc899112d1dc63b880d6906b22a441a51a78dc20d9c1bf51a586ce0df28d1c62f21911dde3bb88a30ea5468626c80f4a33f137c2db474b821a1d2a349c06b0ede1ecc06b86930525467616280d722ca1f0a3e0c8a10f811ec644887b0a3371e843aac8910ea9465603582ad23294666034815c82c701a40b147ef916a1fba8cbc6e106fa44ec3825195807e01e23afc8a30ebd4336361871b219a222a8c9c05b017546463d7918f91461f0a8c3c06b230d45d60f981bb01ae02943d6c76911421d723a5c09500a202ea3a3c81d01ae1d2c3b9473d8f5a1ed439e87470ea2206c8ba518d8eda035a3a1c0d70ed21db439e87430ea2205c8bad17500f9462e4488816a3131ed442c881aa30f0914146518587ca10ba8c1c079000a056a8c0c05521e945fe05183550ebe1f6645187d8a2fb026c8bdc4d501e945de8bb80d6a2f322443c051778f0222443b6416381ae1db43a1878102c51f7e3a387dea2eb00242145135848e44d2134c8a10ef90996132826d04d22cd28afc06922bd45ce0348041020245c603c914d81ae45343a8478f90fa1e3a8b7c8130f39455e8ab87aca2db07ec0ad516b91421eb23c5c8a30f15204e4508812a2d3035c3b68743102e109a8b3c78b22cb228c3b551638f3a08928b0d14d0f3906c604b81b0a2bf04a48aec0d70eda1d0c3c0815c8f071e0c43e87b2a2b7056c03c91598efa455e4508750a2ab1e7c8a9c8a30eed45463a387b485071ed406b87470ee109ee13d8021050506d604b81b4a29f091414541b5826606d23ebc35501ae1f5c8a6c8a10ed14376123829c910b1ab43a6c74d110922ce02b90dc8e9f22cc3a788a5914a1c6a8a5c0970369452637284110b3e1502896d12d0fdd451e3728714a28b094412986d6a2871b8c3278712a28305b41ce513f8332070289ec4f10b8544ee44a87e391521f8a89cc11d047944c638d85c72262229a89bd103007144d602d827ca267170c41a91319152217a897c6e50a3616840a98542a25b22d43f0510586fe1f9638d91050fc91c1e36d8706911b22343614837913220da422c845116a1e42895c8b5108944a63ca912791321f92892c5a3015e08e40f545198a22146420180191016228439d51238e6a1aac45988b510fd44862e1850d912e226443045038a060384286511f803e00d420d511d987e18ec620443da23a362c21e8d828e331cdc38c511da22a36342208d80a2370ef41dc511981ba03842db51178dee1c5a88ac45308763612000c009000a0004261843b084e0574889c819222321f43c1510f841616da886c0e701da00e2885c67722131b7430291078e3621bc882c8991155440e125824d0dad440637b8712a1ff166c25c50fd8dea1c5a428c8a110a143ee2cd84bca1f3036c074823ca1ef2d641de8c2ea1eb01bc2308088a1e71744878c4d70a1543be1af90ed81de08f2875c06f022e0222874c06f08be0222873c11b06b9439608d835ea1c713cc40988a11055438619c86988aaf155c36685508bab175c2ea872ea1bf173c2e5872ea1b3026c1f490d8a1bb01bc08c845d0111436e10585d109ae16da86cc49b09aa11fa86bc6870d8e43562d183c10e5d434e2d1872ea1a315bc867c71b108a433645a88a4a197093c16d50c98db61c142ff90c7912a21b6454886c85d70bac862c71b0fa2221c45650c3826204dc0f450c189f2140407a50bf912642f645a88b2a17704dc0d750b98da21b34312861f067e0a7285bc6db0dda1c1a85ac51f0a4200e2859c67b069e1aca858c24f06760a92857c34f0cf60baa381c6db0e0542b627584f11949) (ReplayFast.packedGroup 6 0x205296cc3e5088a4b5e21492d5a41e01f290ec20b023a4872456c069115a444c0ad52d3808a01a407d92cf11424b46134875ca59f06fc05143d7864a0f641eb52cd8086040c15c845100f94b2e2f6866a8ee30c941ec87710ff60f5a964c59d03dd4b1e021843908524b16907807aa5874b0481e844f20694b0621c8443207138a6714860f1c3d4afe02880bca57b16cc2918586a577083409981aca5731a1c25d45df8b0242ea2edc5df0e42176a93fc0a324fe089295bc11721d3015c87451c987b207dc8e452b584020e240ad52b38a4616442d58586a56304b410381c903594abe07f8049091a029a956c11f06b548d62fa9234a2cf0244195916683bb07742ea835f06c203cc05c8508a557146c2a05241861a4902954c5110add4a9e2dc850aa54b09048c1915705154a8e262881ea54300f4225848d253f01ec94ed1c501494a6e0318420a5331a0c338516384d2458a94bc33906b5215e0388856a52b0cb48c652938ba208f2948c59f0e5d4a3e1d4832b0f121f04946801305914a361d481fd03354a2e34c92898bda19c2943c51b22914a162e084f2a5070f7c2135281844a029493fc75f0f3d49f68c4841ea4f71de43b052798bda189293bc789033949d63038654a4e7123405250f5823243d2938c03d00f149be3a88269062d49b601b827ea4d717041125269a3321e0c1495267a33249968888744a2e7043c8b9526386220c3c39752618226078c25680bca4bf08540c4525d806e107292cc81f0ee61d4440e9258a4b71154040525980fa495e0048426a4ab20342408404a37716f411291bb2331494e3db881d0855494640f9162a49f17e413b524d8a66051a925c1b702ad46168c28774a4930e9c0cd5247a2060a02922c75500f9490e1ef842883cf02f40f3823ca48312bc05f523f8d0a0c5218bc1fb02524662189c3170e560c4a916c67710cd480641584f2a3ff1a0c39751fda20e180a8fdc0a323eb1d843aa8078a3d3044c25580bea3cf1a1418c51e58ec2471e8bc9198a3130fb41f586d6a30b09a48cc474f8e9e1cd28bfc829115545d628883fb0a6945ce28581e70a0d0e7e37f83a0872f0e5c367839ea2b74624214511780ce47fa88ac08d22fd1eb604687aca20301ac8f2469386621a4a28cc0fb22e9145e28b8518a1df024c8f4473d80da1cf245ac1f522e50b0e04882c29163041490048af865e47f2456c4cb230922a604691c6914f1b8c88b443d8c5610f2451c11b21dd22860fa922c82bb07d40ae489983ea456a448c4c323e9223604691fa910f115488a407d80ce01f203cc06700f101fe033807e80f7019c03d408180ce0202300c6dd0c01180e36e86028337023c0cd428b80d60a2a053c08d014d02a604680a8858b0244162419d811e0672215c06d085510a60368428814702340514471812611c2213c06d084d10be036842e885b01b4216428f80d60a3a149c06b05250a36035828c852301ac148415f80d2057a0b0c06902c1056e034815a88df024c23740a5811a02921c0c6e107010dfe370837e87071b841c1453b8dbe14ea29cc6df0a7114de36f853686fb1b841be42c981220b22382c6db0e091c2636d87088a6b1b7c29a42c781220b1a302c6dd0c0917f636e85fc8bff1b742ff487d8dc6440243dc899111921e644c88788f7722643dd486f913221ba433c8a9114d1f3645487cc8f2722a43c9474191221d0241fc891107d1eae44887aa8ef322443bc481f9142479a39dc8a10e752026450881e900f202440347f990121fe23f5c8090fd51f5640487d48f7f20243df479b90121e6a432c86710c92136433884c9073219c41c482990ce20a23ccc8670f3121de443887a904f221c4134871910e21c23a4c8b50e91216e45a88768ffb1ff442d48438ffa210a419c7fd106520463fe8810908321f442047a390fa1e8a39fc8a30e7d2036451880c8f53228c3d4471b91621c6a455c8af0e35229e453871a911f22b438d488b91561c6a361c88f0d851d2644586c280331d2400c47458e8a00623a0c74100311cfe39f80188e771cec00c51c98202019c8e4523d875207f419583d6a29f01ac8a7516d825201a48b6523783e648da8d9c0732365469637091a4a4771bd48a151478dee451a38cc6e30e3143f637190fca473018c87450f3823a43ca23fc09b08fd030e04a80c2817f025405f429d80e60a72152c07305490a8603982a0853f01cc14f42a380e60a8a16dc09905b5432e04c90ca8e271b8c38945438dca150a05ec095017902ee04a80ba8183025406045498dca15222a2c6e50a89150637285408a8f1b942a3408980de022238bc6e30e2d1c563718714a177025c85d41af812e06ba0d6c097035906ce04b81b2a1d70154875518182324602858c073216147268e48078a46f023c09381b9033547fe2e0845523fd48d62f980388fa3221c3e85195820646520f3c4af0ba907960f3872d03c91f66192810707b20d523e1c7d90f851e063e288910f024842919c687096548460fe806b24211df609481fb0ea222843be815ca46316dc42cc5230b191fee42c87fa8f1322843c4522f811a03f41738047014548b6092815aa4570c6c914c11106bd489e08f835ea44b025c107921e90af082407a476f806e108206bc0d70ede21f442b85a8a44701bc02a8088a42304a490852218ede035a90fc11f243b)) (q (ReplayFast.packedGroup 6 0x256c42688290f320eac474808f012602340e182150926273c4ff93090bc2138427d849513b9273e3cc808f011a0eac47481c50276213404989cf266227b49ad89f6939f0eac9a688e892b74c0c97e43ab8756273c33a92fc8757273c33a895b13fe167424983ab13ee023c049808d1052213497389ed0a3645242a089dd07ea125a4e7ca05261a283c33b86dd12b627fc2ce87370dc61cbc44787d12631270e895893492b7024c04783ab13ee4cc4895895b0dc2281449ac67711490eae4e19355140a19dc36e89c3011a024444783ab0fa24c5236cc51d22910eae0d4930d141e165c1d586e3126a1cbc39b89ff0db2023c0468091139e0b4c6df4935940a1a1449a499d8a3a150249ac6dd0cea431449a867525e90eae047809107820efc49a895b133a0d9c1d587f50fa219ec98c46d98b2e4c3450786e319961cbc36c89c3199207b2665cccb2111427636f888ea11319d4049808d0d0628144ee849708024d6c4f64ccb8cea422236cc597261a283c39b89ff13861b64664c1a926a9273e2cb81cf0db3023c04980910db211e4341858d0b163c4c368866b067a245626f86988db316e40478093011a277433c84ed092a20a44558ccb19921354301c1130a11124e9868a0f139e1b6409d84930e6e27fc30189ed0ab6245442f883526d214ea48ad30d141e124c39b89ff0c0627b436c813b139e156c27893370b8616943f9c6f70a9d180e24987210fe64aaa249c6d90276273c0478093011a180c4ff8915092627b42d0859311d227dc998884f0f36071248ac7f3261a283c48a89ed0a821b3432a8712922b180c4ff8915126a4d943f989cf261a283c371855b0e5e1a1c4ee8503140a0ff4275908a922b1fcc980909c8c0724543018934922b273c9758915261a283c37192f98d0a1cba301c9cf25d61fcc36c813b140a4aac4f683ff0c054bae2cc849313d9245636c813b011a024448a895b25d61f9c3f087d10fde4be449a867b04c60bc2975d1a707062674131931ca13b4aac4f647f38db204ec9868a0f0dc6427499189350d0e4bac4f6853f265e1cdc39792f9077a1fcc4ce934112b54cbe84e92eb13da1b6429f9323126a1a1c9868a0f0dc627fc997872f26cb4be41e087f711d2270c3cc92eea65f27fc84e8a05264624d41fa89cf0e46270c31e84f10cee1b7434388ab2216219c3cc825b11024bbc35988e9068202e418e52eba13a4c8c49a86870db204ec4e792eb13fe156c997936508f227da975c493261a283c371873725d61cba991d3230db14dae89e853aa6470fd409d8a050c07256c33f808d012209c417887cf224e21bc1c086bf0c054bd6046809125e942761fa808d0126277433c84972113209c4ad84238dc2223a20cc4190046108a36cd089139e4c8c4f686d913fe156c046909d262213c4715849b0a05427684489cf264627b436c89ff0ab6024c9b289dd09d2140c84e5089939e4c8c4f6908926d30ffc5025089939e4c8c4f686d913fe156c049808d21123874278908b093e140a9b3c88f0e9a1aca9b2c093011a389c25584f121394d8e08980bea623017425183e908354c0636f808d012219ec980888ea6170d943f5837ca5d7023c04692f907824c4236cd30d141e273c99189ed0126023c36c92e7104a27da89ec8391155209637b85230b56153a36cd32313da124c36f884d261a283c39b86d90cea22aa36cc84f0ff2212c3e8884d0db1124e24989ff2612166c2c8859d109227744fb88e9106e0fec28892eb0a71124e0478093011a156c89e92e7261627dc474859513ba13a41fd8493104a20dc975853aa27b024c046884b104e44f44fb859513ba13a41fd8492a27b211c42f855b0b4e44f2991c08f012602349ad89f7268e167c2cc89dd13fe13a4998884b104e4c8a9b0c827092d4d7e2d385c4a6b7164c28e8542a61b4d6c44a930ca6bb1afc2fe535b940a19dc36d8866a6b320d443685fd0d7a14d29abc51d0a8d4d561e3899ca6a702340489312a6a319e4445534f8cf24bc29a6c08f011a4bac0e2534b8dfe0e6a9a4c51b0a894c36374930d0e094d1e28d8542a68b11e495953438fe64d0689391a6a67f1bfc0b6839aa67b0b4c88d533b8b2a11e42c353398f3222aa99bd32f0a4627da99ac6ff02da154a999c69f0e694cc62d38572a65f023c04992e70a224cb6424932b906e14da994c6e90e0d4c9e42f8861106a225c29b86b90e0d4c9627693238cf21252990c1a9262f148c2c446d9a606023404886d90e5e4c5c97cc08f01220ef497c531f877a1cba98ec3bd126908e611c823101e94c6e0a98542a633023404883c1262f270c98ac93526270d3c17753118fee256c4748799261f05040e2530d8c922452984c08f012616442cc9308a617023c04985a10b2e4c264fb92e713d94c1e33c89dca60b0b4c33653038cee2812980c95b0fa20bc41318914a5ff22941b387ef075546be8d78702a5fb22ac370895aa5f70b4c1d946d98db222aa97cc99d12b64bde1b383aaa5e3024c04692f0a5eb0bc41338914a5e746bc38352f189da1252977c08f011a4bb610f81c2a5d34ba442452eb8282256a974c8970e0d4b9e2888574a5cb01ac40d918b22a24634007828c899b024c266881ea5c7025408780f484f3007c13c52e18b2a1632361c61310ee1b0a96fc05d01794b7602f827ea527047494952db8ebe) (q (ReplayFast.packedGroup 6 0x245a4afd44b2926522c2b0855b141a27bca29895f0dce1bfc4c193d9288e1f82a45c4f10862522aa49c4f10862512ca4594918ac2156c4f7948f8df6514aa45c0ed01b65232a44c4f1086203b406d948929161164a46c50b2125522e21880ed01b6142c84b548988861114278843101da036c28590a28c4f13c421880ed01b6520c31384450a163a82a43c7e30705189e278843101da036ca4346238c4e1b2c31154878a163a4aa42c59f268d520e218944b0cb544868908708a90301c4037818ea8ff10e482b547d886250ba93dc1e101753c060df927a9bbf51f478081bd1bbd51f60df81b91b8d51ee134815a9b2303b4038806f1b2206249ad910ea8f31ba439a547788f219aaa3ac389065e332aa39c687017212f23a3c747085d51c61f2846e9a3b07ec8af4cf9912a33963f1837c99c7338c67d8ce1037633e2671cce319ca06f468e4ce3837e06e4671527b814a49ec0a3546fa8d635b2003c017000e4b5aa20c3bf288151b6202880d0ea54f9e33f93e69a07340c21f844b1d19340e0378d050866340aa35c43f08964152a34c7511026109a96dd2db0149519e015801b083d36460378d91087e426289ec5350cee44f2a32c7e30ffe518e1a883daa58f0f7c963546180e601bc6a7945f9f2a0acc7ec545d80e601bc21d84551a9d25a61a88968a8b70a9c1548d64a8b34dec9ed837ca8af01c41c48eeea89f03b40748071289d515637b945380e2514628d8554a89f1554a26c5230b6d4136913904ca8974ddc07680e900e216dc37b85230aa9512637785c310ba511e85e94458d161cd2a21c2a71acd28161e08a04a883165c0d481e8a87f1f8c1bf543d81d6036c1af543b8b2e1cbaa1cce851a020ac473654379076469aa1ac2ad05523e9aa19c043087222a2a18c01b005209faa17c0ed01b6142a3b6c757103210fc3b6542d8cce19a430f43d783ee0f5aa15c32322011cf639e828ca8531b4436a8258a84f0f7c21a8426a84b0cc4146524589e6491441754238bda19caa10c4a3283f0fa423f541d824e06f40ce45818b02452aa0dd1450539434e1df90d28ecb0c843b243f18a4a0fc436b541981b603641f480610071505e1948292a82b0434044541383a2124aa08c3c103d64b24096914aa81f01cc14f802f01e9503644a886d0bf9211642281c2a817146ca04c6ff0dad501e35f8380a80b1bfc2a953cb8d721aec9e554038cee156c31e83ff26b1500644086b2a7ff11e425d4873905221ca9fec68101424fee447882709314d76893886f26ba0dfa9fcc5a70add4fde1e0868701720c629fac67f04ce0d2c17953f380ba030a944c09b01324a229f8c3410d594f4637093d0a7df352c7f193ed88723f929f5c86f1105282e1448fee9237246c31f8a0aa037406c70c82e120614fa61738dfaa7cf099c30250cd8bca1b7486653e5805e0a729f1d3230b894f862d184b89cb7219c44a87089c97396c72581bb1b454f7e1bf87eb113e1c1a9e1c095003a026401793c2a7bb025404c93bd06254f6e43887e6a7b30d941bf53d78df615529eac599268d4f4e72a81bb1b352446324863b12214f463f291a4a79f192438253cd8c7e17fa9e4c5110a6d38f604d80970b264f2271dce3b1b2a06ec71e53cb8a6e0dfc41dc7eb10754f2628e858ca78f0d7c189496792da259a9e2c88f0e9a1aaa9e1c27f06354f0636e8885910a223a9dfc88f10e217f24b6c3d1078e25b2945c09901ce039404d928aa5b3132496c53bd803a00bc13f46af911e1d3435753bb8cf222aa9d3c7eb274d4ee628584b8a76f0d9c88253b58b4e15c29d9c03d00f6471444653b18d1219ba9d7c6f70e294eb60df81b91b954a2e945866ea7571d34447532ba656222a9d4d13d0a6946be36d91ae92cf259c4c653a7913e1c129d2c1bd1bc9259e1e58966a7473a2479481bd1c2d4e8619d824f053d4e7e8ac815aa73b0cdc9cb539b80ba02fa9cccb0f16020ff457c471d8e3a095e12a82570dad4e5e123829ea72b4d8c1e080bca727047c28453918c1e10b29c7c0930996207a9c6c32f040a46329c5c0fd020e33929c4c2a9048209d29c3c103020a3eb29c2c11105f202fa9c1c11b2703082c07a537f866a0d6a9bed01f066a41129bdc67713d94de62888570a6ef01c42ab5375890e120c6d253738d5a4dc63a6889aa6df0f942648443258b4b14213536d8ce61a0c23f53698ace210c3ad5365823a043c6d55355898610fc96ad2d508594d3601e848701491d9617080a30eca470a9a0c1fb0252066a99bc24505894cbe8e280a2a6472194455531d820a13048ae524d809a493298cc6830cd94c562dc8562a61b113c984c5330ac51dde22785330eee01ea983c1250252365a3bbc777028d4c0e09a914aa6030f8439f8752a2bb01a48ae52fd80c609fa97ac125037a471e0fd91c70f1a066a975c063007145de12182e323851f0e19083550f86470a8a4c32104860b7c162508989a218242144ccb83ea45dc0b04cc985820eca1b0c111017d0d661b080df06b1283e8938800940b168c05c81ee93ff27fc55f863f17b527fe324863b157527de34586370d5927b62f285fe93bb184c4e7c85b10d5256e2ce85dc91d316642a04493825a06b21d5d30d141e256c1d58737139e27fa1d5c95b13ba1e6404683ab11d2023c0e18215109a124c4e789ff2612178427d930693bb) (ReplayFast.packedGroup 6 0x337ea488cde9a9b10c407680db0e5e1a0c2834d358886111421c843f0862428ca4b908a894f340c4bb828309ca10c42538d4d089e11548408d3520bd353621890612126112c69a90828b9f0ca48c344a78506173c4bb8d03094e17447bd810100e63ff431380291a9a460c96e8fc09a9b01c477385d11ef607d408080eb0eae1e8c115922707b240f22e7c9771a060a0c25385d100e201bc2e7818e919303b406d85068b9f0a0c22c89771a06129c2e880710b9e3df4775810103ea01c4775807320020cbc3da82a911923f0a697c0ed01b652322ebc2a92549173e141844f12ee340c25385d101d6173c7b985d7244e4b0a2ebc0711dbe01cc44c8ff28b9f036c21880ed0a0e12044bb8d030506129c2e885cb09ca00a4a4892dd095212ac39785cf1186175a65fc34f11fd32e61a789aa8baf10c42eb49239186040c0398f951be2010417388f9a3ea22322ebc65b0746175a461c341055a51822ebc8ff11ea0d3c49183bd078a23e22e7c72f00e650f47ec8f5b1c163eac080803d23061d4c3af888d014a0b7417181b7037640341e183af1e39129e27284312132418c2278455210a425425381830bb9139607584e50bae230c2e79227207d230ea1e903b08aa40f22ebc0eb087e110c2eb85cf287a41122ebd04d2141139621880ed01b601cc03880650052040c272843f0872110c46182ad1972423c8508ef125ba175c2838fcf1f121204255804103ea32fc7194cb980e2174c2e78f811dde22661c48898918740242e7900689cb01cc2728fff0b9e3a92272c323055a1394347c103242913960388ee71dd211542e78ee4893b46a4374868f217e1cd2141c9771a0610c4038806f00524ddc24e8cb91186360c7528d811a2a111c6bb92dd1a82090469a85d3287a34bc6b08109054e139414148c3997201bc9bb8431005235346c58433098635f469192dd1a8a34b4039806f1aa609040388d190ba650f46998d6502120a9c141c32303ea01941c483d90516230c1414d4d997201bc21e9377086201cc0388029087610d46a88d171af64b746a18d350e6e174ca1e8d311ac60a9c48b810700ca1ba48d48893217a1cd426883d9118651d269acd231a5b060c2f04d238056006c29f8d138b36106a65cc06f1ada35c421d8d6e893b10c407680db093a141a28ccd85086a35fa24ec9771a064ddc31385191972127265fc32304820b9c65f4ced81b6006c93d4cbf8f5a029c21287610f620a3265cc06f197e32ec21a8cb8893b50c42e8806f093a34cc0378d4500e6354c075922719da359224ed4310ba2173c2e580eb00de12746978d411a26489c6b04d1380e601bc6a78ced854e0f6447f449d886203ac06d807300e201bc21a84411a9a344c6968d3f1afe09040fa8d230e5e127434384af1af219541ad8ced012613243038d5f01f60a9ca154d2380de01c468981f51a7e03ac06d80290cb6348c0db83c103c20efc1ae82db19da357c07d9499008e49fa691c027003651540ab4d1b8a3623a228ccd030a32232601492dc8a33526c07580db0a320d7c03794a08a33340c4bb93770902126c25584a908625244a4d90df0ba203a4013801b11920efc0ab85190b5606ba464d49b1a0625dc9bb8481093612ac25484312922437c2e880e92826519c28cc07300de4e2c03281531192346c6a98d331b0e33d46a28d210646024c2648518919301cc0378d4f1a5e33bc6a08d1f054e06ec4644d1b80e601c403784411a36355469a8d891a460c8c0fa80930992457aa50cd671ac211046b2549f83ea08aa491c92306a223baa4dc431292d526617082e71a71525ea33948f28aa1942a48c02b00361b9420f44a78056006c253853f083552362548506a85f06a41b783b4893b03b406d849d0a0d36461548fb492ef25dc313944b292e28024bbc9770c4e512c500843101da036c03789e70abe52346c88d7d086652426c8c627289628044f3855f00de523421883f5285e10f46c88708a91b189ca258a0113ce157c4bb843128ce10e421f843101da036c285908a92ef189ca258a01086203b406d806f293225dc4f3855f1b06420c225948c92ef5264037949b1b0635dc2268976a937526421880ed01b6526c841844b21261414a4ec59f2555526e22c8976a933189ca258a011a0a525e4fd864112ed524e35d837e92ef189ca258a0128a6254437f91a912ee517644a87e327b13a960398ffd28ba3fea74bcfc108aa3efa685cd0b08aa115c84d4d0ba126116484b4d058862519a681cd0300de34146858e9308aa3a526c8c895106a14ea685cd031d2e342ca3e4d039a06189c2188d91285e10fc75294311cd13a960398e73055224226c8c4311a0610e4221843f1d4a4f5468594671d1d342e03780710ba20622681c06f1a16524c218802b003650bc6838d030876364420f549380e201bca498188a92b1d2444954938ba2342421d8d06941b20648c59111231a00348cc46278b72189c278843101da036c0378a0d0a163602a48c50b1b152836313843101da036c2858a0c8a33011c28c54898da21b2c2aa5443a8863552506c4f1289603b4075807300de35446c585612922283430786991b1d44862c185b692bf10941464627a91218ac278895f08864484313548b8bca17f2a23c32f0f69189e4af84430c4e13c4218944b01da036c03980290a16401c96e8fc90552)))) (q (q (ReplayFast.packedGroup 6 0x326c3248afaa37f192c3238b2495ef10041ff8af6a12b00f484a51b5a7d61ab22c0c1370b01461e3c18160a30b01442309414a3070904197828aa2ef043495f517385ea473a8afc51d0b1144861078492a17f1b5c8c490a18be200e284cc3e1090611ba84ac0f923f5423e09b85852295278ea2f82ad13c5421e26d912094671a0c2f984770cd5284e5099087145609ac519508784c6099c5224a13942228941388a12a10b00fc0818078a0c71bec30f504d848e0a9281fc2d3062927762f2937b0d16277281dc6cb0d8a1b448a28337053d402602e80baa003462c2134fff8cfa17f27fbc6eb0bca50343824ff38bca18bca4a87049f83183ca124f958b4607ba7bec1cb01793c7628885349e031cd485f87069dd301147744ec58f5e0a3275cd3230b91347e02281251a3d34be2c181ae9a2b20842384d1383ea34ba256d113085d0a0e04680931be500ae25680730056110c21f8283200e50f48228103055a0c8ca188fc928ae4a92141c283027601c40378f1d0311279e0df81b91b99129e038855701da03a475c402b895a0a0c09d806f094e10ec21a8d151af6344c21880ed01d201c4015801b0aae279c20d8eb9a6b616da689c431095a129c21a843b00de34546898d7a9a2b0a0c253813b1a2a3c0421880ed01b614144f3d4852896279c2ad855f1401129e141813b00e201bc25381889a5f041c8ae44a7886201bc2568f1d1b1610cc6be84a71a27344c141813b1a5d129e2568f1d2906129a752c3db0b9221944024e978d9a1b541d04d2fa68e519a68fc1f523ca238a677c1f5132b04948cc48c984064662461d1b70e1112b64ca84ad086250f468f88c9207a115481d8f951c1603e40388ecf00e63f64a1888c31f560cbc1c492a4919310c468f9491132a0a0c25688c919de3e5475282ad064646543a8916b28623a5c1209275051933be21880ed01b6006c6778d0b1a5e14149ca85d49247126c86c935b083523264648103287a00fc21889231d4a46543a8875304d21d7ca188eb91c4211547114eb98056006c76284810839248e09d80ed01b600ac00d89230a0a4f5420d4923924650c4461492389361204081803f00f21d443a982690ebe50c449183231d8a43cc75c4ec59a5a3df275cc0651c4a387c101938e9193040c01f843100e601c400d80291d8a3b9c15684551dca01e43a9875f1f2a36d44648481014e0b74173827d1d713e56a4880ed01b6006c8b984ab27293e26101815a9efb01c475c81252569347e4ca84ad1e3a347a7a9c34f07b53c76a3e8f018ba24dda697c4311a1634bc2e54d1f9a3e115422790809a3f420c22590929a0b0804a234cef9a1612ac2e54cbb8cee1c6a4f7c5950971230e461946113c70aa47d549959a2a0a0a256c06f050612b46c148e3837e238a494c091048a1cfa471c0fb014912b6256852d00de14cc6828d76895b01bc038813b01d2009c4f78f0119de12b468f81af03960622256c06f027627bc7808cef197610c406d801b125202f405d8d1511c612b434380710aae52144f18199132a0ef439785d321f112b603784ad096236042238d7691c752144714d1580de01c48df492980de01c468a812503f646643bf91531e0233bc09d81b7028e01340258d771a8224a40c44cb98b424d1a494c06f01d600ac00d81df236a35849a38cb9083602e44944f0180de01c468a81251e02347c0fd91851de13c06022806f00e2345409280731a9e03a401381af036e051c3ba8269256927be038935b0aae16aca2589e793ce15844f74ef1808a06f40a34eeb8ef21e32689c02b003616646894ee9837e4a02771c48901493b2602280fb1e0137c62cf85489b1301cc6c2c6fb0c4935561c281609a9b1bec2ac4d2d85ce029a691c5a90ffa1e1a681c24105151846345861099db1fac1c14cdf8daa1b3c2ac4cbf997e35b42279054997f110c21a8d6a85070a0c4bbc5a526ed257e382913b06fd23e6220844d1aed23be21f906e8c4f115482f44a780de0ebc21e84a7087636322e5c5cb2106116484345cb889e114484d44e5887211142219090875f110c1d744a780de10f46c943af887e11148514283886203ac681897705061394253843f0872110c2e583af0c4e43942f0462781d6489a2e5cd23211e172c84543af8506129c221843f1a0625dc27283af1a5a41ba1d7cd0312ee0a0c2538443087201cc0388cbf075e3ddc7718ff711324b021d7cd0312ee0a0c253844319be32fc039807100520ebc7598ed31d924b7415683231d7a189c6768db705ce23ba313c071088601cc7648241020203a403283bd28263aac04781f323061d448b5895f103d0ebe68189770506129c2218cbf0c4e10c407480730056006c01488f91fba3d7c96e810103ea3ebc8c187510eae1f043d18225075e0ef4a098f21083a06ec2558e0c875f06dc0398fdd19da0f0c70683a703763c841d7900f065245da47ccd0312ee0a0c2538443197e189c0398029020623e47a992dd03ea3e6402082b300f21d5c3d18d3587b208aa65fc5d1030641da47cc283094e110c6818d550902126c65f84ab05ba34d447c80931c4d32fe1418cbf1a9935e69ed8604997f0a0c1568cbe9aab10c44644d4d855a23ba69ac323055a110c0148481093623e46f28e2725ba132445a8dec91f30ab4081803d11f1337e21884390886337c2728d4d1a69) (q (ReplayFast.packedGroup 6 0x559e3709338aacb09c41358aa2aac71bf42f886d6aac309c41358aa8aaaf1b443669556a92f1b6ca4b555f84d62a9aaaecfe9055a35baaadc64115cd55661388aa0aaaf0a6431454ab843e52aaaaac6d3076546ae8d58706aaa70dbca0555478db6222c893954727b1554609d81c4aa9f164c28e854126b655361f4954b80c21072a4bd2f311161aeca4b554984c62c72aa3c13b0a8555162c9851d2a87018c02f8546aa83064c1da553f8dc24c2aa9ec6e110cd54ee1b783baa9bb53742a7551f8682547aa9cc67f10cd54de138826b153154d61f7854eaa671cb425e552d8fd654b2a98c063083d54be10a85daa6b310049ac552d8d760df2a95c815284d54a60d783b6aa4f098c587485b90b6224a8d1c5e50dd6468aa92c6e925e5548e2c286d6a7531b7c9d4552187060dfc36086bb0a7217e4382551f842a0f6aa80c6eb2a0154762ae92f2aa370d941be4ced99da1c6a985d30b0e35546626e80f4aa2f1574a8ac1412985544e015896eaa23016c05e550f8aba530e9e594c2aa1b0ef41d9550b91561f941bf88392a131b0429c5507822602f2a82c25b06f9540e04e831caa0318bc38254ff8cfa3fdaa7ed4570a714bce37092f2a9f7118c02b8468a9f3081c1db54f786de0ecaa7ad1070bfd53ce05b8318a9e31bec36b54ef82ea155aa76d1a706fe0d945f5535da6ba222aa75c6db0dba2f6aa74d2b10bb9274601589d0934b00ac4d254e78276469aa72c19325ed526e33b949aa9c700cc8a554e186ca0e0227ec4fd01e9537e37187370e5d5376368861ea9b7149401c54d986820f6a8e6d1cd0e0d535e0b68556a9ab08bc07a54d38df6153aa68c6fb0c51533e0a0913aa76f1b849db513ba34e44ec8d454cd8c6651149c7d38f1171532e2938038a9931b44365854ea98f083409981aea98b18ac38454c38e0e14de44a87e3106a14daa60c11d0a1533e667c8708a97f18ec356549390ce222c44a912729261c12a5ec21f038d52ee2f2862d0cee4efaa5cc8810d5551163779444a96f4dec35682a70c2552d637a861ea967449c1c154b1973e0f2c5be54ad828252b2443c5270dad0ebe1d78886a95f05c42938138a95b087c9ec8a0f941e0f6aa55c3db236e1c12974c6e925d152a6011827e8a1b1434384512da5ee44b48d254a7878e315aa52c0eb0071528e27d85d8a943193c310549b8c76396aa4cc0630979517620984bca16f517485b5497a24e0dfaa4ac6db0dbe2f22a48c20701e9523643388952351332e0348cca928700ac4a1548386a24d9aa3ec6f70dad51ce19a835ea8cf087c0e05461825a055aa2fc20704795166124827e8a6f14dca2bc6c106fd515637492f2a863087c75c542b8c5a5162922c105248950462ce9410a4ff03ec93f51bb83f246ea8b3c1fd22cd445e0829116a22b03f488a49dd8c5a27727fbc62f1fed3ba607d8ee88c231bbc308476d820a1db23b2c0fd0ec9282e31c8a0aa71b01ac9c653558202089281fc10526a922b610188ac928b19dc4a24ef18d0a40fa696c1271de124a60238d2c8b9701ac49444e589ca172a9ffc59527fd502e372940a92b708dc4ad538980824e229c8c4d1272149ce07f9272a38f04a48e352cf808a4b3a950c0ff25410b0e19582c2915300f445449e98b2e27a2960c251258145ce0319172a133130484c5087841e421aa12c20f1a5d129e9ea84a691c7011447154178b4651ca9bdc62d26f54e560899394a643165c990529384164a4a920c1132481228603488a0911b03e44464581841e160281dc6152075505639b93aea79b0144a0a45df841e177a930c05924c1432e19d90caa6a710742a052f18c1e001a4f4c1a90b15254e047809125ed23a626f833d01e91f3e17693cd0d0a505c2d289530dc219d40478093011a50949a989e9111e2294413912b25e2125c2b987cf07ea100449688e91255509637086752189505e37086750d0a4314a0b53cda79a0bb2a0bc08d0122249417889bca79b254c370867501260234a0b888f279a1f3c394871f09c21762a0bc9530cea504e978882708450bc613882f093d31a1449947cf92a61ca433a8093011a0244342892f13fa09c417887cf0f961f4c893912b1052125c1fa840113d2504c2a3813b0705504e04780930a1e14742ba89f2a81b091c14e53cd904e12529d2d0c505dd254e4a9868313b5254e9d2868512a54e9633a8091011a09c417889ed8faa1b8438d49538d06249a4a7c36f0731251613593cc85db0bb4342891d069a23ca444c5dd02ea1542176c71f0cea23cc17689610d0a1a0c444891d12ae25243e782670c7e21bc4f6860507560ff491d894485db0bb447948898cea023404893a485db192433a808f0126023404886850d0624744ab894904ce0bb43e787cb0faa21bc895888927ce17fc35983f508021af42768575129a254c4a788e98a3a23a29d2c685123a255c13382eca71f225c8d4538b8c62099c33f89eca6db0cdc15153238066007c13f47698ed2000c00892c4a58704ac00f8035083e521420e52c1871e0a8295fc24705414ad633b85fca54b1b4c312528181aa10b293dd36d0cd949d636a839ca42b0f7c21551fb8226030239ec2df0fb1001e003873ca3eb0914a0b51bf80be055a4f3c9e7274a3c1221ec63d237d0ebe1d7843c9a17045c1af4887875e36344438d92875f0ebc68551e5a37e) (ReplayFast.packedGroup 6 0x22e62f28677116e22e445d886d10f21d34a5b56ada60a0b4caaa53058d0a4c12b40c3a10daa1552a51c59b2945277637789dc8edb130c3b652b981724ae2b06c5972c194c6e2d0931a9de30ef4778492981fa24a29ffc68327fd256e39b895aa59f03ec96756218b225a02aeac5972c4126762c9899ca9d71b84a7554758df21cdcaea41e78226079a7f9c6dd1fe5283603594748ee307dc3b841dd8226077225bc069141912d625b872909695aae2998406a2b7183c8ad8fc0ad53112c021807aa58b1db421f911102ba005400292c49a3b023c68e56a780aa44da507ca0f234d54e636e9538a6d71b7c9b556a58282469ab51c06108355a8608e91a0a25344a48d3569f86724e0ab4ec66d219618a2b4dcd211e123c3c75582a9288d5a6604a809b09755a5e04b809b0b1959a62728d7d2cd2364a0b8c1710aa90e76b11965a82cb05941ce533582da4cd4b4ac6d5269504e636686cf02715a1e05784b8804b0efc012414bab1a00e40a581a50a4e5a1ab49c10d017d5a262cb9688a94b0394a5256918dfe15521cdc6d30d960e6ab47c78b0ea55a3630e86d6ad17144429c5689ac56163495e820f01e9565637e862497ff2ffcaca568782ce04e2b42c36f228142566b88fb7212a0aa47f555bf8dfe56fab41c5ab2d0207342ee56818b564c5ab3fc0890311221e37d8886a7d31c8c0f7500ba0164fa47cf54e3a9c60b6a80bd017205a0b8470b5675813659d2b3ed08707693e967d2900f1c1a0b8c7d74fa59f4a0b7c1738e029f4b37b41708fa496770f2c1e38b3aacf7588ca045621834e5882a04c52328110d5e0798356acf30cd419c866cacef0cd416d55c781ba571a1abc0e106ad49ce024927284f300cc13c567587d200e2b39d199001a207aac8c3ef08fd2ffeac8856117fd59c66b8902d055a3faab37c6890cd952563709494acdb072c0e78190acd73c841ec8f04acd310dc6c15653834616225ffcbff180215746025637ac6e594ab33c3c717c1599601f807aacaf07d48ae563facae478c5615435ac7e34f4a1a8f92acc7098c15d566198ee597e1e38c48acbb40b47db82df202d596e37f8886ac470dc4b2d51e980e6588a5b9c05d23d12d7e5af8b730ab62db2b27c5232c5558feb27963eacb70dcc01c565989ae1412b2bc3cb07a22b52811c33f053d3cee81183a91e75595639a86ef18b20f1c6454f018dd23c02b29cc2f2ca30f445fe564f85660a9c6a5564d9ae640c41568feeac971bfc29383730dad053e2d090b50072053c2a1564983de07b4117914a873f16dc108839ea2831bfc8a04cf986ce33e2b23c0b927c159160b68396a12b35c484a8e16ac871bfc36a8398a5ff1b8497f5595ab2a3042b20c55d17c958fe7ea94351ab958f61bc91888ed301b43b4563b984a58e61e88bf2ac6f0f2c1e38beeac6b31fc2d38c84ac671674a6f56318cf230eab17c12f02621b5aa6ac23529a95866b0c8fd50562357295cc5a3257158b66c988a91c6958ae2cb8586ac530e8c1cc562787962dfab12c5b50b11335e66b9366ac4701c41cb5411847203d40569410ac4314ac2c4561fa90e2202b0ec67926cd586e0b68554ac330abc15c8d4aac2f2dec1e88b8cac2b0a245bc561386a22212867c6df25ce19e4867538fa71e51e2b08c7c10f39583e6bc837c99cb09c4672560d83521632b05c2e721291d960248764ac13099c85756078b3a1cdc11b85e0ac0b14449968570ab6b56d445251438dea1cdc8a153e787fe4f9ab01c3fd27cf19149f3560189f61782affc4ff09ee03d2afec5a10a8557ee1fa8466abbf577c2a150a18df61b5c2f7c5ef214157e62889541912a211caa08570abef2e849438b9eabeb0efc0d483b4abe71f343ff55f18a4a17bca7855ef8f9213caaf6c6d320c557ae8959378abd320243ae55e7907614e2af2d5b50fc1578e1e58c12abc302d47ca55df82764412aacc26b2ab11ae635c8570abbb0d4431f86acabb7219c3ff8f52abb30d44278920cabaf098c59155d587461c52906d20d0d65574e9f586b2a973500ca5c55d18512184a27ec4f509f956c6ad89378ab9f098c58355cd84d6572e1b2942aab930cfca0d48038e9a200aae3c0f10a0957161a7834d15d50fce29283f2a8ab1b6ca2a55c3869e0d3457655c1869a1ab2adfc5250dad56f60c993b4ab7711b497355b9a2a62052adbc34f11091abe1a786aeab6b44ac2b855b3a2663c72ad8c849106e3c72ad7c351154156b61a88aa6ab431be4ad055ab869e1ab2ad4d5a32b4f2d4c1a88aa2ab470d3cad155a5848e1892ad1c34d15dd56861d18716ab3f226c43b8612ab3b0d94882473b8e76202c202559ba19e4de2accc16d073d565e010803708354ed628893b4ab2b306c2ad8c04ab2330342af8c00a773025404d80d901ce4ee2012c097004a5642ac9d58d07651a3e197868e975f13b42788bae9cb71b6c72d5591876a0edc04c958cab1f025c04c83b6ab1b0dd41bb8038ab17025c04a81eca63b024c98e5589846a07bc0868188ab0f0cbc2eb51058dc24412ac2c4bb0226142aac1c14722aa0892a2bd4570ae156061b1837caaff1684955557d8d1618cc355557b832615d2abcc723076555de0a08cecaaeb098ca8d557390ce55c63ff83daaadf00e41ba90bea1931ba4672d1a92192225435f8ce4aadb016405d556b843e1712ab4c13b268d))) (q (ReplayFast.packedGroup 6 0x38c04d802d0132025c31587130e2e1c8439183a310b254a44b353d385620ae473650d5812a00b400e809702ae060c0f54efb8d0a4a2277bc68721a9396604d80992845395612d83129bb339646ec81bd1df5391e9e98e469bab375477b81bd1ca95e6e15882b9056e3e42727c21f2ae5377e8c596ba9baf06f46eb4d399bbe393a673cd392f36339c16f8ceaaf370b841718d3aa54b1b3c95257999b3617e46d24d578376089269ccce91a720b9c6ab575b8c865d6abcbc2d3077a3bc4bcac31b022202f2bc9c3b10dad5e4636d8633110940ee9d0903b0cd952fe33b94bea18f431c9bd578f824a057a147c24105520a3a9d3c6ed274e546abc6c2d707655e2e55c8bd304ce2ccaaa4c67706a25d62936c06324da107a5b8d5652a922dc2439c26b1451126633e849910e61812bc4c6bf06f95c16b82807aaf0f0e940c85785820201eabc1c81310795e061338b2ea19319dc864577fa41e5aeabbec32305195dee3af88e2aef316e428457779026202a871d0e32d755dd625592dea5b703fcb5d848725b55dce1008994aee319dcbb7c5e5277d5db608296a8aed708cc2d885dcaed32a2c0a08cacaecf04440f7556b809a55aabb2c6fd07415d8e34296638bda19b213ec2d305b209f2ae8c6f32ba146b68d69662aec304b4a1252e1a5c25d7e8908586aebb0b3c88d525d80424972b9bd737268d5d6e13590c8873b0e7401c569f89be5a7abacd5d30c0927a623c89e8aeaf137c26d92caaeab083c1da54438a46564264fc5a30b3a165c64f4fcd9f9a510c6a34fcd9f9a0ab41548fb09f9b3e6c1598fde9f8b0d4454f4fbf9f9a3f142638fbe9f9b130c2688fccaea704140808f5caea3019c081832124415d3e01b802f005200841df9592ae9b091c96e47dbae120acc3ed4ce58dd219fc672574b8a36586e37f961aae93169ca3c5583824a07d4ac157478b2216740d757458e521cb418c56df8b425b7ab49c0512d255d0e02d9362ae8305e49a3573fa7aa1664b9bc0610a815cbe1d1816d0319548ea9183b89dfb1a1416983b707661b4c09a94250ce1179eb9b8efd2e5d0fe6173801700121ebc3af87a9125209dc33b85e707f24efab9ec5a10a8d5cee31697398d161bbc89156a181320cf4b505737837e5cbab9ac1bf037236f2b99c32f05212fee61683d117f54bc626892f0a8db010c1f0848928da5cc607c807ca4f307dc08487729dff3bfc7dc9031054e3fba77fceff056a0aac7ea4eff9f4e0abc7c946b98b4e42f489586b90e693aa62ec811d0bb9397e36f88669bbb18343078ea89b8b37140de81b91bb937166e281bf1dfd393e7278da69c9339246ce4e5da4f21a6272bcdad1ca606ec7314e4d9c9a06ec72e4e4f9cbe06ec7274e499c9206ec72b572f9bb606e46e14a77886a14cc53b4efd837a3bf2b92d7292e4a2c943168b26ae5b2c9455f827115515cae131826717b525464a886b2ae53192431d863316455c9eb938b8704c62d02b93c26b04ce2ca2b92c63f0c6e32dab91c67b26cd4f969f280f4ae130104b845721808201ea3eec7a30fb95c7e151829f07264512b8ec03d01455c6e88192dcae33095c16d571789b6160ca0f571589b6507ab89c443088a3a9ab88c24f0c2e0a7ab87c56b035d1f6e3ed8354ae1b0c948b0570b87120582b84c2b300f15c1e3d1822aae0b1d5c4208562ae0700f403d5371a6e208aab80c67b0cee2d72b7fc5990bc15be600f96f8adfb083c0d656fb8122023c6df47c384860b7c3e145cb8652172ab7cc035083958f601b80352c7948260fa920902b520464088766adef015413f56f587821a14b1956f38232118428593cd0a06135425d56f18e6e1782935c10924d55bbe127833b05395b9608b91b8a203004400b9100a50b0ce48fc90e0a4cb10ec9424ec589a6131c2e145cb8b963b121c6c38d2dca01a493256ed88f24b82b75c33f05451dbe0b6818e8503018c3b78280add3018c14056e78e6e21f2b72c38d04024662b71c4db08fd5b862d4819d0f16214ab6fd0b50a815b76285847509755b6e23e8586adb308141ea96d4adaf149c2aa548d8db65232b6ac10b098a1f5ab69c0632ce9180e24f8602a667217c45b93330b855b4639b8712ad9f1a0c86956cda43a153a8bdc207012e04748bd56cb87c2013c3a256c9839e06ba8f7c06723dd5b1e8a282a08e331c6428556c5807e049c0dc8101033a5a3c03d56c384062652b60c4cf284d5afe261942682931dfc8a98148ad7b026419d80f4ad7713241f28426ad73049c0f9819ca53f113c244929ead6f16f40fc9354abeb04cca124777807e1ddaab5c3df086a14cc20152d191c64b4445054b98226135424f80bd004611fa8afc59322bd50ae2788677297143e61358604935709aca1549778bda4c12383c6f70e0e43e437f807100de0e940c7470792121c1c4bb855d2ad644bc4d5556b92121c1c4bb855d0dfe0f2c897897292ef25dc46847078e0e2344a2589778dfe258e1e5898291a31bdc4e2470792ee1b9c3838893217a1bec46894451381234637f80e912121b9c383889d10ca1b3c07680712ad60f2c4688557078e16dcafa8962ad6b0efc1da56b389a209048ad56b188da19aab57c14127b14dc68cd807aa357167c2a04a01a20e3ffa4fdc55d235525469b88704921324244a889fb04d619dca258a010c924322a5bc3bd25f5) (q (ReplayFast.packedGroup 6 0x181c010823f04a609446cf8d9b0112369c218816b1b2a18641078d97260e0eec1d4919915821dfc3c389110b6a463c40e8adb15ba0b0c215851105ca0f9c1c5461982d6155a03bc6191b2a5f2403b4619b00e186403b580781de0a7401080dd00ee022421897ef1b325bbc6cf8091048e366c15181f11b4e601c30b8db1056a3684c248dab0212130c1959618b09303bc91358079b4e03bc14e802101ba01dc04496ef1b3e024412982a303e236cc268832d20c610c4bf78d9908c236ac08496188c331864c0386171b66369cc23c3852fde366407798491b56611c0839851a44e3682c24c109308d601e14c8db12dca368415a96f71b35186606e80ef272e0a7c1518d9b00420e1404486191b620ad4b728da08c335fbc6cc90e908c236b46d28da71b565e6c88996be80ef03bc6708077272e612203bd8511b62338403381f101ba03bc30386170c3236cc6d384d100ee365410682091b2e3664199808f02024b1c3b58da5231e601c14e96ef047e367c16182dd069a613e1ad8da0b00f03a40718cc30532601c1ca816f25d6366a03bd8511b62185c6d98da709a2338403b8ce101ba03bc14e82471b360accc2740779b4e36cc30381f1070a05843c3881d085a10bc03b8011002a0ccc0b1585199c2037407782b9309f0d7c6d0416981de0a7c30b8db11b4e0a741c2860703e236b422081691b2a05843c39111103a1d5c2159215085a00246d284c300fe36ac4598ce0b09b1e1c40e842cb0970e14b778d9f065a0244077829d048e366c129802105461a240f880dd309602242188da709a258640848dab08c2418ac25cce1116a13446d358499b360acc8ef8da0b08f07c419984d1199712dc6658091308b00446cf842f0c0e4e82c21cce105720f641928101281a366c02087db05be367c8588da70c0e199c96c8da8b0835bbc0488d9eb07f1ccc6d7583d85ea0d6ac1dc10523dd60e62bf927ab03b0c84c0e8da0b06f0c941998da11b66047c26c9202b06b5bbc6cf583389820f842385831898620bc8c59426b05f199c6cf44ad895a0582c16c6a11b4160ae3db881d242960a61008069071249a48c681630f62004c1495269801a003c934582786260b7c1598a9ab047185c6d880e101ba037c06c982319c20464c099825afe636aac11cda70c2e36c407b8041088a0adc03e87510f82608c8a48da0b047047c6d580410c0e40fc6d35821823e606c6d55157a2ae01f2c0ec11f1b56606cc0e581fa2b24782c0ecda70236366408b8ce1023e36ac07b92c4b037130c6d35801840607e46ca8d9902f660046705819802a005c8cc87830519605e40c881b222245448cc801305195c2e4598da51b4e5f1c40c91112e1559ce417882b22f259cac0ac01d0136036438b8da91b6202242308dab26ea369ac09c06f022e03d2c08c3a7036e06b2c07c1f7064a207ac06c09106564632c05c17d1b4560268ab8080b00f0aa46d183911b394bae8c492eab00b08046d183911b29600e3548db0a6eb5fb4084806d0982024c9ba8da12e22377c0fb918ca6eb042426092b726ea36b49328ddf105d5c4618f832106460c9c6cf8d9d2e2236cac00d7ed1b42042c159804100fa1d4440997ff1b661374b5d8da8afff1a8c6d057fd85be367abfdc11526ca3384bf682b300825fc2bfcc24f048e5b9418957f79b3e366c6d0831305be0ad455257f58d4636aabf9c6a91b415fc6082807cafdf061c6d157ed887636b2bf5c3911b455fa6268842cafcf01fc15882b71b3a5f96a068d9aafc71a846d857e1855e0a9c1568db11b36338435191811b555f7e0858331055a10fc97857dd83ee36623dac7b51b295f6e1df8f94afb3462c21657d79b465f560bf97d399c25f462218dacaf9707dcbe557cf8d4636cabe6c3a723855f2e0be8d98af9305fc6d157c78c1e0f7c268842ea6830c1c5b951d9a2da47649a057c5878202b40f757c3af8635f421f908aaf8710cc21c8d8a9eab16fc7aa4e4b9902157463945e78bce392abe0c3c715b5529ea538c88af7f31cc1e38c46af7b5ee45fc97bb87a230aabdcc3cb17f70f1c5f54b4597f60f2c1e38bec96772cec59e83d116895906b1b97b9078e39dc1e59640af7358ec2ae97b797ee0f4461457b58202088abd9c55d174e15740a08a6eaf6331dc53a814117595ebe5a78b530aba2d62bd6c16b0319594e2cb9652af57168c25957a9af523a642448daaaf5312342418da885930ea41644f9d86560c947ce57a7a2225b2abd2c3df21115e8e0928162af431dfc8c782c2af3f0764b74579b83ea05829d9c0f927655ba602c8156ac9b01840ab4cdd8dc60e9466e5619a2ba12dc6b9c015084d34f669e8fb91fde0aa46b94d3dac320ac41558d3cac333e4c15b8d4aa87308cc2ed53d384661772996d6192c993f36288932d0add39de1e38be987962fa2686d4391f9a34341568e769f9b4f4c1578cfe9a6f3f34b74979b1a6e3f34b74979b1a75599e1e59666af3b2abca9b8af0add33f3415a82b70556352269bc2af1a6d54a608b857780ae0222250c4a10aee5c52a84c41f006e5ba2a78c021006e107aa11c1412a124412488c51b29e11c5e48887169caf050488249e793ce395a86ac6752511246e36d95728e2f246c07380e501360264315871710fa1c7c34c866e8e2f508c31586f5225e1c4c38b87210e464354ac554238dea) (ReplayFast.packedGroup 6 0x80c09c8d97026a01a41c5803302c660340088d9f085e0cec303934b054949a66d3812302ce36546a68f890f0e20748bc87831b3a080c034838b24d2058cc069844a4d304e46cb813719860b946d083372e3e181c4564d4d8f0636741c281670b4a04e46cb813700663534150478382ce36541c498651b42369cc2c8db30c1e1e0c0b38d9504060e2c09188ad24d2058a3c1c1671b2a048c19a8d9f07121e0c7c45859b0ca36840b38d9504060e2c091833930b2619ac32c1671b2a080c1c5812305ca61946d9986785924572c32c2e502ce36541018da707165b5e30797e122014b96091915ca2034b94880842e8273059c0c981392dad22b66d381671b2a048c013802d00ee03dc0b780f51b56135c26a8daf115a36a2c31c1671b2a00b403b811f24060e246ce47838f0647d2c30c3850541617e22c8dacb0bb0ac4040585b80ee0abc1588da130263382c2cc027005a01dc07b816f01ea13646d5565b80660a7a1c5c38b06e6330c199832b1b66367c332965a87170e2c18f80330539615e0ad91132d755a364568d948c37186cb465855840a16a2c25c2010eaa01a40b7980d1b3e1d44409800d002a207c19783251b3a3684b728ce130964e82c0fc20130a2607cc29c16f0d271a4c03d585184020024002804102b6366c3c3939d103a612e30388911b4d612626383332319611e6d1980784025f2c6ca47b5866a1ed2bf5c56b0b515366bf78d9908c2047c57e8daf00ee01bcc0a94d923430ce48d0570b854e0abc6cd91811b6147061ef84d1086a181c214881d0eb6010cbc28d9923823674b8597e11b41470602183df09a210d43038429103a1d6c8e08da1020601ea8e0c43500865e148e08d98ae171a248728359066a5d8a953c32d058948468dc8d9c9bbb4e846ce4afd9b5a046426b8da72fde366403780772e1636c438b844101ea2bf46d081071bba0cfc19e8d9d1b3e07dc1ec92110c1a173c3d987a3254e08aa6eecda11b621a846d94afd80de135c08c80771b621c5c07a8da724060ce46ce8ddd0c46484457e570b8232135cbf78d9900de01dcbf58da1302a03d490183391b3a36cc0fb97c92e163652bf5c8b32302046426b8da700de01dc6d283df086a601c6d4809b01ea368cb8897ef1b32041c1a08d9b02fe36540fa982d09a236cc19f833d1b3a367c18982a72fd560b625b8426b00f369c6d284352e225fbc6cc8107012613246d1817f1b2a07d4b0c57eb85be2a6ab99c077063e0c9cc098da0a4bf0e248c39732a4230aac1578d9b21d636828c1d15123e922bebe48d948d2711546d6416f820a04240b7407780ee369a1c5c32f1b390b2604880931b3e08263338da883e310cc941407780ee05ac6ca40779b5a08246d584c300ee36740f88d992fde081c6708d97020a22ba0f8c2091b5610ec26180771b3a01ac0f881090b8248443c39179103a20cc4218427085a4e442798567002219e48c683232f21082603b8d9d01ba082467097ef1b320b246d8838b0556368c6cd922302fe1a4c6ca8819222248421c5c20919c25fbc6cc838b0f0e460c6ca921180ee36741c4979aa3070824be48ce0871720741c58693859236c41048ce100ee3674218845d1b4e369430692148717082467080dd24460b246d888b32f32369457d844d1b590b261048ce12fde3664c248da1020e01dc6ce92111b5e460c1c5808f001a365c1068d9505920e243495211a42208446ca5211841e365c03b8d9d07124844349c7830d25460e2678da68d2701dc6ce820919c246046cd80ef23060a9cc28438b84123384be48d9504123384bf78d9900ee28346ce42c983e24662104c0ef30a21a4c6ca82091b3204041088daf00ee36740f882ad07b20b2411585bd1b590b263498d9504123664080820d1b2e023c1088daf00ee3674197806b03e21e7c3ce918f103e0e2c1648db28fb31f648edc67b27891a4e03b8d9d071207c40b080771b3a0e240f880f101de1e14888915123b60aa41568d9b1b424ab487282f51b32367c0808091048a47d4349860721c236ca8edc0771b3a0e240f880ef288e460c8a781031b36367c6d087b585ea4ab21f3c49b0a0d0e2e06680d500ee36740f884d31b5e08443da42c9819a035403b8d9d03e2132c6d487b5041a365c3338d9f048a0b22172c107020605be6cc97ef19c105a6081970880ef05a403b8ce12fd60e2a03bc16f02d208246cc8101041a365c03b80dd01de01e43a887590f821f7c172829d2dde08fc1238d9f1b361cf416191db1b410b96bf5816882df05a407780e901c6330c02080431b363694123829f053a1bf41ca816f25d505a603b8d9502d236cc1f3925f30960b9292fcd9500ee07c467082e5020236b40b091110eae2a5e04082518886369a0b4c07702d20f9c92f8247049e367c128807701ba36641038d9707760ea490c8d9f1b36368418982df152d0b966cc820b1b5e01dc172816929b31ccc6d942e59b32081c6cb807701e203bc07480e319820944123824f1b36367c1dd83a929aa285c56a81c70f361e6438d880505ca2a5ca6c8312a60f36c4b72982c87cf5fbc0c58d9507160e146cc979b0efe1e143c587fb0aae369c1c5838f070a5fbc6cc8077041e4c1c1f3824f02d2611c6d943e7841e365c6cf83bb075248f4946821f0b622b7a1c5c07703e203740778cc119860a8c14e96ef281a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c44598da5086e0f7c214881b22a245a46ce8331115e046425b8db1052247d415782ab1b3e36846cd8335307945a68d083ab1b4e134425b8db1209a36ac4598da5086e0f7c214881d00da5fbc6cc93a11b3e0cb40fb877305ca36849ce9168a3431a2425b93070c4545a625b8db1209a36ac45997991b36369c2688da5086e0f7c2148815231e04646cf97f704860cdc1ad82dd254d413625b904c95fb091cb7b48af871222ba1ebc3d7035912de6d38afd1b425c44be48d95096e36acbf78d9902de36b4665c4c303ea10ec66580112c31332e21d916895fb5fbc6cc981519962bf46d94ccb896e36acbf78d9900ee460c6d393751b512bf695b8da52fde3664c0a8da7096e36ac6d68447098e05bcbf78d992f9236540fa937507be60b42ab8da909b65cca25bc4b729b2368225bd71105ca18ac1048db308c25f246ca97ef1b322bf46d784d303ea369c87a802100ae12dc6d297c707be3674217860730c2332a8c1c4dd0672604a8b4c1f53059453e2618433248544066d38d9d064601b40b784bf0d4636cc26e84df1b5236bc04983e52fda45a40fc8d992fde3384b5d881d0eb6020286dc3411b6613746d484df1b5e5fb41f2809300da05bc25f8247049e366c6cf8321300245a2826c69f1b61377603b8d5524050f5e1d383d69aab4db408f8dab1133368c1c28391303e365239ec0df272e366c3ac87df113236541c8817d2fba1cf244cc75101be4e5c6cd87590fbe09a41008d550e7b03dc06f88992162606c6cf93650e7a3662660c04101ee5e1403e8d990566046c6d0425189a236b419382e5088609446cf809119823674bf092f0998336b422192bf07223654100961884a30c9c172825127425f846ce47d980820c9c17292f100fa36743a880730f821f6254bcd9f03ee60323ecc077064e45249788d9f2d7a3672128c44325e23772104cdad1b621f6408c8ce1209a368426c8da304122a5c6ce82ad06463664172868909c2330412880810eb21f7c1ec9100952f037c30b86988fb336b46d88da3209a368454b90db19c208246cc82e50d121384660825101021d643ef87d8a203476c1aa50db88c205fc57e8556952f136403b8a971b3a0ab4b858ce08413136403b97ef023a338410482ad1b3a2a5e19f8617281d08266d6811d05ca13641048a971b3e1d443e091011b3a0cfc86d4a97afde2a5c6705101a2d6453c0be83891b290826bf78ce100ee5a840158da70102483cb5d8208a1b701dc03986172d7a4e5c6cf91491b35413619c92269a9b0404c058d988593365438b82e51b4205bc6d5807700ea22b46d38445019a032406582c91b5e487c26b80731b3a616c3069819302e10a2164cd9500ea22b46d38445019a03246a682c9085a01cc3068d9c9a9b111440c881d22221d6c0b088c9070a0014bf348ad99c204046cc980b1b2a0b946d083371b3a0ac419c8db30c16032492f42c980ee03dc0b78dab0e2e0b946d091a11b6603d46d384d505920f946d4489980ce42c48268d9f1b360244195804122e11e0e342831c8717204cb5d42c9888a4222152c11f234104e66cc8ce1054a04e4a1e8da0854b0b2403b82a50672487a164c09b059104e60398138854b36646708da1054a033406984bf113236741ec8783070a0e2c2dc920904561a6400287a10c2e1d546d397132f090e2e1c28d9907b2338406984bf00ee330c2db838b1b2e47843c287fb247a367c3329409071e368a3c1c3d919c20a9406680d5308650346d88d9b0c2e1f6c85897fc8717421c164cda90992369a152c33f027322646ce413780ee00b4013803502ce36546d381391b2e04dc25f84d1099e13242618db31b5e36a46d5858308fe436c8438d992bfe13ec19f83391b3a368457e889919c104de09c8d9702ce36541c58123004e00b403b87831b5e0a946a68db30592137c07a81371b564d949128d991a26368209bc1372202366209bcda72fda35346d987831b5e04dcbf78ce102ce36541c58069054a22b4164820124b104de6a68db3026e36743c18daf004e00b48808d992fde5a7c67082ad1b4144061528d4d1b660b243c18daf115a059c6ca838b0246595a6a6c7831b5e0a9445681391b2e369c0b38d950716048c013802d00ee35346d092251b5644046cc81f5258a3384c0984db1b52024c8ae5101854a35348728da09a9b369c09b8d9d0c1e1e0c6d782a5115a059c6ca838b004e00b4bf0910103ea3664bf7921d19c25f7c6d542a5826e36746d381671b2a0e2c6a682a51b66183cc144d4d81e604dc6ce8da702ce365409180c902de0b946d58da130c60ce419a815b1b66367c3c2860f23050a9609b8d9d02ce36541c58123067a367c1008389242504de09b833b1b3e02441c583371b420b940b38d9504024b9209bc7831b5e04e46cb8137026a059c6ca838b024600cc66188ad1a9a36cc30d82c9054a0e1410081629a9b35346d381671b2a048c019926919c210fcb2d8607085a2064888829d070a057a934d6e52ffd35363c18daf115a059c6ca8027005a01dc6d5921d09ae366407a81f5023233843c18daf0272365c6d381671b2a0e2c091915d0ed2024c21c8da91b4a160c86c48ad804e00b403b80f702de03d426b8daa8f071e0c6ce80331a9a49a41728da1066e22b4303829ea4d349a46d3812302ce36546a68f890f0e20748bc87831b3a) (ReplayFast.packedGroup 6 0xa44670843f09864e44b5d8db31b52199c6cf83290ed25f2c0c8428d84a2204c0038209023e36ac1488ce11aaa181c6d3982123e109466d680070522338410482511b3a355437d8751023e36ac07b80db01b204dc661845519825aa46cd8da521ba091c1ca92ea84a31d440038209023e36ac07b829119c209441548d9b1b4636b422a96a91b4a45cc6cf83291b4e130cc03876884a3001c104811f1b5603dc148825119c108266d38da1052e3674191829119c20ab415b8751102645ac30e82e504120a3400b842a85cb0a44003980b02410ade1488ce11b420a5c6ce82ad000e03dcbeb8080852f369c0b68da1000e03dc06f829119c20a5c3a897092fc90a5e0b68da1000e03dc06f829119c2204c6d197d5281a5aec6cd8da905665c2439e8607085a13446d99823305d094692d8dac82df010c22597f0800f369c00380d3056d001e1288d9d052e36ac104816f06460a4467082ad05ca5f44003433b89aa0f9a104c60f0c1a08246d942b782de09446ce832305ca0adc6d984d12dad0ade14b8dab02de09446ce83230522338415682e50412183422290ef1b52199c6cf98090b9d0a5e0b782511b3a0c8c1488ce1055a0b9403b97df220210fc2618db3052e367c04c833d01ea01c46ca82011182019c92c429784a2367404884c30522338421f816f06460ab41728067308e4962128c16f056e0cfc6d997f5056e0cec6cf833f1b6605bc172829119c20a5c218838b1b3610a415c8db11b46116c6d38dad1b4a4704128442988620cfc6d982e5052233843508db108b6369c6d284d107be010ca34807c87170104159807d0ea21f048a44297856e0cfc6d9816f2fc6369c15b833f1b660a5c079816f05223384214838b1b3618743ec4429852233841598d9b0717091c97e4297852233846d28439052e0adc19d8d9f02de0d041c592bf304e366a1c5c29119c2369421c8043052e0adc19f8db309a20cec6cf8091063e05bc1c582b31b3609446d1438b85ca0a44670980523dd0a5e15b833f1b66134419d80f302de0b941488ce10c0e185414b84291b520f9c6d2804307be10e41c592d6885311b4339438b852233841598d9b25fa36948e08dac856f01cc0b782e5052233840338077056e36ac8be8da90126369c1c584c907ca0ae415982091b36368c6d99397281a0e4419386071b2a08043a3438b856e36ac039816f0522338403b838b1b5e135c07a8717041236cc21484310fb2366c72c939688530a4467097d112090e2e1488ce12fa2132404982b71b5601cc0b782e5052233841c582091b660c9c102874323de181c02093971b350e2e0b7829119c201dc38b80f509b236cc3048327040a43ba15bc16f06820adcbf98db0856f05bc15b82c98c2e5f3a15bcda702de0d0403b97ff053e436ca07416f9b42484415b8db102de0e2c6d3829119c2206c6d483e71b4a10e46d382b71b620e2c0b7881b1b520f9c6d283df041236cc26882c90522338403384290f6a462c256835f1b320cd40808a9687cf116c1f344ad9b4e0adc0b782091b6613446d8838b05920a446708cc305520d646cd8da306120c142ea850b08b605f46d28d9507be0e2410084ac9037369c15b816f041236cc26882c907ca18742148815231e0d7c1ac833505ba367c12292a68f6b13448ad96b3048a366c3da8d9e8c3b0a44be9416f9b4e36ac261829119c210fc0b7838b0592019c30e8d9f1b46601cbec980c8c3b01dc25fd43d102d12deb7790dd06350e2e079835e866310fcbf842c9a43236cc8dc8d9d0c1e369a15bc29119c21c5c15b860710360b246ce8ddd273a18746cd80411b4e18242228db300fa13743a8838b1b510b2615b860d1b4d0a3e147804122ad0ade15b80eb06bd0ade38b829119c204dc03b8cc306620ac415b8d9d1b36368c90190dd048e0e4c1c884bf071e0b249758da5258e369a198c4b71b661c5c1488ce100ee0cc46ce8d4d102e03d46cf88ad0b9e45ac3a880810522617c6704331866212dc6d987170c5601dc9018da72bda22bc6d584d7307d22be1488ce1088a1c5c09b8cc302de22bc6cd90dd048e1bf49758da5229e010c40e875b2fe10cc638b829119c20cc46ce8ddd273a366c30e88af1b4d41368a2829e915f0a446708445008212fc96a4331896e36cc38b829119c201dc1988d4d01ea22b46d384d1115d3536198829119c212fc30e8da7115f1114003461d852233846a682c8896f1c5c1488ce100ee0a9419c8dab01ea05bc22b84dd1b4e36a48f9881d0eb6187440d92d90082366c9ce84b71b39206e1488ce105620adc6ce939d1b35187603b8717054a36ac1488ce109ba36a46d391f3103a1d6c26f8daf08ae05bc25b8d9d0c3a01ec1488ce1026e330c0028043008236946cd90dd048e4bac1c283952d1912de148985d19c10a46457829122d23682148c8af1036181c6d382911b6612dc6d8871700de01dc8268dab09b222cc07a8da5067e0cf421b83df1b3a367c15792530b9d413625b9802903712dc6d8881b1b4e12dc6d8904d1b3a18341488db30e2e01bc03b91691b421aa41578dab09b222cc07a8da5067a10dc6cf982b0b9d45a614892191b6541361488db3096e36c438b806f00ee0cfc81188af01ea13646d597f90d52613a457c4b71b62206e08b811930490a4625b8db1052218246d34291a09a36ac6d384d1096e)) (q (ReplayFast.packedGroup 6 0x3ffc3dd862b16b6193c5b48a9f16d61bbc34588b9288a16942d386f716ca148c2a74fff9ffe15748b6867716d145b67ff855d165e3ffc2ae8a9f2eb62da28b4c6ed22b71b6c8d8515589da5872880c21f241943be3dc82bb050a0e8286dd36710ce1704ab84fff96da18ac59c8aa916ee3d2e13586770dbe223c445910b10e2449c299940712892d2e1e88b4a969f1eec5a78f4b0b723ffcbd750a78cee2dda829c26b1b653ffe5a7855d0f763d2c1a88aa89e973d2c3278b4d06a22a6a7a5cf4b2b5a2d5a7a5c88306a239663158e5915493d06291933a9cb319dc36f868b245a220445b86ab0b765112441c62b16aa2a6433b85e51bba1bbc34588b9288a16942dd93350d562cf444188792ba137761d18b3d2b9a2caa5a7cfc5169d2d7e28785548f77156c5a78fc50ab616e42b0843116be2d3c278862b1bba2da454f83590cee1acc44187bb07962cfc31583c7168e5a1414282bd0886409a6eec62b07462cfc5978a9f16d209ac33b951b0d661d343f348118092100c40880a49b671b84447871b10e21facbc485fe9b630d9c39695de9b5f4a1c6114dad9b5231da6d5c561265136a61d193ae9b4f21f41d24da589864b126d1c1f5044936861b3960e9b3f185cb754d9d8c5e1bac8cb4d99835a06cc107858695ef2bdc6cc8b069b370274170900a9b334e6457b83fb15f5365e030927c95ef2bdc9cc4d958ac620f441f88130f42109c06980cd0449360e26785bd084e5e0c2b14d55902a1d4c21380cd00f51f0e08383d907521f0a6a6c2b3239134a626a847e9a4b132c2de85a899c3113cb5b919b2f09330e93591552499330609387768f0307ac02c81e88a2b09143c082c284e704c4a6d42618b5e155a10dc55b0dc213c41ff86770c7a500ca15910927523ae49b3885f1d8a098413985130a2a088410d834922c92a5ebaf8858920b4ce489f48f7825a06ba460c0592a0d22be0968207035d22b6087889980b202f240dc67106361374a1047fb8d0651da3ecc03705b60cf451947b58bea0a323b8c7710f6a34a41548f4a8f6b0acc1538d268ee33d0c69282ad1e811d1e31f867b0d1646d49c547438d0a0b4c1de831a8e7b19e4a46469388023ffa339c721097918761e081e88c2b14942aa45d78e461cb4bb545cf80be01540c644ad8cee5d6a222c09b00e60cfca8c442b8136136c9c0442989f643ea1f3c3e7214e1a8482343e78d3e1a8c82943d7a04619b21cad7c30896360a1c9c6870a0d0e3e33b862d0bca1aac9f585fc871710446f842e58fca55d2164c7eb0cf61c6a14bc6852ec60c5434493f085231a141698670851b11e494c42518dbe566a104c6872c8d057e2628205103d056e09696c882731c849f4413782124a8a06ac69909ba19c203bc4750d064b2a007c4a32735001e03b8385027236741048d95001e001cc0e983480ef003c09b8007023e36ac09c8d9d00ee08246ca829119c2003c06a80d101ee614403c8751309651ea09cc32f001d01de007829119c201dc6ce832306520aa46d08d9f04a2366a03bc00f01aa001c06c829119c201dc19298371b4236ac44c815a826f0c946d0400f801e369c1048d95000e0a4426184d1099e36ac9b28db3027236ba007c2091b2a001c07b829119c2019c100800f1b42047c6d581371b3a0e242eb828d1b3504de0078da1026e056e1488ce121ba366c02080070412365408f8dab040203dc03396ef1b3e60343aa9852801f04dc1488ce1001e0acc15682971b36091c6ce400f800e03dc1488ce100ce08246ca8201001e46343d8917902b636741c482b70026057a0adc137052233840ad80411b36091c003816f81be0a720adc2091b2a08041488ce100ce001c07b9171001f04dc1048d95000e037c0488003001e367c0ad8d9b04920a5c0b7875122d60adca068d9c856f0e241454297800e037c1488ce1055a0a746ce416f800e03dc148807919c1056e09b82091b2a0a4467082b302b636741c488f682b7610409bc2091b2a080400380f701b60a446708137070a0a5c6ce816f0122024c0068d9f1b52093c1648da52da6366c15b8dab023e056c6d042b7826e02446cf824f012636a400380db2da6366c00683850412365414884e1056e368409082e50ea209a40af42e58716001a0adc15b22b25c22164c16f001a000c1c282091b2a080400380f7052233841648da1023e36ac225939f00f50b260b7808f1b2e02446cf800d070a08246ca8201000e0a44670813700ee0b249b28d9907b2056c8de8785036e1fec1eb42c98592204c1c993a085930a446708751259a36c416493a082df0e141048d950402001c07b80df05223384033881f231a1d443ce918b22f20e3c15b82e51b4236940b782b31b364e5c1c9cda70c0e453a1c7c2091b2a080400380f705223384033813700ee36ac9b2811f1b3236848b683d90ee2365cc0897b485cb08246ca820105223384033800701ee207c3a880db01b204dc66184e1056e36840908da3071e0e4c1728d9b07175fec6d342e5848e4baa15bc2911132338214bc38504123654100800701ee0a446708067288e175c1568d9b1b42047c6d5828d851a207c0b18751000a1a4a146c007023e36ac1048d9501ee0a446708091001a367c0ad9173222236943ab96a884a30bd41ac420984120a346ce42099b4e094440980070412046c08f8dab01ee) (q (ReplayFast.packedGroup 6 0x5b49eb868b18e94cce248872d0a460ef451f9333171a551cba58bdea6674ccc09d935aa6671244396852314fe162442c83bd0e4e1c8c9cf935b0a820fa4030933306ce28fc88253338a465a5c9cc83d10bea59ec5bd511da666396a6d5c491174e0ef46148367078229bc51f8dab1cae31c26d5cc292e960f445fb4491877a12449f884910e5a148c53f85890b4a0ef41e08a3f078e1b6c51c821f27c60f2c2ae8b792e962e4a248c3bd147e52341e384910c922b7a248c72d077a29fc51f9525291a1b6c61e8867111e209c44a86e910b211b46d5951d092130c62fa939889230f1c291855518625374943854107ea44742768490a9bb05b4b204c31878e30c4ba5966694ff0ef41e0852314fd51bebd891a7175950162918552a6d71b840a0949b14c930f61e083bd187a1bdc29196210b56537261ec7230e5a0ef41e08c3d28de28fc9b59405171a28e45c98b971cbe087c3ff83db06a22ab2a02c3bd078228fc61e936b280a0ef4391872d28de3094a11c3cb1b522f92a02c72326d650146d481410dc21c6c4558e570fd620e41b2942317c61004a76540594aa36a41e58a48a6d71c8c396946f280a4daca6dc3c714754dae1e38ba1174e2e8c36f888f10e24dac5cf923b10fa2ea45d5862b16b94dae72f885f0dbe0fec274855b26d617240df93faa80b51bca025471878e0f44525546f8a462d32a02c3671b5250149e89105078e286413593daa80b0d9c72b83c72c713d8e7b18f5d0d423e1a7b1c6a90d3e3d8a61ec3bd078230f2970cae3144e05049db4c638dbe1b8455a4c3d8dee546251fc72329b636a4a0285ab077a0f0497086792ac628fca378c3d078e318c2ae8c66987b30ec2ae8c3c947f51bca388a3f18c60f1c61d547198ce0f1c61e4a3fa8e2545c51f55718cee2c1aab1c3bd0782536c29196ed0dfe29faa8cc5232dda29fe95d8554947f29645348a3f14fe0d9c37483c727be30ec0a08a58a43f0d44278921ea80b536c1e083bd0e5a5012522cbd3148a087c5d454058a464c5c95d9404aa0f148ca2f9625047953ce894919ca9d3059ca444be397e20f1c5f1542b8b5650aaa6dc3bd29b5537695d8552a9b719dcbde5477980e0f2c634539787a22fe2970d3970e5a0ef41e084790a464b849a35397877a1cb4a3b8723255610542069399005219e4291872d2d2e0ef439394db18460f2c9cb8be2a9b719e433b94d9878e31a2a38d471174151de1e083bd0e5a553ca3b547b8cd21b5aa3bc523152e3664b7c8546969b1bdc5a69146a8e30f1c5c8546f98820f1c6365447865e0cac7e853998a465a5c9a39399271650f63839452a857148c98b92bb0aa1503e3678554a80f545452a53f1972e4fa61e38ba6a7b729c40a08c72a73f1c1ca275399ac4216aca7453978bea59ea9c8cb99188e3144530951718ad36666cc858ca71705340aa80389aaf07cc6ab53818cf656aa444c59911114d6633e9358a6fb07ccb624ce18086338215bc32f056d332e0848ccaa3c307d48f049118dca244277ec3bd1df94dd633b973aa6e70244ba8527d8b3a49f29b2c4c928e14d2e241983284eb047c13a41f1898607c28c1c09b23054a5e08f9296a40b0254902532b82065d4a983c0f92e054bc601e97308c07135430152e583725ae2018c0732d7900960188024a5b31cdca5148ad83b222b2457c1c9115d4b5e04696faa5ab146cb9f41b5841a06d2966c1132ee94b1e03796a6a58b51e4b2a439f89be0e7a357c67b0d5d4a8e36f87e49fe71bac7f9527d8e465a0a178c67f05e1009600e8024a4eb166cb00437186e2558a934cd231329497e13d827f04925d1292dc10f25bd3df60878f7ca26f017c89b4d5781f6355a92cc3372705494e170971ca10301741f484a3083910de21b97a49aef1b3493a4395872a5f0c221843b086a35ea1cac3951aee113c2238d809aef420422a8d76872b0e548415243a8de417a91ec6db111e219c43888950e0a1adc35d85fd220a0fd409d8544a43f087c752521d969e451a90cc68b2789484e34383b129e65632908c7d105e53dc63518f70a41f147498d520b8d124e3a901c155082a15128f9d3a1076547c637788b98d1622e4a2251db881a15028e4c1992b6947069b98704a37b1beca6e51758abe45d28dcc687263d46d62f295d0a12719ec4454889a7aa146c4444395872a424a8d8c64f21f9468685883b2a33b05040e043f98bc222cc0c443818bfe4f6c1c0427589b2142a09ec2a7048201ac1738047011a1ebc1fc875f0f521cfc917892904ea0dac33c813d2209205e160881726fa17447af51978cee29c28b9d68908f603d42da9652a2e3028486282f28e8f0d343a3516d8dba1b7c6484fff8dc61bdca2186d69cb319c4335833d0d313776345838e96d702448ce427984f246fa12cc2d904b10e061b383808b970d449054245848a172a5b2c35120612d762f2869296b71b7c9954b4f8a362d369a3888382f215523ddc7bb169e3ffc5ad8b4d11062d741d18b6496bb0d6437b8b5d0dc62d940b68b750d1640ccb229695228a408a5aec64f16b92d961e58b40969b2d94388888316d6396454d864f154d220e5a6864f11062d5a5b5c62b1e962cb43278b370dde1a2c45c83cb288a2ca42d2933496cb4ebc5b28b6b1cb22a6c91d8aa696d718ac7a583a307962ca25b2cb4d153248ec6ee8b5696b7) (ReplayFast.packedGroup 6 0xc9417e88171a42040c3ed8f0924c6373410081610efe1d7c44686791879205e0c381851e0a394c083812524110bf61de84910782175c0d880a902d205b4b3592930aad05a61de84910782175c0d880a91e4216e479481692cd6066e949844482d30c9439182dd02d2369c0cd8d2102fe061c87a81851d563c1401d8051040237344f3927e83370b7408187db055a3c2478782fd281a0cfcbb192be82d30c940b48f05030605f40c38e531d56348484291592ee505a60fb87dc81531cb439180a90bba05a44b6817d205a1c8c39680a90bba25b40be817b02ea064c913830506160b7419b93a3212905a63968723015217742dc849107820b740cd94b906020c3c0fe8817199a34640b4902119ea3b2a68ccfcf1d7a33d62b684cb1a460c5a0b4c24305861f143aa917902d20c5c68c81871db5333680e8fc71dda090cbd08316902f05f40bd906b064a07f46b88067020641dc047856d0996035a0cdc7230e5a02a49e985dd1d52064c24883c1077a066c07e8817266a333467a8edb02ea41dc9d1856d28e2297267ac3251a3a132c83b4ccd8e46205c39680a90bba064c24882dd12da05d40bd906b21b235c482c93a3286641824b6c0a90aad205e391872d01521f0e2ee844582fa155a0cdc3251c66385c0c1817d030e001c6db8cf5062e040c8888d1d0eae132c26991951c4e38dc2228df6815302a40cd8e17111217440cd83c10e46205c3e147dd820e0d543ee822a8f87063c0c883d382ce5ba20cdc0a90ba216bc2d8808f111216e424883c10336019c1e987c31bca398ca5c8301061e0c2cb7492cd1efe3d5c7a48f5f02463ddc1218041260205a23e1c5b90b6216bc2e880a903360f4c16e81f302021f0c4b68db7062e1dfc8bc918f0f4208ac1ec8e0d05ee0c147018ded04860b0a4b6c5d1033601d405485b90b6216bc1e987c30312019c444849107820b7404a94b906020c3c18596e9259a044c013812301ea0c7c4b6808f201e3ebc82190391da6090cbd3831692db04040f983d904561f6c3d08ebd0f8f45e418b47c382f2001c180830f061639ec7358e8305661f0a1e9c07509220f041de813b024e00fc0c4807102da259c3e381b907a61e7c3c59471246d1f1e0478f7b03fa379403383c129720c04187830b259a044c07a831f1efe3d5c7a48f5f1eee0f842648243020645921e9c1f303724d520cdc0a90ba216e40cd896d0f8e444418b83d292db16e42e880a90336049c3d0879f22f21e2c18b896d037233340bf8cf506024a346ad4ccd87821c8c68c88171b6d1f1e2dc85d10152066c3e383d392da07cc0dc8225020e0f4c0bf8db706163b4a4b6cd3302fe3aca3e3c7c7027602a42e885b907821c8c0ac81fb031225b440b819305ba37944f38225020e383417b82c31c0525b60fd813b032616e44b68de513ce08940838e0d05ee0c1470182431bd925b609d815903120f043918817a2ee49d49e6419b8922066c18b917922221e8440b896d030a33d4180830f1ab6090c6a2496d800e0c041878e7b048639aa40bc817033607ec0948069011e33340c28e6312da041c1124ccd878233d4a5c830f259a361c6a296cb1af925b604781930782279ca5c830f259a3a6c73596cb1d21205e1e98185000e0c2c74143d399ea0c2c6b240a98ba222242dc849107821cb439182dd224202a40dd81f31aae49fc3d08045007a45e418b819b833605e40c28d18833739140bf8d08815302742e885af0b621694047819301525b9c6d481fd199a279c7318127008a205c0bf8d331ef6019c07c88a9014610e43ae875f1eee1e2486c819b1efe13241e9876a902f02742e8819313ce13847598189062e471c037811923021dfc1d4896d1e921d7c7ab80f5245e205a666c179030a3acc69983170efe44443af8757199902a61d2816d1d660c5c3bf91110f161d7c8a98757015206146998ccd911a4c1c240843107f23ddc21c8f7a87f3447cb2640a99d6607ec0948ccd013a064c4f38e6307f2067469680451eee1444054848f09124342890d3e307820b740b38f6b037607cc93f803b008a055c744488987820ef439687270e460b7428d93d51112346c0a691210ba24b34999807102da5d040bb854d12ce58f49c59137228a3ca47b58e1703764252999c723111217449ea9121266606147948d1b27aa1c8c44485d1266606149668e170e464f540c288890ba216e49f1cedb062e45e43d08d571ed549c607c9270a667063c39687230a362d34ba583a4a58b121c26087ac80fb10c403e41c183821e543c891272256515a2a8c51b0aa14476a1b93c8987b5254445912728aa4b12248c3bd07821244396942a947f18ec5d44491877a30f451f84910df61bfcb1b948d168a18bcbde4db1879630c61e38b7894ff0f445bd44918e5a148c53f858910b230f41de8a3f05ba124488e9333273e30c41e58b8b1b622fba9ccca65078a294a618d35b0a461cb42a0806107d25a5c393967b0e4630c2999d0f7175a1b84445912729ce4d6a88ec72d0a46162461e83c1147e0b74a4a888b224e4474962d46f21ed44761de8523147e30f42d2949510ce22dc1e583c717de05b49eb8c590d164b126d5c16d27ad31d6893946e89231cb42918a7f0b12169451f86db0dd236ac433911d0e5a148c53f85890b4a28fc36d8c3d077a12449998867116e51e46d5855d2c82)))) (q (q (ReplayFast.packedGroup 6 0x49ea4e4c6531a6d1f0e17e872d0e461f0a0cbc6ff032d0bf637f816d032d009e00d802700de0bf23b7c16d03161dbc320c05302ad02a61de80a9147e272432687230e5a22249ea813b0c82299c5a6464d86c60d941b38c3c8c83272451f80a9077a1934320836306ca30f6a058bde8c831c8c39683bd0152222416e864d21ee4f5409d8a3f220a30ac320867d1b5e3082326c3bd01521c8c39688890c9a2d36ba596368c9b02a49ea813b147e0d9c882864d250e2d34321867d15d12d3633c8c688c9b2d34321864d18bd2d36aad8af0939328fc391872d077a02a444493d5169a04ec38b898d227627225a6c5f501521b2ca298d1b07da4f5496a803902565222535c6792209299e374895e947f1c8c39680a9111226be5d68a3f291a19dc5d448898a362d323e3c62b0adf31cc57584f98cee414a054c3bd09f202a42ab816d2c7513e6054872d0e46177427c8445282913e61de83c1092200c4054856f0e5a1c8c2ee821505ba13e44d787c721ee2eb4bd8913f0f2a449cb5247c78abe30845cf85d983320504a7944f9877a1244054872d0e46177475485d90e560b74a5184f90aae05b44b3817b10ae22243e394d32b2222f634b92ca8f8f1c8c39680310bb213e41de83c1092215bc3e3846d21b2510c233854f0c561b9c3828511112a1f8c4238575117a51c452a48bd8332205a3e3c72b299239622b7c72314da309c5d28367033631fc2af8c5d2946299a0cdcc271b521f1a054c0310ade1c8c6d480a909220f040cd88bd18fe29b46378ba50abe0d9c62e84fb14cf319446fc6791cad22f62b7816d0dfe2d7c0cd87230ade36a4a4a85a507821cac46f8c77174629ac3748367033215c4424884f109a21ec3fc88bd0bc64bdca3c82c12cdd237e0cd87230ade36a4a4a830102da1bfc46f80a8935f29d42af8a6691bf169401883c111be26bc2af8a7523922fce33b8c88935f0f0453391c9135319dc62f48df892216bc2d885a509f61a7446f896d8cf219dc63448df87821cac43391c9116e29d446f947921820b349d8419b8e4615bc6d483bd006216c4180816d0dfe02a42d784910e560b7487b898d184a157c61084fb033643022b7c491077a16941e0872b12da29545ef8b8d184e309440b86f10dc20d9428887e1217a44ac3a4856f0e6a11b42f186890cd525b6a3883d116f62fd45f9814103321444af291a68f8f0f445fa41c18f8e1e82054c723077a02a439685e1042a169424883c10e56070452a8b8d184e309440b81410a221f843f4912b0f3220e42b781c70a7211b404e848921fe308a0e0c3c109221cb439185e1042a0ef42d281c128e123561358a70838358ec1e88b7b17ea05040e04889aca243da40bcbdf2d5e2e323edc701074902a639687230bc2085424885a507820b746d480a921ee29d45d68c7f2f6207060cc81c081531cb439185e10b6216bc11d83bd060236a41e085a50e5602a407a816d059a522433686890d2e0c3eb92938e83371a7416686710cde1b4c0cac33f2b3102a638b894111be2634a6789ae80630f041de872305ba06546d48031015243dc5c6974b280e3092054c72b077a0f0424885d701521c8c39685d90bc216bc11d81951b520c04018830f0b4a06c4ba583cd1e021a24166976303351a76ac88554879b36b45d68c7f2f624472187c1b125c603d4215871711be26344da89c921fe066472d89a91e661214798430182da1bfc039968080630f1c018419bae4a194c79d4197ad2a1552018c1950e461cb405485e1047617642d785d7032e5d2c0c191e9030605b41e0872707365914b25803102ae5ba48df801d24b20c4a0cbc19502da1c8c6d48491077a1cb405485e10bb216941e085d703620b749ea81970d3a1a240cd8eef1e660c5c97a83cd0efe38ac8c78301061e407c3ed8fc88d3b1a747808b9d0e630504624469d9e0229920cdc3c1077a0b740cd82f706160c1496b869d098e1cc409388171d9636dc07f81bd11aa459a40bc31725ea1dfc7018ded231e0f343edc24323851cc67558dcd079e0f3409280ff22b91a7677a8e3725ea3cf20cdc3bd03363c847699051238e1cc434f868b0d3606f48d78c591c1a0c04bb1419b8d461a9c3548f3d1dea396cb3091c702822e720cbc16d1ca6391474e831722221a7468481871d11065639687230152178411d85d90b5e16941de84910782175c0d882dd033650540c1817d030e4f540ca83c7032e394c6848e451d3a0c5c888869d8eda3a520cbc3cb16f229240a08be4832b06541e88a4b16f62fd45f98141223906560d88c2514aa26244c68b8d184e050407a8e531a12391474e8fcd063e065c0ca931c83371c8c39685e1042a17642d287db0d3a29545ef8b8d21ee0d94376819a8d3b0f2c5bc8bef0dd23c048e6869d25e51f6e1e383d117fa292c5bd86e906ce066e9ef813b02824f54b1d4169a8e2486a054c3bd09220f042eb81b101523ca40b482f7077a12441e085d7036202a478b830505ba1f6c1c2816d03363aac78482431e0a07d40b0832b0efe463c16247db877a12441e085d7036202a40b4830b1b9a0c147848047023e16e4396872305ba066c2ee8f050b5e07dc93f80fb13ce05e40c2969b00e60cdc9f2419b8782066a17ec157031905a61de84910782175c0d880a902d205b475587231b520e1479088890b721cb439382dd1e52) (q (ReplayFast.packedGroup 6 0x19dc4758add2bb230ca475ce4f11870f144b748738e462e546d489048437121401883c10e46230c10d8da9151517de1a882be84371c8c1de83c1090a230c4c4821b24762994547867710e64f4210dc723078212142fb88c31312263447688eb14f65d2c542821b151d263eb3c9226931b1c8c6d488c2931336a4523491b86a213c475248c38e460ef41e08031090a17dc4618a5f078a293a461c723077a0f0424285f71186379451c48c38e460ef41e084850bee230c9cc48cb8cee2a3a461c7230e5a0ef41e084850bee48ec43e862b1196285c1b388c291970f041de8301078a231e27c8a509187286c46588c7144a19dc10d91052ad2287a2fbca3b14ea21f431585719432465c8298a7089171bb44af4485890a15c4461913b0c8e15c41e385f7090a15c41b388c3220a543c4d4848b11b719dc639448b890a230c2b8849106ce4414943848b2e96236a245d1a70fd21e643f0912b06ce44141e086ed27be19dc5388c7b18d2066489f81c50b7a122c2b948db97f219f45f8476f89da1aca393c09d1ca91aee0b6818b0ede04bc99f45f78ae200c42fb83c7190117de33b84850ae2230c9db45718bee146c24283bd006215c435d8c350c8e1c9c62848d78db6524a393c67724791aee28d9287169a314431d923c8bef12141de80310ae2230c62285f70cee31422fbc6db10ce222c44a9127106e54846284571877a15c44618485078200c435d85f70aba1c0456d84ad272117de1e083bd2986296c10f85f68d7715c41de84851186543c6124571877a1214461872d0e4e15c435d974b216e2f7a35dc98d1312146c2b093470a8230841fa9287081a308c615938b0cfa53fcaa38c2d06e22f7a2b8c51b077a0f0424288c30e5a1c9c2b888db11ae1aec2b093470a82295c1fa9287081a2964530938b0cfa53fcaa38a6306e2292235dc8d711b6146c9a3814d02aa150499488950fc60dfc1b1836514921bfc8c48d5a8ae31214461821f0ae217de2fb83db239a1ffc35d943e8bef525c352821f292e1c2444e886518b115c610f83bd090a15842b8898f17964a1c1a08993133619f448d45718e5a4d1c1de8561029a00c4a1e851b0a82018410f848511861b6c2b8834107b61ffc40087e3112e0dfc1c186bb10ce1c142fb8c37081a356ca7645718ac200c4a1e821f0ae12f2e1de8099012a1c5c4c78313250e096c4c9899b0cfa36ca2b8c51b0e5a15041fa9347077a1214461974b0ae2071c04e8d870df6599c5e597bd2a8e3fdc5f64d87829a0ef4393963d226e4e2c12b831297970ef49438b4c8ae31e54ab39127112e0dfc1c186bb0e0a17dca764485918600c424883bd1b0e12145cb8b8d172a15c45c9974b07962de22b8c21f0aba4c9c9af448580621b6c2428571114a19dc5e94571892200c46c38485174e36bc5e58bc50a2206648958571078a1694a6b8b849b5f00c42428ba7078a5d2c5c24905878a2e0a242c4911b5e361c4618199090a087c2d3890517461574b0249059186361c242821f2e9629fa242c1990db644fc48287950f221e6c41b912b10d237b41e38ba30b4e17142b985c70ac21214afb4ded8aba4f226f2c3c5146d361e1e083bd29b628e2684c8b32de533e642393b4918734cc0188cf9118634249f4855d1b0d34260188cf911864fa467c88c3092234246d7c3c7174934264618cf91a66361c1e08d091476066497493b49b0f0f1c5d14d5bac4600e42fa940a9a671cb4ab44cf99a12230c01883c11a6614b4bd9814127b62864321826b19f134ce09d872d268e342463986772eb62baa696c677181d348e37586390e09348610f94629a333edc81682a71fd534261e388c299eb03fc9624ccd9c9e4f4438d92ff0682096c3cd82c1062631be04e92ec98b31a9c2e44a3f89e250c2461c13b0e5a4d1c1de88c3147e1b6ca4d8b9891870ef41e08a3f00621c04461936b2721230e1de83c10e5a268451f83bd0782296c0188c45043e2b6c32488c328c528fe39683bd07822684018813b268e28fc6228a5b043e2b6c62c8351123531661de83c1006228fc09d872d268e19dc6234a3f8aba297c0a08b96934304ec52a8b8d02824d1c612473186524cda054c4dd08fd00c605483cb006106565ce873114c900c60548195077a00c41e38bef147e268444a4a3f877a1ba49e78ac093430ef45bc86e110ce19dcbdc4031a82a1bdc3968b4f01520f2cb738195015200c41de83c716f22f94560862b1e965ee24b7c35115950636038806f03191f0e01583cb12dd175e8db91a8832b06541e380a8861f2f4489f8a46832b1c8c6d48194860313e45304195877a06544d083010cee266a180c717291906561de830f15ca2e7437081950276315c13583830fd632ea0cac16d0bae1f0c180872d0e4606542f085af147d0c3e0b685d70f860c043968723032a17842d7830f147f062408c80f50e5a1c8c2f0811902da1bfc24883c10e560b3451f96790ce252e434e831324ea488a51fc16d29110c3eba5872d0f8606541e087230bc2175c1808c3d02da1bfca4485af0b4a12443958c59147e1a241874a3f8cd628fcaff869c98b316bc2d284910e563164aff90c10d3a4b2c344938f18bb18ec8f24c598d2e28fa61ec0350046055a0cac301047606525a6c6770cf230fa0cac5d70f8616bc07a816d0dfe12442aa94890daa14940ca8a3f859a) (ReplayFast.packedGroup 6 0x1e2242c091064246321e6c11f0a150e36951837e87031eec5b3436da6ca481cb5d430189724024259421d84d618fc6d0421989ba507a0cdc679114906663188600832b18fc829403186020f042428031032a2a4410c8199151e28a4318905283330c041e08485119600c601884850602066c1de8199078e314a0ccc48509220c040cd8219077a087c10e819906da519458d4199870206640cd821f090a0c041de8ae528ca08641de8381033212141808ae5043a0504296803107820e0c13593908703086410e819b043e12142488301077a46743ca8791224e44ac9da836dad4a313a10ec36d079a0ef4180848503365d2c10e436d8336121418083bd2cbd0c060cd8219077a1cb439182dd11120db41c08301071a0f34a11456f87962f921e6c3c703350e3610f85d90282144410f86e1071a1fa43f587e30f3220e438d87ff038e46749e4853907b6027407e81930ab6012424793af014e4ecc3b09179062e0f340c1817d030e33da1e6c3cd02f2061468743cd9c7605fc67d438d82824f641c18da9158209aca7643018702066c1e087230e5a0ef40ca8889043236a443e862b071a0c044638a14871b0e3450f430186ca14441e683c506010f3651386f30ade28921c6c87d0c5613e45414381833612441e08723077a0e0452e8da9078a29321c0c7230e5a0ef4444819b09220e0462187231b520f14605438186da066c10f84910e460ef410c81411b520e044618a0e87032f9c56e835129590db601883bd03361c8c1e38da917d1066e10c8195090a00c41e083bd0e5a1c8c0cd8c2914de3214641888918e2050464085e515de09ac31886770701066e1b684910e460ef4242819b18fd0db6242836d071a31dc28d819519161cb410c86e1191218b4bb883f50a810e36391872d090a0db44448dad06da1c8c39683bd0fad0db628883c1043206541de872306da0e3437b87130c5617ac1e685708bd730b46d48bdf18560d94379856e879b06642ec96a50b7a57ac3f0438d8a5a1214018849107820b7487b8a75033258d49bc8c7510910db610c8195090a12441e083bd05ba0e341b690f7033229d21b6c2dd077a0f042488485032a08641c687230e5a0db40cc8da9149629cc37983670a2215bc538436d9b520db21c6c52d0e5a1c8c67c87ed071a36a41e690f6871b1444370836d06ce44740a08143027e169c5398a4b11ba4de43798849143221ec14485eb0bd20e321b6ca551342205c10dc83b279108660ca8491077a1cb439182191112086c5d18ba517562e342888da916f60db43798ba90adf19dc866421b8e461cb41de8219111200c410d87230ade36a455583c5155915be3918da906a215bc3e387ff07b6087c43947c7861e1f1a439c3c517091f1e1e28b868adf0d445cb8b93043e0f6c3ff8e5f0cee2e62187c6dd2459086e1de83c1147208643918da91bc908660188491078212141de872d04322e745238bd103322eb45eb821f0436217c2e384f109da2ee45e092871792094433b8bda84372e745238bd103322eb45eb821f0f26211c187937902764d1c5e44219806212142488bd10b4e2f5a0cac48504320ef40ca8b9d078e2eb20cac48504320b740ca90f70436124463f8199006232145f982dd21ee1b8497f88a505821ae43449762832b121410c83bd078e065410ec3cb17dd0656ba5819500621214248821904360ef41e38c53189e312410f821d0ffe0f6c1a88ae4843b144437087e3106a219c1c185390bf6315a0cac485078208641de8d33078e065210cc72d0062086c43988eb04321c8c10e83c70df61c4c315819906ce15bc8d387e10fd244ac3cc913f0f8e2bbc27c8c808f8f16f48829379243a236a2b7c13b02824d1c2b7421d843223ac10d8873077a1cb4391821d123604ec0a093470f8e21f248dcda9223a1f5e444963a843b21cc10d8219033223ac018821d0fae44a4a3347d78dc21c8c6d491a7224e0f144828c18843b086c10c88eb00621cb4391813b02824d1c10e8da9078a303210ec72d02764d1c475821b028221cc10c81990dc21c8c6d48ccd078a34b210cc8eb043600c41de872305ba25bc10c821d10fa18ac4c4421d90fa48ec315821f0dc2087451f891b0cee2b8210ecad709f230da10ccc2924763084278898713161b84615863d0cee13e44558eb9278a4d9c4328219043a0c9c76287d692df23ac37d83bd0e461c4c315896f185613e456a496f8e461bec389862b11d600c41de896f13132b7c27c8c5092df1c8c37d87130c564ebc475821b10e648ec1de872d043e1b844b78ae115ae19dc27885a7226125be370835128c6436c402867710ca30dc2ad84f10bda311c2e389112e82169466f48eb84361bec01883bd0e4623ac5cb8b8d12de1c4c3158aad17320d4436e867721b525be5c6821f24762e3c48d8aac91d71c8c91d88eb173e0f146d48b7c91d721cc10d803111d62ea4018821b0e4621cc47583c51b522e1a475c72d0e4623ac1e38ba70ab622245d148eb8e46066439688eb174e22245d183ff0b4e56c2475c7230e5a222436e88eb178a14441ff913c920b19dc44548eba43e1c8c1e28da9155521ce248872310e62e94576887d0c5613e463d48738e46086c0188491077a1cb4439923b1b5221f431588eb18960f1460948eb843e23ac6268b17182a0d44a568a0f2ad232a2475c6e1043e))) (q (ReplayFast.packedGroup 6 0xf2c62f49139806244c62c4c758a22579c8d34c718b56501261cc59b0bc130a61e080b90b4607aa2a3c547180a0f4461c4be18282257a2a3c5470c7631642a3cc29186e2f842a38c5d8cee45a262cc6772919251e2d1894698a71a5434b80f4989f0c6488188c298971b749df4845908a15d2622c6830de5310e28d8bf29563037c8764a9b95362ac261ac2711b4130ce31f8fb0953709c454d4c2d940a547c37349178782245a614cc5f078a300a49cd22b0629151e49c8c388037006c2a347d780361f5a545c01b1515286e00d8a1a8a53006c294439d80360e722a2c01b0a89266e00d899a8f2b006c3ca4c25803644da610c01b2715303600d91729817006c909442b803610aa139c01b04e517be00d85ee97e7006c8504bf1803645f25f7c01b25d52fb600d96d2854b006c1524be980365b7a57cc01b2d41280600d959293f7006c8bd49d180365b320a5c01b0295273600d94d49397006cb3a49c9803659ea0a7c01b029d270600d95fe9377006cb1149838036504227ec01b09f9260600d958c92f7006cab74973803642fa4b8c01b270525a600d92e28473006c11c49638036489207ac01b01e9256600d90c08073006c01c4955803642d24a5c01b217113e631f84f8928f0f0405c92b903da11b4abd49458bda5a724a1cc91176219dc0ca8af8927318ec61b49178d0e02e418d49138c763012486c6eb22b524261de8bde92070b4caaa829091eb59e48e548d189be48c2462c01b0a525b6c01c48038dae1f6e00d92348f873d4c401938085df0b04177470780360254b748039216a196620791aa8c670b4c14886d32a19189608d947286d70f7c20140718dd201c2116c6d5281d089e342866c831b39b468082a91ccd03ae11680c9044d036e1a894be80e7164c9ab406f877e50ba032c4c3084d00ae2b5847e805315ac0ce4027a912189200dc02700de06341d1802b00ca006c48b890d122619dc32995fb1fed006e014801b004e063413f8065074603ac06d807300de0d7c4e441998c661cf2074c86d0fc65e244a240718cee18ec8ad4065831a01cc03897650daa03a2015c02b1206250c032826b13950196013818d12860e8c4e8802b12060e1432c8707139a348c44a886d0fc60df41b4836b0056240c31c8943118a01cc038806f00ca006c01489cb04fe06647e18d471f363afc02183df13821cfc3bf8f888e0f01cc2f695948cb318ac4688027031a250c1d1802b120601c432c83510dfa1c1c1be87e321de1b549eb470780e601c41b183a089170d9424546e7878202e4343831c831b26ec0c644a7819201ea0c6c18d0dce260c25389388dcf1f6c01344a7adce23d431584f912f506360c6890900e201bc0c4944b0276260ca1e89730aba530c49c418d9212009c038821503064ddca4484a70b4a25cca25898313f6157437585c5130221846c48897298903b633e85e5140103a60389690804f1b9c074890901da009c3e1807300e201bc2ab9481031a169410a813b12961c1c2aa8d7712e61bb41b293d912be1fa4315886508d213842e340e981d2036c038806f031a063c0a9823c8dcf25a4ba580ed12d2251c03780710f86063c0c6813b0b3208dc038806f250e4aaca28948f0aae0fd4373929308d218ac4af836512f625c4a7f8980928f1f0c2cc92872556523c4aa894707ea53fc4ac40ed81da23448f48962938b07e4112496980e201bc4b440278a5a01c40379377031e009c11b939e92d325a40c749c18c1e18349c747c3a3d21f0c4684969846e009a076d1e91376544c453864f01d603b434c80db06be26ec4c088f50d1625a481949bb8796234247fc5e52b3d234647f807126ee52242d2944f17d223424d2c2b31aa523fe4d2807126ee52242d28be9138a5b9c39b923b0c5623fc4e091f113752fa65f494cd13812fa60398d8929a218ac9054be78bca18b42fe4bdf85a60eda5e5c6dd29752df636b83b12e312dc636986cf0daa1894ae495ec96db16842a44b67890e22325b2c05301112cbe5b8978a94eb29d47234adb95b606f40dd8e6095b7001c0dc8de295ab38ac0df8f80955b1a7c354905095231c8c0f44a8b812e524253acdd5037e06e46dd4a739c3206fc7b7443d98ba10f48f2863f15fd298e5b68b2f153e12b45b44a5f85be37a252ec0310639296e7798f8b1c6a4b4c7534a59891a012421983df229e5ddc202491b9236058252bd619002260b252ac08d012637222bfc57f09b65642527d84d2331292e40e96c0949319245b24a3f8212612250dc6ff0aaa522436a839c942f130424384f30f92029a507c5990a91151e85a8546873b56fc1ce4545a7161512203c533009a101a4d4c04d07be5aaa4d0ced11d5a170476945298a5614a24cdd3d70a4a532a294c5290071264e7b88f58931b41ec351902c931351342ab44298d0e10a24c3c06900da3b3a4b7caa9069e2bd248dc4d1309923ae0c2907291d32064888979a879b489c07983cc91b704c48df48cb917a3962258c4b125bd231e14884dd2609230e02d827e90f708ec090487386560b1241dd2e52d1e124240bc6850bea0b4433647ed877a0b4c8f347e18dc255da15bc2010712461c15b47d7813223a23e3c0dd01e2142a0ccc5e504d606623cac5f30bea4e2a379c6e5252105be0b780888c035cac57245eba14a1a848224571a2260c5a248c03f0202) (q (ReplayFast.packedGroup 6 0x2c045f08ac695830d941b38ac0a2d30a44463847ea2cf448484a9348a2cb19f4a9e51618c3e523243dc87b23511dbe1a6876ea2b31004302510d8b6a155a43dd53911291406280808710f5440688691008b17025c04d858a8a53272c294511da23a36ba50bc0ff142d33ee0a88cfa9a9f1a24b584d418a3615124f1c9e31a9e350289fc299074144f60b6818aa2730a547e14703869e3f1229bc141279614dc3814be18dda2f8289bc1412bce5aba894d2110fcd1f7619283d90fb94486744805d0e8544769d082951271443633e867f153944065528681160d2d66101926890370b4440d496f96b225ba87bc18108d1039604c809501b203949e350f59b5a489a877d1910e61353e4f18d4f054e35825acc35116b143b60be8552a19b18fc5bb436180b60d82860c67919452d661a68b58a17f19e4ab84c5795ca18fc62b50b98cf619dc55246c38bca1b0a85bc351220103b620080eca16b0d348e04fcd88c6119c26a8fcca15b32b42008ca4a15719ecadb50a7938243fa850c3412a0525664ac84649c9b1b748fe4dc59b8a393400350959d1201643a1433180820cc23ecc7db0fb200e2842c5e50c2541ae26f8e58a0cf19ec33b8b54a0c719f438d4e779cee5eda828c5ed20c541362d184792d0e3032821d5e318f134b6aa78d2ca043307c1e58c88a03b1b74bb74c0598c20f2c6024c238cf6429a32ec5f50cb92f8e5f183d10796308a32ec7db0cba02646be45258a4a51f27e6c1190a111f663ec8fc68ccb037c07086988cbb1f6c332865d01ca3f32807d795062915beb1d83c70add3e6e34192991f3619aa6ebd0ad1bad402627d868321f5329e33c8677194d3fde39b87149f9f1b74a7a4fcd8be635f488686989f8f11dc94c4f49881a119a6c9c47b257935fe33d86790cee2d8263bced907123fa247cc6fb0bde18a2477c337283514662f085db0b625d1a226c8ef19c511266bf844908b211342298d7a89cb59a427288f90a31221e2f6888718ee00e20a4c1250292265267fc5ed122133f667e82a719fd35fe2248d7f089e111c6c64d7f9afe11548464d45806a107a582c4f109d62c12224cd451e9211242258d929e93362c22890a29baf32342768c9895ff523457f48ef94ea0aa46eb46278c4e23ba79dcfc71a9532fe7a485468c1b32fc79d460bb07647bc07c8e148c131824305860d20cd18267f286091fe123be83088ef1ae13f1e7f2843f1fd13f0e06a866c9f370cf416d4f999afa438406a85f3221935f6336866f01361f6a6a2d0912116115c6be49a5934a516c6a282ad1f5d26967ee89a51f313e26030841e9eff03ec8b04f719f2637bc1718fd09eaf00fc01e80069e970404115451989ca14624a5c6d10d9a252a7a4d2431e9251fc6b746278c4e35bc21d8d6c8c4f110c31345eb8bd642ac82786a321453cee79d90589e9351ac2198d6a9e7b04742844f3b9ae210e48304f318dbe223c43883ff0bfa1af49d44c718dfe05b4638485b90b61c12794c67d29193c8633d915a9e1f157ca8a4f098b4a54ba4a3d3c91e3a04ec4a34f058132025418d4f01a79a352a5f0c36517c13be6082807a9deb09aca8d4eed910e2fca76dca051d971b9c31289169d8b0a245d54ebfa82e272c1044ebdaa6e5e741338b2a93a303cc4e84ead81f23ab245cc6ef11713ae607c925287df136c1f74e8382123a0a6d2c1011b49322e71e8c8a97cf19dc5f34c0b8b6250e252ac08f14a9206e40d866c875b0eb46054eb380d259ca4e8c0e713a13ab6024929e9d5707fcb704c0d8a46303245cc63f117135360208d4c9b370d046cd4d2583f23492752c523152d3a6e083980e826f07e409b43ef87de60e2147c2a9051d3a2634297969d07130c9324e7b8dee54d2500d58f140139ae8c4806108412ab636b91890a7a5a8a2f5caad0bd539563248ace928f0fd44a34e538e3e1c8c18a4361860e0d82727ca9f069e2baa724c5230b56534a723cab90aba2ad271dcc19181e2e1ca8b8a509c6705dc2ab4e0d832204ac0c74ded8a86476c6104de987962aaa6f2c6ed0dd630726f1c1ab1bc6162c36a97549bc706ac2c64b718d922dc26ebce492e6a375c77c494bab4a252a013c6fb004d36866d0831492271c044894d2d9a5a4d6a379c6870de5310e3728c429bab30849a34dc981ea06acb104dafa74236ba6ddc05b00be07ba293c9cd03dd05c629381708a5314a42c34daf853e0cdc18a4dad81be03cc28443d7a7420f5a0b8c6ff02e136a6ae391389b43544418c4d89866e5c7a6c3c0e101e208f2645d35b191626720a7c40d029d35de33e88669ab70b4c9fb4d4786de47ccacc4d33ad2a4132696c51d0b262a5a687d559156d33ee02e81ee8a935cdc01c44178b3e105c2a18541081e308220bc59f0a3e255461084170a9133e62bb818891870c54461831899ef3ba4179461f8c761c04b9287010c3e10f40b687170c564f5c36894d72b2a16c42d7829b01ea25640438468999b1a048b84c8b881a30820b2c37302c9187e30f8ccc990b0a64aca461f990a1c0421e972913fe192437e87170c5644bc0b694d7161e5224a8795950c3e04ec14d829909be266c4e6808503113216ba58c8b190a33363248b1c991719245874c858e0219244ff95171449320e1de96ac98ef14945f9498d931a41ba62ec4ed27f9244e4898c5d0c7631da62ecc5d18ef) (ReplayFast.packedGroup 6 0x17041a8822a98df1f34637866c97df0c94356496381724ffc29584790d0e1fec40b866f0da21b4c36286cb059a5bb44b18bef0f0546d60f682c129c942860d489088a57069c29596ec8bff1be4b1445fd8bfe17f412d91b4996f09ec1ac8fb092c7168c10489630b0d2f7610f88070f360f6c85094bc964f32dc5938bdca47f0f0491f51918dbe542a332c66521c2368227ec68709fa464475f4fc38d0a52dc16986d31f8544a633d834d2aea098c8944b2789f22c9a95ec61f25730f2c56752a382024942944d28918a54a7e39b929f275d0cfe19f90b11f854a7e22285da958b0f2c5625295a00e41141568d8aa523160cb71528dabd2029293dc62d1751472636e91c8a4d32e9c1a78b3291ff1bac47f9500a4cb024494a505da50610b482e860f1fc5498eb9692632e56558459c5263964a5cac5bb525d8e3654b48ad525986de0e8c99f45fb906a1f8c2fd8e5ea35b18dc1a68289235a55d2929cce522d144fe7b19252976f1b743708bb68d9b1b54366913ea4a72bc41a68b5483b7076c1e143a1822a43a21cdc6cb0da60e841cd4b4b96962d0a921c981077548f636b9103026a2fb291bc10101012b9657a83c715c948d6036809309924632681c323054e340a916c6ff2d0148960959189184919ce38f8672827b090409e82a72ef9487e75e979d1752098c5aa521d8aaa155c2919118a4370c6c18e9213866a342a8e1c7230e3e0d648ef84bf063545ce5b49527178d2a6e8e18a9aa1ff025404d84b893d31f6c33548d193d223426f1d33d0da60a424f4c3bf0b2e1a0c23c917313d2378c36386d121be43fa908c26715a533b63708cec8623016c9ca97430622437a907d25d25f9482e44a8893108e42f453e513981fa12121ebd3a122720f5a904c4c1090622c2903d12f290a4b7a6b9c2691026133c6b988c8a4030b3418d51fd86a228ba8fcc0f323f1351600f8d44a3e70fc423f51f18df23fda8f4c4d90d31479626f8628a2673f942678fec9f1f2bc48558aa49ec70d441a78aa49ec33d8c7c28f8f0d463d82784c4db0b6d189618d862506392b6e56d8f0315b64eb472846d98b4e44cc9e4451d8db2322c28e802122063c22891c68b0dde169489141658dfe05921b9c373295d36662ca84791b3113a62749130a01b0b8c80651cd8cf618dc34591cca3b719ec8e6d3ab2b81472636f86e1178d3e66b3c8f98a38f0d6421e865b1f6137b66f69724945318fc5144d778dba35da8e1c26b04ce2cb28dbc26b2f0146d648b86e707ea0cd4913941698974ea435e8c4a966f557c59b4d0f9a1e55641338b30a09b1a0c8264ad7878e2b5a699d6dd0a050e5e37c86e31a660e5a8d7c4752f5503b636e80eca0130dbca5b4f0984ae403a310cc530c41071e27d859b0d0612cc804846d013a434478481c6a1cf314c98c435d86ba439cbb3436baeee0daa8cec68706120d2a8b8c099012a0c626f6c16d2d2a4f5a4aac2cf2e9d16862cc8dec8a4319dc35941538d0a16840a983c12afe483c98d8415081a1b44290895522e2206a214c0b7082610a25f4d323237d053e0a78be89bdb25546f6441f80ae107a8cbc41f1f1257828cac5a3016a52628c8c5a3016a517287fc68321fe19ac94c80af0fad41ae835866aa30f11dc01c44bd81720f0434185a31d96245c3738a0503d60b341689227025a0d7c9f09419097923461df91730da223422c5c5972baa162a8becce5184945ee519931905b200e28b9c4792c1923462d184790ff627a40d48de311a145c634291692c920bfc338866d09ba5642672c03729512ef65de814a968f33945a34e89877a0b4c3a18659016e280272ac363296d241636e89049b931d0ca5b80b71301353e05b841e987f55a42454bbd85b22802165c2cb01e92c1e404920095b31a244bb4a7dae92353c9fc44ad88f218ca1a5cdc90c3e12b43268c6914fa2ef465186e9291a0f1ca558675187e0dbc56c8b6106962c1a6e4c4ad0c9a51da62ec3cb180d2ef632684ad177a12b43268c6914fa0f2c603861f23520f1c61f836f112a1f8c62e83832b9e52dc5b04c5d827605049ea8c9c962f192458b425986ea0962535c28917b126fe1e58c188c9b19e4256864d22c252341e58e5491bf0f2c5c3473d87962942326c8df095a19348b38c2b0e7a187c9cb464d895a19346408a711752237c5aa8681291a187c5fc959d0db604ec9a483f518b919362568ba911be26fc9ea813b0f2a45c48b3864d14d5237e46f84ad14e231cc5d48141137e530c72591711d121d0c3428ef1296e008c05586d322d2231cb3c8dc8a2e312b45aa868111ae187cace8bf891bf12b453888df1855440601883c291bf2ea41b388df18e53ca634686128a73100429c4c6f8582582256cc3bd0dd246a4a55889506821e4c99e831d032631ba2fdc141070617eca7e44ad895a287630f8c588c871a2c46244ad95b2287432184ad0dda1c1444a87e31dea1b6c7e38866895b12b45bf4ad98cfa2874321948c943b18ec7948ac70dda1b6c382889510ce3ca45638ae922022acc50e9167078a2b62794c63b1e514436b7797629f8f19dc33c8bbc9b1305ac88648c58c6246d2292c6e30a4909662fa825887df1b441f746598be63f1a28fc51f0cb1149eac585268e0f0164383458b8b16231210ec67704390eb604b83ac874336241d04be18cee36ca50ec67d143a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fb40fc82171fd216fc04684c5266e03dc3ce87a5106613cc39984871fe23f9c3339447103e2c1e0368fe4936f085c7f483311fda131407b810f1e9a1ff62df81f90b521ff43d282248a0304a4761434384521b4c36786d501be334c16e82e106850cc610b8fe906623f8c28089a39a965db43a8881312e307c47f2454d915e15ac2c190991fcd14067f283311fc604346f78049042e3fa424681f1102a20843af91d08663085c7f483310793130c7f2434396fa3f42198c2290da61b3c36a9337042e3fa407080df01b2334c1a18def07923d3408a89711a963f54192850103fa3c2c7f293070ea2204c03296bb07ba3f9c948923d09020cc2280cd4b007a0234114933701ee47bca1a824b25f90f267f583c91a96045c7ea83d9064a07dc1a18def266e085c7f485c1011a3dfc4db850113450f260fb83431bde02341149337042e3fa407b8067007a3fac2e082c72f0a1d443ab8269103e1e8ca2383c91aae4d540b08f0b036e3b0c1d892ba86874cdc10b8fe901ee0434088810f1a963f547a683d903ee3fac88b82c7000644e2163c5c126e108a699b82171fd203dc7f582291a960b1c6f78111021e3f547a685c106865e143ab83d903ee5c1a1a1cb071fc60b1c6f7810f1e9a08a46a58343042e3fa406c8cd3007e01047378f931fca3694761854d0a96489289cc06703ee3a6c9624b07858e45246f742c7a2723f8c16380d901c20d0c06f8b071e9a25c47ea82291a964cdc10b8fe9260e4ecc3a882e110123f443518ff10cce4d2c7f35139858e0364070834301be2c1c7a689711faa08a46a5933727660b7417382e11f263f4403191ce875313047f342c781b203841a180df160e3d344b88fd5042e3fa498084810686085c7f484871fce12347f183e925223c2c06c80e101be2c1c7a689711faa08a46a593370cce3f4419082e1075244e41634b078452352c01e8feb06864cdc10b8fe90b825e143a987570eb61d7c3d188331aae3c2c5838fe3241212042439244a4134cdc10b8fe901ee037447180a509e639bc26092f4960f08a46a58feb007a4cdcbc2875b10661d4c3af82171fd217041a180dd091a49cc90488e325ed200e7f3856b09822c1c84c42299fca04346f7808d022a3d3408b8fd51fd60d0c10b8fe901ee036466992f31fc6015c92b8481090e3f9c1f4857f2e2a4a442b58f0b037607cc114819d024604a4401854d1d8508a6261806d0b821e3c3c492210f3a0d241145257842e3fa426181151e9a3fac1a193371d0620bc416918b10421d7c92b91d1821a37bc08a8f4d11c639bc07b80dd014a47440db81bb0ad64d9647b8f0aa5e704547a6810d1bde085c7f4848d30623a0a198cfd51f260cc48e28928a5d73c2c922d7171fcd474607b80dd11c602949b292f6a29304346a58fe5266e03dc021807b0ea2085c7f48e0d902607c21a1c2171fd23fb41a187598b763faa1a1c2171fd23fb426293371fca38346f787591e9a045408d8d4b1faa00f48008fe7090e057c50b83432489400608a8d4b02363f548e882171fd2131499b80f7200213cc416875f1d722232800c11b1faa04546a582171fd2131499b848d0cce3f8c7e8900122734bcc3e2500185c20c8403682c5229208fc00b8f9317da400489c81ff04063c2c0998ec28eb3023403682171fd2131499b80f703f21d6409b918d10564de42798d4b0902121c24681171fce3f8c7ea80570d523fbc22f92ea8eb3474410b8fe9098a4cdc9c08d4b022e3f541908fd1270620bc8c58758a7074cdc10b8fe901ee13cc2438354a70307e410b8fe9098a4cdc07b80e126f220bc42a84f30902121c2468fe71fc65faca0f5379a66e4bce3aa9306a3a33fc49798fd5022e046c03686911a963d3404682171fd24cdc09b8751260d38367f28fed1c1a3f9c0868d4b042e3fa47f6936b23a23f8a9b5d209105a20849a551d19fce0f940878f4d03f204447ea806d042e3fa4262933701ee47447e890010909474602e8fe70222043410b8fe926d64744198cd4b286a0cc47c9536b87ca085c7f484c5266e51a2706c10f1e9a07e40888fd500da085c7f484c501ee4dac3aa84850d4638329b5c10f1e9a07e40888fd500da085c7f484c501ee1a8c7f886671fa212149bc918b26d54de60878f4d021a352c99b937780125e129b5d337042e3fa426284269c1b38347f8535780ce20bc4158755026e000c03d415f9a96019c04682171fd2131499b80f7090e13cc0af882aa66f085c999cfe9264f3fac98ec43b1fc94c063518ff0a5ef39bc97acd2f1fcd458e0df916319dd4bce10b86a31fd14bae1f4841c842f03dc08f8113023237bc6a5803d042e01ec93892e32ce1085e08c8d4b042e4b8c7f552e985ba0b848e78fd0a5c7110c7f24d2f836e06ec785812d1a5d085e10b92e29d730b84706c6671fa1085e3a9875f0ea21f0410b8ff10232352c08e8f4d022637bc08f8fd501ba199c7e883211d720b840db81bb058e3c2c1d38e0d03594b8e7f3977f1fc948be2de8fec8fbf421c7854759ad760d563338fe6842f047c7ea83270232352c03381131bde00f4046811d1e9a03dc6698fe509a23fac22197850ea21d4c3ac8813103e1d7c3ef81f903e607d47f68f0b1d864b8c7c9922f05ce085ca1a8354a5c7046408e8191026603642a6854b084e0f7461249358dba24d2962c79d0206) (ReplayFast.packedGroup 6 0x44443ab976d0302352a2a6c5711e9a06040b283f50ae23d344018ec31fd2352cbb6875104d220242a6860a8ae30fd40b285711d86200e0bb84648ae33fa47f585c102120594218857110a6268c785812d041e509440181ae93473fa40f88fe48ae307d47f48feb036e49ac3cf875f24e637bc0e781c11e1507c62b881f090a70344240848d113237ba1d8c31f0692079e1af8fd482cb059432d843d1fdd05960f381651fc603448788fe90762268a0f3c70101a24ebc37b871f0e421c8c0f38b651a95079e7f68feb02ca3f8c0688cd30086113c5be8f4d10a616ec7f48d330f8e01640ec81e690a73fac7f681651fc6010c2278b7d1e9a159c0ba883d1d865014134885296fb16f49b4978496cf5184785416582ca3f941418feb16ce352c2218b7d09022ffc7f484c318023d3468e881d0eb64c1cbcf8dee9a3b3f94141842707ba3e2267ac1751d85300626184431d0620bc8c5875526ee109a5ffc4ab093637bc1aa8fe696fb3f94221828301a25a8c1f48fe706aa5aec6f78819115a4b7c0e787a31e9a06dc78596b703e63fb493596591fd12d9e03080d1011126de8b796ba82cb3f941418131025604b488f8ec31e1612040fd8165062e1e1c8bc911110661e847f585550dee2ffc4db8d4b03023d347418fe9095637bc0dd80fb142f0f2c11149b78eae110c3b693071fd212ac6f745b58aee063a1d8c0d116c90dae0bb8d4a85073f947f582831fd20ec42da851b1fd60a0c7f4843b06d63b0c2aa86ff10ae352c0c08f4d0b82332c1ea8c0090af1db46d291111e9a214e18b88af1e1516d67f582831fd2130c0688e3d10a63b0c2ab85b50b6603d418f8ccb1e9a06046a581051a3a3c2c0e4945e90a73fac1418fe907630ec42e0881182ea3d321d8cfeb05063fa421d852d0ac605dc420876d1a950dae28d931b05060ec47f2928708623fac7f4852d01a222646f7836b1fc6103422f8d4b0eda0d5488888411fce158c2e085bb1e9a3fb49488f0b02ea1ff618b8ec286d707c4024848d06d50ec614188a70a363fbc234817727ae5c92141c2830a060ec43fe8fe708623f8c1f0852d255649846f780490912100c40588132d763f923fec2830fbb03443d643b1850603441d887ad89aa14221d8c3b108ba352c218828301a23f947f5852d1fce1eb47f684d70a111eb61f28d8306aa3d343acc8ad1bdd1626bc185648763140c141cfe5293a3fac255849b1bde3f9c141817707610a0e24d8fe7099212ac1418def0b123d340368feb090214b4761875908823fbc7a680d1031e48e495b8f931faa24a474d875c8eb30f946c196bb06da3fb440c856b09ae16dc888820f0c170c5c78545899fd65274255849b1bde3f9c0c083b19a960d56221834387ca1324a349306866306047a64321890e438a16dc33909ba215a114d3bd22f9085e16e8a1683ff3834405415f891a2042088c48709e503460688def021a352c0888fd506623fb40af8f4d03f2085c7f485bf266e03dc1148fd103fe0b7417f94350fb908a603381f90b7e13149b984850f461d541158351246d07fe0688def021a352c03381111faa0cc47f6815f1e9a07e410b8fe90b7e131411486d30d9e1b5407b80df19a62df4785808f07b25c32068c3311fda057c7a681f9042e3fa42df84c5266e03dc0ff84f310621e8c11282db1cde057c7a680d101ba06dc0dd936483ff085c7f4848d03fe3f8a16dc2171fd20cc47f6815f1e9a16fc262933701ee01140df90991fc607fcaf780a483ff034410b8fe901c21204243941f1fcd057e1988fed0452038406e80df12d2046c6f78fd502be39bc190878d06aa0b7417083431fa23c2c0ff825505b606f4093924886ab0c843b080dd01be03844b48def022a352c01e80d1042e3fa407b92af16ce029c7f18fe70902507a190c0dd01be03844b48def022a4de46a5415f81a20cc47f68229115e3c2c0ff815f0642092c13f432181ba037c07089691bde023408a8d4b007a046c7ea82171fd20cc47f684c5266e50d47c992f10c160b9c3a9832706421d7c7f88fd116ce0d520afc11b1faa037406f80e112d237bc08a8d4b266e085c7f4805f00c250d47c98fe325e20b9c8e292ae81a30cc411486d5042e3fa42b580d102be3c2c2c487290e5a16541d88def037606f47a68e6f022a046c7ea875900be0184a1a8f93063a3f8c173848d15391d66114856b01a2057c78583b11bde06f4737812f0662457c92543b1866208a42b5815f22be3c2c06881b7021e3d340dc8e6f025e5ba20afc0d1036e085c7f483311fda131411480dd026a06b41d882051fa2057c6f7810d0222043c6a58fd51e9a4dcc2df83d90f463d2a0afc22901a206dc09a80dd035a0ec47e883311fda081410b8fe9098a03dc0af8fd5022e352c03393793019057e11480d1036e04d406e81ad07623f44048944706623fb410282171fd203dc1a082e102be352c08a8f4d0b7e3dfc69a415f842e3fa41988fed098a08a436986cf0daa4cdc07b8cd300ea019c01e983b19ea1eb4a1a8fe7091a48f47f140d1842e3fa41988fed0eb21ff47a68115136e37bc1988fed10a603440af8fe520023f9a429c0f7042e3fa499b83311fda13144db8def0ffa3d3408a8d4b02363f542d4803d10aa214c3aa875f25e20d3405147fd842e3fa41988fed098a03dc3fe5099891a57bc9394f7f8662)) (q (ReplayFast.packedGroup 6 0x40411287a10f461d541638f932e420bfe2218fea858f2dcc2558cd326820bfc1888fd51fa244cc9b941c9801237bc0ec8f4d039e3c2c0f9808f036e00142dc8fe9021208943d087a50eaa20cc7f2806d098649440e48d4b1e7648dcb908283068e3e4c1b08fd483933fa47f284c3001237bc0ec8f4d000a16e40db81091fd610ec0e442838902128c1d484f2814f03e498385a90eae3fb43d189c48013029c7a680091a9600147f580f9036e16e47f28443260e1d5c3d181f70449029e11b800480130cc40048fe9000a029c7f581b70b723f9421d84c3039307240bb8ec2839307d46d181110f3900260048fe301a211740bb81810b69029e07d82371e99002600480f901f60cc46a540099fd6002476180a706d6059678580050b72113c98387570f46355c40840a780123b0c1fa81b7000a16e466981c903a23d347f28435014e12342448fe91fce05dc6a58ce1260e3fb43a8875721be204c3d182250cbe034c82e40a7809215341b54009800a06dc053881900123f92053c1b7000a16e488887a3062e368c78581c91e9900261ef8435009216e4b5f96c1084e5aec7f48fed01a613447f385d11fe23d3493f82dd252e3ae47ea400582ca10c400482c71fc6001405381b70506120424f8def009215346a581771fca3b0c3ac80a50ec21d748bc8d73062e1f7c7f6475982ca002421880a7036e0a0c2408005093e37bc1638fe3009215346a58fe51fd605dc76180cd01f6509c7a6881903924444305454da60e03e494e428380121f7400240a7800a002406880a7093e2262053c009000a0b1c7f18165086237bc1418d4b08c23fbc7f281811e9a03ec2a68f930bf20f7c6f7804909aa03442848481080a202c40788130ec242240538ff10cce3dc22a6c2831a960594004817708c23fbc02980050136334c45394891bda5c94952894b1dd90f263ce834504550db62689426850737bc141812d1e16059421893070ea209a409587fc8507002400284d502ca0a0c8df84311bde4c1c3a9875f01a23e4c2848481276624a416e8f711faa47ac25f40059fd600140bb8d4b1fce05942188fe507923f9c0b280091fca13241638fe301a200140bb8d4b0086019c0498431012a0db40db81d9039e3d3478581012f0a33840f987511fda207c26b821109830c7c07a436d80b20a0c8f680059fce0b1c7f1800902ca10c40688ec3000a11847f58fe51a96010c26083432d7637bc40c881d113244443ad8481062e5e141b68f0b1e9a15ac103815a800b3f9c1638fe302ca10c47f78feb000a0164029805f1bde352c7c98d3d0bf251b2002cec31fce0b1c7f18165086215347f296bb102a20643af9111062e3c2c00281b70392073c7a68def009203ec771400582ca10c47f296bb1032444418b8f0b058e3f8c0c08f4d03ea46640028759090212248bb8dee8eb3059421896bb1032210440a880d058e3f8c1f0836d080a15ac03888f70ace083c917454d9d863f9c1638fe302ca10c41418d4b008613042a6875104d20c5c5b3454d9a9601fc983932d1a7a464c6f744c1858e3f8c0218165086206dc7568def03b2073c7a68f0b24de5e12163c00902ca10c422e8d4b1fca0b1c76184c11fce0d0cb5d8def10324b3488881cf0c1513066a58fe51fd62ffc3ee42c780120344163849b0f590b1e0b280091fca11746a584311fce0b1c26081cf07910b1e7f3816500123f9422e8d4b08620b1c260d2cd07930d0c6f742c781a20594004845b1fde1c5c0ba8f4d1e1607cc7f28fe7099211746a581011fd610c40db82c71fda135c10880f5063e1da2163c9b72d6d00267f48feb001217047a681751d863fa47f580090b823d341638fed0a9a3f8c0b284311fca0f2422f8d4b10ae1db42b59111062e3c2c2c18fe706da0d0c240875887933fac0b28fe90012170487b8f4c80133fa400481751d860f24004854d1fc601841418fe5098207ec78581c928c115c62438dee89833fac7f4816508620004088875109823be46a544c1830200262a68fe31fd63fa40b28f4d0012117c0bb8fe51fde3b0c665831f0d5211c66858fd48223204c1348427002a4662004cfe91e9a04241638fed0a9a3f8c0b284311a9615c40048def260e16a40c7875b042220cc6978fe709820442004c10901a2226424084a31fce1304279882f105a1d544109785001211c22b8cd4b1fd23d341638fed0a9a3f8c0b28431036e16a42b88dee8b53042401e93070ea61d5c3af87a3014a4d346ab848125d515c60db8d4b1fd63fa40e78f0b03e616a493542c79fd63fa416381b70ae23b0c0bb8d4b1012200c7a648098ae233d2401d6b70b531e8c3b68fe48ae305641d842c78b4a0b1ca778f4c858f0b1c1d8c5a50aad0b1e0fc8fe9021213147f585bb0a9a3f8c0b2843101a205dc6a580670ae213cc24092df1bde023401e9307058e1d441d881368ae307e4084882f10624d5c3aa87a3260e0204b908f4b1bde0d147c991931fa915367f58fe902ca10c42a68fed0b7613142b88f4d0b523b0c0bb8d4b2eda33843ad81b71066214c45845a983f2042426285bb0b523c2c094831723761e1c0db883310a613ca2d4c5a910a613cc4178eb322f20f540b045a9836e073c84c8dee8ae33fa42a68fed098a3fac2dd81751d8615c41018f0b115e15ac2d4818110aa352c3aa976c8ae33fa40ba8ec3062e) (q (ReplayFast.packedGroup 6 0x1d5c428884103824c347f141c18b7243642b585a52266615207ecd4b01a207f419d932d1a7a0d847f28def01fa070478541fd8b723fac0028e6f007e3f8c22785332e09057e0028e6f007e13547f3936f1fc9051ebbf807a814f0b747c982e71faa02747b8833501a20d6a052c0a51faa07f46a5815f028e018c79d92e9115102960fe8f3b03fa352c0af814700c6001473780a5024e3c2c04b81251d86002c0918fe901fe0114068854d260e120424387551fce0fa44e5929104923fb47e884c5014e3d3416d8ff1040a49920fec15f028e018c0028e6f014a049476181271e1608347f4804501a248e47f7808902f610c47a68feb0b821a7c3548ff11faa460c19c8fe7042e0d6a0a3c09d01a23e4c0a382dd1ee20b9c9bf8fd4828f3fa40028e6f008a051c05281251d8605ec7a68feb0b8207dc93f414783fa352c79d88a8814b001473780451fd2057c7f5931d014a352c983875322a6051c29688a905ba1534240828103fb0b7404e80d10b524dfc7b840a59fd2057c7f585b5263a00147378045014a120420d81470eea1dec3c4884303fa3fb42dd856283fb0fa40028e6f25225c54785856b03fa507220dcfe90b6a057c1f480a50902015c296841b08be3fbc34f86a91fe23f5410c8d89230502967f48fe50986057c7f585b5263a03fc0028e6f008a034405287610ece462c3bc8833028e13cc741852d0b763d347f6842d0856140422f8fef0d52182419c8fd48b6b3fac0af8fe9000a39bc02280d11fce121c2da8d4b0c1610c42bb460b800a39bc0228fe91fce4b6c7f245b588aa15320afcfe91fc6057c2238fea82bf3fa47f180051cde3fac00ad2730ec21de407f8533249a00540af45a99a963e4c7ea94352c1515c625180d125be001465c84a307d2017421040a7800a39bc0df85bf014d14069888def01fe4c9c1f48fe5098600147378057083612047f5850102f63d3447187c91d0514067f2800501a23b0c2ab818b097710ac18f820114ad123621d8fea88e3001473781bd024e1d443c481fd03390f4ea6397db03690c860028e6f0372049c7f58321249a352c1b58fe286db0014737812703e61e340ce856b01a22fc41d48ff11fd643647f180051cde049c926877510260db47f243a9867207c47ea436b87d2015c22e89228643001473781f324d63fa40808cc11fc643647f2856b08864df218bc56b21b10b1e10a8005031507c6083921681fb13542dc80d103e23d341038a8b063e08147f5808d01360b1c07e8fd5054a1ccc7f842c7899e01b48c680d7231615acb6090d91fc507c604684cf00da001473780d103f203ec0df9251044a0c7c3d08bf122f208344ca8ec28383001473785b9037a3fac0b2c0051cde049c2678eab0ad643647f1812bad8256e49264049800a39bc108820b041e3b0c7a68f0b0372368a002c0051fc900260219784800b0014004812b1a35002600481651bde01241e98ec28093056402480d1001205946f7956d0d0e04ac7f1800519a6155c2d585b10062056c86f8f0b03e23fa20b2c009000a16e41638fe902ca3b0c2ab85ab0b62174447b8f4d03823c2a0b2c049000a04ac04e859b02ca1a0c25d4049862e3f9c26480d1001222646f7812b1fc6122402483df1fd610d400285b92506205440c880d108210140388566862f034400488991bde0b1c7f480050b7205947618317226617447a681c12ec23c2a0e0c1c11aad05967f5812b1fc610d400481771a964c1c3a888132d823fb4afa8164862f00247f5812b1fc610d400285b9250620648888841062e159c785834b025a46fa163cfeb02563f8c21a8009000a16e4261885301fe60c427941c986aa3faa095c1c91fd23f947f588b31a96110c0e48fe91166352c00492cd1bde018498387510eae09a442082c70a5a055c095812d0c163b0a163cfeb262a00120e4cfe51fd6002406884c308760724417882b0eaa0c847f382c71bde4c1c6a5817703023b0c7a681f502210b1e251889883933f9416381c91fd610ec2618061000a16e41b58d4b020a13cc240842086d73f947f5843b098600142dc817703023b0c7a68ccb03ea042418f81110f3a527c1a4847083933fac21d84c3001203441f48fe7064220bc0e48d4b0aee06042058f4d25be15c474141c9800a16e408281c90ae213ca190cfeb0876377a163cfe51fd610ec2618009000a16e406882c707d2147c7f392df1bde03fc19042c78a5a3f947f5843b0986138400285b90ac620f441f8813105e5aec7f383470b560b1a1a3d4ef0bb50b1e26d96e3284212046f780ff09e5072600492cd1fd2034444c8feb000a16e408284550505002600280091bde07247f182c71fd207647a681cf1e1607cc2dc81b7021208943d0918b12e10c469478fd0858f07247f180091bde07647a681cf1e1607cc00281b70b720b1c6a58043020208943d0875527da01ea163c0091bde07840028cd31fca0b1c25790df1c650b1e0e48fe307be3fac03680091bde07647a681cf1e1607cc04781e100b206dc00280d119a602fc1639241060e4e1486f8f931fa23fb402782432d82205439f81770a010b1e16e85b901a2334c7ea8107044a1e848c587ab2d823fb418884d721be3e4c2838303009e11847e88fef1dfe090c92741c9801237bc0ec8f4d039e3c2c0f981b7000a072416383319166352a163cfe50b72) (ReplayFast.packedGroup 6 0x292005c0291bde01e40288feb000a39bc0688fe5001602f4240849f09463fa40638fe2801703047f68feb1fca0014737800b1e16049c0148def036e04ac2b88fe280f303047f6800b1e1600a46f78feb08da03446a5807901a6040c7f48fd509aa127c1b08fe5088603f40db977902c903f60028e6f259a0d2c7f185330b125b02060c0c1005237bc2518fe3093e3fa42408feb000a39bc0638fe48183136c0028e6f00163c2c09380291bde3fac06880ff1fc603f406080bf2d2606dc0118d4b249a330423f8775019215ac93b40fd800a39bc07f8fe3009a136c0058f0b024e023c0148def1fd6034416e80fd0046014402d847f1a963e4c2b58067089e4df47a6842b063e0b347e88243058a1f143a083df1fc903f607f8fe3000a39bc0058f0b024e00a46f78feb01a202f40db924d0eea03f47a681df026d05260bd8d4a81fb00147378feb00163c2c093924d0ef207cc6618fe901fa08441634137836e3c2c00280d10c3a10ac166831081ff00a42b88dee818f07fcab5409d803e0ddc99e80ba801700a46f780d100163fb42c1820f013a06dca1281b1003e04d4a5b80ba813b02747f48feb005237bc0058fed09b6160ca108fe3000a39bc0638ec3024a49343ba88132d7e3f92063c00b1fda00a46f780052bea072c0c880291bde002c7f695f503963d340ea8583036a136ca108fe3013602747f48feb00a2031c2408bbd088e00147378533009a0f742018fe5101e20bc74140c7805237bc7f5809d1fd2002c7f695f503963d342e0858309b650847f18447000a39bc29996e307ba36547f2400b813a3fa40148def1fd611b40028e6f0b76034c06381ad03963d340fc80ff021208943d0879d22f25b0c761820d0266002c7f184a3263a070404d80d1029203d2005c1090b7607e411287a10ef21e7404d846d000a39bc0688447249a002c00681c1098204da0d6c0c7005237bc236809d1fd2034c7f585bb0b4a0014737917709463f8c6f885331502176c0bd8ec303323f92063c0291bde11b404e8fe901a63fac2dd84c5000a39bc0db91770902128c7f1804d0a66111c06384f3105e203c41f840900e215a2063c09d1fd23fac0148def036e11b4069917709463f8c22380051cde0134240874b0b7613140c980c7018a04240858f4d1faa05ec17c91931d863f447c9824316b2145c42240d39a96041403c409d805237bc23680d119a6127c04e8fed01a606dc8bb91fb1a9601e408181011faa3d34342830b0baa517a069c0d30b0a334c06880291bde02747f6849f1fd606b4b29820722ee4b347a68d4b19c23f8a0d6c0d30afa00149ad8cd301a200a46f7809d1fda127c26a8feb08da39bc5f881fd22ee02f48fd92cd2a22352c03c801f1fc60d2c08181ad0a662a147ea83bd0d0a537c9c941fd81a6334c06880291bde02747f6849f1fd6026c23681cb2baa3d340fc80ff0292352c080807882930c7c028969300720b74166823f102e3f441629611075103fe2de80051cde0f741f48fe31fca14cc21a8d9481a7334c06880291bde02747f6849f09aa3fac0028e6f2972508423f81cb1fc63f941ee8f4d0a6610d46c1409d893e160c1079291297200d401185f303aa452c05f8685260a437c8cf40299fd6001473780d1013a01140698f4d01f606fc0fe80a51fda00a47858583041e43645f88fe30a6603fc76195830b72421a07fc5832bea0f4c0da83bf259236b2014c0d31e9a07f47f680051cde06fc0528feb024e07cc163821101fa1de492683211fc61e7c86c878b005103f63d0836c81a73fac0028e6f01a6352c07c8fe508864c1c07e8f0b037a330423880a5062e3f8a07ec0d31a963fac7f28443260e1d5c4208753101a1d44409846d01fa3fb40028e6f0b0603fc86c8fe30a660f7ca1392150aca101c268862f11fd03fe23680d301fa3fb42c18d4b1fd63f9422184db01f23fa405281b72bea443c1018ec281a73fac0028fe501a63f8c1b58fe9087603fa069cfe51fd6034c0bd8ec3000a39bc21a819901fe43cc7f640d39fd6001421880ff09c20dac2308fe31fde034c0bd8ec281a73f941ef80051cde14cc0368215008a02340688cd1024a06647f6820b042e509c90a80d30c1226540a492670fae1dfc3c383691fa220344218243080e36742b242178a66011440a8819101a21042018563091e44c20ccd6c322265b0207fcfe51fd600147378fe9014a03fc0de8f0b02f63b0c10182171fda16ec0cc42178b06136c88742038986001473780d10b72066425d8fec8333049426182031ae6293c415883d09e606642b341fd88da03f40028e6f1fd603ec0fc81bf0b7a0294112836b0f423f8c8c596c11fc903f66a580f900f33fac7f380051cde352c01f80791fd211542dd807b0ea21d5c42081c101fa4c247f141c190263f9c26e8fe51fe21a2cbf440fd9fd601e47f485bb1a96115426280051cde00fc03d875b106613cc240941f0ad6352c7f58fe908aa0014737803f00f61d4442885bb098a615203ccfeb1a96034426a80790a120014737803f01a2120424f849b1bde3f8c227854d036e06fc0de8f4d28be3c2a03cc4e11fd600147378d4b007e16e403c848109f6127c24d8df11bde3f8c227853300f615349d987530eae06fc33d880d1082316c2048569069e18ec90640798b723fac0028e6f1a9600fc07e80790ea2)))) (q (q (ReplayFast.packedGroup 6 0x2afc59c8bd71ea60afc17990b3043e4a82005caf5175a13e46444005807e1532000c0131e9a00040bd8fe51a960bfc0028e6f007e019401481b700163f9c7f283e500da004c7a6809319a60d0cb5d8d551bde20748a981cb0eb63c2c03f9665024e040c39f81451faa09740ee8f9300b64902032d33300263d347f4800100ca04140a4406580163f9c7f296bb103a1d6c0098f4d000200147379665029100a60008fe500263d340058fe7000a39bc0148fe902f6352c79d803f020a051a014c0131e9a00040058fe71fca0f940028e6f01a205ec6a5803f1fd60d542218def2d7635549668819101a3f8c420956b0a6612042b295110c9900067f2800b1fce0f94264800100523b0c00297731cdd00a668a877e800300147378ec300163f9c7f284c9090200047f184891bde00a46a593ef009a4a0c40c881d22221d6c253899480530014737812500163f9c26480131e9a01448bb8f7d036e3c2c7f581fb086a4934088877480033b0c0008fe909023f940098f4d01a200a46f780651a9611742ab80798ba25962032c00b03923f9a014cec300023fa40058fe71fca13240098f4d000a39bc66992cd03963c2c0fd80291faa22cc6a5803f02063fac024c44300f604443a84029a59a017492081dc800312040028e6f024a002c7f38fe507ca01b40098f4d0126034424384831bde3f8c02e925b27363df40db8f0b03f600a40858fd505f20c1c7f58fd11f2600041219266805307ec0028e6f024a3f940098f4d00163f9c014877f22f21e2c91a819d063e15b47f6820b12d2137c7f88327065a3f5417c8fd0805307ec00289951cdd004e02480291bde01e400980671e01004e00980491fd204240058fe7099607e404980a700ca4632053c0c11d86029c032c0491fd23f94246800b1fce0f948c5804900ca3fa2053c049005237bc0538fe300ba02540098fe90b7e04240fc85a50016001473780d10f42089411581b703720d2405d84b11e163f5417c83070266531c29494290b0d030618f80d103ce00147378125002601247f485bf021207e41a4822b0f4245e446440a780f201240148def00263fa42df800b1fce4dac78040799fca10c402480291bde004c7f485bf021207e40058fe701a20f940538fe31fd6019440c918b0f4620bc03c926a814f002c7f383e5002601247f485bf0212132c24184f3105e462c03240a5895e0e4c9b1404980163f9c0528fe3002600147378feb0a66029c78580c10ad6032c16394c7036a2db402480131fd616f46479685282a244c64940cb80163f9c0528fe300260014737853307c210c46c18fe481833fac060883d000a39bc00980a51fc614cc2de80490ac503060058fe70026214469240a7824e06e42b6924d1dd64b92052c01303f2001473780a501a63b0c677917922221e843ab80a7063e032c11188b31a96030424840a78026034c76180051cde0494053843100163f9c26581f90126457468981011faa54a46a540d3814a22cc6a580d31e16025c1068feb0202019c0058fe70026132c0fc809301a216f40af84c12545034e6a58101000a39bc03380a500163f9c00984cb03f2024c2b6883b25ca1e3c3c492210f3a0c7c11180c1868a489c7ea40a79fd6029400981f9000a39bc2de8331007e5e148cd9354814b001473781b7037e4b346f7401380163f9c00984c91fc9004e00993331fd6004c9718d4b014a22cc7f140a59fd6004c024c4351fc9004e0098ff103ee3fac7f6800b1fce024c0028e6f01a202946a5803f02025e1406387530eae0c94a23875f0f463f543eb80a70092083c6f785c11e160be47f481b919822dcc7f140a580263fc47f68215000a03440698b07014a511c06087d681a73fb410a8005021203ec0838fe91bde3f5404a82a5018308440c540a59fda004c7f884df03ee3fac0058fe70126001473780d1231a1dac40f880f0ebe1e740538def012a014405281b7037202f47858481041e03d419c8fd507b208ac2e080891fd211747f2956b1fc502960fb800b1fce024c3b5875f103e1e740538def231a203c92881f124d616e47ea8fe904ea461422e8fef014a3f8a053c1f7000a39bc0df8029259e07c416e92971fa9004e0fb800b1fce024c0028e6f0666004c7f180c11bde011407d8029014e0cc4063c06701a5029e7f580a725c6352a053c0c11bde00a40028e6f01f60ccc0fb8feb00163f9c0498fe500da11043b58fef0ebe460405392ce8183004c7f18fed01a2334c0608431264e3fa426b8b73259a12ac06340c1866607dc0058fe70126001473780c11a96019c01f810101a74534bc240c180263f8c1998feb1fda03446698fe500da03047f484d716e64b34255845d018f0f041c990df0a0903060fb800b1fce024c06881090b8249e4928883300f306dc14192de80272c1c0058fe701263fac0fb833300f2352c0028e6f002603046f780fb09125dec3b540c188624f32009c00b1fce024c7f581f7066601e46a58013021203ec0838fe91bde3f548c28fef014a202c40984371fc902960058fe707c200147378533009a101c20185f909020d847c9401380163f9c04981f7066601e46a583e1000a39bc299804d231a1dac2668779101e463c3ce8403090212246f7805122ee5a4c0db82dd03e249347ea8013270a4a9c7e8407980ce113c080914d001100a60028e6f037e) (q (ReplayFast.packedGroup 6 0x2eec622804a840701c45e941ff8cee43020fec7230e420d720fdc6e10cf622aa0f9c1f30cfe09c41a782f30dc21f941c181bf2bb507ce33f89ec83cf177cbc941df8cf6335a0eecc51172e13e456f41c98e3a0c6a0e0c3fd0cfa19141358d791de906c65f3886d110221ac85e86770d163774a2283cb2db21ab20d6c68b2f2106763529104832b13e458d40fd81fa2d0a0b2c4810c99057eb1e954a82b3166444441498e364d9c40384e107b60854b7841478b3646e20a2c72725d904feb3c9228826f23144e7948a825705048c841098e5a0ecc1db83772e8d0416b938aab152a09c456740ff94262cbc10f921e81fb484460f40d38a3e1522068c5b326410336629897681971b7c3708b80814b07ac3c08113014903262c290ba818f14ac23c868313de082482680b50fb61f6416a828c818314444a340bf8b460f0405c91b5122d02ee375885b0c25029e0598318813f166ca6f40659aea0ab4819404b978a32ac27c8b0c807f19dc22784552eb100a665691610cee32aa00bc6e105c9002e1a7834d155d001600b80050016316200bc005001609ec1ac913f0096194c32d8607002e00a41d2838500ca3d0c0c1817d030e399c75a8d3b024a00fc218978f22221d5c03d80c9019a293c7d54065800a002c00b913f00c900a689f827b06b201947d340178096196c21886530c0e00a489f800b000a09ec1ac809f017603041d280bf1a76031cbc287510ea6204c8b5880d014e3ad41c881791f22399c1978293002e101c7d4845b1f5a22447d540a78862029cbc240c7808600fc7d48e6708b605e47d68fab1b4a3ad205fd21f017e0994552826f157502fe21880c1042a181c05f81890722031c0809785051e1d4c3ab875b1cda20343d1883303ee032c7ed845b1fae26a47ec40cb842a10c413d84e101a1031e10a843104f634046a4824103ee0cbc14987af0f661edc40687a31066031c0658d6301a317049358b2f036e176c1a585a50902127427940cb8862116c6af89a91ac1031e68081090442358c597845b141e357c2999172817f031c07b810901f604041108d6319d62cbc02c84fb017d031e21880c102f2181c06380cb1a2235a46b086172f3635243c287870482454440e92810525032e3039785051e1d4413480cb0c2e5e6c76b40cbaf363b02063c431018205e430380c71a2207d448d8d60818f10c4bc2875104d210c40bc80c723c23b3a063c8130c0e5fa2060c60704f63e9c6ae804102025e1414787510002204c30b90332fd2409a05dc21504f60e1437683a50e0a3e9c0c88d5d1136487c09d806700820404bc2874d09161d5455d8b3512ae07dc33d90b5309242ca04fc04b0cb610c43298607227e09ec1ac845f08c202ec1d28385013d02ee7d390252056409c0278a59229e0f7c704881524aa5a4a04fc04b0cb6118422f8215005244fc13d8359030a05fc04f8eb51c7e3b344d08533165e283c8b9409f86b2012c32d913f02fe261c0c2846108be194c303827b013e22843c3881d01763ea47d6914f1f5502ee450917903ea012c329913f000a002ca7580c1121e42e47c78a3f26cd027e73e8e7f1d0223a48a7404b805244fc005800529d609ec1ac8fb12062487c1d283850096027c05d80c71daa032c0c280c11d09032e13d9031018e3b547d882651ace04041c280cb014e01ea065c27b1f62157cba59172818f0e440bf8d36818308543038159114206243c2807522a21ba43828f2111362cd43de825d057a0cbc14940bba1725232053c75104d2478204fc00b06b244fc002827b1f62019690f85d707b5012e13d8fb100960f6c40088970e0a1bac5ba95d717b1012e1c2806500962c8c85c890c809709ec7d8804b16ea098c5ec404ba062359c0c28e8502fe3b544509111024a01a413d8fb100961bac691889b11261ef415e82871e422cd449992d306f61d1470885e9279a5a4c3a4838b0a2645ca032c215206209ec7d8807500ce0104080806503123b5409d81f5013e0a149d0901101220cac05380bb166a2f6433d86eb238225443468455018d02ee121826316ea1bac691895f11362dac35f88771e51029e59190b9116a1bac34691c0813f01d469b8d051fbd01961c283912b0e3f7a014d13f00160d640148653209d00a689f8359205a44fc002800b00520d641d280650cb6413a032c709112a20d472d90d51afe42e433c867b04ca17b459a825d00ca2da41c58417082246ac0bc86cc80cb3364a61813f00ca3c7481c8b6f0826102c4e44065926624c4218873b07be40f2014d13f04f60d647d740138b3616741a5400b800a192431d8af10c76192495e4005800a002c8668aa880170d644b7827b24c63e9c1d28005184627fca75871b05d64f4400588070faa1fac1608c571ea60bcc1c1836f037e0ecc1df8a29151d001613d896f24c6471c61194eb000a00a44b7835900ca004c6d98abe802716e42188db3175a25744b0801280cb2ce40ca8aa8805325bc13d926306b2471c00285b90862308ca758b77164a28245038c8900271c6c17591db26ce201c3df87d50656131c2708f53057e0bcc9c381f72546027c063400584f625bc93191c70862308ca75871b111e002c00988070f7e1f543f5874d16ee2f6c5928cb51ea60afc17983830ede087c002401392de498c61194eb0e36223c8848db30016201c3df87d50e9a) (ReplayFast.packedGroup 6 0x10de131890a87db1c041aa43af8c7621ea1b4c70100090d1e307813c86634bbc467428f8662080a058c0b101360d5428f934525aa4f5468d974b0062146c372828f0df617b467f848306d10a3e68d83550162126c0549081013644bc9a2868727aa5d2c0188651068e16c447b89090a8e0ebc3ca8417085a43ac14740b186aa1a1c9ea83ed012a02c421b85af0b6203d43ca88ca886f0d5468d84ab068e4f521f6c3550d0e00c42cc86e50972437c2cc835525aa346c054974b0062146c2a892c30d0e240c14389670ce20b44069435588ba44bc054974b0062146c1aa818102ea0fb4aa6855727ae155494986cf086e4acc4578490886f11741aa817507da146c05485550d9e44bc2ab954d0a7e00c46c3910f25f62a5a1f6c0a908ba0d5409d912f2e96346c0aa8183133a0fb40388487042d0d56ba583a506a90fb6a75902107da10dc60243ed8406306c1f68ca4886f10dc2d396350796305a21bc43717fa294c604821f0cfa13a221bc3cb18da2eb41f6c67d2b390d5622e80a92e960d54aa5954d07da10dc1489636886f01c414897bc86ab0d5422e912f0152346c0aa899d090e10da24ec22904fd121e30681770aae44640444437842e01c464c8a7b043e31821aac45d01525d2c1aa8437042e01c460244378152553468d850309423da21aac4371bb602a47b383551ed2121c24e84a19eca10ec7b543559eca3d9c0548503086e376c22e80a91ed612841aa8d2a894305dc08c82610a0d127610b80711919117622e85572e960e949a4935b01525be428d974b225e10dc9ea845d0c3206bc24e8da902f6153c31386cf267a151a24ec0a926925be4897935b035e5d2c018851b0bce153c36783b502d111769ad934927aa02a488c845d0422082c67c445da6b64f54ba5919f225e02a49a496f9035e146c2a184a10e5200c422e841d00c60d2c33586d3076a58da22ec3ed0cd510de21b845d225e23048bb80a92e961274aa5908107da189c1488546893b5d2c897843708ba45dc44c80dd118202a4018851b1a36267447b91190a9e1b3c1da8cbe88bb5d2c897889901ba23048bb80a90062146c0bc849d1a36267447b91190aaa337c37d83b508ba151a24ed12f02f2226407088c1115a02a428d954b21020fb49eb849d2dfe1c7c72c449d8aae44bc0549119052234b221bd12f22ee02a4ba580310a364f549ad9349086e00b496680dd223206bca69854f0d9e12461da85470cae0eba246c11f0a061a1c6994483a20611c62fa828e88d7313c18a445d8cae112221bd207269110b68ea831c8857194c2354229806e106a054d74b0152025c04d842a815302a44ce92870a3608a420d8544845308a467280a925561c848a39349029a1ca428d8d1b240644bc943974b00621b9484a8f05201e1e541688d4106f257c41f986531f9908a60549349029a4aac394851b240644bc943974b006206140bc93d727861e541149095201e0b446a083791e921494329422981524d240a6851b2e961b941d286f7045102a628d9203225e4a1cba5840d01521c842cc85930a7e106c2168557086e361c88744378312062c22f8da6885b059ca638039139610ae6f1896688371a142fa841a81531a14206851b24064a1c9a3814d050e10ac6458039013202a2215c685081a44bc94380310dca0b4440b8671015211ec28e86fb0cc9106e16880a8882300e44c0975c8817026c8c344078cee2212054c66d015219c2201c01f00c65514b9e81ae87c31ce437943dd9aa2170469343d380c6015423243a999ca4a6a1c9c24b049254321bdd6ef26da0c521b6c0df23ad0dae34986bd0a710da6b17898106f10d86135826316c10d76b0a8b9a86b742c4960950c8693148c85d4345863a015492f402d805a5be21a1c6772b390cee5c3814114a10cce11d84ff2dfd0cc68d381dc831b063467e82b3055a3992073c0e70bde4792196cd911add0caead18aa2864f1facbc44321a34a077218cd05304050c5e27c8280805b00cc01684171a890c4632c8a00861713c433b940328010bfe1e092f885e718ec86440178cf6005a175d3470e42451a172c71f0c4a04e210dc21b27b10b6e39b8e7683e307dc0f840a78782029a16ac3a322790b1e34292008013113c0044079823a01e2097c12f237d0a4e2f88c8480ef1a5403b428f8d0a206a146c67b26250a1e2f6865c8507018ca84428195ce0a0413283a3267e0dbc56b4281958a2b9a13ad3470e4221f2137c6790db64972132c217087a19dc57f425d8dc2424c13194b28457187c8d4422386ea230a10bcc5f042e0f2c6014217842e088a112c031013d088e11297012012088a112cc97176e088c1b788ab109a089410f8a7900de5ad464a8193276a44bc6484225976e219c3ff946315f5085e10b8223878e30da10bc21728ea326a110c3510291085e1b786e90c3e456ca5b970083632f5c50e8bd2826f04dc0d840c1906a211c0604209878e0772101cba704060f2c5c24203807e40249f8403f807e2f545998ab90e8e2f4a01fc20317ae00fc1108bb4807f088c2f68bd30c7a49a45d3820317ae2ccc55c8359165e09ec10b8faf1f4e00fc38882bf04121ee43958c6e84472f4c36e8ba716661a241118bb50c7a42aa111c20317ae08863278217a4d22f4c55c8359165e09ec619420995722ccc5e98b2f057e1ee4436960327ce))) (q (ReplayFast.packedGroup 6 0x421c1e384cb011e02441d18f10818b24fc8968263120100461e8896a801f4d3c4d3400d801e0034062810f0022073c0e582d4833f3d5480a410f818a069c00840c587964772008c96b078e2592007c00d0006199c3308669001e004426380c5039623d408783e71ec217ac2e090a8821f075433086e303ae1cbc33386690e22043a062c0030cce003c008808d1c7238b435183591c1d004600786690cce003426a8603011a38e400190cb033e031428180110a150316046818b018a0eaa0cfc7c703161a2c1d5418b8dea5282007c733001d043e0e581cf2cda062cb4987fb0369003e333800d098e043c0e58603001e16fc2de90a4821f131c333808d021e38c42dd8e36821f003437b808d098e19a4333810f1bce27ec1038dad211e1fec0da8552821f199c04685bd1c6d004606f87fb29c5003e7c385bb1f1900360068667001a000c047808d0cc219a40078dcf1e7e180c79a88f50d463c8a007c00d0006003c0088335255902b624f936280230044301808f011a374c6e886a11b810046047808d0022180c6dc8dcd0b7a131a008c00309aa180ca60864f05d9003e00686690cc2000c047808d0022372c79c84c711ea3c7c3508f37015a3c0c08781d9001e39445b68f2d1e6614cc3dd834f135902b604785bd1e65004600686690006131c2df84ed015a00444d385a70ff626ca056c9270ff6169c4964011811a0244257400d811e024496b8f190c063c5478b85bb098d000e0018011015a067c52a81b5001a155a0cfc00d0022000c0cf84dd03da11d4280419f801a004400180ad033e068c1e092d7054a0c749fb91df05c90c7628092d685cb452c01a812d21ca281423f42a58672479a0d1c0ad001a068a0cfc6f70022000c33386e3033e07b4981908f28f507b600680ad011e0234152419f801a199c056808f011a07b40cf82a59b9e1ccc6e9419f878228cc40b80ad0116081c0cf8f950072017c25e41ed800656443f9800d800602b437b800d01e2083c105821114aa30a434e400d800600440568f090dee1b8c52a914b2606160401986d70b6e023404980f309be17b400683aa802300440f681a1045e30a20f6c0ad00220f042d182a5185207b4047808d0306370a152c95500220a9416b93f7058f0ce464142a5834a02b400883c10dc65b3c34182a5282e3afc8ca806105c90a9604581a509fa18cc2d1849b091a1fb20f7c3a31c250046056808d0126004404882d31c01004600180ad0021069e0468091074637ea0d1c08d0122381c3998e0480231d0c641866324a50036714829f1be5000e850912f000602b400681a3034e1a1c1e0808b01260234048847927fe258c9f08e01067a2be415282d109fa0c746729196801b11e452a40038b2e02b41e084a70412000c0f5851714aa023c04684ed08f63cf46e5400381260044056808d0006378495882c70019000e10a81a7015a000c008d0870019000e2918597078207bc049808d0b0e384c0c28cf1012602346f0808b01223804168868500060044067c151007100462f983f28007004400180cf01260234030828720d6181c70f842f103a1d6c71384432f090b1e2c1808d012602440568e01059a165c6c983c10a4d003629186f7034e44bc05683c10dc606dc045808d2c9e11f42438c0d058e0b349638c252536003400344878b2e364c29180ad034e022c06f962b08fa1a142cb83c10dc6149c0a8858b085a0b4440b90e106361bd46124303890e4d3a056c0b9060602b42638093011a1422056c0ad08370f045ef4303815a165c20d85050172428425380b9060613b428b430387821b8c047809301223cbc78a830305f2199ca1d8f1f1e721a8479387111e6d14163018858894f023c04889a7131619e497f893e8837428426340ad894e1c7c20d85050346069c05680b3050e19ac33882d10fae162a282c0b90126023428284c70a1314244119325134e145e1e389908a1314244d98513878e265a284d12b0a0f023c04993308a0b106c253871f0166069427fc2870521106e20d84a7210e1c7c05980b909fe57542c5847b050e092c7ff44ffa10e02e427f90870a0306d437186f719be15648f980f1211d13fe05c82290166022c0d28e7b0071106e253871f0116130420d44c7841226e2260c0ad016602e485081a1034a0b4c77880cd04520a1c7cc441b8116129c843871f0396073c05980b90982106c301847d07d206d42318711031513060e581cf015a02cc260847d036a59fa260c08b094e421c38f80b30172106e2608e530836162c8fc847e883702b405c841b102e068c23d928921c113060e581d701660f0437182d105f219a401c90c3026a1b5c38586f90dea1c348588eff2c7d129e0eb86e305fd076eb7a81da818b37e471c860f1c490036062800d011a02446748e030eee37f2176c3ab011e02340488dbf14aa432c3338dbd1ba6183c6e341db894e24fc176891d2c6613040ed894c894f131c25344f3811a024414644c7877e51d4263892509d30f1c49044c7811e023404884c709a3262c265c3cb12c9076e93e83bf0b3a1cdc9a38d1b03b607840e885e121b22952263c953225a1fd413187d1051a2402260c6df09770234048828d0cf64312258c7d1051912be14695f31ea5129e3e7963289434c3c4b04491a686254a243c8292775120e25689df0cfa282222ec6172045) (q (ReplayFast.packedGroup 6 0x4b9c3f88793011a275c4a48953261e264485088e081671f34007808d0166033c49593f5120d033e05987cd001e023404880cf05e24fd447940cf924e2474049808f108e4b9c49687f10f2602344a9930f1242234446640b38f9a003c0468091016501463e6800f011a0244006805101670a3449940518126023c42389eb25ce12043f880b304b60142059c003069627d4850801080a31f8c02889570006187c137407380e601c49e7890e80e71ba4001405192fa546c4ab401192ae254c4cc400f937a0036038800380222404008893f000625ac0078925011a44a2001c00d0006023c0468051038a04ec0e1821505a90146008893f0f32003c00881fb12490046007801111e2000c007801100e601444974073801a004400794750796247a008c01100e60f2c49d40738006003c006808d01220a343e9879925de004401fd475007d000e00188cf00062374370800f09762332028d2ef043e1e644029462801f003c0288073016626e4067804b2e96069a067c9f3011e024c04692e7109e1e6c98782028167014405989b313ea033c1de8512819f0144342800d0e6e1b8c97c809f0b32275c06789e48167003439b80730dc6023c04980b3021e00c497c8599219e27aa087c08f0126023436e867d018a2294455879b225620a40e18573092a08542d284e10bb502ce087884f0f3600c4342800d011e023404f80b3261e2522087c08f01264b9c01880b38d0a003439b86e325f2027c2cc89d480e7000c03940ad8d12320a007c003001e01ce46e83cb11a64024056400f811e024c00792ef0f2244ac998879b00a202d44fa400f80620144045808f0126023449f89b32662212c42788270f361fe498781c512a626b409d898b001e105c6f8839308e1014600686e30006022c05980510b2a12b423c85231d4a216499d8d9926b604d42d28033003e26b444386df075626f434586ef0cee1d3a028c0b300e6269c9a78679104e0142067c093011a19f420093612139031636e9062816701cc05992ef078e1e5c413879b0126023499280b513b612b44cc40b58dba32ea059c0730006024c04680ad095a238447386dd0cfa45fc99240738d0a00343718003011e023403988dd13721cdc2c8931f131624fc4a987f70f324c3c4d6955126b501ce342800d000602cc1de84ad016a27644fe867d11ca1b740478093011a223c38d88270f36125c0e283f5080204ec039804a816b1644a6f40b3801a0f1c41281dc815b000c46c83c711b90146211893e801b01444e3800311da023c0468091001a24dc33d828d0fa61f443cc81c502764d6c84e89f0801b01444e380ad001a120c05a400da672014400188ed011e02340e2813b26b60032056c6e112c1014600188ed138e023c04689f900a24bbc50181c5027602b49ea89f0815b000c476808f011a1284028c9c7011e024c04680910f2e1e443e8912b051a4b9c49b89f10a0e02c4501400d894227c2001c003015a27e44e3800d126e01443e5912b011e024c25d86b50ae90146001800d126e13cc4e3400d818a4284001800d13be03140458093011a27e4028884b104e0b4c1148a09019e19f4059849707fa10044e9814f13e1033e028912b000600344ef808d012233140cd400d818a000c018800d138e02e450480cf13f20144424884b10de1d343a1825b123219dc9bd95dd15b20eaa067c0b9011606a48928c2914aa4b5c11884730595031600189c7016b0f1c4cf4051801a000c047809325ce02c44f8400d8006280c4b080ad13f2141c42787f9001a254c4cf400d8006014449b800d20122612056c00300a224dc05690a1133d02b600189c712c21b840288937011e02444a98491225a1fc43f7813b04b61ffc616819b13bd014600189610006271c008c6e10975003600183cb138d000e0ed800d018a069c00180c50346003402883cb011e024c48f8011127501461e58974801b0144006908707464cd2006c093011a07bc056800d00a21f3c05a82d7018a000c1df86e30126075c0e5872f03fa0e8c7b383d9205101460478093021e023c04680510746370a028c0cf0dc600341b786f907e202b416c808b007202d4028972e819f02d400681a506e502d600681a3016a0e8c0478093011a3c9470981a102b502d600680ad05b2022c371836f0df20fc4334962f019d02b6006800303460e8c1b783bf0772069437c86e30126023404890131bf60fc4b3e81cb203206d47cf80ad016a34a40cf40ad81223e7c0499013011a37ec056819f833e24bc21b8202836b0244371836f0df2024c80983f1011a37ec045805b0072091cb4241a3801a01bc006800311a203140d181a7879625e20d1c1a3123a249c37083028347024c0468091034619ec14687d310524c9421189488347023404884b0818b000c0068925137203144d988d1134e1a04a09893e818b26e40018925127e023c049801183f62134998400d818a0f1c00886f9001a000c049808d012224840d183a31c26404c0e590cb1ece0e641ec82552cee40a20d1c08f0126024452a8f1323a624f447d82631e0d043e1d18f248023043c008400d801a068c008c0111315068e006810f878e1342006c003018a003427440c5800624944c5808f01220312006c003021e432c0069087011e0d3c1d185ff1e360954b3b410f8006023c048810f124a03144c5410f801a) (ReplayFast.packedGroup 6 0x2c0a06dc1950456226c3a687bd0c3e0c5c1798ba5179e2adc37e85ed06a2036c15d8689050a18a2179c2f303290c5e0ca90c70455031633e8e4d064e0312112d12f0121075e27a91ae838319ec1ff863d1869027e2758216812302440ca832528ea027c0e08acb09f2305204fc3cb013d070604f832501222f44a3a83cb1705027e5d28325012231fca3a8bf506ca027c10b914318fa31ec4d58aec813f2e94192809118fe51d45fa836515da31ec4d5809f03ae31f204fcaed08622e94192809118fe51d45fa8737136a29b411281c104d603a432a86f118ca1f8445b86830b36075404f841706660c5c3448c530e6a16949e94225844a19dc33d8b6e844b089404886771961089633a83250cee19e41128ca086430ffc10b409181220dcc11583c7112e225436d91610cee0c848048c4c86e708ac44a837b06e629b40ea85fb18f50dee0388bcc86e75d2c0484325864a0dcc5d243318b9621a2192c331064a0cee1e38b9486630c941988335878e3132198c3c709f22b72192c32520860cc419a833b07960dce57684f918f50cee5d28ab7043e0a6c5e6433586620c945c18bf518260cd45654145877a54341db8363032605141be43359a421ffc0748c14866329b419283cb14990c961928a21148613e4543432586620c948048b6f09f22a82198c32506de52dc5984325864a080c5d280790dba2f32192c6e1064a31ec03c8cae864b13e40f98aec86430c3c8498b6e828f09bc0a340e984d603a20caccb1032a2f42048c071182a2c5c5e6836501224e9c245825b027652141a5430380e20f2c181834b175231a433c825b0db64c2a18ec2d906ea0eca18bc5f50066008440b917b07850c0e03883cb14e21bb418181d517520d940a0895f0c922bc2181c59f250e085c3238c3f17510bc61698685077a0edc744874309820d2a176d38f0b4a535c60c82e587963202165c71f2dde598a152c447042d0a3619d8c0e82b70814267815b2d8101fe218807e82b720740ad426f8dc609bc14686c9296e58dc14fc0712f790a3637183a504f6333c140d21f07960412137c26f0d8e36aa137c6e30ca61b8cb928cdd0d8a1b2439283d72b310956166967923cd085e140821729620954a3a828d2e9609ba10bc4f9042d09be10b826f062e080a137c94304de0a9410b829f22da2ecc5cf85110cee0f1c5c785a704a243440c9846d1bc50a9614f828d22da09bc5d88b2d17662e7c2d382170cfe0e1412a8251074605b403c827b15363adc1e391d8853f0a7c10b831704062e7c10f829b05010a7e10b8281051a13e451e8b9f078e01bc5c7429ba8c6201c05a419b8d161bbc445830f278a1d3c43c8881040a4214356832f03350a36a58826f862e085a132cbaf0405095612a8217143a244a12acbb9042e13e4132423195262cac6908a2a8133026404d9298841f0c3c33d8b68836b157c0da41fd960a0a0200fd00b003e297c70441fb8a1a17120f7cb2f035907b69ee93bd233a3c120edccf719d906b6190820282cb0714557410ba1de47d205dc68b0c5a179433b8385045602eca6681ad2346226c68188770e9a1ec4308957d0986042c0b241d9877e2ef2049c2710125075e37a96d083ab31cc57584f91745072e88286c116b507167628b7a829f07dc19281f10f46053a0e1c5c128c506d62b0804a835f0dbc14d9598834f09ec1a541a38ab63cc20d0cb471725000e0019266833f000cbd140d78006035a0cdc0032da906660018a0c82c7000c0b1416580064e3200cc0030031056e0018772829f000c91041378006207a088c0032319043e001874081d7529414f40cfa57e0dea05fc5230b66153a059cd8529d217ba050c34d2e45024e33f8db2812332a4543814114cd023e6878cb6811b570cad78b508107195445340798cf6087caed405385c20b9c7d0401fa016366c1718fa6803b10c48ab4015a0ca005408c9073098604547b78117206203dc9e6808320f2170421d8281003a05dc76e8ccb03ea04441e4401d9ede17048188e191d16007453992cf0ec61e8c1a880ea803b40c470c82dd05ce406c8e78fb8802b02242bb805320b63a2c00a907d20ca41e41ef8533086a06646c18edd02f63dba00ad06524464f342bb8089003e014c00e80151d16416c7dc90790a6610d45b68281176209ac10b401d9d1638640db8a73037a082c79581af284a15e49599506802b419404480531d1615dc82d803b003e007401093cd1c320f7c00a907300f23dbc07d808d1e56083c0d794250ad641b42648489251a11ba046d3cd1c320224010801d0aee416c0298e8b002a41cc03c8f6f011a488c09390790a6610d438c8ec902ca29ea03cc07920f2105c53b408d89ae419483980158aee416c04480531d164f3470c8433002a41e2045c42d2ded01ce6598b1d05123062028c0030cee04da008c13b017d003e36f871a801b2f0452380a11671000e001800d112a01ca006c051002200343c9800f0116080c89783308117000c38080b080a300443e6800f011a0244146891c802301443f88953001a1f8c008951b2e962592008c7f112a60144008826b11f501460288369000501463f1808b05a6014432c8dc904b639541be4051801a0fb4001400d80a200344f5405180a202cc4238003011e024c97380cf021e01c44fa410f895a1fc400180710021033e049808f108e))))) (q (q (q (ReplayFast.packedGroup 6 0xa4037c98927ad00a611b912f0096080c0e0822b112a1fc43f18d47002307740d6828f06ce00a42388531034209ac8b28ff300222c22014c23704060774897804b045622543f887e30c3e00a41d79359041200441e38c66805308dc0e68215225e0704014822b02da11cc1b7806f011a0ec4afc41cd842a08ac44e88650c3e07ec2d2816d0dfe4d7c063d405011900a6115889d10ca187c38081d5005207ec2d281cd041e08ac44f880707b60d0444e88650b92138444a9455078e4d7c6bb8675011a45c403780c71875083e9af97bf264202320e6c22b112a083ca2a41c1846e44bc10a872d077e00c40e681c1075e068423a820984122d4a23ac61f08e906861d7822b112a1f8c30f87012f5e0f1c0f7855d0341070611588950fc65efc0e0861f08e611d60fd85a5262e169c046447384123202238ce4b1a8e5efc2ae820888df3bcc7c58e3525a23a9a1cdcd0b2dca0b3419c96791d2e5d8c1cd43fb87f6085a232c46519110696a20808c814f069416984ff052219bc05385ed250911ae37088a488cb529c00283cb2012307a223c3bd29ed10de29e8f88885f20940464423a43e2b0c5788aaf2b962bca1ffc6e12c250e561ca8465042d00468d291a704b60042137c26f08d5079e13781e682bf09bc0af42ff84de0bfa1cdc26f07350fce13792f887e309bc73543ed84de2ab21f3c26f23fd0f2613788ee873b09bc1ce43c384de5b3a1dcc26f17e50eae1378d96873309bc30d439384de548a1c5c26f2e350df6137963c86f709bc77b437384de5b1a1b8c26f258d0cee137964a866b09bca04433384de58ba193c26f12f50c5e1378370861709bc86942f184de4c7a16ac26f12e50af61379144852b09bca0d425784de095a142c26f231108961379102843b09bc397420584de1b5a06dcced2b3a041206bc0d70e0205fc06d81d7a012001206dc5572e9608ac44a80db040a0c3c0eb420584de08ac44990bd112a211c0ee961b291208b4a04850f011a458433a8a7c83af0f1c72540db943a036c0eb8ae081b728740438085040a09bc11588950fc61c048d2825b000a1a1407280312c36286c86f80da840b01d4115889b0f7a187c6158351057a0a1491641d7878e2bc204ac229012a05c401c41c18aba07ba0a9c0311a8d036e0178261181603d414a8e96812b025c04a93bd03ca0d2a06bc0db038201540c3818502fe4ef406b815304f5035e12d91610c3e08ac44d87bd00ea035c63886750cf2075c55985f71741035e06b8ab483af023427d85db0b4a021c1158895108e4aa423682611816075c07a41c181b602140c3817f010e070427d92750bb616c4380800501ca081416686591ca626ecb729598840b1c0400280e504c203d20ebc0f32912232a0e0cfc722c1054e2d0838b26b608a206dc70100ea02140c280db000a03940ca838b02a60d2a0cac2030aba08ac44a830f178d036e101855d0456226c3de861f04b61bfc0608e4701af17dc5d140c184de02a428d924681771654046409180e2023e047809117f244bc181409186d2023c048830317f60c0c4bf870105a60d5428d859f1d121964aa18981296d0246897808f842e023c1818a51170e3c3c607408f81220754bde855f2652225436d808f20ce219a048c8df06d25ef401280910abe303c32380db274d02469948895011e0f2c607408f906a42840469175018251da046c26f01ae085c0478c7b017608940ea808d012213ac2788c6518f2327c39b96cf184e0bfc5a881c1174902360478c7b032a31f406b82170c7a08940ea83ff0bda19dc5768ba504d608740eb9759184e0d04046916919ca3bc20ebc08f15da035c10b863d0cee0244135821d2eb2309c1a08d5b011906560478091032a37741fa957f03a9065606b821707fe377206bc08f0176065406b8c7d0c9e568206bc08f18f60654576863f0cee26c434588b92e9608140ea81d718ca10045ae8ddd10da131427784ed11022fbc06b41d78122023c63d8aed0e8e2d442f2863f0cee1b7488385fc832b023c63d89b101222fd40ca82dd05aa1a1c05c82f118fa1a2c316805107ea075c1e88c270fda438464142f1832a024416a80b90d0e0f0405d864f0bda12f46c2825528190b5605d808f18f60b5463c8c6509da02440ca912f03aa10046ee8c7d0c9e2fd42f690510452361434b91b3281a0f447788c2685ab02ec04896f5032b023c5a88bf5174a005c576408f832a023c5e641a399aa4d9a047c195156e0f2c5c186dd0c7e023c1e38b95201242ac598408f832a0f2c5c180bb28ea02ec0ca868b179e023c32782170bda2adc31f835107962e0c101830b17860f1caa98b94811f06543458bcf0d122adc31f8351011e25dc19d419587960c5c05d81950c5656820cac0bb062e51d40ca809109f2089433b82d506820d3c6d9825b16162c5455081a30dce085c58195a10c9e0bc216ac0bb032a0c5c18783a30ffe0f6c10a80b50fd60b5409d837f06c64cfa192c67701d318fc074835128010c5e0ca84f9159506561e5819485e718d410b4195832a3052178c0ed16310aee1a8902a832b02ec1e392591899036e12d82f08177065403880bb182a0f2c63d40bb800a02ec63d9009066902ee00280db04b6024425e81950176096c33b8091078208ac44d874d112a187c15d826b174a2f3c14b83c705a62e5215dcab722ca) (ReplayFast.packedGroup 6 0x3f600880fc85db00445a5429f80222c9a148c01124c50a360088ae484e70044856426f8022375a130c011194d08e60088c22846f0044bd8423380222782115c011185d08a60088c08844f00445b1421980222f02109c0111469083e0088b9c841300445c541fb80222f220f6c011182107360088b20838300446204195802231220b8c01114c9054e0088b38829f004452340d580222bd2068c01115a502560088b1280e3004454240138b360f9a008c09500220da400980d102a619248d48897012a01c436d81cd26a25362068c3c10b4602e425e80d5264609fc031805f01a2592206ac6850bea205c168825501a9035eb77974f0541025638080050e02004cb9280710ca61a140ca8011077e033c0a983a5002a282c3458bf920fe4a14524408f820e053a008c1c106d2004c0a98071002237940478303183a18e489d895f1caa2faa047c07106d2004404780a906060a32008c369006207b4ba586ff02e200441a58095264633940fd808506e2148c24e401182e208ac44d8877112a20d43f1974b0c3e0e14009870102da004435d820903f6035c329848108623a9c2378ef31f16228409281f50efe083c84884a32136615c84f420f901a07040098071009a1024202853707c60f7c3088a8c84130da40e0801300e21c0409d8185234e0dfc1b194b714c2311ca8b94fd03ba0fd427d842a82e35d2c00987010cae082461e8f8902e219040d7420986d200440b680310d0a06249e6808b07361e0a045d3cd21d6022a0fdc16d002206220e0c1fb06d240240e041a78b4e069a0fdc07106062e1a0ebc34d06a22d5a09fc351167901de2f690511b0a2dc44a5839880270da40eb89770d2e0b4c2f68291118e0ef477d868500e2004c04786fb03f601dca21837504de08249c9813f07a609fa104ce4927ae08640b5918312b107ee2f681d705220ef477d80710026023c23b81fb0852260497d41fb83ae12b404685ed00e2004c4bb8689077a0c740fd8d850c564e3c2d382ec83f717b4b77829d0d2e089a0ebc013053d073636d8b4d111507060388ba9078e2e62009c0130daa36aa03bc205118e0a44ac883bd05220b4c1c9401380260da40d980310d0617b419a808d12220cec37e82050a1e08ac44a87e300ee40240e085a30172592409d920b051d070644990bd112a211c3f1807114fa012c1018a8902820a3a0d9c5ed0132037c07782cd21cd01de0098369006217b437e82050d06026419a833b0e0201dca5b81b32b320a641ce8429016e196c0e089c1214e43ec5f6942d027d07060b985b10022084a03bc59b006201dc2f68099017212f411c8f951b7609cc0b686cc836b2b5474e41af89ca085a0d6d3511601069e7a0808c82a701c4578815303430f1c570415382a6065638081d682a701c4567807107962bc209fc685062a04fc18d40d181a24ffc05b827e8037167cb4c801a82a31a1c25c8d4f0965052e34383bd05a60c7446140e5a77a0392068c2d10f6902fe2c3808c812319f48ac4015983a0f2c6434013817e024410b8011002605b430f83850e02001432d93cd05ba0d5400a81b5030a296a05fc0130122140c10b8701017e0d2c002865b19ca0d54a988448817f024489784190026140c10b87010cb61122048c011002605b437f8701000a0d540488189012a054405f80e501a218549eb899b1376155caab852305320e7a068c0110e0200140b680130c3e0d540488189012a06dc09d873900620b74218865302a603441f981e32c59034611588950fc6187c14781950aba235c8d39630817f1c040028ce5277a4b7412689bb066a08a204acbe90695024638080110c3e001417e82dd02da0e140c280d7012a194c0488f8b1d4e3bcc8bb92d31c690256042801102da1bfc30a93d70a460252048c1b70e02004430f800505fa035c0c2816d070a194c7c58ea71de65e3c8bc87a103e21a141cd904e805345e43d081f080271c0400280130b62535a009c701016200c40b6801104c21bfc009806f0e3e4f0c04880bf0052185407a97c502a2052c1678446817f004437f816d18e200c438080b1002601bc38f93c30122098434e89832c361b44465409181220d2a009c729002616749e18091a64633948df818915fa3a5c1b84029835e351a008c701002200a42e985cd000a01be01883f28053535c0144011805205b400886ff243a08f41058556805308540088029046608ec038830312fe2fe43808acf00de30742f68c53000a4434a68406f9a46172c44f4029802200a404880a9250e069a014c01100e20c0c71d4011802201c401483bf2f7900a638082370052168c39c83e6805300a4008807100de1b4c36585ed0bea17ccbde8011012201c401294b72342052c2aa808502fa02fc4e894fb07a60d5c3159477286a52343408aa4817f5e344e6406f802201c4bde806f0e0200944e682d7000a428434282292cf2230a037c701002201c4bde88c7000900a63808011000a01c436a94b72f79004611b912f045e08ac44a81c1002207342ae8029061e5efa014c16d005201bc6a3402986de08ac0b686ff0aaa155c05f850f0b4a5504046401181a200a411b912f0096080c0e0822b112a1fc43f18010805300a411b8203045622540b6953d0cea5d5c2ab40d1805208dc897804b038205b4068808d0a220ec41b79541045500a60b68237045e)) (q (ReplayFast.packedGroup 6 0x167ca4e851f0d065214b9b802d21fe1e54069809901a102c60468355006202c41f0403587ea0034054808d1a365274137400d806a02a428d800d0b3e5274b9b802d093612a407a84f725160a1c20b86711cb21bec12b40f5a93a167c9a380a92772105c07a8031024103d6054859f2772105c046949d07ea4d1cba582390f2a19c416c80d0801b00d40548503011a00340a68218801b346c1fa912f01ea023419a86dd029a0b7c00693fa829b346c1fa93d5027603d404683350dba4d72090c6871e0a0b443ca831b094619c204cc6832e96260404c825918860cfa068c3350242442201ac0350b3e4d1c09d808d066a5d2c0a6829108de0b7c1a180d0829b02a40468170824303f417683d1060503d60468260806b00d404680a90cb500d60548035073e4d1c06cd0a3212e110c4758d8c806b3f2c0468335006a0d541134035a14644bc07a80351f96023419a80a90cfa0cec8469097088636348bb80d9006254a43c140d9a25e428c0549097088636348bb8e2f011a0cd428d800d04e2084c06c8ea102ee4f5c14f40f581ea02a420d40f5a25e02a47e5808d066a5d2c394872d01ea4d2484681550676089c119900f18420b3c11440f5a14602a420e80571b1a039e221909681b306fc0de8f851e6e081cb8740c19c2a3c9c0de8e86815302a4002808dae96146c37b808d27aa4d1c13a82eb269257f4a42839f07ea0364054864f082a116c22f80c127e60d646bf83730aaa059c0b5817d2e1e039c50980ff089a338c56d8d391bb23d5c81f8bcb227d039e3158a7522120d6489f831d1f210366046827501b21952071ca3b079628da06cc08d0a364f5c0b594d327aa4d1c1cf87292eae1022061c4471a75026e1058408811b05640468031029a055428d931b081a1bdcba5809b01ca534c9eb817902d64ebc38f87210716039c95580d90186272c84081c881b317bc01886f70a364aec0f383270a3e403a061c409073e48c204dc40d0dee195423d8082811b0d6428d86f7011a220c453408d82b205340aa851b2636103437b809b2556023432a8177011252241b4855301b20374070841d064e1024218409b8a361bdc3908478811b146c37b854f01c64ebc206851b263619549558159029a055437b974b27ae05ac073809b081203d41dc80c309461c1c1ba808c81cf03cc14a80e681eb146c9eb817502d61c7c98d92ab02b205340aa840d0dee5d2c04d84090bde057c193840f07d2048445e80f480a73e94673844300a5057e218815e81c7146c0bc86f70aa9026e04b809b01c511ee3898721169d103637b851b081a11e64419146881b1bdc28d81550e421c8c955840d08f2563c6ea871d140111e639092ab01521bdc13d83590a365d2c23c91b1114e0dcc22f94352c7d11e605486f704f60d6428d974b0e2205e40c293d706e611ce69b963e851b589c5d040e381c648c20b8c65b1f9503560b881410329029e17080a7051a03544d7822b08de4f42146c0a7051a0f1c239820e84e71f54139446b88022f2a0f6c033006e17d40f6441b8a365cdc9a9436f84120f2c4d74273999242ba0f6c03905b235f433884dd0055073626f8408818b100406240a7800a00960e680b1296e106c1b781a9032600944248685014e11b497381d5079607b2012d12705be0d8c20d95050d0a00942608742839b07341d2873905fd073620d846b039a11e40c9846b08de0cd4897863f0cee09cc025860510d644acadd863288d70b7c0c9847904c2320c34486b908d511e639c83c2817f02fc83444758dbe4eaa239c4f9066911c60fd8a6304c6025209ace1520560b9c7da40bfa0e215b4793408d817e023409a96fc881f10342078502817f0e7c05f446f866a09ac16f829088cb1194568863f1839119631b862d159d0bce179842915a1116626a802a88630ff405d8f9b011a02fc01996fc884f0b7c0a9834f05c211640068427274a0b042188215078e0f2c107820906de0ecc391872d0bb9116616f8153084e10c410a82e1069e176c27084fb087a4d9a218c2df05c2219c3ff8f5302a5109e101814f05be01e40a9429fa03a0a7a03dc43100f502062188080884b10c42134217884a085a1fbc3f7042d10ce219821688af138c10b443b8876085a21cc439042d10fe21f82168887110c10b444b8896085a22ac457042d113e227821688a7114c10b44418882085a228c451042d11262788216886b10d410b444788aa085a21bc459042d10ae2ad82168853192c10b44098ad616da202c56b229502362c6808c8807163c04643fd88f202320d5c1ab01190fae23e808c87c715ec04643b18b5a02321d7c5ab011906a60d4808c874b165c046439f8b2602321cec5230119056e036815a82b31cdc0ac40a58e56029207dc0fb22c5095634282548737017c20143998cee5772066cefb01990e4e1f5843686d31bec30a400380d2000a052c72901490d9e33b975881a7167c0694099813245ea16fc2df135d0b8633b8334834f16940d342df878e0f2c10790090411014e17080531bfe0b7c705405380a640321abc63d042d0d2e1e3817086770ff410b431d94a228941448a8c85c33e846f582e11f55089e10c8271044d0276a88916680370ef418e809b016e128c01c801b025a0272111c3bd044508a611483d1038100460089768866b0044232430380221802006c0110019) (q (ReplayFast.packedGroup 6 0x487a00cc083024e02fc7da803901821a24136825f04ce006404b8685102e05c4000806b009e0cb480a866d010a117c39887db20ae417c3e2812307be043a0b8c0050106049c32780bf006236ba060c0390182001483a8083024e193c05f8fb50d162f64643826302532dd41e38c8318a9030600280390106049c32780bf1f6a4a1481582a7227e0004342807f88ba5bac12983d68073001404181270c9e18ac05f8cdb00721be438a871f0e4601fc5918af10d1642ac55280c12c8901fe00680050cee020c01c86f90e2a1c8c38f8135070a41bc093864f0c5602fc66d9219157a2c7c04987bb278a030403f810b000100e60028083024e193c3158cdb00722b3c0a68ad08073001404193af0e461c7ca0a800d20de049c32780bf1f6a00e409482dd018200040b8845f02ee05ec82b8e871ed214cc0258b11161e16f49ba4171800a417c05f8fb50482020c093864f1ade0e54020804d07ea1d443a9916b0f523f0413b838f07962bca094c0050e461c7c04181270c9e02fc7da8039018231da093c8a7000902fe0028019012e020c991827b017e0f4c2ab87f304fe08341ce8171080902fe00294150dee0064843906904f60b7400c808320be0f4c26483e504fe109411f8249048e089440a9015000216048c783292f9900660028019114d00e61e5921e8033001404191b119b618ac01c8fb500320d6490f902b1ec619dc1a79219166d00660028039010646c400c90152742000402782cd00fe41d4333891505a602fc20196432c7d01fe0029015010646c434582d315e60f1c571404f9f6a0a9c19692132055006616e80391f6a020c7938243003201fc000806b065a117c093905720be013c1ef812880ff001401c808323621a1401880c08033001416082dd0072020c8d88019000201fc38a871f0e46030688e80ce80ff001436786f9223658fa00cc08300723ed4121906f1e4e01ac0d587510f4e01346b7845f024e415c82f804f07be09dc122801914964dd2026c04100fd00e604193bd19ca4c8c13d82dd018200e411f8249048e4054000804d1ade06540d58751010249c40818e15060e40aa0d5c7c10e61013604193bd264633940608039048e00040358249202a08fc13d82dd1e4e117c82b905f07be049c0268129821e1f14161404d9e4e0b740268e8702ee145476c41278252049c76c81771d0d065616e80831e4e35bcaae902b060e385407c803d058647dc03d40c1810641bc793808500c6016c02f8d6f20ae38540608e8701f2330209ad1f10009020e00280830dea1c5438f8723032a4f34045921b000a020c0ca86f50e2a1c7c391808b1f6a4f347fb90fd20de0d645978135085600341c0408b811609ea0cad06f1ade110c82f417589721062041c083000905c601b8981059e54320afcb871bba2e22028c68b00a1054e33c8677180d02a6214867901510516002814502a6303c92c97be82a70f2c0ea4145828a012c0a994750009054e0ea815302b30f2c5c04155885e00120a9c14500960014b73862b0cee07541e590531591053e33b863f216d05160ea814f079605120a7c1d5043e1b7405a829b00f2201c1ed8fc520125f020a2c1d5043e2e0448280b503e6449c403879b078e2cfc1ed8be506820b4c0a2414d8cee4862090d4150009046e6e28d390872338a07ec35708522aea07ac4492891035607c807c81a7561428140d1800a0a8c14a86d1296903361df958f0d0a0b4c3a184c1076d02f61a483b4804f00143278026816f5ef4318963e816336cc10140ab83fe2c7465180a9813e520a050c6e108920282053ca1909f228ea04ed2b915e102661018a2309f22a22038c8d5143100d68c58484803735c482c843920c1001600680048023223c4458871106e0daa002c005006a029c008823705c24edc0554011814e00d437082e10022001400d871b0fd60272008c25b000a029c00d834b006a0b8400d80710022050437088ab10721c6c3f58e572d4a1b040e085390669004601a86e105c21c6c3f58071028222ac41c879b0d0a395ca7e80110d820fd419a8321038e13ec04c40118fd6050400d80a7002202560188bdc80e301c4054801b08e101c604a80a9006a029c03886e105c2006c531871b00f2333440387d5079e076c1ed40a98152065204ac351012900d64d780a7078e00d4107402b88560c8401540ab803608aa054c3c703a900d600d8034813b469406a838280230044147402b86ae312a012c8c3048e394a00dd009004a006c16983bd0c66320ca86866300461d0c3f68255025e342c015811b2f0d00ae3f683bd04aa0d7a011c2d32a1a0dd41bb8c830c6613741de83b70d0a4a2c04e80a90356008c05b840a804702f4011802a81530b4ca868377190618cc26e83bd076e1a14066970f21c20ff46d0409d85a654341bb83bd076e02a4319401b85a61a1494583bd296e1b4c1bb8671076e027400d80a981ba02acb8783eb1301027636983750daa0ef43a187ed04aa0d7c06e839b04fd006e342809d08ee006a04cc0bb07fa12ca046c3f5232100d60069495135e109c2d281fb029e0b840a9871b100e1f541e5820900f20d3c7a981b1075e09440c981bb05de54ea006c08d015210f4058827b011a5d2c01a80b1047200349ea813b066a1b7438d91090fd603f49ec836e801b023411c800d09c202a4ba5851b04de) (ReplayFast.packedGroup 6 0x15fc342806f006212941a240f9800a004402381110c9e4e747398177060a0bd400c92851d46339407c8d0700aa3a4c50083a30c1e2d1207cc01102ee0c1c00380471eae03e403d8005008e0444008864f273a39cc0bb82f51cf20b7404ac1ab0ea10046734809500223a040028047022247e48ef817705ba193c006805d250a09ac7518685207639cc1548d07022e3a4c25f860f1cf2321c1e5810a8023001404a8e81008e0444327928500223a8c0c9c68b1645063602082411a064e241a18276812b00141a08e6902ee011c088864f001a006402e8095054e09ac73983a306b65ef204ac17700222bc477881a0802300140238111001a038c02e81770c9e0064388862b198e00440a68af2802319dc008814d1612063476d8687163e289c04a80b4831b2c2476d814725c105de00280470222193c74e862b001a331c1ac8e81227e09ec7348171243e19dc727834f00222cdc54987bb153a559489192d882e30d4490f4111800a3a8408881771d0247e48ef8019074605c474f87170dee5b9c204839d079239cc15882ab1a0e39a4672932306e10446002800d008e00641d1805d01c604445788343158504461e58acf0cee04420b8c5a51d42011c0b881771d0206340c98e610b7a3a720c9c1771d0200648728187066e341c1588e72831b18fc00296e70c6e32cc8de84690672342a0bbc2af05720ad47398d0715fa39a20b8c17102ee0014b738b1c82ef00142d280190dee3a742de85a71cc20e748764171801a011c33b805d01c604460468462808f0034002801902e23a8474e8e930886341c0bb817f1c860e8473081f521d203dc9e6800707464adc740806d07ea331c0b78e73064649b47348047054e0d1c1738241027a085c08887ab071e09da0b7c05729e205ba0bbce9d1d1e10d474941719d26110474e4165ac0e0012074c1d501d21b849d581330d660bfc7274161800a581c099415f874a01ba071c08300ba07541e580e2829f05145414133828a287a071cac909f2303a041c0050746006202ec00500320e8c027c0590106017402780e30266217c4308863106a21e43a6815f079601fc04b8161029e2e1a0b0c12f170e2e24345839882bf038c03f8b7b02be025c0978ba90c862eaa0afcba9029f001437b832116be14d2099c0050dee020c02c805d009e038c2e185a50b4e031a071c0050032025c21586df00fe04bc07185330a5e390c0998ea10e22053c0af8baa829f01fc1e58b87029e100451b83c316fd057e3778b7b038a2ea41c3868b0d8504ce23283cb24f62eaa097c005004e48ec3278b712dde55e2071c15f07962eac6ee8ba880bb00640be805d00b2020c02780e300fe069400c817f025e0564ad9412f803205fc03f81a50266064c9da8849106e04bcb45815987ea0e52097c533000a10ac00c817f025e0f2c234864f02bd04ce002842b0032025c0bf807f077e07940f483b70e420b5cb7791d3247648a40c6812f0a660f2c0af40e38b4e069403f405d80b2020c00c817d007205fc02e8211041a038c0968f831d3e06e479a405d825a038c04b805d043e0cc42e3405d800a00640be805d1f063a7c0dc8f3506921fca02ecb7b0de2250400c817d025e170c0da8f811d3a217c42e81b91cbe42f479986750e6a04ccafa8689072a01744f4412f800a10ac2348ba90c9e4dd45d5412d800a169c2d286f7021f0e742a74059800a04ec0418019074606140bc8183021e013c04b80591b163bbc36c815916f60e2480396ef203e058409783bb2a1a04b413c8b2b2dd23f241718e2a825f1b54367812f07923f24159904482c30efc0d483b682b33e041e583d9043e411451b83bf03520e941db81eb05ae0be48e540979bd22aba02cc00500320e8c027808308561b7c0878185030605e4234864f00b23ac400c81591ea2025c9b683511eb905661c4816505362e1a02cc005010600641d1804f0856061408784690c9e1c44387862b0dbe05e42dc80591a2e05640b0802100be0a8475d82a91d8d05661e180d71f8e3b1ca41816480b3001404185bd00320e8c027842b0dbe043c2dc862b0e1e1c443278159148a0584010806100b20a840b88401051a12d4236817707ce02ec4e192a882ef1caca994161948a055ca30833306ee178c99e80ff0cee3f3a0acc005010600641d1804f0856193c388870f030a060c0bc81b70786035c0ac817102c20f741c48b87171211ac5bf416183ee040400487510eae09a43d18a1702c105c67fa838902bd056611683f0821f001400c83a300fd04261f890d704f5030682290071b163bbc94a868e8107001400c8083040502feb73800481070e8c002960700721b7c39b807f01062aac05f923b1712473459483bd07e63bf41699439021102fe002960715561b7c05f8b89239a030459440bf800a1bd408796d1170e041433b862b06424422041c00500fe581c01c83cb017e020c37a96d1175218ac190810f243e442a087c0052c0e030677e929e810700145d5960700722abc36f8083000a006439b8165017e581c01c814706b62e841fd8ff5241e448205fc0050032581c01c86df0e6e48ec5d58da70c5605345d4409797562abc1ad8083a39a2caa03fcdb12c2d013e0ac81d4807305145204019800a00e404181270c9e02fc7da804f003241d4942868520560a9c03f8000809f02fc7da83590576)))) (q (q (ReplayFast.packedGroup 6 0x3402740b780121c7c32a80428107001c02cc019030a0e5200ec0190146003400e403d8ade0c84bde401d800e00640c2801d0729009e0ea832107f631a200ec0190012001c0088da700f63e2420c94f11a8a0eac1bc830b187900460088009000e0064040842901b1004600680190012020400381850022363407390a28023038c003801902f2028c03a8009030a00442158d8b0db2114429d883510be170c2d280c680232bbc1e58acc801300640418009010211a2004c011000e0024021862b0202006405181830bb630e42d290bf2e720072004c00d0022001c02c80090106318c00c804301f2362c31580270146060c69885bd013a19dc9ba959d15a1009e58e814d163d0046006800700320614013803d000e002405b801080770ef402f8ce526460c248df841103a60872008cd51074e006401d8d63054e350c02f92dd19ca4c8c9de827b002246fc208823f049235ec0db81cf1ab21d9467940b788d247e402a90e106b2320c013c03d000e002400c80831aa2028c0bc97bd026204dc6c680b7004e2d1209bc05523f243845a28d8f0c1e3602098ccbd007618ac02a814d1689020e0038185003100f60038019030a001c004800d007a0064098805500b60cdcba680832dde025438f872324560d62098c0a326d900161108004807f00fc002412983160012091c2db000904460a4800482170e5c0024109ada20012083d6f50009040eb7880048203450c00240f9a4760012075c95b0009036e9d7800481ab43f400240a38746001204ac71300090206388800480fb1cdc002407b8e1e001203ac70d0009019e37c800480bb1bdc002405b8dea001202ac64f0009010638a8004807b001400c974d1a86358c15a8d8d0c9e05c401e80050c9e4e84189923f2dd100f6002803300b500ee6c68d51055e358a01ac00d02ad00260048074803b2bcc1e58ad08013001400e8007003200241d180050c9e0064388870f02f2060c01d8fdb1d8e3d448ef8359020200f41c5800d006a010403d87510ea609a43af8095000a040400c871100aa5ba40f081e3061a087202ac2dd1bea028c0db81bb1e1a1d0c249403d9fb60d6416e8101026201541838df5001a00f48df807b036e4cba02acfdb06b204048ef8035008201ec3a887530f821d7c02a82dd05f20bec17b8df5043a028c0db81bb1e1a5c3c1f1405585ba3f4c12188728077001432780190e1e019c9b6974d2742367c1b982a31f5a3b44995904b063e0104100807b0ea204dc26684d320820fbc82340359f2e4db47d64009803a001c01a803b000a0aa432780190c5601240728083038a060c026867706ce1acc440886d26f62e2400483c500be33941ae827d13025432004c1c505ba0aa47e48f4700121d443e08731078a3e8c169835c809b29ac5c3404986b209ec7d6403b806a0aa400c801d2c3e18ac29080050c9e00ec643828907462fe201dc0050c561ac4344864f21661a2c0944035800a193c315801d006a00eca4388810d661ac433b819280772af455d86772ba64dea01ac0350f521d4c026403584820104315801d006a09dc16e835903bd00d6315801d0cee1b749b3401d8076003401a805d01c600741b282ad0206010403e87530f521d448b5818d05d20e32021c87d000900d6006803b000e040c156801900ba02043a8916b02f20c8c1a0804300be4b74672932304f6055c11f8035282e0a2c85f953e8087040c1568d051d750076156810300820074681403b801a00141a08007003200ec02a8061009200ccb2683a30306035402e8043049e03ac91d8e532172036a075c005000e00ec02a8061009200ccb2680190746060c06a803701d6010c02e81b701f2035c560819c81f33f2c6a68f8481d700141fa83410c56193c21086e7227e42e4211834f203a2a9a06ac03705720acc7e58f9704a6093c6cf931908410126002800700aa018401d81030682006402482b905663f2c7cb870f0c9e11749d092c105423efc7ce8285070a0e440758ebb024608040b14049800a001c02a803b003201d4327805b00c2040c00c8f97200e3fec020807d0ea209a40bc81831d8e3d440fa91990092048c26489cb20090256091815c80eb01d4234405b87460a8202ac0750729010e0db8f971a9a3d4201dc075072a001c1a08ce5006b017c96e827b2646108412493f702ad0046002870f0e224b741c5824b0212236a003c005008e0034088864f02ee0b74008825b01f23a0401a80431a0e040c13f92fd0076016c7478007006201541568e732742479a02ac07d00ba038c3a9875f111a028c24787e0808700d4b7b8010806b001402a8e9901f23a040088177008e044400c8e9d0e221c3c1128247049239cc73c806b0086341c22f818702163a4c7478e611d3e5b0408381f9099e00d2021c011049239e41238e73006e008402a8e9901f23a040bb82dd008e003415680431d1e108424084a3000e3d5c44691c501a9015607c8e81002205dc16e8047001a11b402a8d0719ca0654010824d048e09247398e7900863a3c94c842080870ab40818043012a01f20cac0470022015468380f91d02040c236817705ba09fc97e803b00b63a3c00397a9111a1d843aa807a80ab004402a827f1d2613240ca918f01f23a040088afd1ce60c8c0bb82dd047e09241628e78832b011c0888e9308be3a3ca958e9c8217) (q (ReplayFast.packedGroup 6 0x36c38f81270e42342400c809f279a19cc132862b0caa181c0168d1906c20a947d9400381b61c8438f8121001a049c02e8037279a34242bb8057000648740b389cb02e900de093862b0242003401a926d286a318c01980db0e3e00f400c84ab14ba000401b902d1f6e385c195813d034e03d201bc035001a049c936943501b61c7c090803d006600642558a5d18c618ac01b8689278a19ec3dd8aa2806f048401a800d024e49b4a1a80330032036c38f803d09364b2c32a403380660164830403581b604840068047079a006401b803524da3514a78841906b2036c391872100d23b2c67d8ebe80d3048400688a32c9a064201bd1f9006d011e023800d23920d04093862b0d162214020928500d2011c345907b00020a241a081270cee01d4b228bf880eb19dc0008289024201741e380751832253c0ee40758d1618ac03a812d288901d645d88bf0e9a201c0e186b080d3011c1a081270c5601a4036caf12c8a4ae2034c68b0cee4f02023c041008e019e57983cb2c8a2b42023c041008e321cb22805387963072023c041250a0d6427c8bab078e320c5cd4045887610d42218019204a22cc6ae404180aa035201ec1fd0a06006201bc11721d64f348e14035806a0a942238d6a806b41642258d70806710ec21f8d70805f2dcc00c402980ba15542ab809b0739007600e8d6d089e415200ec435088635aa008c0890729000e00180a3026a019c0294003801a004408c801d006e00a40018f811ef210d420f8f74800700440068035006600a401e80dd003a04340178002807b004408c8029021a003401b8e2b1c4210d420f8e1a8053037400e8011021a00d40068033005200be01b8021005e260402e817f00821c8c09c80bd04ae0eca019c033004201d40ab4029803a00440068117047e00a402282a508763dcc0b7803c808b0034008801d006e3dec219841f1eed00a60088117021a00cc06e801d023200d401b8021005e26040238075001a055c0148069086603dc046816f008901a67738e231d2a40f403481bf07b2023c2738a6e80530a9421d85c10051011e081872d2e8e0ed2014c1f700660084101804b00ea055c023806d005205bc7464075806e00bc01081d880db012c0fb8047005239fc73883d907122fda014c1f701f60504bb980291c15011e76f8db51c82565c2408ee8808b01147228db71dce01b4769404580d201147ee8e751bee020c7fe404583ee0cbc1c480451c463a549688457033d01162618198807b0a9421d8f731eb63abc7a782b724da0a9c7a24003802204640238045037e07dc0088117023208fc01e84812b2e01d4bb98125000645e41fb87a103e240da03aceef1dca10d4770403d83ee347c7748eef1da210ac1ec81d4806b01d40068011021a045c08c801d006e00cc03d8185083e15bc01e808d085639dc0b28519006a05a2046d08b1d22420c81c8f771c3a01b60368083898606fc047407b81b601d603a800d0022043408b8119006e1c7c391807d010210b400c841f239219cc6bf871b0fd611240f74075824e00440bf804300fa01d490e403593ce34e421d8ada8023004401a865480c31b7c370803880b3111c21d8d6c802300440d7405382da487201ac0530d06014c3958037005e008401a898105b20eca01ac03700421074029871f0e52007407083950a063aa402c8581014a00cc010854b006a062202cc037004210741ca8113023e014c394805b003a0c5c15e8257044a150401e963f062601ec3b8808d07b2487a029c0530532008401b802f13765662029c011072a047c0898053006210b2029c3950226047c030805901be020cb1f97bd1676099c029827b011b278c4d28443086a34fa029d6ef281a014a041c6d5005e00cc01085ef01c2037401b827b01065344b7783b324865d3c391872d0192177c75480d28107185c12c407b9abe40d4221903880c300dc010802f006617bc02d82051302089412b82bd001a53c41ca811f022658fc52e89e3134a2cec2218ce680b300bc01980210bde016c01b80950e3e1c8c02c8317057a081412b82251302037c49c835908e50166149805b012a01f400686d50e46016403083b501aa0074a78921d072a044c0b481790235018606e834880b3007402d802f006600842f78059073a0374019840500b60254391871f005e008416c831103d9016636a80950e461c840f481eb022602bc1f68394805b318c57b81fd1c3640dc7fa813d1f79007608e8115072a004600694f08013112406040078032001c00481850306004403e8c3902ca5bfc1fc839480230164003801900120044021862b00f6023410186e101060fd4030801d0cea02dc1c9802d018e039434382d506c60dfc3f3887121f202ac64040c7965e56a4024408d801a038c0048019000e061402c80a30a5a10ac6c5839524da3f2415982a9208a401ca7891b280b3003402c80070012020c61e8f8880b3003400c80a302ca004402c808d159a012c10193d90fd220e4063968b07ea020a063caef074a08741df83c503b902360068165000e006402c801102f206140468d8b1dde036410e81e103a2031a06cc01902f23bbc0f181d3018f38ac799877d24e10236004801902ca0044021862b001a318c051842b156a2b240ea93d90fce449c3a690b3153e0dec0d640598cea001c06380e3011a0162063c0190146) (ReplayFast.packedGroup 6 0x8402a818708320e52002c00100be001401080810012166c88083e68013000402f8005001a011c0108187042a228c558817d014600a401a805500b6007c215839529e20a74004401f8d0e080c0ee80990bb202ec1fe801e800b003400288a31b0e2ac401483bd00b900a600080211146011c02a8187005200cc01b805500922cbc90f84490f76001c82281410059012602a862b009244fc02bc321221500de5088a1323fa0122019c145146100a60008021008e061c10a91c9006a015433d88670ffe3d4c90f8049006e0162002c001004201540068047030e02040a3823b0066001433d804900520d3c005834d0fc22862024c27b06b2015c02440058002028c0338145239200140324067945a0f2c51740058b36001433a90670602000c1fe40058c5600143f08b2a80cb05845088a9321721f8202fc001004202041bd80010042020411782350786016c34192891289015e0618fae807300e4074814e808f0004010805521e61112010c05b012a1c8c03e8021008e228c6c38ab100ae01763f682d329f225a202cc2030fc2026202bc00100b6025403e80471146060c0c3804100421c84b1f816900fe00746868141268e0512026d63f09f25ef2023c05b012a0084020801d0002060c010805b012a1c8c38f93c302fa08bc390958900b617b43104021801a008200cc0192ae500860008187008e008423440298e060752010c00102fa016c04a807d004203cc01440218002061c02380410037016c233801b00b602545b882850e3e5bbc14e80210be2108424d8670808f010402d809500fa011ca60836d09b2034431140478082016c000809500fa08541ac8187008e013422495a8809b0d64023804f01c61b84ad4842b2146172442f86a510cd011e023804d209210dc6b1404d888e114c6b340479aca411422a904e808b13b45d040418146000201ec03d0796075453480c514e100be017803d879628ea017c3cb00e1000e001802f00020c840518bcb01fa0c3c33b910b1102096c1e58b89020a0f1c018829705a62de2017c0010006028c46f4003879600040518003007a0fec0a086df00fa00bc6038acf0b36001412e83c70cea2d041788bea807b0504288807d232244dc63a8679180e2fac33d81471681000e0a08002806b04cc01c84f9029d00ce00080a3050100be00080a30c560bcc02d8108805b0d3c1a88a92804b1c84548401f89660df40a8401d8e461c7cb778025066e437449c401b8c461a5472e4015869a04fa008c4ed16fd000e19086772321000606d871f0e46000400182fd2dde004401291f9240a12da008c00105fa5bbc090800d06b2004400a802d0856007400d801f2b4e0114813401ba79a006c02c802e803b2bf4141801c805b00041ac82fd2dde00b480b91352cb900b6093800105fa367c83d96ef01b61c7c016868b2cc62d5a016c359205a0bf400cc35107962a5200ac00d02420d6409381d5002a0e047e2902c802b0034090804b00220d64093862b089219ecae281a28023036c17e800100ba01041b9871f2dde049c6cf86d10cd9000e001816b032d000e06e80ef0002049c090800d05460a7402a802129e21f1c0084001800205ac00080f101de000c0208699005a049c06d871f0e42048468491df002a263400c87230aae08b4014975513261704091402d8002049c090802d00aa1f1c0198018805b00b400080ef01b61c8c0b5810b031e082c1038cdf076a58fa016c00101e203bc34c91df286a09ec40b827f00be5eb200ac17324590006b228047000600b4043812708c2006422f8041006a036c39187210e3e0484000804d1a32005433b806509da04b42e088b9007a0d4435182a703ae31ac7dd83150cce12ca01ecfa71eb2099c59b826b030208f476d8bbe802b0484093862b0082118400c805d00e600f400a85c1073a1a9c7ac817b0aa90136093800300820004035800d239200d406d87230e3e01b43158677012e024c026819b15e501361e58a95062a0b4cb1f4047805a000c042812708be1184090805d04f64ef49918ce504fe0dc402b824b04920e740238067009a2c72033c05d26464ef46728371073a09ec12d812708c2117c33b81270c560484058804d803213b42d3804d20ee155c2e0817b1ed9013606d87230e42048420484db076648cc5f1404780ba00b40019323277a33941b8839d04f6049c2308019008200d4000803d0cee019a01ec1270c56048403985a7002a1a6c353902f039a40ca016c003008200d4093862b01b61c8c38f802d278600f4a1a800119ca011c02b8067002b013400a82890d160ffc5fc40678082049c315812100ca04b445c905317560d441e3902f17362424843863280cb049c31581210631011e0018035007a50d4672800101b61c7c391802d2786011c02bd14102da173c4dd404781b61c7c39193c300ae011c99180b927ee10b416684fc80af054c1e5896c808f4c8c0208121001a46fc0c88ab11b0e08f434c811d00ca1a6c00c403d807a19dc036403d80060104033800d2392049c315806d243240742708158805b003400191c9008200d4093862b0242017413d94352172219c44088b7005a1a2ca2286ad0b4a0cac2d3810e805b2af45918093154d000e001802d003500de015913e8037007400d402d806a036c38f93cd000600b452e8723011500b613d800d0242))) (q (ReplayFast.packedGroup 6 0x1a14004802d003e0094011837b18d2181c00a8bf905123204276896d000200641e08011019e087480383a521ea11847ee89a51aa60acc67293d108b218cc6154023801a007c0168011005607545388025070a5abc89386070dc2222cbde802312d900ae00f802d005500ce33c83fb025500b6020801f000218ac00a80250c0e004434583cb07fe5ee40118152804b00440058011004a007c3708041239a2d02015c04117f1009600f8011079646b45aa40098012000200fc01109f20052008c0110029006632a8000802301040088b8707960062008c0010c56009400c802d0cee00440158055003d00ae00c86dd110a0f2c015803f001d007e00c80250dba0f2c020801e80230034012867706b209ec00c802d000218ac36e91b71f5e00442dc83cb007e2e02012c67700320d44000862b0dba221400c86890d1600941e380190002002436e8c8317222e6c07c80a8804b1a2400c8351000200241bd83c7004a320c51c40258cee0004004862b0dba00649b3829b09c2085410f8024803f2ca48e68b888033007c00c802980aa000200ccaaf1756006459587471751007e5d4800d155e10a40ea832100322cac33f8ebd0c0a21b444088750f7e09ec1ac834d1f5e0afc22386b2803300345d48019155e07540008677003e0c8402a8bab08ea27da011cfc3058e052a00fcba90cee000400c8aaf003e01545d58be727d627da00fc0010caa007c56c80231719009661c82028047010453f401f801a000432a85ed000a2ea433b862b0d0a00640ea86ad110221fc4368835217a4ad435b86bd0e6a169400f842b0406010407585db00fe263c01187ec803f003429a81d4803300645d58041003d0066557860700320d44012804116f500961a88bab069a0d040238289165600944ee401f801a00541a88b7b0de20d3459581d50682000402a8047064201fc33b8055000a18ac56c801f0c0a009612d8ef0803f18ac435886d217a220439a86ab0b4a138422485db0405006e0018154802b002c55783cb0029004686d820280170104005801b243e0034561836503aa002c12d8af10cee395c0088a18803700041e5801b001a318c31583d9001e101c567401d89c2448a00dc00100160f2c12d862b00362b4434587c32c7e2a54567800d159218ac0768e89158d006e006800100160f2c564825b00aa2b3c0828677064204ac50a8011819a58fa005c01107962abc00681d500220d940058e570cee2bc2005c00d0022002c16e88fd03aa0004004862b003a006c578840122ca0244028888110ea2bcc3f5805529c2027c0a186ab09320d9c3489114803b2abc33c800b003728641bd8ae88023004400ac04115550046000862b00822f84567400b8dc22a64164951a8003002c000827b00221a141698c83250a088ca864011808201dc000400b808201340198041002a003400580111f8e000413d91c9278a02b400c40118b72002c020804507960042005c041001601fa00cc04100fd002e006800119ca09ec2dc8041077a002c224804f079a2f7c1d694b68017000413d83bd19ca002c00f80631401002e005800104f6052c000827b250a320a005c001264633949de804108ce016c4a583708003002c02080010036006404e8637190d006600580010036006438b804100b6042404e8bf90852005c07c801d16a9006e000800b003200340ea80410c7e0d5c31686772c7e2b0c5798365000a03e40808e5715de286449a959d225604ec01295bd03490006006800b0e2e01041e5802908ca016c084863f06ae58fc07c8723025e00040b38b7108d2006c23383b31b5a5bbc19e841311f100a6020809d0796002c0208429005203e4232402980160f2c00c804108ca01f400584290dc21c5c0208005183200a400ec01d0166021423394fb1a6e104c87a40298082003c1a883592e4e2d047d78f430b821aba00cc041002b025c01b83cb0c7e2e1a005c0bf002a002c00c8041019a013200ac00b00320104066807e801700541ac80290796487c595800b1f6100a600a80290796419a014c6e1002a222c1e59127243e546a00ac04100520d640828fb1227e005433b8db3155500a60068041001e032c00c84bd02a622149e283411de2004402e961323c500460088202803300641018041006a00a404c4035959a13e460c4029801a012c10181412b3a19dc1724019801a018401480350092050402187230e3e010402c800f00ba01e41e3801916822b3c5f596131d12054a00cc21f00f2010433b80b517ba006202ecac309f22fe202cc1410796567433b906712da3a24bdd4049805201641e58041009101660538a70806b003401a4049942a13e452840298052002c1a08041008e0c3c3ff82311de201fa023cabb06a22ea2014c00d00c245540248047196e00a407f921f00f255cc33b8b3480930104146404780823a2403f40378c7e2ea2019c0bf040500a65098cb6801f003cbde802918622dea014c4f92c7d003e3458689005230745fc8b8712ee04140068b41181e19ec3f08a51077e003c3f5958104e500a6344800d006e016c019862b06ae18fc04a82cb005100de3458ad109f22e22019c03315562dec5c0897706a2041465b805500ad00ce33b8c83020a36ca014c68b0d122b442f68128804302ec037401f80c65162000c17f000100260408000800b00340008005008e) (q (ReplayFast.packedGroup 4 0x104528800d005e00f2001c0170006010439e8012800700340098017029e000c2158041003626fa001c00d0022004c00b814f003200540a080050396435400e821f002600440a081cb0cf60f2c004804121aa00145a08c190366166c0018c390bba0ec44e0401d801200340098011029e05041a894631cc63d7c3ff83590fc60104a76803b1d11005e00c8009001a005c2cd80010c56004c0088005002a30e4270801d0cee00e200ec26b000218ac1909548802f00043158011002600541358057001a012c224832480270044005801309f20042009c009000e321c00280110dc20104578801d000218ac02a8017187213840098031227e419c9b34017801a00245fc81d51902005c2158b5506f629c40a0821b0041007600681d518d201045fc836515e200044b68055002e395c0138419013e2d5453881071902140c215908a800f0104303801f0046001c06b97bc800f0024006802d03aa007400f802500460dec6348bf9020e320430380150512006427680110056001c29980430c561b847fa845f1aa200d47cb82b322a900d600683a8805700246348c810c0e2fe400c84ed12da010c31590f51b5a116c15182890c0e47a434597391fc23fe480183d506a6056a00ec009004a008c1bd802d000225b4315802b01d600740b2402b804a) (ReplayFast.packedGroup 3 0x2080130022001c0008015005213e402940018012007c00c8015000a000c00880130dc202a40058013002a00443708041079600043158b41001e476a005c013027628140208c5c8013007c00a800b0006004400986e101520974006801d020e0024651842b08921b62006cb6100420f1c5a4400b8006004400986e10002002c315801f0046003405480a10036007400b4023803e000c2ce80250cf6008c00b402580021674009801100160d4431586e102210026004815e8047002417f400d801a012a010c00907850076004837a8037003464e4017801a2da2001c01f001a053c0018011002e01040199476802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38774 : (runProg 6 (evenMask 217) (s38774,get4 s38774 0) p38774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h56 h63 h64 h76 h84 h90 h96 h99 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7616 u99 99),(R u1 Z3 1)⟩,⟨(R u31 (R u7 Z722 7) 31),Z4666,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1729,Z5447,Z1729,Z1729⟩,⟨Z2584,Z6976,Z2584,Z2584⟩⟩,⟨⟨(R Z166 u12 12),Z3827,(R Z7798 u99 99),(R Z166 u12 12)⟩,⟨(R (R Z915 u90 90) u114 114),Z5014,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1924,(R (R Z5632 u96 96) u114 114),Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z7123,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4139 u84 84) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1110,(R Z5138 u84 84),Z1110,Z1110⟩,⟨Z2074,Z6737,Z2074,Z2074⟩,⟨Z3071,(R Z7300 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z583 76),Z4350,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1312 u28 28),(R Z5317 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,(R Z6864 u99 99),Z2334,Z2334⟩,⟨Z3425,(R Z7479 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3663,(R Z7682 u108 108),(R u65 Z22 65)⟩,⟨Z778,(R Z4913 u84 84),Z778,Z778⟩,⟨(R Z1763 u114 114),(R Z5509 u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2661,(R Z7017 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z267,Z3866,(R Z7843 u108 108),Z267⟩,⟨(R Z967 u84 84),(R Z5065 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R Z5726 u114 114),Z1955,Z1955⟩,⟨(R u56 Z2885 56),Z7165,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z386,Z4199,Z386,Z386⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z6775 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7349 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z628,Z4416,Z628,Z628⟩,⟨(R Z1393 u95 95),(R (R Z5341 u90 90) u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2393 126),Z6890,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,(R Z7505 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7718,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4942 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,Z5540,Z1826,Z1826⟩,⟨Z2680,(R Z7046 u99 99),Z2680,Z2680⟩⟩,⟨⟨Z297,(R Z3903 u84 84),Z297,Z297⟩,⟨Z1023,(R Z5088 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6029,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7216,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R (R Z4264 u90 90) u96 96),Z459,Z459⟩,⟨Z1182,(R Z5216 u114 114),Z1182,Z1182⟩,⟨(R Z2183 u108 108),(R Z6799 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3321,Z7398,Z3321,Z3321⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4450 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5371 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6921,Z2472,Z2472⟩,⟨Z3517,(R (R Z7548 u99 99) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u65 Z70 65)⟩,⟨Z873,(R Z4973 u114 114),Z873,Z873⟩,⟨Z1863,(R Z5596 u96 96),Z1863,Z1863⟩,⟨(R u117 Z2755 117),Z7077,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R (R Z5109 u84 84) u114 114),Z1079,Z1079⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7267,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4307 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5262 u114 114),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2259,(R Z6832 u99 99),Z2259,Z2259⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩,⟨⟨Z695,Z4548,Z695,Z695⟩,⟨(R u1 Z1666 1),Z5419,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u108 108),Z6940,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3563,Z7587,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7627 u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z4687 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,Z5462,Z1738,Z1738⟩,⟨Z2619,(R Z6982 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z7804 u108 108),(R Z190 u84 84)⟩,⟨Z926,(R Z5036 u114 114),Z926,Z926⟩,⟨Z1931,(R (R Z5641 u96 96) u114 114),Z1931,Z1931⟩,⟨Z2825,(R (R Z7133 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4162 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1115,(R Z5143 u84 84),Z1115,Z1115⟩,⟨(R Z2080 u120 120),(R Z6744 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7316 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4370 u96 96),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u31 Z1358 31),(R Z5322 u90 90),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2344 u125 125),Z6872,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,(R Z7483 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7691 u28 28),(R u65 Z26 65)⟩,⟨Z782,(R Z4919 u84 84),Z782,Z782⟩,⟨Z1788,(R Z5514 u96 96),Z1788,Z1788⟩,⟨(R Z2665 u99 99),Z7026,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z272,Z3875,Z7847,Z272⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1962,(R Z5762 u114 114),Z1962,Z1962⟩,⟨(R u56 Z2897 56),Z7172,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4214,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R Z5193 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,(R Z4428 u96 96),Z635,Z635⟩,⟨(R u31 Z1461 31),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2423 u43 43),Z6895,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,Z7514,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7725,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4952,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R u56 Z2684 56),Z7055,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4050 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1049 u53 53),(R Z5092 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),Z6269,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7223 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4271 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u56 Z1191 56),(R Z5229 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2188 u108 108),Z6807,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3327,(R Z7407 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z679,(R Z4464 u96 96),Z679,Z679⟩,⟨(R u31 Z1558 31),(R Z5380 u90 90),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6926,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3524,(R Z7557 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3764,(R Z7754 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,(R Z4980 u96 96),Z878,Z878⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5602 u96 96) u114 114),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u117 Z2764 117),Z7090,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1089,(R (R Z5116 u84 84) u96 96),Z1089,Z1089⟩,⟨Z2041,Z6719,Z2041,Z2041⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7275 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4318 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1244 57),(R Z5271 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2268 u12 12),Z6838,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3382,(R Z7448 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z701,Z4563,Z701,Z701⟩,⟨(R u65 Z1692 65),Z5424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),(R Z6949 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z7641,(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R Z4904 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,Z5471,Z1749,Z1749⟩,⟨Z2634,Z6990,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R Z7813 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,Z5049,Z942,Z942⟩,⟨(R Z1945 u46 46),(R Z5666 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7148 u108 108),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4168 u84 84) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,(R Z5152 u84 84),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3115,(R Z7333 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4379,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1375,(R Z5329 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R Z6878 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z7490,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7695 u28 28),(R u65 Z30 65)⟩,⟨Z788,Z4927,Z788,Z788⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨Z2670,Z7030,Z2670,Z2670⟩⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z980,(R (R Z5076 u84 84) u90 90),Z980,Z980⟩,⟨Z1968,(R Z5826 u114 114),Z1968,Z1968⟩,⟨(R (R u56 Z2903 56) u64 64),Z7197,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4229 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,Z6788,Z2140,Z2140⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7384 u108 108),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z649,(R Z4437 u96 96),Z649,Z649⟩,⟨Z1490,(R Z5353 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2434 107),Z6899,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R Z7729 u108 108),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z4960 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z5566 u114 114),Z1834,Z1834⟩,⟨(R (R Z2713 u114 114) u120 120),Z7063,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4062,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1056 117),(R Z5097 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),(R Z6409 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7243,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4286 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u56 Z1200 56),(R Z5239 u96 96),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6813,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3351,Z7418,Z3351,Z3351⟩⟩,⟨⟨Z684,Z4506,Z684,Z684⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5395 u90 90),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2489,Z6930,Z2489,Z2489⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R Z7760 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R (R Z4985 u96 96) u114 114),Z882,Z882⟩,⟨(R Z1894 u53 53),(R Z5610 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7100 u99 99),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4123 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5121 u84 84) u96 96) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2047 56),Z6725,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7287 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u107 Z535 107),Z4326,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1276 121),(R Z5292 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6844 u28 28) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,(R Z7452 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z705,Z4583,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5432 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6964 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7596 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7649 u28 28),(R u1 Z18 1)⟩,⟨Z762,(R (R Z4908 u84 84) u96 96),Z762,Z762⟩,⟨(R Z1759 u114 114),(R Z5488 u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2648,(R Z6999 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R (R Z7827 u99 99) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z5060 u84 84) u96 96),Z958,Z958⟩,⟨(R Z1950 u46 46),Z5691,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7158,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4183 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1126,(R Z5167 u84 84),Z1126,Z1126⟩,⟨(R u57 Z2102 57),(R Z6760 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3123 u108 108),Z7340,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z609,(R Z4399 u114 114),Z609,Z609⟩,⟨(R Z1389 u95 95),(R (R Z5334 u90 90) u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2386 126),Z6886,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z7497 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7708 u108 108),(R u65 Z34 65)⟩,⟨Z799,(R Z4938 u90 90),Z799,Z799⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨Z2675,Z7035,Z2675,Z2675⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z989,(R (R Z5081 u84 84) u90 90),Z989,Z989⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u57 Z2940 57),(R Z7208 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R Z4254 u90 90),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5206 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z6794,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7391,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z653,(R Z4443 u96 96),Z653,Z653⟩,⟨(R Z1498 u125 125),(R Z5361 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,Z6917,Z2454,Z2454⟩,⟨Z3509,(R Z7529 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z7744 u28 28) u108 108),(R u65 Z66 65)⟩,⟨Z859,Z4968,Z859,Z859⟩,⟨Z1838,Z5579,Z1838,Z1838⟩,⟨(R (R Z2717 u84 84) u120 120),Z7071,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1067 117),(R Z5104 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2013 71),(R Z6518 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,(R Z7252 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z493,(R Z4294 u90 90),Z493,Z493⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5245 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6824,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3357,(R Z7434 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z689,Z4527,Z689,Z689⟩,⟨(R u31 Z1614 31),(R (R Z5403 u90 90) u114 114),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2501 u108 108),Z6935,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3546,(R Z7581 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3787,(R (R Z7764 u28 28) u108 108),(R Z162 u12 12)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4996 u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R Z5625 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7113,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4134 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5128 u84 84),Z1105,Z1105⟩,⟨Z2061,Z6732,Z2061,Z2061⟩,⟨(R u121 Z3048 121),Z7294,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4343,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1282 u90 90),(R Z5313 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2325,Z6857,Z2325,Z2325⟩,⟨Z3415,(R Z7469 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,(R (R Z5437 u96 96) u114 114),Z1718,Z1718⟩,⟨Z2576,Z6968,Z2576,Z2576⟩,⟨Z3596,Z7611,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z7617 u99 99),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4667,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R Z5448 u114 114),Z1734,Z1734⟩,⟨Z2585,(R Z6978 u108 108),Z2585,Z2585⟩⟩,⟨⟨(R u76 Z178 76),Z3828,(R (R Z7799 u99 99) u108 108),(R u76 Z178 76)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5015 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1925,(R Z5633 u96 96),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7124 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4142 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,(R Z5140 u84 84),Z1112,Z1112⟩,⟨(R Z2077 u120 120),Z6740,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3092 u64 64),Z7302,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4362,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5319 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,(R (R Z6865 u99 99) u108 108),Z2336,Z2336⟩,⟨Z3427,Z7480,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7683 u108 108),(R u65 Z23 65)⟩,⟨(R Z779 u12 12),(R Z4914 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1764 u114 114),(R Z5510 u96 96),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2662 u99 99),(R (R Z7018 u99 99) u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z268,Z3868,(R Z7844 u108 108),Z268⟩,⟨(R Z968 u84 84),(R Z5066 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,(R Z5732 u114 114),Z1957,Z1957⟩,⟨(R u56 Z2888 56),Z7166,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z387,(R Z4202 u96 96),Z387,Z387⟩,⟨(R u7 Z1135 7),(R (R Z5178 u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6777,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),Z7350,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,(R Z4421 u96 96),Z629,Z629⟩,⟨(R u76 Z1430 76),(R (R Z5342 u90 90) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2394 126),(R Z6891 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,Z7507,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R Z7719 u108 108),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4944 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z5543,Z1827,Z1827⟩,⟨Z2681,Z7048,Z2681,Z2681⟩⟩,⟨⟨Z298,(R Z3923 u96 96),Z298,Z298⟩,⟨Z1044,(R (R Z5089 u84 84) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7217 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z460,(R Z4266 u90 90),Z460,Z460⟩,⟨Z1183,Z5220,Z1183,Z1183⟩,⟨(R Z2185 u108 108),Z6801,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,Z7400,Z3322,Z3322⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4451 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5374 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6922 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3519,(R Z7550 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R (R Z7751 u28 28) u99 99),(R u65 Z71 65)⟩,⟨Z875,Z4974,Z875,Z875⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5598 u96 96),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u117 Z2757 117),(R Z7078 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4082,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5110 u84 84),Z1082,Z1082⟩,⟨Z2031,Z6715,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7268 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4314,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R (R Z2264 u12 12) u43 43),Z6834,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3376,Z7443,Z3376,Z3376⟩⟩,⟨⟨Z696,Z4558,Z696,Z696⟩,⟨(R u1 Z1669 1),Z5420,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2507,Z6941,Z2507,Z2507⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7633 u28 28),(R u1 Z9 1)⟩,⟨(R u71 Z740 71),(R Z4688 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1739,Z5465,Z1739,Z1739⟩,⟨Z2620,(R Z6985 u99 99),Z2620,Z2620⟩⟩,⟨⟨Z194,Z3833,(R Z7808 u108 108),Z194⟩,⟨Z938,Z5040,Z938,Z938⟩,⟨Z1934,(R Z5645 u96 96),Z1934,Z1934⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7135 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4163 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1116,(R Z5149 u84 84),Z1116,Z1116⟩,⟨(R Z2081 u120 120),Z6745,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3102,(R Z7322 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4371 u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u31 Z1360 31),(R Z5325 u90 90),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R Z2345 u125 125),(R Z6874 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,(R Z7484 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨(R Z783 u12 12),(R Z4921 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1789 u43 43),(R (R Z5515 u96 96) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,(R Z7027 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z285,Z3876,(R Z7851 u108 108),Z285⟩,⟨Z974,(R (R Z5073 u84 84) u90 90),Z974,Z974⟩,⟨Z1963,(R Z5768 u114 114),Z1963,Z1963⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7184 u108 108),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4215,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5195 u90 90) u96 96),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2128 121),(R Z6783 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R Z7360 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z641,(R Z4430 u96 96),Z641,Z641⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5347 u90 90) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6896,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3491,(R Z7515 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,Z7726,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R Z4953 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z5559,Z1831,Z1831⟩,⟨(R u56 Z2685 56),(R Z7058 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4051 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R Z5094 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6273,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7234 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4274 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨(R u107 Z2228 107),(R Z6808 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,Z7412,Z3328,Z3328⟩⟩,⟨⟨Z680,(R Z4490 u114 114),Z680,Z680⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5390 u90 90),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2482,Z6927,Z2482,Z2482⟩,⟨Z3527,Z7559,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z879,(R Z4981 u96 96),Z879,Z879⟩,⟨(R Z1870 u108 108),(R Z5603 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7091 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4113,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1098 u30 30),(R (R Z5117 u84 84) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2042 56),Z6720,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3020 57),(R Z7276 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4319 u96 96),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u57 Z1245 57),Z5272,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z6840 u28 28),Z2295,Z2295⟩,⟨Z3384,(R (R Z7449 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z702,(R Z4567 u114 114),Z702,Z702⟩,⟨(R u65 Z1694 65),(R Z5425 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R Z6952 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,(R (R Z7593 u28 28) u108 108),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R Z7646 u28 28),(R u1 Z15 1)⟩,⟨(R Z754 u95 95),(R (R Z4905 u84 84) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨Z2635,(R Z6995 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R (R Z7823 u99 99) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R Z5057 u84 84) u90 90),Z943,Z943⟩,⟨(R Z1946 u46 46),Z5670,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 Z2842 63),(R Z7153 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4170 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1123,(R Z5155 u84 84),Z1123,Z1123⟩,⟨(R u57 Z2091 57),Z6756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3118 u108 108),Z7337,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨Z1376,(R Z5330 u90 90),Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R Z6879 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,(R Z7491 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7696 u28 28),(R u65 Z31 65)⟩,⟨(R u76 Z791 76),(R Z4931 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1819,Z5524,Z1819,Z1819⟩,⟨(R u56 Z2671 56),(R Z7031 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z982,(R (R Z5077 u84 84) u90 90),Z982,Z982⟩,⟨Z1971,(R Z5838 u114 114),Z1971,Z1971⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7198 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4231 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5201 u90 90),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2151,(R Z6789 u108 108),Z2151,Z2151⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7388 u108 108),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z650,(R Z4439 u96 96),Z650,Z650⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5355 u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u107 Z2438 107),Z6900,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z7523 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,Z7730,(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1835,Z5570,Z1835,Z1835⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7064 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4063,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1058 117),(R Z5100 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7244 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4287 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u56 Z1201 56),(R Z5240 u96 96),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6814 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3352,(R Z7419 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z685,Z4507,Z685,Z685⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5397 u90 90) u114 114),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2490,Z6931,Z2490,Z2490⟩,⟨Z3533,Z7573,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R Z7761 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R Z4986 u96 96),Z884,Z884⟩,⟨Z1899,(R (R Z5611 u96 96) u114 114),Z1899,Z1899⟩,⟨(R (R u117 Z2771 117) u125 125),Z7102,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4127 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1102 u30 30),(R (R Z5122 u84 84) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,Z6726,Z2052,Z2052⟩,⟨(R u57 Z3033 57),(R Z7288 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4330,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6846 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,(R Z7461 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4623,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1706 u99 99),(R Z5433 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6965,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z7605 u99 99),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7650 u28 28),(R u65 Z19 65)⟩,⟨Z768,(R Z4909 u84 84),Z768,Z768⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨Z2652,Z7011,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R (R Z7828 u99 99) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R Z5061 u84 84),Z961,Z961⟩,⟨Z1951,(R Z5696 u114 114),Z1951,Z1951⟩,⟨(R u56 Z2881 56),(R Z7159 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4184 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1127,(R Z5170 u84 84),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6762,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7343 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z620,(R Z4400 u114 114),Z620,Z620⟩,⟨(R Z1390 u95 95),(R Z5335 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z7499,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R Z7713 u99 99),Z35⟩,⟨(R u76 Z802 76),(R (R Z4939 u90 90) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1823,Z5532,Z1823,Z1823⟩,⟨(R u56 Z2677 56),Z7037,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z294,Z3884,Z294,Z294⟩,⟨(R Z992 u28 28),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1975,(R Z6002 u99 99),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z7210,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4255 u90 90),Z440,Z440⟩,⟨(R u71 Z1167 71),Z5208,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u46 46),Z6795,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3317,(R Z7393 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z654,(R (R Z4446 u96 96) u114 114),Z654,Z654⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5366 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2459,Z6918,Z2459,Z2459⟩,⟨Z3510,(R Z7530 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7746 u28 28),(R u65 Z67 65)⟩,⟨Z864,Z4969,Z864,Z864⟩,⟨Z1856,(R Z5588 u96 96),Z1856,Z1856⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7072 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4068,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R Z5105 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R Z6549 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4295 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5248,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2253,(R Z6825 u108 108),Z2253,Z2253⟩,⟨Z3359,(R Z7437 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4531 u114 114),Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5406 u90 90) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),(R Z6936 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3547,Z7583,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3789,(R (R Z7765 u28 28) u108 108),(R Z163 u12 12)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5000,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1911 117),(R (R Z5626 u96 96) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7114 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4135 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1106,(R (R Z5132 u84 84) u114 114),Z1106,Z1106⟩,⟨Z2067,Z6733,Z2067,Z2067⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7296,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4346 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1296,(R (R Z5314 u90 90) u96 96),Z1296,Z1296⟩,⟨Z2328,Z6858,Z2328,Z2328⟩,⟨Z3420,(R (R Z7470 u99 99) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z716 7),(R Z4650 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5438 u96 96),Z1723,Z1723⟩,⟨Z2579,(R Z6972 u28 28),Z2579,Z2579⟩,⟨Z3611,(R Z7613 u99 99),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7618,(R u1 Z5 1)⟩,⟨(R u31 (R u7 Z725 7) 31),(R Z4675 u114 114),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨Z2586,Z6979,Z2586,Z2586⟩⟩,⟨⟨(R u76 Z182 76),Z3829,(R Z7800 u99 99),(R u76 Z182 76)⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨Z1927,(R Z5636 u96 96),Z1927,Z1927⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7126,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4144 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1113,(R Z5141 u84 84),Z1113,Z1113⟩,⟨Z2078,(R Z6741 u99 99),Z2078,Z2078⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7303 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4363,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,(R Z5320 u90 90),Z1341,Z1341⟩,⟨Z2339,(R Z6867 u99 99),Z2339,Z2339⟩,⟨Z3428,Z7481,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3674,(R Z7689 u28 28),(R u65 Z24 65)⟩,⟨(R Z780 u12 12),(R (R Z4915 u84 84) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1771,(R Z5511 u96 96),Z1771,Z1771⟩,⟨(R Z2663 u99 99),(R Z7019 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z269,Z3873,(R Z7845 u108 108),Z269⟩,⟨Z969,(R (R Z5067 u84 84) u114 114),Z969,Z969⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨(R u56 Z2891 56),(R Z7167 u108 108),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4203 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5181 u84 84) u114 114),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6779,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7356 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,(R Z4422 u96 96),Z631,Z631⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5344 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨Z3475,(R Z7508 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7723 u108 108),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R (R Z4946 u90 90) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,Z5544,Z1828,Z1828⟩,⟨Z2682,(R Z7049 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z302 7),Z3927,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),(R Z5090 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),Z6053,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z7220 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4267 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1187,(R Z5222 u96 96),Z1187,Z1187⟩,⟨(R Z2186 u108 108),(R Z6802 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,(R Z7404 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4462 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u31 Z1554 31),(R Z5375 u90 90),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6924,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3521,(R Z7551 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7752 u28 28) u99 99),Z88⟩,⟨Z876,Z4977,Z876,Z876⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5600 u96 96),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u117 Z2758 117),Z7082,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4095,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1083,(R Z5113 u84 84),Z1083,Z1083⟩,⟨(R u56 Z2036 56),Z6716,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7273 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4315,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1239 57),Z5269,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6835 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3378,(R (R Z7446 u28 28) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z699,Z4559,Z699,Z699⟩,⟨(R u1 Z1672 1),Z5421,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z6942 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R (R Z7590 u28 28) u99 99),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7636 u99 99),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z5466,Z1740,Z1740⟩,⟨Z2623,(R Z6988 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,Z7810,(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R Z5042 u114 114),Z940,Z940⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u56 Z2831 56),(R Z7145 u99 99),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4166 u84 84) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,(R Z5150 u84 84),Z1118,Z1118⟩,⟨(R Z2082 u120 120),Z6746,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3104,Z7327,Z3104,Z3104⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4372 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1365 u28 28),(R (R Z5327 u90 90) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),Z6876,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3445,(R Z7485 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R (R Z7693 u28 28) u108 108),(R u65 Z28 65)⟩,⟨(R Z784 u12 12),Z4922,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1790 u43 43),(R Z5516 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2667 56),Z7028,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z287,Z3877,Z287,Z287⟩,⟨Z976,(R (R Z5074 u84 84) u90 90),Z976,Z976⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,⟨(R (R u56 Z2900 56) u64 64),Z7191,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5196 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6785,Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7372,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z646,(R Z4431 u96 96),Z646,Z646⟩,⟨Z1479,(R (R Z5350 u90 90) u96 96),Z1479,Z1479⟩,⟨Z2431,(R Z6897 u108 108),Z2431,Z2431⟩,⟨Z3498,Z7517,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7727 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4958,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R Z5560 u114 114),Z1832,Z1832⟩,⟨Z2686,Z7060,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),Z4055,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1053 117),(R Z5095 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),(R Z6333 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7240,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4275 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u56 Z1195 56),(R Z5235 u96 96),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2234 107),Z6810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3335,(R Z7413 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z681,Z4494,Z681,Z681⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5391 u90 90) u114 114),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2484,(R Z6928 u108 108),Z2484,Z2484⟩,⟨Z3528,Z7560,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R Z7757 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,(R Z4983 u96 96),Z880,Z880⟩,⟨Z1871,(R Z5606 u96 96),Z1871,Z1871⟩,⟨(R (R u117 Z2767 117) u125 125),Z7096,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4115,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1099,(R (R Z5119 u84 84) u96 96),Z1099,Z1099⟩,⟨(R u56 Z2044 56),Z6723,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3022 57),(R Z7279 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4320 u96 96),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R (R Z6841 u28 28) u99 99),Z2310,Z2310⟩,⟨Z3385,(R Z7450 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z703,Z4571,Z703,Z703⟩,⟨(R u65 Z1695 65),Z5426,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6955 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R Z7594 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R Z7647 u28 28),(R u1 Z16 1)⟩,⟨Z758,(R Z4906 u84 84),Z758,Z758⟩,⟨Z1753,(R Z5482 u114 114),Z1753,Z1753⟩,⟨Z2643,(R Z6996 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7824 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R Z5058 u84 84),Z954,Z954⟩,⟨(R Z1948 u46 46),(R Z5681 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2863 117),(R (R Z7154 u99 99) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4171 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1124,(R Z5165 u84 84),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R Z6757 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u108 108),Z7338,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z603,Z4382,Z603,Z603⟩,⟨Z1381,(R Z5332 u90 90),Z1381,Z1381⟩,⟨(R u126 Z2382 126),Z6884,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,(R Z7494 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7705 u99 99),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),Z4935,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1820,Z5525,Z1820,Z1820⟩,⟨(R u56 Z2672 56),(R Z7032 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z983,(R (R Z5078 u84 84) u90 90),Z983,Z983⟩,⟨Z1972,(R Z5841 u114 114),Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z7204,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4235,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),Z6791,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7389,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z651,(R Z4440 u96 96),Z651,Z651⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5356 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u107 Z2440 107),(R Z6910 u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R Z7526 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R (R Z7741 u28 28) u99 99),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z4966 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z5572 u114 114),Z1836,Z1836⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7068,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4065,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1062 117),(R (R Z5102 u84 84) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),(R Z6493 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7246,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4290 u90 90) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1203,(R (R Z5241 u96 96) u114 114),Z1203,Z1203⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6816,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3353,(R Z7424 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z686,Z4515,Z686,Z686⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5398 u90 90),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2495,Z6932,Z2495,Z2495⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3783,(R Z7762 u28 28),Z141⟩,⟨Z885,(R Z4989 u96 96),Z885,Z885⟩,⟨(R u117 Z1900 117),(R Z5612 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2772,(R Z7103 u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z333 71),(R Z4130 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z5125 u84 84) u96 96),Z1103,Z1103⟩,⟨Z2057,(R Z6727 u108 108),Z2057,Z2057⟩,⟨(R u121 Z3046 121),(R Z7289 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4339,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1279 121),(R Z5298 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6847 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3412,Z7463,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),(R Z4627 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5435 u96 96),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6966,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7607,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7674 u108 108),(R u65 Z20 65)⟩,⟨Z773,(R Z4910 u84 84),Z773,Z773⟩,⟨(R Z1761 u114 114),(R Z5494 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2657,(R Z7012 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3863,(R Z7833 u108 108),Z247⟩,⟨(R Z964 u84 84),(R Z5062 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1953,(R Z5711 u114 114),Z1953,Z1953⟩,⟨(R u56 Z2882 56),(R Z7163 u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4191 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1128,(R (R Z5172 u84 84) u114 114),Z1128,Z1128⟩,⟨(R u121 Z2115 121),Z6764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R Z7346 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,Z4403,Z621,Z621⟩,⟨Z1391,(R Z5338 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,Z7501,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R (R Z7714 u99 99) u108 108),(R u1 Z36 1)⟩,⟨(R Z808 u96 96),(R Z4940 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1824,Z5535,Z1824,Z1824⟩,⟨(R u56 Z2678 56),Z7038,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z295,Z3885,Z295,Z295⟩,⟨(R Z995 u28 28),(R (R Z5083 u84 84) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1976,Z6009,Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R Z7211 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z446,(R Z4259 u90 90),Z446,Z446⟩,⟨(R u71 Z1171 71),(R Z5209 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6796 u28 28),Z2171,Z2171⟩,⟨Z3318,(R Z7394 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z657,(R (R Z4447 u96 96) u114 114),Z657,Z657⟩,⟨(R u126 Z1535 126),(R (R Z5367 u90 90) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,Z6919,Z2461,Z2461⟩,⟨Z3512,Z7541,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨Z866,Z4971,Z866,Z866⟩,⟨Z1857,(R Z5590 u96 96),Z1857,Z1857⟩,⟨(R u117 Z2746 117),Z7074,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4071 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5107 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R Z6562 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4305 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5252 u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2254,(R Z6829 u28 28),Z2254,Z2254⟩,⟨Z3372,Z7439,Z3372,Z3372⟩⟩,⟨⟨Z692,Z4535,Z692,Z692⟩,⟨Z1659,(R Z5410 u90 90),Z1659,Z1659⟩,⟨(R Z2503 u108 108),Z6938,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3548,(R Z7584 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7766 u28 28),Z164⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5006 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1914 117),(R Z5627 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2789 62),Z7120,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4137 u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1107,(R Z5133 u84 84),Z1107,Z1107⟩,⟨Z2069,Z6734,Z2069,Z2069⟩,⟨(R u121 Z3059 121),(R Z7297 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4347 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5315 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,(R Z6859 u108 108),Z2330,Z2330⟩,⟨Z3422,(R Z7472 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4651 u114 114),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1724,(R Z5441 u96 96),Z1724,Z1724⟩,⟨Z2581,Z6974,Z2581,Z2581⟩,⟨Z3613,(R (R Z7614 u99 99) u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7623 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4685 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1736,(R Z5458 u114 114),Z1736,Z1736⟩,⟨Z2613,Z6981,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z185 76),Z3830,(R Z7801 u99 99),(R u76 Z185 76)⟩,⟨Z921,(R Z5030 u114 114),Z921,Z921⟩,⟨Z1928,(R (R Z5638 u96 96) u114 114),Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z7132 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4151 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R (R Z5142 u84 84) u114 114),Z1114,Z1114⟩,⟨(R Z2079 u120 120),Z6743,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7314,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4369 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1353 31),(R (R Z5321 u90 90) u114 114),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2342 u125 125),(R Z6870 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z7482,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R (R Z7690 u28 28) u99 99),(R u65 Z25 65)⟩,⟨(R Z781 u12 12),(R Z4916 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1787 u43 43),(R Z5513 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2664 u99 99),(R Z7023 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z270,Z3874,Z7846,Z270⟩,⟨Z971,(R Z5068 u84 84),Z971,Z971⟩,⟨Z1961,(R Z5741 u114 114),Z1961,Z1961⟩,⟨(R u56 Z2894 56),(R Z7168 u108 108),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4211,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5185 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6780,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3206 126),(R Z7357 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,(R Z4427 u96 96),Z632,Z632⟩,⟨Z1447,(R (R Z5345 u90 90) u96 96),Z1447,Z1447⟩,⟨(R u63 Z2404 63),(R Z6894 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,(R Z7512 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7724,(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z4950 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z5545 u114 114),Z1829,Z1829⟩,⟨(R u56 Z2683 56),Z7054,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4049 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1047 u53 53),(R Z5091 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1987 7),Z6149,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z7222,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4270 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u56 Z1189 56),Z5225,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2187,Z6804,Z2187,Z2187⟩,⟨Z3326,Z7406,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4463 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5376 u90 90) u114 114),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6925 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3522,(R Z7553 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,(R Z4979 u96 96),Z877,Z877⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5601 u96 96),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u117 Z2761 117),Z7084,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4099 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R (R Z5115 u84 84) u96 96),Z1088,Z1088⟩,⟨(R u56 Z2038 56),Z6717,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3018,(R (R Z7274 u99 99) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4316,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u57 Z1242 57),Z5270,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6837,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3380,(R Z7447 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z700,Z4562,Z700,Z700⟩,⟨(R u1 Z1675 1),Z5423,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2515 57),Z6945,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3635,(R Z7639 u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4703,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5467 u114 114),Z1743,Z1743⟩,⟨Z2632,Z6989,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,(R Z7812 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R Z5045 u114 114),Z941,Z941⟩,⟨Z1943,Z5665,Z1943,Z1943⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7147,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4167 u84 84) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1119,(R (R Z5151 u84 84) u114 114),Z1119,Z1119⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨Z3106,(R Z7328 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4376,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1369,(R Z5328 u90 90),Z1369,Z1369⟩,⟨(R Z2347 u125 125),Z6877,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,Z7488,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7694 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),(R Z4924 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1791 u43 43),(R Z5519 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,Z7029,Z2668,Z2668⟩⟩,⟨⟨Z288,Z3878,Z288,Z288⟩,⟨Z977,(R (R (R Z5075 u84 84) u90 90) u96 96),Z977,Z977⟩,⟨Z1966,(R Z5817 u114 114),Z1966,Z1966⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7195 u99 99),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4227,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5198 u90 90),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2138,(R Z6786 u99 99),Z2138,Z2138⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7383,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z647,(R Z4432 u96 96),Z647,Z647⟩,⟨Z1481,(R Z5352 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2432 107),Z6898,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,(R Z7518 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7728 u108 108),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4959,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,Z5564,Z1833,Z1833⟩,⟨Z2700,(R Z7061 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z310 7),(R Z4059 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1054,(R (R Z5096 u84 84) u114 114),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z6362 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z7241 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,(R Z4283 u90 90),Z473,Z473⟩,⟨(R u56 Z1197 56),(R Z5237 u96 96),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6811 u99 99),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3341,(R Z7416 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z683,Z4495,Z683,Z683⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5392 u90 90),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2488,Z6929,Z2488,Z2488⟩,⟨Z3530,(R Z7561 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z881,(R Z4984 u96 96),Z881,Z881⟩,⟨Z1893,(R Z5609 u96 96),Z1893,Z1893⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7097 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4122 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1100 u30 30),(R (R Z5120 u84 84) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2046 56),(R Z6724 u99 99),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7283 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨(R u121 Z1274 121),(R Z5286 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6843 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R Z7451 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z704,Z4582,Z704,Z704⟩,⟨(R u65 Z1703 65),Z5429,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7595 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R (R Z7648 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z761,(R Z4907 u84 84),Z761,Z761⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨Z2646,(R (R Z6997 u28 28) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R Z7825 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z956,(R Z5059 u84 84),Z956,Z956⟩,⟨(R Z1949 u46 46),(R Z5687 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2864 117),(R Z7155 u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4182 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1125,(R (R Z5166 u84 84) u114 114),Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z6759,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3121 u108 108),(R Z7339 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z606,Z4391,Z606,Z606⟩,⟨(R Z1388 u95 95),(R Z5333 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2384 126),Z6885,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7707,(R u65 Z33 65)⟩,⟨(R u76 Z797 76),(R Z4937 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1821,(R Z5526 u114 114),Z1821,Z1821⟩,⟨(R u56 Z2673 56),(R Z7033 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z986,(R (R Z5080 u84 84) u90 90),Z986,Z986⟩,⟨Z1973,(R Z5855 u114 114),Z1973,Z1973⟩,⟨(R u57 Z2939 57),(R Z7205 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4247,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5203 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z6793,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3302 126),Z7390,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,(R Z4441 u96 96),Z652,Z652⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5357 u90 90) u114 114),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2451 u127 127),(R Z6913 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3506,(R (R Z7527 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R Z7743 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4967,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1837,(R Z5575 u114 114),Z1837,Z1837⟩,⟨(R (R Z2716 u84 84) u114 114),Z7069,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z317 7),Z4066,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1064 117),(R Z5103 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2012 71),Z6513,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7247,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4291 u90 90) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5242 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6818,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3355,(R Z7430 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z687,Z4523,Z687,Z687⟩,⟨(R u31 Z1574 31),(R Z5401 u90 90),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2500,Z6933,Z2500,Z2500⟩,⟨Z3545,Z7580,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,Z3784,(R (R Z7763 u28 28) u108 108),Z160⟩,⟨Z887,Z4992,Z887,Z887⟩,⟨(R u117 Z1903 117),(R Z5615 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7105,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z334,Z334⟩,⟨Z1104,(R Z5127 u84 84),Z1104,Z1104⟩,⟨Z2058,Z6731,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7293,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4342,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1280 121),(R Z5301 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,(R Z6856 u99 99),Z2323,Z2323⟩,⟨Z3413,(R Z7464 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4631,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1713,(R Z5436 u96 96),Z1713,Z1713⟩,⟨Z2573,(R Z6967 u108 108),Z2573,Z2573⟩,⟨Z3595,(R Z7608 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7678 u108 108),(R u65 Z21 65)⟩,⟨Z774,(R Z4911 u84 84),Z774,Z774⟩,⟨(R Z1762 u114 114),(R Z5497 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2660 u99 99),(R Z7016 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z264,Z3864,(R Z7838 u108 108),Z264⟩,⟨(R Z966 u84 84),(R Z5063 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,Z5725,Z1954,Z1954⟩,⟨(R u56 Z2884 56),Z7164,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4195,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R Z5173 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z6772 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),Z7348,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z626,Z4415,Z626,Z626⟩,⟨(R Z1392 u95 95),(R (R Z5340 u90 90) u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2391 126),Z6889,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R Z7502 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3727,(R Z7715 u99 99),(R u1 Z37 1)⟩,⟨Z811,(R Z4941 u90 90),Z811,Z811⟩,⟨Z1825,(R Z5536 u114 114),Z1825,Z1825⟩,⟨(R u56 Z2679 56),Z7042,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨(R Z996 u28 28),(R (R Z5086 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1977,(R Z6014 u108 108),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7213,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,(R (R Z4263 u90 90) u96 96),Z450,Z450⟩,⟨(R u71 Z1174 71),Z5212,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,Z6798,Z2180,Z2180⟩,⟨Z3319,Z7396,Z3319,Z3319⟩⟩,⟨⟨Z663,(R (R Z4448 u96 96) u114 114),Z663,Z663⟩,⟨(R u126 Z1536 126),(R Z5368 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2463,Z6920,Z2463,Z2463⟩,⟨Z3515,(R Z7547 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R Z7749 u28 28) u99 99),(R u65 Z69 65)⟩,⟨Z868,Z4972,Z868,Z868⟩,⟨Z1860,(R (R Z5592 u96 96) u114 114),Z1860,Z1860⟩,⟨(R u117 Z2748 117),(R Z7075 u99 99),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4072 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z5108 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6614 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7265 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4306 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5256,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2256,Z6831,Z2256,Z2256⟩,⟨Z3373,(R Z7440 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z693,Z4547,Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z5418 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u108 108),(R Z6939 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3826,(R Z7768 u28 28),(R Z165 u12 12)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5010,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1919,(R Z5630 u96 96),Z1919,Z1919⟩,⟨(R u62 Z2790 62),(R Z7121 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4138 u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5136 u84 84),Z1108,Z1108⟩,⟨Z2071,Z6735,Z2071,Z2071⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7299,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4348 u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5316 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z6861,Z2332,Z2332⟩,⟨Z3424,(R Z7475 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z5444,Z1726,Z1726⟩,⟨Z2582,(R Z6975 u99 99),Z2582,Z2582⟩,⟨Z3615,(R Z7615 u99 99),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38774 ok38774)
