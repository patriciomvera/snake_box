import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (node (lf 1333088032240467976) (lf 1117009264277127252) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 6272640667264605274138) (lf 5436465227) (lf 5436465227)) (lf 3162391)) (node (node (lf 900799099506311300) (lf 119858310889516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 87970057748488) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 828759099599880230) (lf 52232909840411) (lf 52232909840411)) (lf 3244363)) (node (node (lf 14161191059) (lf 119860189937736) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 792710503452557324) (lf 69823350956087) (lf 69823350956087)) (lf 125909249589412) (lf 3187075)) (node (node (lf 14966579355) (lf 8412670162993851039802) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 738671708655091732) (lf 125908377247941) (lf 125908377247941)) (lf 2023651) (lf 16644104312))) (node (node (node (lf 1597573) (lf 8265096191712208519192) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 126452293779558) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 891806195445710890) (lf 44535523156041) (lf 44535523156041)) (lf 3195173)) (node (node (lf 112711552868493) (lf 918828889097732140) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 828755799051681800) (lf 12550824083) (lf 12550824083)) (node (lf 1794261) (lf 91265371340838) (lf 1794261) (lf 1794261)) (lf 3342681)) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144299327646) (lf 87970326118412) (lf 864796144299327646) (lf 864796144299327646)) (lf 135805189808295) (lf 83571943604235)) (node (node (lf 2617548835) (lf 954868682575216704) (lf 2617548835) (lf 2617548835)) (node (lf 13893181639) (lf 7305793440084505690132) (lf 13893181639) (lf 13893181639)) (lf 7986798647) (lf 1035930178205564986))) (node (node (node (lf 2483134469) (lf 14227767336) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 7231754255613330292744) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728659) (lf 6272640672762163413028) (lf 1728659) (lf 1728659)) (lf 3522861)) (node (node (lf 1433745) (lf 109963377180726) (lf 1433745) (lf 1433745)) (node (lf 1107989974287311026) (lf 855758701897170952) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101321435) (lf 104465953325118) (lf 15101321435) (lf 15101321435)) (lf 3424613)) (node (node (lf 87971199090824) (lf 15033417824) (lf 87971199090824) (lf 87971199090824)) (node (lf 869299194036617376) (lf 101164465651724) (lf 869299194036617376) (lf 869299194036617376)) (lf 61030076604459) (lf 123154362794024)) (node (node (lf 55528357437477) (lf 954873080621727816) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852041) (lf 765702099425329174) (lf 48933703852041) (lf 48933703852041)) (lf 1007725) (lf 1008922873824018516))) (node (node (node (lf 188423) (lf 1117004865827602472) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 87970057207816) (lf 16040468655) (lf 16040468655)) (node (lf 16510599366) (lf 891813892295540772) (lf 16510599366) (lf 16510599366)) (lf 3408193)) (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 720657313635139596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181459491) (lf 104459510874174) (lf 7181459491) (lf 7181459491)) (lf 3309935)) (node (node (lf 1812111373) (lf 8265042165009354391606) (lf 1812111373) (lf 1812111373)) (node (lf 42336097181763) (lf 792721505279934484) (lf 42336097181763) (lf 42336097181763)) (lf 13503584176538449985582) (lf 12214951990)) (node (node (lf 56628540153895) (lf 8412724216084984234060) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982089117834) (lf 108857020432406) (lf 981897982089117834) (lf 981897982089117834)) (lf 3211529) (lf 125351439925259)))) (node (node (node (node (lf 548869) (lf 126454038577176) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1026943867457142880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7010528444612839030810) (lf 5302214727) (lf 5302214727)) (lf 3326231)) (node (node (lf 106507) (lf 11543593004) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 7231862342004387381256) (lf 12953460909) (lf 12953460909)) (node (lf 12765696388194831515674) (lf 882806693175001126) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178833)) (node (node (lf 1220629) (lf 13422641224) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 6051225687487578062860) (lf 69823216705591) (lf 69823216705591)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 123708011454623) (lf 1116994970625966138) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 7231871355800711905300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1859763) (lf 1032203))) (node (node (node (lf 1204363) (lf 9150593950447406153752) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 87970326421516) (lf 59926672416805) (lf 59926672416805)) (node (lf 101553310987325458780586000) (lf 96767761383472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260711)) (node (node (lf 918828891648401546) (lf 954857687458938924) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544503578662) (lf 828759097586614280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745101) (lf 101166478983210) (lf 1745101) (lf 1745101)) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 136353669906516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 7231862344203410636812) (lf 1581121) (lf 1581121)) (lf 15504023753) (lf 954846692946640920)) (node (node (lf 11208532131) (lf 9150611986836148224064) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 891794095449096212) (lf 15503843527) (lf 15503843527)) (lf 16577781943) (lf 954868683179196480))) (node (node (node (lf 10000343173) (lf 15435874344) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 666607513118081032) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 6494019616045590200356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309873)) (node (node (lf 1695883) (lf 123157516910646) (lf 1695883) (lf 1695883)) (node (lf 106115288719513) (lf 882780299661443080) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008928926708908190) (lf 909834889216999492) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359079)) (node (node (lf 828750302635262088) (lf 15301853284) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5033746499) (lf 693635708220522516) (lf 5033746499) (lf 5033746499)) (lf 109412288176132714901618730) (lf 9060565032)) (node (node (lf 10773348923200854310916) (lf 1008916276150272072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512009) (lf 909817289648668694) (lf 13490512009) (lf 13490512009)) (lf 14093884496544902529086) (lf 1117009264881107028))) (node (node (node (lf 1368199) (lf 1117012562409111592) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 101164196741128) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 7305766427282834440228) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 10805715085) (lf 109964048269376) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 6493920523659648335884) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 107758045757508) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 19059081228) (lf 8265096208204882935862) (lf 19059081228) (lf 19059081228)) (node (lf 55531042054213) (lf 891800697082265620) (lf 55531042054213) (lf 55531042054213)) (lf 131407076245678) (lf 14630469643)) (node (node (lf 88859811120685952352403462) (lf 1026932873683042380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 738678310154043418) (lf 42336231399437) (lf 42336231399437)) (lf 3326217) (lf 1117019160754192486)))) (node (node (node (node (lf 286739) (lf 9150404799263056248856) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1035951068054077536) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 101165405241370) (lf 7449731143) (lf 7449731143)) (lf 3244315)) (node (node (lf 1155211) (lf 7822320301741961707564) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8191093033839028895752) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 101166210547750) (lf 14698569883) (lf 14698569883)) (lf 3391829)) (node (node (lf 117108257235091) (lf 119860458373196) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691405487) (lf 738678309214519308) (lf 106115691405487) (lf 106115691405487)) (lf 16577847527) (lf 3539325)) (node (node (lf 123708011454609) (lf 8486421113790339317824) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 6494019607249497178132) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 958565) (lf 981884783653765174))) (node (node (node (lf 1597587) (lf 918828887084204072) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 93469226737706) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 12349341776) (lf 1728595) (lf 1728595)) (lf 3457321)) (node (node (lf 253963) (lf 1008900882987483180) (lf 253963) (lf 253963)) (node (lf 101717107957927) (lf 792708307113869320) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 855780692129726512) (lf 69825498701915) (lf 69825498701915)) (lf 3342687)) (node (node (lf 48929945346057) (lf 126458467762266) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 828755799320117260) (lf 21475369008) (lf 21475369008)) (lf 2040037) (lf 100059182333963)) (node (node (lf 11476983971) (lf 1116998269160849472) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 87971265200150) (lf 48933166964805) (lf 48933166964805)) (lf 206716307161204) (lf 1008918476045942860))) (node (node (node (lf 11074117765) (lf 954863182198259752) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 6493920521460625080328) (lf 4228243499) (lf 4228243499)) (node (lf 14295802005) (lf 765702102512386084) (lf 14295802005) (lf 14295802005)) (lf 3391803)) (node (node (lf 1433759) (lf 136351656640566) (lf 1433759) (lf 1433759)) (node (lf 105565532897432) (lf 909801896888844296) (lf 105565532897432) (lf 105565532897432)) (node (lf 193520556818520) (lf 108863999901766) (lf 193520556818520) (lf 193520556818520)) (lf 3359083)) (node (node (lf 85232590957989897410068490) (lf 16643981418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 792714901499068436) (lf 15235326147) (lf 15235326147)) (lf 7315693645) (lf 11543863340)) (node (node (lf 125355869642914) (lf 1117002666804592712) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 101166478606358) (lf 58829979623499) (lf 58829979623499)) (lf 3195139) (lf 119856096428122))) (node (node (node (lf 79790579942186610048679940) (lf 136347495776296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189365801) (lf 720660611901636616) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 891802892078989348) (lf 66526963769417) (lf 66526963769417)) (lf 3211591)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (node (lf 102816283967642) (lf 7305577262904345001996) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604257418382426180) (lf 8191264204709729747014) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3252619)) (node (node (lf 6375596059) (lf 9150593966940080570422) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 6272631656766815633428) (lf 117111478853827) (lf 117111478853827)) (lf 974947) (lf 15301927012)) (node (node (lf 1035923583015338118) (lf 1008922871877861460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124496039062568972) (lf 855771900465889306) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3293453) (lf 837753097467265048)))) (node (node (node (node (lf 1106053) (lf 900803495471939608) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 1035953267077333092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 90170691616804) (lf 16040714443) (lf 16040714443)) (lf 3440925)) (node (node (lf 1155085) (lf 7822338316140471222316) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 7305658325498614562824) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 882796791798988838) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 954846693886673028) (lf 13691076684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911309487) (lf 101165808320524) (lf 105015911309487) (lf 105015911309487)) (lf 16577781927) (lf 3441023)) (node (node (lf 1008911880453079184) (lf 8412670166292385923136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 882806691967041556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 100064887291958))) (node (node (node (lf 872488965) (lf 12482723880) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 720652915320127496) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 107762877595716) (lf 14295916739) (lf 14295916739)) (lf 3260715)) (node (node (lf 81605370723245044590002182) (lf 1035922480751755308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841255) (lf 909828288926007304) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451359) (lf 891809489148756016) (lf 69825364451359) (lf 69825364451359)) (lf 3490145)) (node (node (lf 101715631349909) (lf 125359358771296) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288670369) (lf 792710505600253964) (lf 106115288670369) (lf 106115288670369)) (lf 136354878750920) (lf 112159514787880)) (node (node (lf 15235113123) (lf 918844283602698312) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 999883785980035094) (lf 48933166964745) (lf 48933166964745)) (lf 1040507) (lf 1117004865827602439))) (node (node (node (lf 13221798021) (lf 1116994970222805032) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 7305577260705321746440) (lf 7449600047) (lf 7449600047)) (node (lf 135254830104774) (lf 7305703376888051138596) (lf 135254830104774) (lf 135254830104774)) (lf 3244351)) (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 999873890375893000) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101313184) (lf 122058139484248) (lf 15101313184) (lf 15101313184)) (lf 3506539)) (node (node (lf 981871590588432522) (lf 8486367065097252634678) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 6125012668180596998164) (lf 14161633475) (lf 14161633475)) (lf 69826438324327) (lf 1116987274916986924)) (node (node (lf 125355869642884) (lf 9150539935839179931724) (lf 125355869642884) (lf 125355869642884)) (node (lf 8043708269824413548682) (lf 999903577189629974) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3318163) (lf 123154631311456))) (node (node (node (lf 110511187370117) (lf 105564659515436) (lf 110511187370117) (lf 110511187370117)) (node (lf 91880723694654925561987088) (lf 747685508200841224) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691792317210304249880) (lf 999889283538616356) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3342663)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244527) (lf 8191020978444014092300) (lf 35738356244527) (lf 35738356244527)) (lf 13134604257418382180388) (lf 3449251)) (node (node (lf 10805829787) (lf 1116992771602710582) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 7231862348601457147924) (lf 125908377182403) (lf 125908377182403)) (lf 811091) (lf 868359)) (node (node (lf 26940786663461) (lf 1026937271729553492) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 87971265708058) (lf 13758980237) (lf 13758980237)) (lf 3244303) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 90117) (lf 119856968712216) (lf 90117) (lf 90117)) (node (lf 1333091880732491784) (lf 9150612001129799385178) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465223) (lf 828753601236353050) (lf 5436465223) (lf 5436465223)) (lf 3227927)) (node (node (lf 900803497552822404) (lf 123156845821996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702701) (lf 6272631650169745866760) (lf 11879702701) (lf 11879702701)) (node (lf 12765696389844703002698) (lf 7305703377987562766374) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342667)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956079) (lf 882782497342144524) (lf 69823350956079) (lf 69823350956079)) (lf 1892455) (lf 3219847)) (node (node (lf 14966841503) (lf 981886980462428218) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 8191093040436098662420) (lf 125907840311429) (lf 125907840311429)) (lf 2023635) (lf 16643981323))) (node (node (node (lf 1204359) (lf 954846691000483864) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 136347898544234) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 882802294725836848) (lf 53331750412361) (lf 53331750412361)) (lf 3227941)) (node (node (lf 112711552835717) (lf 9150503889449974857772) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598262853778) (lf 7231889363602151653384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794253) (lf 828759099868315690) (lf 1794253) (lf 1794253)) (lf 3359067)) (node (node (lf 10256524826167014998022) (lf 125358553464916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864796144299262110) (lf 87970326183948) (lf 864796144299262110) (lf 864796144299262110)) (lf 9076870067985174806694) (lf 9060024331)) (node (node (lf 2885984291) (lf 8486511185782886891584) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 7453367392674450538516) (lf 15503794375) (lf 15503794375)) (lf 2040055) (lf 102263910383674))) (node (node (node (lf 4630618117) (lf 14630469672) (lf 4630618117) (lf 4630618117)) (node (lf 96768634421388) (lf 7305541231908302716936) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 828753601907441700) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 1695889) (lf 112162400469046) (lf 1695889) (lf 1695889)) (node (lf 1107986675685277862) (lf 7305793433487435923464) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101321423) (lf 104465953390654) (lf 15101321423) (lf 15101321423)) (lf 3457381)) (node (node (lf 101165808427156) (lf 126459138850916) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115221553312) (lf 891789697402585100) (lf 106115221553312) (lf 106115221553312)) (lf 109412288176133265261609034) (lf 123154631229480)) (node (node (lf 55528088969221) (lf 981894677043822664) (lf 55528088969221) (lf 55528088969221)) (node (lf 12101460473106039078920) (lf 792723697592205334) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 208915397509228) (lf 1026937269984591883))) (node (node (node (lf 319495) (lf 116555346772008) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 738665108095549448) (lf 11745452199) (lf 11745452199)) (node (lf 135254830104774) (lf 101166076264484) (lf 135254830104774) (lf 135254830104774)) (lf 3440961)) (node (node (lf 5435957257) (lf 12483117114) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 6051198665889813790732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 891820483728162884) (lf 15504023779) (lf 15504023779)) (lf 3342703)) (node (node (lf 19059130388) (lf 9150485880549023481910) (lf 19059130388) (lf 19059130388)) (node (lf 46734143692867) (lf 101165808386068) (lf 46734143692867) (lf 46734143692867)) (lf 13503584176538181550126) (lf 12483387450)) (node (node (lf 56628540203047) (lf 1008918473831350348) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 108857557303318) (lf 1679437) (lf 1679437)) (lf 3227913) (lf 1117018061242564708)))) (node (node (node (node (lf 155659) (lf 10201415704) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 9150612004428334268512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 828759098794573850) (lf 6375989323) (lf 6375989323)) (lf 3424537)) (node (node (lf 221195) (lf 136350985551916) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 7305649318299359805448) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825607806998102042) (lf 891813892429758502) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211601)) (node (node (lf 5704425491) (lf 136352864600136) (lf 5704425491) (lf 5704425491)) (node (lf 96111964126363120197550110) (lf 6272586616372495335436) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13208400238163494748198) (lf 3441021)) (node (node (lf 106113677861009) (lf 7822320312737077985344) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412634141899923931268) (lf 7305658332095684329492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1728691) (lf 837769595577647158))) (node (node (node (lf 1335435) (lf 1116976278928293912) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 747674511809495052) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396576851988690042896) (lf 104465953980478) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3309863)) (node (node (lf 918828891447050372) (lf 981879283881033772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 7231916385199915925512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159933780172) (lf 909828291610361904) (lf 123159933780172) (lf 123159933780172)) (lf 3244383)) (node (node (lf 1253401) (lf 14228111444) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 738667310608580620) (lf 175926223028272) (lf 175926223028272)) (lf 2040039) (lf 1116976279532273688)) (node (node (lf 11476967587) (lf 1026926276613275712) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 891794095985967124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023607) (lf 109960491778120))) (node (node (node (lf 11074084997) (lf 868392) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 720657313366704136) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 7010528450110397169700) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3359031)) (node (node (lf 1302663) (lf 125356540198966) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 8191237149027105013768) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 107764488208452) (lf 1843297) (lf 1843297)) (lf 3408231)) (node (node (lf 1269787) (lf 15435907174) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 87970862514196) (lf 13356277955) (lf 13356277955)) (lf 7315742821) (lf 9329000488)) (node (node (lf 125905692565667) (lf 9150611991234194735176) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 101166210138134) (lf 13490495625) (lf 13490495625)) (lf 14093884496544902398014) (lf 116557293273172))) (node (node (node (lf 1630343) (lf 119855223881768) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 855758700152012808) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 882795692287361060) (lf 66526426865737) (lf 66526426865737)) (lf 3178821)) (node (node (lf 11879456909) (lf 112163071557696) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454634) (lf 828743704692031500) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 999906875724660804) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 1302559) (lf 8486457137089800208438) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 87970862989332) (lf 46734143692805) (lf 46734143692805)) (lf 1958065) (lf 15033171975)) (node (node (lf 127005875298467) (lf 1035940072937799756) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 747685509408800794) (lf 44535388872717) (lf 44535388872717)) (lf 3178765) (lf 136348770959466)))) (node (node (node (node (lf 548883) (lf 9150449835259330035736) (lf 548883) (lf 548883)) (node (lf 6862972516324592599178) (lf 1117015860944126048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 8191210137324945391642) (lf 7449862223) (lf 7449862223)) (lf 3326235)) (node (node (lf 1269899) (lf 900814490588217388) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 6272640657369000624136) (lf 3959873587) (lf 3959873587)) (node (lf 14698504347) (lf 999900283486847014) (lf 14698504347) (lf 14698504347)) (lf 3424597)) (node (node (lf 117108257235077) (lf 123158993305676) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 747685508469276684) (lf 106115691405471) (lf 106115691405471)) (lf 16040911047) (lf 3359103)) (node (node (lf 864779649745617040) (lf 9150503900445091135552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 7010528441314304147476) (lf 1630279) (lf 1630279)) (lf 958549) (lf 1008906381418037302))) (node (node (node (lf 1597603) (lf 1026915279751708712) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786243596) (lf 12349341813) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 12349341784) (lf 6107603027) (lf 6107603027)) (lf 3162411)) (node (node (lf 385035) (lf 1026915280154820652) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 855785093397463048) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034719) (lf 882802289357127728) (lf 53332690034719) (lf 53332690034719)) (lf 3375457)) (node (node (lf 48929945329673) (lf 14630600794) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 7010528436916257636364) (lf 106115691389105) (lf 106115691389105)) (lf 1876169) (lf 100064886702120)) (node (node (lf 12013854883) (lf 7822338331533634011208) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 765696601867108374) (lf 40136939708425) (lf 40136939708425)) (lf 1693419988264583256) (lf 1026932871938015243))) (node (node (node (lf 13221601413) (lf 1116992771199516712) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 828743704423596040) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 8781415881189735350308) (lf 117112082825364) (lf 117112082825364)) (lf 3473723)) (node (node (lf 1695903) (lf 12214845494) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 74772696924168) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556818512) (lf 111063023091786) (lf 193520556818512) (lf 193520556818512)) (lf 3391851)) (node (node (lf 102815008776339) (lf 1032298) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 101165002047508) (lf 13624729795) (lf 13624729795)) (lf 7315693613) (lf 837764098019508268)) (node (node (lf 1026915284114751620) (lf 109959619362888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 96762929217558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227907) (lf 1117012563684425818))) (node (node (node (lf 79791760533807327459983364) (lf 136347898544168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622121) (lf 6272586614173472079880) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287234073) (lf 8191246171619522560036) (lf 53332287234073) (lf 53332287234073)) (lf 3227975)) (node (node (lf 792721505079361672) (lf 125357211287616) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 855786745484361882) (lf 7453151215494289850380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13134604257418382426148) (lf 108857557385286) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375481)) (node (node (lf 4228112407) (lf 9150611981338590085174) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 6493992585651732906004) (lf 125907571876035) (lf 125907571876035)) (lf 974931) (lf 15301959780)) (node (node (lf 1035927981061849222) (lf 9150593983432754987092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531337228) (lf 882793498230161434) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3326221) (lf 1116976278524985368)))) (node (node (node (node (lf 1138821) (lf 9150485864056349065240) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 1117018059967381604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 765703206855852070) (lf 14966972615) (lf 14966972615)) (lf 3473693)) (node (node (lf 3020038157) (lf 8043699245025388494892) (lf 3020038157) (lf 3020038157)) (node (lf 12282388643) (lf 747672310303211528) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 882796792335859750) (lf 120410684874907) (lf 120410684874907)) (lf 3178841)) (node (node (lf 116558232961156) (lf 136353133035596) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911309471) (lf 855771899526365196) (lf 105015911309471) (lf 105015911309471)) (lf 15503777959) (lf 3473791)) (node (node (lf 8265006124671624741008) (lf 8486457142587358347328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106405347334) (lf 101165002522644) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8121147447) (lf 918836587893719098))) (node (node (node (lf 1409359877) (lf 12885426216) (lf 1409359877) (lf 1409359877)) (node (lf 96768634470564) (lf 6051162634893771505672) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916691) (lf 107762877661252) (lf 14295916691) (lf 14295916691)) (lf 3309867)) (node (node (lf 1187979) (lf 1116987273641803820) (lf 1187979) (lf 1187979)) (node (lf 135802505322663) (lf 101164197216264) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 96762929479728) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3514795)) (node (node (lf 101715094446217) (lf 126458870415456) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624272048) (lf 792710506137124876) (lf 106115624272048) (lf 106115624272048)) (lf 61030211084363) (lf 116557561364520)) (node (node (lf 8338730055520019054755) (lf 8265096218100487585864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 12349341718) (lf 48933703852101) (lf 48933703852101)) (lf 1007723) (lf 1117004866834595916))) (node (node (node (lf 7231862348606289805445) (lf 1116998268757737512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 7453151213295266594824) (lf 11879702699) (lf 11879702699)) (node (lf 14899888326) (lf 792723700276658212) (lf 14899888326) (lf 14899888326)) (lf 3277119)) (node (node (lf 1140957193) (lf 119859250413626) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1071931485487562760) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 130854232637528) (lf 6913040483) (lf 6913040483)) (lf 3539307)) (node (node (lf 981886983952621706) (lf 9150449851752004452406) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15235375299) (lf 738678309751390228) (lf 15235375299) (lf 15235375299)) (lf 69826438324303) (lf 94567329153068)) (node (node (lf 1368103) (lf 954875279644983372) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 909834881834975254) (lf 927853687049044106) (lf 927853687049044106)) (lf 3350935) (lf 1117015861950873696))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215841098488869093392) (lf 765699906710355976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987383320) (lf 6494019617145101828134) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3490121)) (node (node (lf 5570224147) (lf 12885934144) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956091) (lf 8781316788803793485836) (lf 69823350956091) (lf 69823350956091)) (lf 15369789637) (lf 3473785)) (node (node (lf 12819112095) (lf 8486367067296275890234) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342661) (lf 7305649324896429572116) (lf 112713432342661) (lf 112713432342661)) (lf 811059) (lf 1106026)) (node (node (lf 22542605918217) (lf 1035944470984310868) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931085) (lf 6272631660065350516762) (lf 13758931085) (lf 13758931085)) (lf 3260687) (lf 100065759117336))))) (node (node (node (node (node (lf 155653) (lf 123155503644696) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 9150621008329054142554) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 6494019610548032061466) (lf 6376005711) (lf 6376005711)) (lf 3277079)) (node (node (lf 900803498022609030) (lf 125355869110316) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953460911) (lf 6493992579054663139336) (lf 12953460911) (lf 12953460911)) (node (lf 12765696389844703002650) (lf 792724799788285990) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457357)) (node (node (lf 14161240211) (lf 125357748158536) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 909804095509020684) (lf 34638576148527) (lf 34638576148527)) (lf 61029808136231) (lf 3375485)) (node (node (lf 106113677910169) (lf 9150611983537613340730) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 6494001592850987663380) (lf 125908377182341) (lf 125908377182341)) (lf 2023603) (lf 16644137080))) (node (node (node (lf 1335431) (lf 9150539907251877609496) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 666609718516678668) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 891809493980594224) (lf 53331750395977) (lf 53331750395977)) (lf 3162407)) (node (node (lf 774698310208405636) (lf 918828890439909420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 765686708812726280) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 792726998811541546) (lf 1843413) (lf 1843413)) (lf 3391835)) (node (node (lf 10256632912558071889926) (lf 126458065109076) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864796144030826654) (lf 828752500785184780) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892581) (lf 100064618266635)) (node (node (lf 2886000675) (lf 1008911876761583680) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 882786896194338836) (lf 13893165251) (lf 13893165251)) (lf 16712130743) (lf 1116994971498381370))) (node (node (node (lf 4630683653) (lf 15033172008) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 7453115184498247565320) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7305658340891777351716) (lf 46734814781461) (lf 46734814781461)) (lf 3211569)) (node (node (lf 1302667) (lf 116560447045686) (lf 1302667) (lf 1302667)) (node (lf 1107989974287311014) (lf 7453367386077380771848) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101321375) (lf 1071961177267748926) (lf 15101321375) (lf 15101321375)) (lf 3506533)) (node (node (lf 101165338624136) (lf 15301689444) (lf 101165338624136) (lf 101165338624136)) (node (lf 4765294659) (lf 891789697939456012) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261609002) (lf 125353654517800)) (node (node (lf 10773096719422698307588) (lf 1008916274808094792) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 101166075904022) (lf 13490512069) (lf 13490512069)) (lf 69826438225983) (lf 116555346771979))) (node (node (node (lf 581639) (lf 1117009263874179112) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 747672307484508168) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 101166076330020) (lf 53332287332425) (lf 53332287332425)) (lf 3506497)) (node (node (lf 5436219409) (lf 136351925076026) (lf 5436219409) (lf 5436219409)) (node (lf 11585104749883086422042) (lf 6124985642184786214924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 891820484265033796) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 19059130380) (lf 8412634131997808754742) (lf 19059130380) (lf 19059130380)) (node (lf 46734412161093) (lf 855771900063236116) (lf 46734412161093) (lf 46734412161093)) (lf 16040911055) (lf 13422878792)) (node (node (lf 88858040197222780681601030) (lf 1026932872340865100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 111056043720726) (lf 44535388921925) (lf 44535388921925)) (lf 3260681) (lf 125353654730852)))) (node (node (node (node (lf 286731) (lf 136349643374616) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 1026943868799320160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 909828290133966874) (lf 7449731147) (lf 7449731147)) (lf 3522841)) (node (node (lf 352267) (lf 11543756844) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 738665111048454152) (lf 12953460881) (lf 12953460881)) (node (lf 14967070875) (lf 909828290939273254) (lf 14967070875) (lf 14967070875)) (lf 3244369)) (node (node (lf 5704458261) (lf 13422805064) (lf 5704458261) (lf 5704458261)) (node (lf 96114251522628260181950494) (lf 6493947545257412608012) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15504007367) (lf 3473789)) (node (node (lf 123705863905425) (lf 8265042170506912530496) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670170696942895236) (lf 747678907372978196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135255098540210) (lf 918834388870463542))) (node (node (node (lf 1597579) (lf 11543085096) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 792710508083281932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502292496) (lf 107764488863812) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3326247)) (node (node (lf 253969) (lf 1008900881645305900) (lf 253969) (lf 253969)) (node (lf 11437512780695877238806) (lf 7305703361494888349704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 101166881636400) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 13745439023113) (lf 123159932829786) (lf 13745439023113) (lf 13745439023113)) (node (lf 21475369022) (lf 828753600296828940) (lf 21475369022) (lf 21475369022)) (lf 1892553) (lf 83572212875288)) (node (node (lf 12013838499) (lf 1035933475868033088) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 909808493958610964) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 109960491941960))) (node (node (node (lf 13221568645) (lf 16643981352) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 6051198663690790535176) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 7305676355290286866468) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3424567)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (node (lf 136901614297241) (lf 891787498379329544) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690018385) (lf 107764488273988) (lf 53332690018385) (lf 53332690018385)) (lf 3424615)) (node (node (lf 6107389979) (lf 136354877866086) (lf 6107389979) (lf 6107389979)) (node (lf 13624713411) (lf 747678904554274836) (lf 13624713411) (lf 13624713411)) (lf 7315742797) (lf 136348502523944)) (node (node (lf 125905692565637) (lf 9150620998433449492552) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 91265370996758) (lf 110514207752328) (lf 110514207752328)) (lf 14093884496544365527102) (lf 1008926172627337306))) (node (node (node (lf 40134926016521) (lf 1117015860944044072) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 74772159578120) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 882795692824231972) (lf 48933972287513) (lf 48933972287513)) (lf 3195205)) (node (node (lf 10805715081) (lf 116561118134336) (lf 10805715081) (lf 10805715081)) (node (lf 104466155454618) (lf 7010429357724455305228) (lf 104466155454618) (lf 104466155454618)) (node (lf 1035953273856082082) (lf 909835981749305414) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473779)) (node (node (lf 2080595991) (lf 9150539923744552026166) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 87970863054868) (lf 55531042086981) (lf 55531042086981)) (lf 1949872) (lf 15033491552)) (node (node (lf 127005875364007) (lf 1117004865827848268) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 765699907918315546) (lf 59928820162573) (lf 59928820162573)) (lf 3195149) (lf 136348771008632)))) (node (node (node (node (lf 548899) (lf 7822320290746845429784) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 123153758896224) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 765702107344224292) (lf 13893198023) (lf 13893198023)) (lf 3375389)) (node (node (lf 1400971) (lf 9150485875051465343020) (lf 1400971) (lf 1400971)) (node (lf 3691405347) (lf 828753600028393480) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066955) (lf 1071957877524906022) (lf 122610245066955) (lf 122610245066955)) (lf 3473749)) (node (node (lf 83572884127876) (lf 125358016593996) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691372719) (lf 765699906978791436) (lf 106115691372719) (lf 106115691372719)) (lf 16040911015) (lf 3383707)) (node (node (lf 1008894837821472912) (lf 8043735284817523802176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56629748359235) (lf 765693306419363860) (lf 56629748359235) (lf 56629748359235)) (lf 2023543) (lf 1026920779927552054))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641295912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 130852622082158) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 891817190561988670) (lf 5704933443) (lf 5704933443)) (lf 3195179)) (node (node (lf 385031) (lf 9150611975841031946284) (lf 385031) (lf 385031)) (node (lf 135802505339063) (lf 882806691161735176) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 882802289893998640) (lf 69825498701855) (lf 69825498701855)) (lf 3408225)) (node (node (lf 1261056275853246472) (lf 136354072559706) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691389089) (lf 765688908372852748) (lf 106115691389089) (lf 106115691389089)) (lf 16711983305) (lf 102263909990440)) (node (node (lf 15235080355) (lf 918844282260521032) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 101165404733462) (lf 48933703852103) (lf 48933703852103)) (lf 206716307144792) (lf 112157300195339))) (node (node (node (lf 11074183301) (lf 864793387331960872) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 7010429355525432049672) (lf 4228243495) (lf 4228243495)) (node (lf 14967005383) (lf 828759099465662500) (lf 14967005383) (lf 14967005383)) (lf 3506491)) (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 999873890375827464) (lf 136351858475160) (lf 136351858475160)) (node (lf 193520556769360) (lf 111063023157322) (lf 193520556769360) (lf 193520556769360)) (lf 3441003)) (node (node (lf 120409073868947) (lf 16644030584) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 855765297221779476) (lf 14161600707) (lf 14161600707)) (lf 7315497005) (lf 918828891312324652)) (node (node (lf 125355399856260) (lf 1117002667207360584) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 12348751894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3252619) (lf 119855223881739))) (node (node (node (lf 79791760605864921497911300) (lf 100067101294636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 7305604282303086018568) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 8191264186018032074788) (lf 66526963769369) (lf 66526963769369)) (lf 3260743)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 666609716033650700) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 999907975236354118) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408249)) (node (node (lf 6375596055) (lf 1035927978309894198) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 828752501322055700) (lf 117111747289283) (lf 117111747289283)) (lf 1007715) (lf 15436144742)) (node (node (lf 1035927981531652230) (lf 1008922873220038740) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980293) (lf 891800697484918810) (lf 13758980293) (lf 13758980293)) (lf 3162383) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 900803496814116888) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 125352782151780) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 101166211137574) (lf 16040714439) (lf 16040714439)) (lf 3490077)) (node (node (lf 5167751181) (lf 8265060173910305767468) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 747672310840082440) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 891803991053746214) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227993)) (node (node (lf 116558434312324) (lf 13691240524) (lf 116558434312324) (lf 116558434312324)) (node (lf 7084410014100092207262) (lf 882793497290637324) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 127008828350631) (lf 3506559)) (node (node (lf 1008911880453030032) (lf 954868681233039424) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027736546106338197510) (lf 101165002588180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523800679) (lf 954865384912748602))) (node (node (node (lf 2483101701) (lf 13422362664) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 6272523563778688778248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 108862389223494) (lf 1794259) (lf 1794259)) (lf 3326251)) (node (node (lf 1187975) (lf 1116987274044571692) (lf 1187975) (lf 1187975)) (node (lf 855785096552530086) (lf 101164197281800) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12913288357932668928030) (lf 882809992917844030) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375461)) (node (node (lf 101715631349897) (lf 15033253984) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115624272032) (lf 882806691430170636) (lf 106115624272032) (lf 106115624272032)) (lf 61030211084331) (lf 119855827861544)) (node (node (lf 1351717) (lf 954873079279550536) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 108862389141526) (lf 44535120437257) (lf 44535120437257)) (lf 1007707) (lf 1117004867103031372))) (node (node (node (lf 1105927) (lf 1117002666804314152) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 666607517010395144) (lf 11879702695) (lf 11879702695)) (node (lf 16510599378) (lf 855785095276511268) (lf 16510599378) (lf 16510599378)) (lf 3309887)) (node (node (lf 3288473613) (lf 123157785346106) (lf 3288473613) (lf 3288473613)) (node (lf 34638576115755) (lf 666609712141336588) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181475939) (lf 882809986475393086) (lf 7181475939) (lf 7181475939)) (lf 3244399)) (node (node (lf 981886983751221386) (lf 7527172402059630149686) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 747685509006147604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438291503) (lf 12214255623)) (node (node (lf 56627600613411) (lf 981896876067078220) (lf 56627600613411) (lf 56627600613411)) (node (lf 981897982156300426) (lf 107757508788246) (lf 981897982156300426) (lf 981897982156300426)) (lf 3383707) (lf 1117015862219309152))) (node (node (node (lf 684626317392527492) (lf 112161729380396) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681342992) (lf 101165808287752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 828755801064947750) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 10403094675) (lf 112163608428616) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211759) (lf 738667307118805004) (lf 35738356211759) (lf 35738356211759)) (lf 15369789605) (lf 3506553)) (node (node (lf 14966595743) (lf 9150449853951027707962) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 7453223277486374420500) (lf 125908377215173) (lf 125908377215173)) (lf 679987) (lf 868363)) (node (node (lf 26940786663433) (lf 1117009263874359380) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 6493992588950267789338) (lf 112713499443340) (lf 112713499443340)) (lf 3293455) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 125354526933016) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 1117012562812010586) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 828755800259641370) (lf 7449747535) (lf 7449747535)) (lf 3293463)) (node (node (lf 1138699) (lf 126455380754476) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 828752500516749320) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844702937114) (lf 855785095410728998) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490125)) (node (node (lf 945853788618653843) (lf 126457259802696) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 34638576148511) (lf 76971182833676) (lf 34638576148511) (lf 34638576148511)) (lf 13208400242012121219142) (lf 3391869)) (node (node (lf 123705863954585) (lf 1035930177333149754) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 828753600833699860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1859795) (lf 1032199))) (node (node (node (lf 1597575) (lf 954846692342661144) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 666609718919331852) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 96767761317936) (lf 53331750363153) (lf 53331750363153)) (lf 3227943)) (node (node (lf 918813498284261508) (lf 954857686116761644) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307581975) (lf 8781415865796572561416) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843405) (lf 909828291207708714) (lf 1843405) (lf 1843405)) (lf 3440987)) (node (node (lf 10256632915856673923078) (lf 14227947604) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 860289795624386718) (lf 7010501415318493364236) (lf 860289795624386718) (lf 860289795624386718)) (lf 16711999717) (lf 10201686040)) (node (node (lf 3422904355) (lf 9150593972437638709312) (lf 3422904355) (lf 3422904355)) (node (lf 15503777987) (lf 882786896731209748) (lf 15503777987) (lf 15503777987)) (lf 2023655) (lf 102263910547514))) (node (node (node (lf 9463472261) (lf 15301640232) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 630578719991365640) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 747687704002871332) (lf 48933972254741) (lf 48933972254741)) (lf 3244337)) (node (node (lf 1433739) (lf 119858981978166) (lf 1433739) (lf 1433739)) (node (lf 1107989974220161190) (lf 882780299124572168) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070927) (lf 891820490707484740) (lf 14967070927) (lf 14967070927)) (lf 3539301)) (node (node (lf 101165808427144) (lf 136354743648356) (lf 101165808427144) (lf 101165808427144)) (node (lf 5033730115) (lf 76971720179724) (lf 5033730115) (lf 5033730115)) (lf 109412288167125515646877738) (lf 126453166161960)) (node (node (lf 88255274378863047984037892) (lf 9150593976835685220424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 891802890870751254) (lf 110514274869385) (lf 110514274869385)) (lf 14093884496544902529118) (lf 116557561544788))) (node (node (node (lf 1122439) (lf 116556688949288) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 792708304429301768) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 999900283352629284) (lf 66526963769429) (lf 66526963769429)) (lf 3522881)) (node (node (lf 9731940489) (lf 12483280954) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 6272559594774731063308) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 909834882237677636) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 156132396138508) (lf 9150503894947532996662) (lf 156132396138508) (lf 156132396138508)) (node (lf 55530505183301) (lf 882793497827508244) (lf 55530505183301) (lf 55530505183301)) (lf 16040911023) (lf 14228217940)) (node (node (lf 88859811084653856798556166) (lf 9150611993433217990732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 5906235414) (lf 44535388921869) (lf 44535388921869)) (lf 3293449) (lf 126453166194790)))) (node (node (node (node (lf 548875) (lf 10201579544) (lf 548875) (lf 548875)) (node (lf 102816082665643) (lf 9150621011627589025888) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 101165405175834) (lf 6375989319) (lf 6375989319)) (lf 3195163)) (node (node (lf 614411) (lf 7527172396562072010796) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 738665111585325064) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569931) (lf 101166210482214) (lf 14698569931) (lf 14698569931)) (lf 3342673)) (node (node (lf 5704425477) (lf 116561923440716) (lf 5704425477) (lf 5704425477)) (node (lf 106115691405495) (lf 828747003226963980) (lf 106115691405495) (lf 106115691405495)) (lf 15504007335) (lf 3506557)) (node (node (lf 123708011454617) (lf 9150485886046581620800) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172895966150788) (lf 747678907909849108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 991349) (lf 954863185889493046))) (node (node (node (lf 1335443) (lf 837764092583575592) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 765696606900404250) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632502259728) (lf 108864000491590) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3408169)) (node (node (lf 647185) (lf 9150593961442522431532) (lf 647185) (lf 647185)) (node (lf 105015777091763) (lf 792708306576998408) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034767) (lf 1071957878195994672) (lf 53332690034767) (lf 53332690034767)) (lf 3318163)) (node (node (lf 48929945346069) (lf 125358956118106) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 747674509863337996) (lf 175926223028272) (lf 175926223028272)) (lf 16711999689) (lf 1138728)) (node (node (lf 15235063971) (lf 105561572851776) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 81369766690836) (lf 44535120453701) (lf 44535120453701)) (lf 1693419988264583256) (lf 981896878281670732))) (node (node (node (lf 10000375941) (lf 1032232) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 6124985639985762959368) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 7453250307880231714852) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3359035)) (node (node (lf 1695879) (lf 12214681654) (lf 1695879) (lf 1695879)) (node (lf 136902151184537) (lf 891787498916200456) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457315920) (lf 108863999836230) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457383)) (node (node (lf 50031738740763) (lf 15436071014) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 765693303332192276) (lf 14161584323) (lf 14161584323)) (lf 7315742765) (lf 136348770959400)) (node (node (lf 94569074278532) (lf 1035937873914544200) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 792726996127137814) (lf 1663051) (lf 1663051)) (lf 3187075) (lf 119853881704459))) (node (node (node (lf 40134926082057) (lf 1117019159478976552) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 74772696449032) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 891802891542118436) (lf 66526426865689) (lf 66526426865689)) (lf 3162439)) (node (node (lf 11879456905) (lf 119859653066816) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 7231790286609372577804) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 909835982286176326) (lf 1876069) (lf 1876069)) (lf 3506547)) (node (node (lf 4228112411) (lf 9150566945342316298294) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 6125057704176870785044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1007735) (lf 15033171979)) (node (node (lf 819750800901554310) (lf 1117004866230616140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386436) (lf 101165808435226) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3244301) (lf 10200875032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265042148516679974936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199746654346) (lf 1117015861346893920) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 891802896910827556) (lf 14966972619) (lf 14966972619)) (lf 3391773)) (node (node (lf 1663115) (lf 900814491930394668) (lf 1663115) (lf 1663115)) (node (lf 3691405331) (lf 7231871349203642138632) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066907) (lf 855775194571587622) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 116558434312338) (lf 126457528238156) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691372703) (lf 792721504743063564) (lf 106115691372703) (lf 106115691372703)) (lf 16577781959) (lf 3408255)) (node (node (lf 1008911880453079192) (lf 8265096213702441074752) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027628456416746422278) (lf 792714904183635988) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8523817079) (lf 100064887128118))) (node (node (node (lf 1089541) (lf 12214255656) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 5460866824533992112136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 891820489096872004) (lf 1745107) (lf 1745107)) (lf 3244331)) (node (node (lf 647199) (lf 1026915281496997932) (lf 647199) (lf 647199)) (node (lf 135802102669479) (lf 891813890416492552) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 891809488611885104) (lf 69825364451407) (lf 69825364451407)) (lf 3440993)) (node (node (lf 88520954912905) (lf 14630764634) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691323553) (lf 7010555458514021908492) (lf 106115691323553) (lf 106115691323553)) (lf 2040009) (lf 112159246352424)) (node (node (lf 12013887651) (lf 9150503904843137646664) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 855768595756695574) (lf 44535120453641) (lf 44535120453641)) (lf 16712122552) (lf 112159515033676))) (node (node (node (lf 13221666949) (lf 954865381221548072) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 7231790284410349322248) (lf 7449468967) (lf 7449468967)) (node (lf 16577716423) (lf 7010555471708161441828) (lf 16577716423) (lf 16577716423)) (lf 3522875)) (node (node (lf 7600842271574581133446) (lf 112162668904506) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1116998273120780440) (lf 1071931485487497224) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321377) (lf 12348751952) (lf 15101321377) (lf 15101321377)) (lf 3457387)) (node (node (lf 837756402512576650) (lf 9150422830154240180278) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235342531) (lf 6051225691885624573972) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 94567328989228)) (node (node (lf 1026915284114751620) (lf 954875278302806092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 104459510726678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3260675) (lf 119856096591962))) (node (node (node (lf 79791760605869320014209030) (lf 102266124582956) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416572945) (lf 693629114774667272) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426767385) (lf 90165859713060) (lf 66526426767385) (lf 66526426767385)) (lf 3293511)) (node (node (lf 1543675923) (lf 12885770304) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 666609716570521612) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 999910174259544138) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424633)) (node (node (lf 6375858207) (lf 1116992771199942710) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 7010501419716539875348) (lf 125907840311491) (lf 125907840311491)) (lf 1007699) (lf 15435874315)) (node (node (lf 8486322024707295297670) (lf 9150611997831264501844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 87971265642522) (lf 112713566560397) (lf 112713566560397)) (lf 3211535) (lf 7379472332187444281368)))) (node (node (node (node (lf 1335429) (lf 9150503878454858579992) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1117018060370149476) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 891803996422455334) (lf 16040845519) (lf 16040845519)) (lf 3522845)) (node (node (lf 81000834017446539126980612) (lf 8412634126500250615852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 6494019600652427411464) (lf 12550824099) (lf 12550824099)) (node (lf 1843419) (lf 891803991590617126) (lf 1843419) (lf 1843419)) (lf 3277145)) (node (node (lf 30238650343447) (lf 119860995244116) (lf 30238650343447) (lf 30238650343447)) (node (lf 864796144299327662) (lf 891800696545394700) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407143297191) (lf 3539327)) (node (node (lf 1335331) (lf 9150539929242110165056) (lf 1335331) (lf 1335331)) (node (lf 13490512067) (lf 855765298966937620) (lf 13490512067) (lf 13490512067)) (lf 8523800631) (lf 1026922978950807610))) (node (node (node (lf 4630585349) (lf 13690830888) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 6493884492663606050824) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728707) (lf 108862389289030) (lf 1728707) (lf 1728707)) (lf 3457325)) (node (node (lf 1302673) (lf 105565330604086) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 1071957875511640072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577569822) (lf 909831590682116158) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3391845)) (node (node (lf 828750302635262088) (lf 136354475212896) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115624206496) (lf 909828289194442764) (lf 106115624206496) (lf 106115624206496)) (lf 61030076801099) (lf 119856096297000)) (node (node (lf 55528088969251) (lf 9150539933640156676168) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166948361) (lf 10738139158) (lf 48933166948361) (lf 48933166948361)) (lf 1007675) (lf 112159515197516))) (node (node (node (lf 73735) (lf 1026932871938015272) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 666607517547266056) (lf 12819243183) (lf 12819243183)) (node (lf 16510501062) (lf 882806693040783396) (lf 16510501062) (lf 16510501062)) (lf 3350935)) (node (node (lf 5435957261) (lf 125356808634426) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 5682263784414951669772) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 891817185730150462) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 7822320307239519846454) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 765699907515662356) (lf 1613893) (lf 1613893)) (lf 13503516619794991923246) (lf 12214255627)) (node (node (lf 56628003282983) (lf 9150566957436944203852) (lf 56628003282983) (lf 56628003282983)) (node (lf 981896882577490058) (lf 107758045659158) (lf 981896882577490058) (lf 981896882577490058)) (lf 3178761) (lf 123154631475296))) (node (node (node (lf 7379382255801213173892) (lf 116559775957036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11215908654132681310224) (lf 891800696276959240) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909905995) (lf 8781415882289246978086) (lf 52232909905995) (lf 52232909905995)) (lf 3195211)) (node (node (lf 12013707411) (lf 116561655005256) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211743) (lf 765688905285681164) (lf 35738356211743) (lf 35738356211743)) (lf 15369543845) (lf 3539321)) (node (node (lf 12819095707) (lf 8486421110491804434490) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 738671708118220820) (lf 117111478853765) (lf 117111478853765)) (lf 111830139851395718072385586) (lf 1138794)) (node (node (lf 26940786647049) (lf 116556689129556) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 7305649328194964455450) (lf 1695823) (lf 1695823)) (lf 3326223) (lf 112160387203096))))))
set_option maxRecDepth 524288 in
private def p24443 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf6604b83d88157024405541ef80d207ba1edc09707b50f7e04b83de83e701a40f941f180d207c20fac06903e9086e04a821a842702541094215812a085210bc095042d086604a8218875701ac1d5407f80ce01fa042c0670109029e04880a6814b024405240a9812202a2040c067010133ee0498cfa82b3024c0ac41578126055a0aec09302b9372e0258d1083ef01a40fb45e38bc61bc4323827e9b5703846d54d8183f209ea32ec16f00c60a9c6e5465989fe0e2a313c6af0cb90c3612a816f05be360418686270de21962341c65f0d0534ee0258d3a9c1b00c41c74e0b8a6e0b4a704c1a91c0f09ac702c0690a2a07c2356c1a903a917ee1d1845e817302e42fd86df0d5a12ea701c2670ad13806033804b010137fe2fd80b89bfb012c68a45eb8bd6027a339c08d0ba917e605c85f90de219cc6f14de59b2a177a2fac0b91bca17d22edc05f011e176c6f343d786920f5a6fdc24f1b0119fe381867e9bf3025412d80d687bb025c1ee4df78516035a1f0c09707c119be33787011beb1a242174df380d2097406b4df1877a10a26f6c16f011637b26f7c2a70c5537b607c82a70ba937866f083e09bd700e404f4de78802017c1a48de69bd3017c6f3c3b70731377e6ef80b89bcb1c04344842a9bc7017c1db839a9bc3009c06b4ddf8bf236cc03a45ff8bfe02e26eec52503a90f5e2a083d69bb736cc3464dd98bea02e26ebc21d04f507660ec81e68dd31c24374857e9bab017c0fd803d00e136a66d986469b0f17142b1462b80be36a4357862b03ca00440038d869b53017c2f386071b51196e36f865a9b23087414745d1802e02e46c885d08c771abc31d4d97812a365a6e9c1ab047d19e632f86788bd717ac05c4dd180a208dc0d581ce8bef17dc05c4dcf9b8a0cc26cec1a91b3937366d985ee9b9703e40904d7580d235d2104c08d041136ee2c78dba9b9309d419846518e1219426e3c289039d3626347865f0be508e604880eb047236226e2c6f70cc517662ec868e9b87202c08689269b8316c46dfc5c30dea1c2438346318dca18c26bac25d1ae936f66a284d09b77165c2d846a58e121a9237bc6f90ded17f62fe80b88b67163c2cb85b308661bd422586918e121a426dcc17f064d1c4e38a87131ac136de20f84c88c4b039c31246338e0218ca6dac6f10c4d36ce37885e29b57018c0fe8daa8247018409145d580c21752327c7150c9d36c606983269a5701246954dab807601c22f6c7030bd917766bf827a8b9717742e54da58b1e17746b046358e0618d26d0c0631b5517ae2fa87010bd518960488da08bb719e42ecc0b90bb617fa2e7c6250c56173c2ec85df0cee36926d7c5f9017136966d280749b5b1bc43394dab834a079a6d4c071000a04826d3cda70171180e37886029b4f17ec69381208bab02e42fc85d50c0604a2324c5d90c91369600483989b4715644434d7b812235ea300c7010c01368602380a49b1b01846c64d9f80e235f605c8d7d0bbd36761348069056607ba6cdc16d02413666380862480fb019c03e460f8e06183a6cbc1ab04353656380866e9b2702e42fc85d50ce60e5a6c8c7030bed363e05f828e9b1b03e46c5c0b90bf2175430181229b13014405246058c0a1b7c3144d87824201c430087010bbd346e04b8d1a9b0b17643154d838e2e1b4e38486d283b318ac05c85d90bf907460e8801f03b1056e049815a9b0306940f24d7f8172190c6bec7010be935ee02780a49af302fc06083269aef01a41348d75835207ba041c067010535ce2cb8d670b9135c60108033039d35be2ce8cff8b92177638985dd0e0b1c142e1415f8126057a190c59719fd0c7e19080d1063d35b606983229ad716ac164829b058135a60d981b50b19359e38985dd0de616ba6b2c5990b5d358e0a681629ac3165c6ac4d5b8b86134c6ad87068597169416585b69abf347401a4d5d8b3e172a325c7150c95356e38486b49ab316e42e546eb8dd615fa30cc6190d271be43494d5780aa074a32ac6a90d761952351c7150d45355635187150de5354e242857f0d4e1be43754d5185da0bbc14f82149a9f0a3414280d69a9b00bc01884ec9a9709941094d4984c608526a3c4cf1a8b1bdc37c86b69a87167c18082a89a83007401883889a7f06b40d582f09a7b0bb417880950356099410a4d3b80ce03bc03e4d3981fe0452230c35308c134de04b841506a60f8269ac115005e0752699c6250e02190a698c0bf01861322697c0c301a60652696c06b0b4e0eaa695c06701da04dc03f4001801200140008403076a0e5c0918d298cea349e36f86049a4b0eac28bc50d0a2e1632691c17d0991348606480cf0069347e2e186c10df21c2a68ec1ad035e163268dc41707c1346620f80d69a2f16042c3845c9a2b03b4033813d00f9067605e80cb0331065e0ce80bf032d344e06881989a23019c07780809a1f019c1e580809a1b10a433787010d11118604b841507b1116e230858308b5342e0be84d7032934262e1832b0e0e1c243304d078b3611d42d94d058b7a0f442a684830b861a8c38a87049a07163c2d884f30d7f1bd431fc7090d7d12de2e1863f0dca1c32245c5bd096e122c20685c69a0316f41e8848899ff16c42e486f319fb1c543894cfb820a056267cc58f08e216d221dc58f0b3616ca21cc439087600d20fbc1b104c607da2d7c58f0b5d) (q (ReplayFast.packedGroup 6 0x3b963a8854f0efd193e2df864e97e302440498b1b96362fc2771c091012a0b7c59a816117292c6e5b2816116353b86014801b02353b7e2a787969dbb12c42424edb807201cc6e686ea9db31f1c23387d89daf0a241a14ed59d0e1122591c16116453b4e2a88dc09da3098c0d881f09d9f09747634ecd88ba117c20d8e409adf16e42a785591add193e2a782070e0a193c1704ecb836e06e42c64ec9811a091c2fe4ec7835207c2720c34b1c813b160788339051d3b0e282839a9d83023c205867c897b133425e4ebf82fe0ba40ab4ebd8b3a172275dc0f11d7305ec06b4ccd81e205f406b4b9b999a0ef466b4b9997360ef45cc4eb78356084a389c7130de53ad635f85b09d67137427b4e1980b23862758c3e707ca2bba757cdbf08753ab657b813115b93aae16885b69d5301ac22d4ea781d22bd25efc3c1077a2f7a752c6b90e153a8e04a826501ad3a8607b80f915bd362e0308d8a9d3f08840d282089d3b016474dc4ff03a93a6602c8034850f0a1c050823e9d131054744431d82fe0ba4132831c9a970ba46a54e978a8a0bd410282ea9d2b0c3c749c29905d53a4612f83269d1f33f42e34e8d89b613ca08ec6b90e39045e08e801d022d3a2e13283249d130d4c1d541678c3e059a1c8c6c10da90e1e1c3802107213a1e34b870a9d0b12c42684e598a963962741c6910c7e13c42bc84489d0316ac2314e7f886e114a73ec6ef0dae151a73dc5ab058139e617a82ec9cef18743854e758b5611726a2cd450b5d39ce25884869ce31a5c37e85ae9cdf165c2d74e6d84ca0c8a735c6f50b5d39a627384e5006937de1418df69ccf37141964e658dae1bba731c1ab04293966047808d1cb1398637b86d49cbf36fc2d74e5d811602240b24e5b8dee16ba72cc4dd0a8d122621984889b7309941748db89caf018c33b8dad1b0a36bc00681e69bcb024407480d6982700740e746e78a121b3c3734bd980a6029a5dcc05503a92ede5db816d17b12ede5dc8bb702ea304a5dcc17302de05dc5dc4bd982e205bc5ec4b3981c6036c0708b3887330e646f280748bd703741f480430bd5395601f83b3073237940394e53893e129c0ac801d014d394602380a69c9f008c0ac4e4d892e33ea725c0ef1a1f01346874e4982e60a9c0904cf782f2055a678c0df00860fac04f4ced99e210142078cec99e333dc2018cf09c8f13b42c64e4581e2064a1aac35706aa163232ec2a70cba18140f24e4384be03c419b828e9c830f141d54e3f878201cc71ec5e90d1e10ba711c0491c45387e12781a5011a018c6d785fd1b6a18ec70f4e3b84c20a3a71cc3251c6f0a6417843138626035a68cc1831a3138d61a283969c330d3c1c64d1984da3462673cce71c3233b2719c5df0c0237c2718c03303a938be68e81d4802f048c69380169c5b193c3824e2b80660e2a713c67d0bfe177c33c8e269c530f0403b4e2780ea00241cb4e259a7e073a711c13b00f9388601281ce9c3f079410682a505b60c720ebcd1d03ad38766d980749c37107470cc34b0755385e1a283989c2b08740524e13866a0b426f8c16d01f2048a6f6c34b078a0e326f5c26d064937a668f84f69bb313fc1c64da5878a1c226c3c2db06520c726b9c5c30cce0cb21a8c4a703310d3e1a8834f0b1935760b8867c9a6b03b4692c1370e2b012403e47118d0e1c2a314c6291a4e04a2387c5ab058d0b163018128857b0af42c282c48cb703e409446398c72196c185470d8826361a2f5c0890bd5076603181d88b9716e42e5470980d634922edc4090bb5173e03285ce861b018c186470781c637c21ebc08f07ad1c0e12a8dec8e0316e46d243218b720c8237cc0551a691bc62018de88dd702246f546e580aa073a371c5b91ae51b862dc8d5c80eb017c03a407180be01c2039c05f00e501de02f80768a9316ec2a445478b76151a2a2c5bb0a89150e2dd8542890f16f424344838b7a120a27ac59109e913de2c884f683cb018c0f2409f8112027a105c08d041505460458150873301941cc43d5811e0f521cbc065072d0e76032839c873701941cd41e980c607a20f3c06303cd04a60308128824b0184092412780c2049a090c06102410f4e04783d2889f164c227444d8b261132225c59308950836046820c8b63163c2d845c78b72171a170c5bf05c112262de8488890b16f424242e58b7e0b92171c5bf05c516d62c785b48893164c22445c98b7217222e6c5b90b9913e62c884f889e3164427844f38b2213ca36fc6f90dd51b3637c86cc8c9b1be4326460b8df2182a360c6f90d811aee38487068c2f1c2430b45d38de2174a34ec6f10d39188e37886228cfb1c046ec46698e0219f2333c6690ccd195e33486568c8319a4320461f8cd2187a306c6690c191ae635d86b88d531aec35446978d761a5a343c6bb0d0d19ee35d867a8c3b1aec30e46d78dca1b5a367c6e50d9d1a1637286848d871b9436145d78e2a175a368c7150da11b2638a86c88cbf197c37146b18cbe1ac2350c65f0d411a3e32f868e8d5f1abc370469f8dbe1a7a336c7030cd9188638186208b871c442e1470b8e1e170a383c7070b851bbe38685c28ddb1c2c2e1457f8dde15fa373c6ed0afd175e373857e802f175c00b45d38ba6005a6fdc0631bf5366e07c80611b353846073804700f9383e2d185b69a9302546a44d4b812a352a69cc0551a71) (ReplayFast.packedGroup 6 0x2c3e1a283b1072d2c360d08b0b84ae079a583c429160738743464a93808e039c03f4a7b8042009c01680330872114a539cd21075528be20e83aa8fcf146c76347e587ee1f661a683d8892f125c0af47d19ad207ba3e6c48102a1196e0b6865a8bfb01840ba85fc8f8f126423047b7849e07a23d8c1730251197e07380808c7b082c31e865f0abd14fe29f855e8f5f399c2da47a18dde1b5c2a1479f900e0434491479d80ce1e6e0c781408f3301a40f8802b01ad1e5e37a863f09e11e562de8293029a354a30cc09d0c311e4e21b87918b5616323b3c5510ecd1e3e02480828f1b0da43c5c4dd09e11d9e1b384f0888b15e422284f68ec71bbc34283f2890712c4241461982d218642264753803a38323a8c30106591cd602980aa845b31f464685411929021e393808682cf163c2388e5e810f059c04387530f16031c00d802b03de1cd411681e10f4214943cf81d303822f143c580c7018a0a9c1938c5c845b1d4c04b8091003602540158c7d165a32341118c4303a613fc1fe8c8f19120f943cd4087810e08b43c2464f85260c243274745838213e2373c1e10dcd1ce639c8b0707ca2c0a39cc3e707d22f722bfc02b03dd08b60b38e0e81373a9426840878ea2021c04d87930ece3b7c2c785bf029a170c30f84a70459134e0c7814285cb063c1a1409b82ce1d4404384d3093e129c2bf82930b1e081c2a785bf0c9e170c17282f50c82026c3d7457f8ea2021c0b384d3094e127c3db87d10e71134e26984a30f9a05343ec82930a9e2d7a269c1670f620274048809501262cc459b8b0e860f15fc182c697089108be2aa8b48810f1d442c785bf0e8a021c76f878f0b86128430f8791029a12a4116c78d013a0592043c7450ea2059c043409b86760274137822e810f166c265858f0b7e025c0488087012a024c3b1870b0d761ae437a8d070b5e08b414982070c9e301c5e88b31194e0c1c182809b1b1a100420584d2845b02440498ed909421f44254822d161d1d8e2aa854f169212a43e347458e8a1d423abc6bb0dea16d23a2c4670b1e16fc3a28edf0d761bd42d785970f311d162c785bf08761bd477286ba8e73025c0488093161e30341f38c0e82cf059c39c47438b1e370239fc6f50b611cee2a687568e731c9c3a847338122006c04a802b03aa0902397c091012a08fa393c091012a0a2411f416782ce1d8a2fdc5a70bf514fe35785fc845b02743db41678e4e1e1404880950126059c116853f0e5e2c5477084a109521cfc39c814d013a2c2a397c01b06720cd468a8a73029a1cfc250849f1dc21cec3a18b3308ce3b8a29fc02b043a006c0e7872f018e00ac0f7821d0176006c04a8c410e6631240fe853f15051cce0638ec516b11cbe063802b03de087404a872f0e662a4c0ff8c7b1d8a306a399c0c7012a07ec5c98ec514f51cbe05d801b1a2a388c58a453f8a660202116c1670e4e1e14063802b03de087400d81d30e8a08b429f8794845b0874015801b03a6031c0f7822d0e6614fe397809516b20cd43ce422d8aa6025404b809303822fec6278c53164e14fc27986c70c8208b43b9c26f0ad91d1610e802b0036074c0b387270f0a163c06380c5012a155c3a2877306420c9c3f281c118951dce10e802b0036074c17a872f003615ac5ac8d1516c91d1610e802b0036074c06381ef0b7e025439987450526154c3b982e105ea1cbc3ce47738b1e38b20b3c7270f0a031c01581ef043a081c3b983331d8a16fc2c78797164e1f9c0848ee109521edc2aa809d02ce170a3f3c09317622fc23b9c2070e4e1e14063802b03de087400d8773166e2c345fe81d30f2e1d2c51781e10a4a1f9a59bc207164f16fc2c787970fa2166c250849f09463b643db85551cbd1dce10e8091003600ac19a8b2705be2cdc0e7877296c3127c0ca4b27843a006c0158b2694e7031c01581ef012a024c5d98c01180a302453982a716c12e4e0fd81f9153d2d96063802b03de02546208c490f3a2a0c5b0c1fd0e652cce0488095172605845994b378446087c59b47af829a1eba593cb0d039e2ff2586c0910126088c10f8b0c8ee72c9c1108c568e5f1cbc0e0877296bf081c1724b15812a2fb458a816116bd2c56048809516292d6604a8c14969f024404a8093029a02745fe8b0d043e2c2a5a4c54f0f6d1f7e1e885428f3b312c5e082a718811d86219844a8e4f00ac01482a3059e1c9c014801b022a0324016872d886e168c73f8da508bd1c9e16787270e5a1d823b3c49f0f211c9e393810d0ecd1cb63968029059e006c08a80c7005607bc06280bb0f3a2d240ca849f0fbd2d2639d82cf0176006c03e8b5d14962d2c15381fd16ca0ccc5b0472d8ec600a4167801b022a1cb43efc0c7005607bc16787270176006c03e80c7018a0254049832716921f7c5aa4b4981262d3c1538b491dd92d3e52a8131173d2d260a68b588fbf2d3c16f8b488e5b0b3c014801b022a031405d849f032a1cb406380c5064e3be43ef472d818e031477b83270e5a3be61848bf09def11a45b64ef587a2151a5fec091012a024c5848bfb04422ff25d8ca2f054e2ec2779c03900e128be0498bea85cb16fc04a809305ca28bc71646538dae194a778c6ef0d8613c25f6c09501262fb2777c6d70a893bb63eb83090f213bae271858c9dd3006c01581d49ccb39942a247d1829a1f42773c5bf0d75))) (q (ReplayFast.packedGroup 6 0x1cac0a0819d00d2328419c8cbb03fa1d32013c019004a0edc1d983b9075a01ac674845b095a017460d802680bb01ac60a845a804f01a46508bf50e810066012806700ba0ed41d88ac706060eb406780cb00d6009c00c845b061629c41c44303804a01741d883b500ce2b1c1d683030f02009c00c84a518010c0e1d6802500ba0ec41da8067158e01a454d876d025e0424065806b004611ac3e4845b094a12b43948bf50f961e7454687131b761ea40ac81a106061bfc53b865d0cce07e4198430b89522ec43e0846508d61f6a02ec067150200941d6806715a60ebc5648d07193e00943b680f70616019c5698403033a01a40338a9d00ba0ce419a8ab11582092407282a702e6369c39082c90e490c2e033802506162b241d78ad28617019c540812b019602f4185819486a3160c2c582c686170eb468341c781ee048a066c1750245009653a806b18f6033453a806b0616009465c83c1196d00961a8876d14ea03842f8812d004a2fb40fe82491b56179c3248b92804b17c409680e100760eb40358bed03fa36ac2ef85e10c0217b43108b3719ea00945a183c1168900960d080270032009411383e3038e13bc1c5402580d6009404f81611b4a0874110836117fe352c62645f180d62f8c1e08be086c301ac5e38c6901ee39221a8ca7500d60d42185c30b075a033c035802700322fb41a8835f07120e2c25084ff0a4a0f6467a81fb0e921cdc39e83d119ce0f04677435186a20f041df8ce286a333941de8cf286170ce406580bd06a1033653a876d00d630bc6228c25019a327403583fb186e0ef461e40cd80d62c7c06d8bbd01ee01a460f8109187e00ec06680cb017a008c56c815705b617c461a817304aa0a9c7248def0c0e07ec3138c1706160ca4147821d046a0d8461045f18046032c0ab82db019a02f403583331d7e30846c8836180d201ac60f81a5049e036c04483ad00ba009c00c82090c6e18ec6d985d30be237543758c1707c60d8432c8c36988b1db40358bbd01ee01a460f810914ea30fc06580231b5609242ef86330c02392461a8c45163e2b6475f815718420b6c74f4c458eda29d40358109187e01a460f8dab0bce192412481fd01c22e4e05e801917252ade0fd8c5894ff00647104a7580ce01ac3b68ab700d6019c567806700d60eb406580bd004e006453a844308ca111c2358ac3071229fc2538199032a0b3c3ed4a7580ce01ac3e48a75148602f400c80a700d6019c1fd8acd07762b0a53fc06700d629fa53ac06700d631140b08a748f9301ac250845b09822ec43e0c7c108e21f22683c027003212946834dd98b4e118a6d2c227013d10b62ff868f085936362c3858108c51db63b684ad1d51354e07081fd049219f46c585df000a01c264fc06b193e31ee63d83b9076e335a63dccd10782333a3b6c3ad18f61db46c68da5076e0ecc1dc8d5319d137060d281d89b4b31ec3b68d8d075a01ac6d283bf0782354c6714da580d60eb467983bd1aa633926d0c24f1b4136363b68c7b075a01ac0338d8d159e2b341dd8d531585363603383ad1b1a2b4c1d78d531591363603383ad076a0ec46a98ac68e271c4c6dd4d53804e00642288d07894e0e2264fc06b00ce2adc55e83b5157519163108644993b02f400c80a698c736d40f34ad195a20fa452347bb83f6318a3a0c74118ed1db63dd876c97db01ac0348c9f17da327267acc71078231ba63dcc7b00d6019c52c8ba907822eaa3a0c1fb0e8131ee63d83b919bf0edc5d74c7b80ce31ec0338a5e98f70ed452e4c558cea36b46938daf0016048a3ddc4cb176231ec62a80670f762b4a663c4dd0a9613ca641c5870b02117a62ac7bb18aa0ee460d8c82994f31dc0fd8ca099072ec43c04c559762315463dc4710f0131563dd806b19e5306e6a385b4980b0ecc6654bf5804e00646ec47bb80d6019c60d87bb156e0f046684b939c2a09ea59bc4ff166d2b665fa8161163d1eee3dd83c115b204ac5c98c04987f01ac5de812d16d12b663dd83bd0782306c21383ad00d6009c00c8c3f18aa2b6463d838d19c92b66067806715b205042508d2298f731ec1de83c100d6339263dc3c109fe01ac034806717c6327c5d5814118e203dc6ea85df0c02392466f8335033931561e08bb118a9315e2cb85c6987f1eec1e08c1b176230fc62ac72b189f36f42da4c3f80d604e461f4c4b8b4e14e23ddc4251762312c23884650f7612a43e44c4b9836019c0358ace98370ebc1db83b500ce306c5644c4982da3632622c0cb1c9d306e0138019075a306c1c483b5019e032c56c8c418946132260dc3b515b2305606780cb14e312842644a39949628e40b08a70981f302455b4399802a001c1cc47458aa61d125d0c3b7077a2e82606ca59075e295a604c3b7077a331a603c5df1b2a0e5a56cc06b00ce2b641db8cf4980b01ac1db8c3e83c737542ef81e30cf93006298838c97fb0d1472a4bfb8a6e1d925f8cc4503fe320a5f6c06b00d2019c1da83c115312f760fc81fb15612f460fe813316e5299e533812f14a12f1621b845e976719b41b74bb19d52033c065806b0992168c21e845e8c5318a40f44b93819602f40ca46b39d1e1aca5b2c3010dc22d7e195871f8cce1c7a5acc235051d2d260fe81fb18a92cde00c802503a92cce29881d49663179433a83b7072e002403945cf8b9e079a593c29905d9) (q (ReplayFast.packedGroup 6 0x3abe2a6854b122937760678e150b76164c49f89411226153464e40cf9c2a123c06786bf11ee254423389531d4a233c2498e36819f123c70a86bf0996033a5f0c0c101aa0a0c1ed823f0042029a35fc2891a9208ec11f83db00a200cc05380c1196e37742b440cf891e1afc70a80cf11f223ec475854d0b2e119c2dd85931cbd10ee2ac88f4819f164c77d80cf0b76255448d854d0b861c141978cfd05321494468894d0ab21cfa067c4670b76164c5f0854d0b861aec06786f5084a10ec197829919eb14cc460432f8c3e199c17882eb02960bd40b2832f013209bc11f4be188ce247475288c305320bc424d8e808d7f123c70a83cf0d7e2f8449e4c178a9a152c4f04be18b76164c49c89130a962f8235fce150d7e254423385931df91afe2478e15079e1afc60b4c7b8a9a152c4f34c178b76164c4a38c1712362f8638586ef06da1a1c36183f11d5e2f8235fc48f1c2a119c63d88fb11e623ac26e836d0d7d31ee233859309260bbc17882f5053233d463d8e5b11951afe1b086bf1cdd3abe0de8dcf8132090263dc5bb123a234c2a68eae987b245448b87db8ab21e82247c48f1c2a14c43ed89270a4a14c410283cf19ce243c70e89248fb7123c3ed849f12a224f463d88f7051230f263dc9530b2e31ec61ecd49187931ee13784671b9d1f6e24782051c2a0f3c24f87db0a9a164c70e8525129a24ec2338c7a8fb70f3c48e891b1226119c3ed8eff8a4a245a769c5b90b2e3b4a185c36d0aa20c2a743c915128a250c70ec54d1c3938b6743844e891f385477d8eff091e38b277fc49f1dfd3bf64a289531dfa246277fc3cf1c2a08147768c590b263bfc49e894512a624642338efc9dff164c6108ef908ce24e272ace5512a53bf62a88c1e9df33be46108c1f12913bee1a9841507b53be62a68c4d12293bb64a38c4d12a138e60ac8e389dcb152c35d44878296121a380c91f124623b446289211252249c49584b10a960c043804ee385320c6c1754ee185120fe411f4edf8b7613742a58ed99a3e13ca762c26d0ad9396e2a58c1e8f4316ec26e854b0f4131ee2c785bb18f61bb42b88e5a9d8716e40674ebb81a60c92759cd4509a11b5636a86c10f153aa62c78591128d3a961808cf4823300c401081189d3f10fc01a4e8f84de0cc26e7cdcf0b5d1cfe2cf83010b911ba62dd84df0b321ba439f4e7d8d2e1b12726c41904ce3932730c5a9058d393610d803307c133be67787189a0f119c23589c48db316742ac85490db21b5c17a8d068db310cc2dd84df0b3a152436a86d90dbe1aa41488e4d0911395618088ce9ca3119c72f4e4f8b7232725a1c59716861b52726c14b05d9392673b81689c5b168c22c4e2386360b025cccb9914a5388603e83cc9c3b137c63d4e1589463832241c4330905383669b845a9bd700d41508dd588821632371c5590dc536ae2c381068dcf164c423892f1292250c465843309be16742ac86e68beb03942fa4da589621c4a5cdcb9b157935566aa8d649acf00840ea4d4b851235241f0802107f2090c1448211187a07526a4c4190ad9152626f85590a9134f60d585009a0f1c6c2e44cf59cce10ea678c1cd0a0133be37b8dba99cf163c2c98928997305e406b4cb7851215b264fc5590a4a24ea64ec6bb0dea36ea63dc5bb1cf91f6e2cb855909be1f6c2a44c698b2e340a3b2c0190ec931664918927189b16446104c458362098c10d4c3f81fa046a61ec56d04ce14942b44c378356075261ac2670ad930862dd854b09ba39f260fc5b90b2e397a60dc5970b36234a60bc9470a96254260ac5bf0b76238a600ce6f0876234a5ffc46508ce242a5fcc5b90b76254a583c0e3160d2cc60718b3097eb10f473a4bf181ca09fa25ec4050979176e07185da8f3b152c3ce472182f21c823e6c0411b4905c60b887cc8f1b152c3c64bed88223b0a5f1c25f1d750f5e20483d68643163c1904a75836629d23a0c0590e810f4e20083d2819706040654be18a963aca5e3c3010dc12ef60c18dea8dd7036c37544978302125a32cc50f0cb11cee2aa873a8cbf011c32f4bb1859e383a5c9c1811c992d8600f8021168b085406a83da8a8f137c2a343998a0a0e623eac5b90b7a1f525a1c6f70b612cde0d481ee857f0a6415f4b238382154c7464b1f84ba07d2317c1c10aa60804746863f0c5d2c2e017801d03a92ade1c684a9071529d615881f294e306a40f94a6d8dfa35923edce610b5d1f2e07083988b9f162c16143998732173a3e4c41f0f83060c26447b7834a1eda3d4c05502351e761b68eb28f2f2c8c5fc476d85e208d469e474d8b560b0a24bc105092d1d260738e508e8308d427f81ab03a51cf62758034833b165c0ce43d3868e0f941e947378a2628ba395c1b11a911ca6765821a8e4b2fc40fe8ab68e432d840ac465d8042045232cc5810b0e35a412e81f08c6f014c052462787760fac02180df08060d1458786711b5a19b4346836f08d210a207cc08b01f205b42e845ef868a100c67885ef1b5a0e5a2f8c04d079601fa1b0c55109e10c2e2cc84db0f2e16c2012c50516150066012801906160ee41db8be68617019c53783b514d90c0e2198448833b359c2e340cf9d4a1352065c49902b101760e78500804f0a9418e4019804a0eb400c83b907660edc0138d0719d1009e012802700320ee43b6812d076e327c08480671762) (ReplayFast.packedGroup 6 0x16f42dd89329c3b155448c4e1585da0bbc04a8d829c1b024c04a82ee9b070a7c15080349aab096c10a4d018e0a1a8c6804d51869a0f6a6a5c4df0ab23a5c75e48bb917615342a788a2917722ec2aa89ec857f16ac15f4b5f96be1722610c5510e851e3614c878d01fa0bc25a1c2650429017602e8e0c8eaf163c3ab489f8b1e397a3edc58f0b763bf202ec4a100b91a9e02b838a87e3165c2cc89ea879f0a6418c82ea86b712c435387191ce635840a58e7880bb0fc4493805d0a62017429583f1124624942c883cf0fb624aa067c2990b4a163202ec3f1019e0f3c1ad889f00ba308425385251685300660082149687247c495887f124224942a78b4280bb0f741ef8419196e017269ec54f0d7530866a58ee0913f227c1f880cf079e247c67389291256248c2a584a7124212c469e89250a5a23fc2388e5a913f0d6c1f880cf079e0f7420c889e968712c469e489f996e16ec494892b12463abc44f470196863be2243c54b1d6a1e2a1adc48707e2033c380892306b63bb2380c487094e0fc449580cf19ce34dc1e783df06b21f6c6ec8924890f033c1f8891f124224ac25884871c2a0f3c487854d0a4a34f4492448787e22484067891f125612c4494859719ce16ec1e789230a96172c61087010e160bd410282990d52121c1794d3d9df2360c36c4c598aa61aea626c3690f160c1618286c4987b347c3c54c0189ce34f24f2c46506d211221adc4a707ba0f7c06a80d308323524018835b069a32dc71c82350a011b063608662922f01641c646d98ab216742e343f1819e0f3c36c891707e201741ef85250a62129c29989531266254449e894b17fe35542414917819e38541ee83df01aa034c20c803106b60d3465b8e3907e2140411a8d4887e30f3c06786d91c2a254c2dc8593126624644a284330aa20db437687050dde1a4c3518685089a12240b083f08f1b0a641788ee302b11b9e086880e8db3033c3738e15012e0f3c1ee83df01aa034c20c803102b21b6465b8d5100ba1e3236cc3dd07be00c406980d50b260f3c36c891709de30f248bc5bb079e1c144f286d1122d27961ef803107ba034c06a83cf1c7208144f28e1d1e151b9e0678c011c2a16ec69b83cf07ba0f7c06a80d3083200cc018835b196e08540ac8d2100ba3a5417881ef052216142918c590dcd30060678c011c2a313277fc52d121931361e783dd07be03540698031189a081471cc1591c7130060678e1518013bb602e8eed07c130061e783dd01aa034c1ef80310db205641ef834d06b60d641ee80d301aa16ec2c98d37079e1bb438286f70da2245c77f85250a0214cc783832505de3004102846b1c3a241a783c2990eda352277fc5bb0b261c1436889491df237644a14917923a245477c8efe8db305642c9854d1d5e24744888525122e1b641028e399c720bba44fc4dd0b22243c2d68f070dda1b0444f4f138d921bca788c54b0a9e2212067c4a3019d32762dc854f19393c3e14c8f0d8b520b0a305c53112a104d6331860b02693c2e298852512993c2621e8e809ca3164c7284eeb8b563baa76ac5931da9183634c860d0269368e72a88f696c3169c1d18458887710ec47d41b99b462232067c1b9124e06e406783cf16c21494298892b1e0f16ec690892519ce1b8a5b0c1b9019e2d82782c5570ad92d861e78b611256248c49485910f42156429589249e0716ec3a14f018b1e32725b0c58f092616ec487892b124613743d086ed0ab21b04492889f8ece14b447f41b9819e06e42c983cf17f224644448555013a2d84385868707e20d943b9c53312111b8e37786d71df1124e2a5889e8373164c0dc80cf0ee61b8c24982ef0a62149417a888b12aa35bc4a646e39a4216ec2c983cf0dc61c2c37786870dae14942998f011df2307c23589068dc7223424f849311060bbc292846705ea1b8c443405d8066008402e4eed81aa030c7764f01879e247404e83f106ca14cc4864ef989be15642a14d218a9e153443e478d85ea3abc2c98ef90f1a0db46904ef99292251c4428d6f0a56250a690c4dd0b762d123b9c773019e3abc2dd83cf1a4230f626e8eaf0b76164c37686c1187a3a1e1b68360987b247448d852b187934862c983cf128e2454442809d0e161a1c1f883650a6e24123b9c3cf093e3abc62c859312921dcc49c4c5998b21e3675785bb0f1931661b684dd0b76164c5a2c6ed0d820d823c6c593123a30f437686c10a5a1e3447e477388ce307a0dcc3cf019e08145a281b90ee631624f2cc211d0e14ac4a348b385320c3c17648a19166154c2a888a0916722cc2aa89e4913f153c2a6889e8ee7033c3b98b45037208141e78d209ddb0a3c6a44d218b262fe47768b61184214ac7434be1896e08c23b9c0cf168a06e41e782050ee6164c5fc8b611842127c49c4b618b262d825a2c02f00622d123b9cbf90b261dcc5b0c889128a24642aa836d013a1c2c599c68707e106e65b081b9006601761ad834d00b906e61ed8d21037206ac35f477388ce164c77c46bf8a0214cc1c4448f8aae1dca197c051014d033e70a848f019e124c17782f1053e0a641978be10d7e0c92197c0bf01a60f6c01080a716660902067c0cf124e3854067848f0d7e0cba77ec54b193937761808d72865f16ec4768ce7121e24ac2a685c30cce0cbc14c87511189033e0678ddd093e24f26eec49f1bb9)))) (q (q (ReplayFast.packedGroup 6 0x70443a47ab8a821eaa2bfc57f01ad3e2601e8f889f3300f40394f9783ea07c415b8d689f2b00bc08a4f93805a0e2a5dccd1d17713e4602b81149f1f06c47024f8d88fa05626d4cda904f13e2e287858c9f1307fc0384f87807201ca7c2c01d1f0935fe14982e297e309346bf8bf09f0b00c41c54f838362098c0f74015801e00540ec4f81886e11727bfc6591d9e14027bec34d1dc5133e2098407099d0ab6030806305593dee13581f49ef31004215460d8c1a113a7bbc41707b13dd62c5858508b90d060c2831706811c6e367871a9ee7155c65b46398882117a16ec58f1c9d069e16e81a70c7208227adc4dd0d861b5c7ad84f2966b0a2419f465580b22cd2242c65509093bbe2c88eee94ef03840728a768f9709243e54c7b98f6286c2a889ec9bbf017c6ef4f719ad207ca7b7c51b1c813db60ba81c69ed7103c5874f6988062c3a7b3c40906920e5a094c17502513d9607080749ec717940394f6185a6051a07dc0fb01ee112a7afc4711b7a3592759c4671d653d762a5863f0da63a347adcf27037a081411d4f5986be0f327abc58b08bd2cc62018b3097e309345f8440b895a102a2a1c54b0a853c9e2a58f268f17152c3c547cd81ba1f322dbc5a50b6d078e03181e28e1b09643864da780c2369a62ac06118a92f460fd8bd09ccf0ef401f80729893022c6244c598b223162716c5931c59341e73385b093e3098466649bd8982341c4de847113e12af65ce8abd025a2f52140c24304820a0410d46e189621b827aac04d01053d4e22f8a0f08b928064f98a009ea3162c73d4cd58b061614083496d85f62352412c82512d9159e2b3821a936333544d84f4f990e07ec5594f4589ce1afa77ec5ab1df9329649083031259314612082430506086a59dc17b1d151c4641e847110891a16049809505e10fbe212868507de15dc3884b35812e3d12595cb2b194a2cec1118c5a96572cac10f822716692cae595822118a13d3605d80c7051d3d2e4f98790842f096c10b4791887a1e427a3c0d51e8d363e0688d8e9e9327d471d4f4781860a3a609c02f18253d161a680349a8b165c6a246bf803e00cc35f4bbf977e2db27a1c28904852efe5df8ced825a2a02205c40b19d93cfe4fa856c9e330a2411d833f1bab099410d4a17942e222a105c541041535be1ac83d892bf107422d4825904a11c44af4d538e9a39ec13481f099b309b42b44a0f88360eaa45eca0f117933564c482f712f1327617d832c97ff163c64e881892c3330c66c85c519b5257e4af896108ce258a5ebc85d10ca11944364b9f90ba21b4212886096932f5c5cf495b8b5227cc2c6495792ae256a543c70f05a5288e2c98a22939327245438b4918852aa6736886b8306116a433c867060621aa511c2fb1add285e472820712a1283e5118207131128062d58dd493e70a6c4f949f58182030c2b446e98b1e1ba24e4c9c9155127ce14e8034937709ac0f84817902e205423a89ba902f11bc233881692fb018c6a9495b92fa0c244ad49c7884a13524d2cc9118ca07ec55e481b938e206c78c89f282df335c66a8c911986334455e8cdb1822095c282816f0bb5268e4d28559134526364c68148887710ec47b49c983fe07e454a49a78b56110414e858c933f28044e489f4931b050416c45cd8b9a3af450284b1141d25b65ff896c905320a44c7899f08ca269a414c82908d6119c4c64a0193aa28042328a16939311ac23389c897af3cfc5eb4f4185f60b8279fc12d15812aa66408b491551255e18082fb12ad3cf607f81010b193cee0bd83229e7310fc1ae4f378526350e0f08d4299df21b40f08a0e912316c46dd898a8ff333bc62b431386220c4a3fbc7f908d611bc3fb47f9912211dc3fc48199e6e11ac23788189e6f26f423b88229e6b0da461e454389ba150a799c25f06493cc62dc85bb13fd0cae180832a9e570db47954f259e4a08ca797c71f0b913cb633f868a9e570da44db474586ce1d12680c4df0a891cf62dd8d0089d3169c2c684e90e793ca62be848483af01640eb4e7d81ca10aa36ac6d51e4d1e7673e879c9bc3025c6f04bd3825a2f4a359c6b309a13c9e26e85448b6f0b342db4c3d8b7630f2792c6410d8d3c8e0e087ee9e4311941b483029ddf1bbc26e8eee8cf7078428443c38d8a19ec1e14c4d81da0212450c4651899124e24988a085a30b447074edf8b223b7a78fc36d060639f427c4f1d8b76164c68f879c9e37117422f841b09913c6623989be9e2f11b44814f158cc23722785c58f183d3c1e20b83dc9dfb10fc2c64ef985660baa745c2f11d160bb22e3c6bb0e2e171a776c5b90b76288a771c41707b53b862dd86ba9ce306ac6aa4e1d859239ea6a3c25b067d1a162328365084a11241f786850d29275e2cd8e710605229e6a385ae913322642aa854d114d22664eb854f113134866908e1d11110afe74a872b061e0afa76ec01f00660e2275ac5731da922b62198edc913b22b42a6854f113922b64f18555115929b634b8a6c938f271c40d4eaf88ce11ac237881692d7166c2cc896a938f11a423689c693eb27d423889c097ff25c42328962905320a44cb498b8b32253a4b4c969121624fc232892892d325a45ff847111fd25a6481846b124120a6238898a904b25a42358960903720a440d846510493a5e6c182ea9cf335c42804e5f8b2e166c2cc89749cb7) (q (ReplayFast.packedGroup 6 0x1c32007cae102f62bb40bc8adf001e289451381b3035206c45718ae705e60b7c3f8818510aa05a430f861d0b861994112882f1d1e08f2007c6dd146e3ab40074d879d5a28da509c41115f51b760e28ae0801f05ac0688a37001e3b1c0f88ed103ea1b7457382a515f602341298add15ea2b846c380e302f23a846d3400f95ba145457d851b15e2104451b800f01a207bc0d48ae315d6284c29582d2942728dc57581ff15d201b619c8ae0801f2bc457d850302d60a9409386090cf20e6c1ce806d001e004c6d3825904a6284c5764fe381a2381236ecae303fe1b727edc00f15ce0e742818ed09bc73e0c0468ae69a670a940f74b0f9b522ba2509cfe315cd196e2818de2838b196c5788b0f15f6071436e49bd88062bd20e2c1c515b9196e1e4865a8dbb15ac574465b81da3fa2314c26d0e6e107401680d688272bec20380e50a06091456e806102e617d4572826315ce3b24357855f0ac615042e28af315f2104c69b45f582e60184153855b1b5e17546da801103d1156e005800d0c5110b6072824504d209945728ae71fb23f6c5718da11a661b72209c3a708262b74771850309322b7c2ad8ae915ee023412283e3085a2bd22adc24504ba097c5728aed034a0a9c2ad442d82da018407285f5085a11cc624455b83d2181432d441395f61044209840d15e22be45798af707463bec69b84a9098214ac4cf855b137a27f64e88a1308ca27f213dc247043e09ea6d4c0f115c1361e201840515e23f5457c4209848e087c6d48d8704113f9e5758d9d15c53f9604682511b5d3a661a78e989f8715ac57d4f8f848a091c124824d15ce2b947c78afa9ed30924072841f08322be4579808f080601946fecd811ece36b46d78d3b82ea2b7268acae903fe03941268ed104f6087c573462181da3a9c51b8d8103fe00f47f541c59a762b9412480ed00ca343c57b8aef068a2bac6fe8d1515c600dc0d081f915ea100c0728f6901f219c433b8adf0c4236140f282a5054e2bb40e28335063a2b9a69dcb0f15f609ac28a81f1003e3f92587cadd161e2ba47f38fee961f3f9c7258aef08222bdc58786771b0a03b469d808500fa2b8c00f8ff304ba3f0a7f9cae504ae14140d081e915d60a9c19c8aed1fe305ec7224fef81da01f407685f115de1044010808515ee0eb45878af51b5a0394346842b085e0f8c5d684cd1dc62be27f6c33915d53fae07180749fd302147f3c13d15d53f9668a8aea9d0703942174d81876a2bda36ec21f1b0118f67ec8ae501ca1b746d686af0822019429185031da23b1c573826919d23b22291c3b708220e6a1acc2530c790bde12d858b1d06311457285870b060d640698419082a105c57d8af10a462be4282832315da171416382f686b30d6421e83e09d07017420b8e829fc73e0c7f0c2b315d53f7e1e38b149b8302346e04fdd863a2b7a7edc1f915c62bd47eccfd7146e2bac6fe8ae09faf039412b81fd1d5f0edc1cc4b43893234da0ecc24900c607642ee819f034a08745a18ae69bdf2b747568dee930f261c674caed133305cc56e4987882e33624c1c1ff15c5260657b83b515e907160d1821f038925ee1e287369043208456483b719d120861d783b315a5206e2dd8982902f206c40b8eaf08ee11c441045cd8b92165c2e648a58aa61544452497592f62d8a4acc99905f6260217bc959130e0bdc4ba4fd588aa115c6b449b1986629f40988bba92af255c4d84b4b826204cc5a54bc3887a1172580c4051c7d2bf657e8223043e2c0257ecafd04422f0a7e9c7f5021a21fa4c1c5bd0b7e260a7e2ceb117492eb67e28bad07d22bd27e2c3eb07ca2bca581c0e316063f1235fc41d0ad106d601981b50d7e0e3a08dc04902353f4601083aa9f9f01641c74edb81b63b6a7e6c34707ca3f142a08fcb8d1619fc1ea4fc980ae046a7e3c04f02353f161f28f789f8714b40f84e3f81c638fa7e0ced11d9e090262acd8b18aa38de009839697d30bc40bf82ea96d3061c26c4b4f830212340ad4b15809a0202589c0ef01092c461fa8f7c8e7b153439e4ad9818a02ec39381988f2f1e5c5b6471f8e3e2f1a54fc0c50176066458a4a85844608845b947a18b221e82541c2fb19fd0fce04e83f2947f2c445f4816116b528f66d68f66947702540498e368faf058458947bf95b22da23d3ca3d0f4e28ec10f8a3e8f4f08841118a848eb71e9c3eb87bf169e1d6a51eca3d1506089c54f4fbf887a12727dec03300620a8a7ddc11102893ee62dd854d0d7533c61c28cf09f6f09047dac0eb014d3cbe17d8f2f19393ece1b6878a9b9b37343754fb192520db448d4faf99b215b27d6c33517793eae07b81249f53251c42681c111153e9e42289390382220a718c0591c620e327d2c0a1048519ae6ca866a9a1b34347b341c782e6071a7d1c4db1de13e860718e66987b152c61e4d078b36341a5f8c0e517e119ee2d0867a9d070d6424a83e09cd73a0c7354f89951a0ee46374e2b803e38aa65ac04f015528061de8cb493e3280401a4645883e27c213cc0e1048e068c01e821f03fe09e432281c49b533e240ff8da89f3f10dc2d5845e98af12c462b4bef893e056258cc4371ce9275e23389d6935b0c2414982e092f72fbc58c4959935a25ec1848958873310441cc4f9d81b601d25f9c26704351c7e38f8750963b2fcc0b08b1c97df05845f74f9b9196) (ReplayFast.packedGroup 6 0x196c08f807683b3000c578800715ca3604014802302aa2bec00a8af90c8a2ba40b581c5146e1f2c2818add016601840578225015a389c7b3898715e505ae0aa8afb000e2b9400a8af9004600a457081c50c8a28dc0fe8ae882ab2b840b580af002a2be4011815515d22bd456e800715ca0894059800315e214142fa8aed0052071466683371b0228dc20b8f4717da07ec579867715c61abc11a8a250abd05ae57a800315e2001c572822501662b840e2825882ab000c578800715ca2b840e28a371fae2bd2057c00715ca000c5788add016608940578afb0a0a17d4576825f15d210b457a40af800e2b9456e80b301ea09b41338aed15ce05cc1538672800f02bc0038adf020a040c05a40af815e0974574866515ba09a4576817304c62b9c0468520815f001c56f8105006200740118029005e07bc0f8850f12b50056017801515ca02bc1348d33002a2b940578add02ea001c56f80b301ea08942ea808d15ce0ba462241298a0607c2057caed00062bc407a8add015e04a430486790c060054572817500c202cc11285d51fca3f6a057c01515ca0a9400184ad000e2b7c082802f1bb207ca00acadd015e0a9c00a8aec815f000c57880af15f6141456e8175016603d4112855b0ba9005600a8ae900062bc40578afb0a0a055400782a507362baa0aacadd01ea096c12f8ae715da0a9c3028128815f00545748add02ea02cc07a800f04c208940568d8b0baa04ac1538ae115da0cdc72240ad800e2b7c018802f011a023c57380af15e50056179866515ba05d40018af1000e2b7c0598031005e07f400a850515f602b4046808f15ce2bcc13380af8832086c0aa83e0815b2b74059817501ea3ab46c540159cae00541ce40078296335431c80038dba28dc0018503000e0a9456e80b30062008c014816b15ca0a9c5768aeb015e02b40ba816d023e2be45708adf08360cd40818105063a2f8c5738ae9034a07f40f38d990bbe0e6403b40af95ba001c0b58ae515d60a9c57686dd146e02bc0018503054a02cc00781e903b20e6c57441d98166199405780030a061b7451b81fd1b822b9c56e8007054e2bb415281d90c26022c1948fdc8c2719940ec827f001a318c32341e984be09945748ae70cca07f46e0416b8a36000a057c0030a26260457d400395ea00c405783ab075a2b743f8816b15f207a451b8ead000602dc0b68adf078a2bbc73385e90d1e10ac1f187c71759147601f87f1160610ac57983e30f8d000e01881e9146e3ab43f88add01ea048c0018d27080e179457d8e6712f62bba0f4c031015e14720b5c7f115ba05d420282f3000700c405783ab075a2b7405980f51d5a048c6c58d2700063d8a092c2e915cd02be56e80b301ea0ffc20d841515f22bcc57a8175011e1fc46c586dd1b0d001e56e80b301ea001c1ff841b082a2be45798af502ea023c3f885d4800f2bd401880af0756140c05987f115ee1b7451b8613024a3ab41e08ae90c0e349c0b58d850bca2b94039800703d1184e57b80b3024a181c6938ead1b0a0f042f282c50cb62b92057c6831a4e179436e8a37015e2b940b58ae915ea3ab4162c6651cce3dbc577416b805e0b1412e8612815f1b7451b86831a4e17943038d85075a02cc32d816b15d202bc162416b878a3ab40b58af48cb707f432d800703c91a0e57081c5146e049656e80f51d5a0492162cadd00c202cc07a868304be096c5768ae702e6023416282251b5d181630287b68d07008c014800f1b52035a309c98115f6147c0f846118836105457c848115e5148605980f5005e175415281f28a3b0f241d54399875a1c2212ccd81073228da12ac41715e508963f88af482e31474290858c816b169c7c540b38166091401781ef016602d457d8259044902d60598245005e3812059c245004600a4017800f15ca09241278ae915ce02cc6fb821481672b941278ae7048a00bc10d825715f61064579841d15e20d2420f8af900462bd41278ae704922ba412a8aed016a02cc07a8031003a00a416d8d8305d22b7c24081710c22184c34183d315de1db457181a10ba600f47258a3696030eb426684050d1e3a0a513c4cd160118b602f84cd080a1fc433e86890e0e18b41f1846108fa02e24e1cfd515f22bdc57d81b115ce094c04684070fe200cc00f89c307563dbc1e48aef146e017c56e8ead02ea35f473349c5880e2bcc5d6862d0a820d1c7e549c395f62b9c129808d0fe2030c20a83a115e615042ec8081146d1766266840700be0f044e2849f13a6270c21784b90bb128962a08ae69303101c57a4855880e09646d7406380c62b9c04685df19d219f232dc1fd1ec918b63f88af3175a1004214439b86660c92012cae503422bc4012862d0cf210442828981073517e669d83b70fe210440328253011a37fc2ff8d270cf2196c2fc850515ca2c7c1528add1c6e04a22fcc08d04a6104403287f10bf1196e03287f10bfe19e432d420b84a6082a417c3c115ed05ae7338aee801f2bd4007840515f205f4570400f95c22bd43f8800f15ca05ac0e2817902f628dc56e8adf1d422bb40458255054e3ab46d347f181c60bca386c3af1c69199607082f395c2071451b42df880a2bd2007c6dd001d08967f08aec8367146c0f8400f95ba28dc7568ae102f62bb40be8af902f22b7c068800f03e207bc7f18503054a2bec6cd86070d5e))) (q (q (ReplayFast.packedGroup 6 0x12340ac4063802a2b9404684030dba28dc1db8007049207f4332803780be389a00ac6dd146e001c3328015048a09ac57d826315ce2bd401b8af1076e01d45718407011a02bc5754037806e2bd400a826315ce09ac57d80d5000e199436e8a371ede146c5778e8903362bca01bc01504d62bec0038af504c62b9c046826915da091406386650dba28dc1d6807515c601b41d684070cca1b7451b8063035201a436e8a37000600dc01f803515de0dcc0ea406d800e0054122826315ce2bd4046814f15e201b407c414f8dba28dc28d819f038a2be207cc6dd07260f3203ac03d03fe01d42f3864904f501b636e8a3703fe2b8c0d48e9c80c726646ef401595ea001c36e8a37001e0054578840300c6140c28a85190a1e2bec126806d01f207fc5718aeb0c7a367459b856315da0ac456e85c50b1a05cc57c85db15e6105c24a8de081f3199436e8a3701f200dc004803f007a1bc45778ae30cee13fc0d486491bae074a036c6dd146e177c6ca852280c70054578800704de1b7451b800f1d8e2b8c01e81ff01f2179c3248d1503e208943cc40158a3607a428d800f083a1e62003cae9000e2bd400a8ae504ba146c0ec401595ea2ba4003806b001e053c00a840708022bec5798261012e035a00acae91f862ba4031801515ce093c57a87f10dba28dc02f820b011a36bc6da87b7029e001c035800f00da2bcc04b80d704be094e57682a715b901b65748063002a2b9c1278af50fe21b7451b805f00da082e0a7801515ce06945758ae9000e01ac031800f016e33a412f833301ae15ac147809715f60874579854106b1053e00a8ae7049e1b7451b8af50fe22ba4003806300be0ffc20d8415083a2be45798afb1a7601b62a0808d0a7d005636e8a37029e2bac0fd8ae315d201b400a414f95ea1fc4574800700d6018c007820b1bf2053c1ff841b082a10745718af915e62bec0478b0d04ae361412a420b95ea1fc4574800700d6018c0078ae7011a093c6d08db51b0a094c10580d707fe106c57c82558bfa2b72105cae7012e1d1c1058af284a72b9c04687f10dba28dc02f826104be2bec5768ce910a9082e2898afb0a821d2a0a7caf515d2001c03586dd146e003c6fc8741082a2bbc57980ad807e0ef45814007800e2bc403186dd146e003c57a87f1076e100c12a8af31bce36b434680ad15ce02546f98ae50ad610ac57d8eb104ae0e6c3a081fb15c502b6578806315ea082c0568ae504b62b72056c20b040a2bc403186dd146e2bd412a8af31bce19c433f8007001e01a412e857f015a37cc74a8afb0126094c2a083d715be176c0a787a2841709545798af10dba28dc57a83b7000e003c1058ae504ba1e640568df30a5a1eac57d420b80c61b7451b8de70ce218d40d2824f0bb615ac57d8ce90416097c6c8425b88061b7451b87f100be2bac1998aed19d20a9c7f28db50f6d0956003800f012e37cc5728af515e21b7451b856b15f6095c1cd81fb15c609541448a7f1a9d09562b58afb15ea1b7451b8257073607ec571801515ce17e457c84030fe2018c5888aef1d5a2ff200ac25b16b1001e57880630dba28dc1ff8015073215ac57d8af504aa2b9432c8fc105e614641ce8af3082e2be42fc8ae705ee001c2c6439d8dba28dc1db87f1001e379c6d6868d085e132c0cc8ae084ab08741ff86dd146e095c1cd81fb15c608d457385f9034a09521cdc6dd146e1fc4757439985120052179cf831aea090200ac0151e8d09561ac8af90a82095207cc3b71fd5018e57a80150ad62bec07c8ae50a0a2bc428180631d122bcc206806b0dba28dc00787f105e6096c6fc828f083608d457c8ae303f600f457b83c1099a38f47f542f38fe215ac57d80f915ca1414578850300c63a24579808f04ae1b7451b8ae70a82066c577834b141e2be42ec8af6833710341de8fcc80c70eb407c8ae5002a15ac57d8257078a2bd457782f3001e01ac6fc8ae70dba28dc01f8af50fe203e457284070336025c06b825f1d5a018c039419b95ea101c3f886dd146e003c5798bad138a0d1c2a084cb07aa2b84340819b1b6604ac73342f38836105457c8af3011e067e1e28aef15ee0eb436e8a371a7618b207ccaf50a063b44573800f0ad62bec129825d0f320bcc57886dd146e0ffc3f885f915f2105c579834901f23f047a340f98dba28dc7678ae3007a09740f8819f163e3b4402f8e9515ba2bac07c8f97092e2b7a179c25d03b22bd2162cd6903e1096620183af1c2d00965788ae504b22b8c7b4802515f5096612480650fe20ffc7ec8afb0832107c5798af9011e37f2112cafb08322bcc20f8af91b020d2404780650fe20ffc0d88ae7048e34ec6c941d983b210740f4c9c3036507666d4800f0f310716007841b038a09746d48798838b106c5748fd515ba3ab416285df0c0207cc0f882a504d2049c0b98aec82d707f43328db31d5a01da0aacaef007e0f040fe8b0315e617a434785df0c020f040fe8003082a3a247208aef16022be456e8ead02aa048c0658ea082ab02dc0b6851d15bd02ce56e81731bdd02be57b83b91b3a2bb456e8ead02e63152056c26b0a2a1e62011c34b12f500567f68ae0800f0ac4575400380062bc44de8af515c205ac057815515f602b400a8af9044a001c572800315e22b7403080b3004600a40e286451b0228dc5748e2703b219dc33c8d850bd2) (ReplayFast.packedGroup 6 0x9c5a9813314d1009e098812f14a50096144833a802b20841de8ace8023155404e8be0801f081c4d6400d880a05dc33e400b84da3ae2003c0fd02b100161fe84a31a6d000e5708003000e03c47c78ae88007001c06c86dd146e000c006800500223a9c202840700162be457d8ae501662bac7d68aec800b003c57486dd146e07f40028ae480231b7400780f3000d00160078ae900061b7451b80051305003e00189811f8500360038da900060a940068ae5016e2b7400380d90dba28dc57481fd1d5a18aa006caf5001726f457886dd146e10142038af915f6147c0e240058352001c06081f10fce14545098af08007002c0068ae500063f8400386dd146e35dc57181ff161d000e0068ae50016000c0958aeb15c20acc709400395c2001405785e70c92177c6ca8add02da2b7c005800d15ca00945748003001e0ae415d801115e200545718027000e036413d4015800e3a9c06080bd0176000c0d4806315de04a412c4011800e3a9c56e817515f21b7451b81c508aa05c2007c007000a02bc2ef863315ba05b456f800b001a2b940128ae901b2030436e8a370006003c75f8ae71fce068c104400580160034572801115ba001c06c86dd146e017c6cf8005007a369c57182a500e90046001808d011602c2006c00b15d6003419a8ae0801b1b7451b800f00da2b8c0d0800701b20304005801100e2177c6cc81e5054a0034319802515d2082457381e715ba005418e81e302da2b7a006c06d15c6068400880710bbe36640f28aeb0016001c06c86dd146e017c01b8ae10cfa0cd4006407180da2b8c36e8a37007a004400380d91d5a01c2036c6dd146e3ab403640b195be009e75f8ae6801b0234045800d15ce2b7c01381e480db004400380d9004a2ba403683290bc60044057406d804a2ba4008800b15ba001c06086dd146e003c00a806d02da05d456f8af915c23a9c05785df0bd2366434780b115e23f5c57d8bbd054a0c8c6fd81248163001c56e8ae11d4e05d457c816d15be004405e80bb0dba28dc0018455016203e428e8aee81f301641a5803508ae3472058c00715c23a9c36e882f146d02be0038ae11d4e036436e8a37105e01da036c02515d22b7436e897d146d005656e800701b21b7451b808d011602c45738adf004e18aa008c0070dba28dc0fe8b0e8017001c587800b0dba28dc00881ff03fa02bc57181a915c9004600380d90dba28dc02f8add15da05cc00a8daf1b6a180c0368ae5054e03e400887b080eb06a400380c103dd01b60058add15da05cc36e8a3700be001c06c80150cfa177c03a8aef01822b8459b806d15c500560058aed15ba001c06080bd00060234047800d15ce2bcc00a8ae30356195457780af00ea177c6cc80f9166e2b9207cc2a703c902be00380c10dba28dc0fe81ef15c901d600386dd146e01a407c401580162b7457686dd146e07fc00a8ae5054e1cc200acde300172bb400a8ae500ea02bc5778003011a2b9c0d8808f15e6001c05e865515c6002c1528add0dba009457480f300da177c30087b080db001c061806c815f001c587807501162b7c0478af3011a2b9c00380af01f33a9c57040af81f236540d8800701823b440d980ae81f31b7451b83bd000e030c3448ed115d6143c2d482b10b1a39f424d83e31add01d656e8173000e036406086dd146e017c33e8daf0bbe36b457a802500ea2ba4577806903fe2b8c3f38ec7015f2bc4281825880eb2b740b986dd146e017c00380d90cfa177c06180bd0176000c0128ae901e62bac15882b700c62b8c036c6211ede2bc2031c1a91d3100966d48006802b001c56e81db15da0364001800f0b561c0c1638adf0532055a003c02515e2018c003841b1a762be2003caf5004a2bc403586dd146e001c00a8ae503fa1994007806d15da3a8c57380750a0636846cc85df15ee3ab4714407595ea009457886dd146e001c00a8ae503fa199457b8ead078201dc720815480db2664031caf500c60094578806b000e005457282490dba28dc0fe8665001e01d4573806d15de00fc1de80691bbe177c047800d1b322bcc0f284151d46094a036c07515ce025457a8063004a2bc40358007002a2b9412486dd146e199402f800f069601b46d7808f15e6105475180d715da099c209802515e2023c57984151c8101b603a8ae7012a2bd40128af100d6001c007806d015e0eac75180d715da099c20940af9b6a1b7451b805f000e1994031801515ca09240128af1082a2bcc04785f70c1e07f420d8af91d82190c13f832901aa01d4573800f015e2bb41928e6d054a0b6c17481e515be00443088150815f001c00a8ae50492199436e8a3700be018c0128af1082a2bcc04785ff0d62106c57c8af5083a2bec2e284bd15ed01d657a8063004a2bc4003801515ca092436e8a3703fa199402f800f011a06946e08ec91b5e140c31d86af1b6601a4577834b00da3a2451783ab15e62bec06a854117e208342b0832905f6387c576406d8dba28dc003801515ca0eb40b54069807e0ef47f5406395ea0b7c57c8007002a2b9412486650dba28dc0fe80b315da0094578806b080e100457d8af3012e346201bc11f15b9009657a8393000e005457282490dba28dc0fe8665001e3f5c01283b708062bec0318ae7012a099c06b8add00d21c8c01b406380c62b74034c003001e05b40ba8adf15f2)) (q (ReplayFast.packedGroup 6 0xc8e191825f1d8914760a689348a330cb46e28dba8a1f1b9c49544f38fb605aa278c5891b55046e0a1811b028d133e5078c82897b07b415e4485829a10cc2428d7e896f05340e94283850615b224dc05909fe37b224bcd411f91125606d8ef2806f00dc401448d901a043449444578b3a3cba22ac99b0ab22672216c16b11ca23e44aa894d0b3a1564797442b92b227e2209c9ab0a9626ba08ec11d178d0ffe299882487df152c0b543ed8b0a117a1f0c54d02d50f5e1e2845a878716142c587288207040c0ae43a78222044c01a42558b3a09521cec4030e190e6e06d8f8687330a2411d439580723e721b9c12f1ed90d06164834086b316e46ee43258b260fba18ec3af0bdd0c1e2a88f1c85ff154478f42c3825e33b215dc54b0da90ade0748bd88567163c49a429781d2029a13fc0551abd09ee1338e6284ef160c2e74015802a20841dc83b507622b1a00ac01504ee0efc1dd8acc84ef338c1e08ac2802b00546724269981e333a130c26903e9095e1b684671cd5067623a8c4e82d7254c0b5895104ae24f413088f70b72165c0ce827b1cde09dc37a86fd0962185c35c893304fe0bec471805d1f7e128c0a584d5113e24641f6816484ff098447b816b12a21ebc13dc16b12a2067413088f704ae24f423389271632233c72a8d0684ef05ac15b895084e73ad4728416b84ae24f40b5891904e6109413b427384e609de29b890884e70acc0b5891904e6249c13f836504ae24f42bb84490d221ad426a427382d6246429b890904fe128472d41c38c9a0aa20b5c27b04c2095c0e18197109614dc484880b056601bc54080850cbe020c02680c3004205aa08ec11d09a1070e2c8826111ee095c49e82b30ef21df42d185370b6e242429588cf1296212c2d081e109b612a44938369057610c421e89e51cb61a5434c8691060e1b0c36786670d6a0a5414b84f50cf6142c198832d099e070c1ca827304ee0bfc2e842bb9ee23b3464d42b384ae24f41598e5b0a6e14c42958909128a252c232892704d60b0a159c53704ae24f448484650942249a130c2b3128a182c15989450a66095c49e8953121211c41308933094624646a289c684c3095c49e8953096211c415d855704c10aee2b689530566251415d852512961674298895104ae24f4299890908e216bc37a86910b1e307c3bd877f0512348418e835f09f60e0c1c08377124e0c0c7a58932863b095c49e89530566251429889510b1e14cc4848471183e0a246908285057614944a5859d0b5e1bd43528c011d2a238c25184a91266249c16fc14d11590aee15989450c16233c4a9859f0b1e16c472786fd0d720acc4a28257127a0aec23887728577095c49e8953057612c449984a3196e348215dc25709a224f2159c2bb0566242429b895104ae24f42338927095224642a8859117f21aec37a8dbb12a50aee12b893d057625445fc89530b2e227c2a88919063a12c419242bb9762212c295894b09b6095c49e880b0a6e242403782df123212a415d8926864b128c49942df884a0b7a18ec953056f095c15b893c85ef0a240f18f4285bf1d9c1b383c28567095c49e847108e60acc4a8419d895a254c2cb819c858b044c1bf845285770da4086860c833b254c15d894b033a254429b85a30a62251442582c505ea0b7c40582f7059623dc17d88e301630a6405882ea86172c8c3608dc885ef095c49e890908e601bc26d88cf1caa078447b862f1112134435b86cd05c73dcc33d42df976216dc6d142c592a60aec4a5819d12a214c44a284db109614dc48485a31ab21c5c38c871d0c7e193436686b90ece246416282df10162ec42db88f7119e07846a18f370a160a44471839305da0b865c9845e85bf242412b82df12790b1629b890904ae24f4162880b05bf11cc26842c583062ec42db832501aa31020cec2c5121214cc4a282df1096163c4a58257127a254c0ce8467124e12a47698918833b06746b285570dea18fc5918cb711110b7e4a988f70e260bd472a82fb11c60b6e14c82eb1da21c3a162c94b04ae3d7c49e42c38952246215dc257127a14b4295890912a211c415bcdbd1cdd0ace5d8880a851f0e8c131c5a7086e116212bcbf9094e2464131890904ae254413fc5310a562514135894a84f714c44a2426b8b22136c2a88d1f0ecd095e1318909094a129c24f8927123224cc235836506061a5c37e825684c7129449384a7123214dc4a8852d0a66252c185894484c306744a9425b9a42227a12cc72b058d095e7378952802b0054679425589be15642844253813a12dc119424f8aaa1aea0d0c1a115fa2bfa112cc130f5108367de835484173e0c0fa826905d5082616082c304d20b120f7c4db1d0d07a618782991cf5079e366867a83cb156468041e383a2374c0ea41d98a963cd20e9cd61038b1c5c32886a51e520b8a0d8cac707ce2b120d2c73917b5068604c8afd1782089c5e7419f91fa0db447f419b924a0434404417381d202a20b5c4a307c20ff20abc0bb018a06620aac6ed0aea13c2080c1011d3d05462a2865305c1053e7018cd905d504a673b8d62824b03f40bc8158823f03a407cc04f014d03ce25886b2817b012c04140b79e4a13ca059c54b1ddd02c676882c6815f0a6471140758aea340a038c43f074e117a036c05500960512031c597126d00f6018865c806f043448f4027957a) (ReplayFast.packedGroup 6 0x11541954295808a232425f8483008a16ec2d6829505fa1d5c3a1882508ce14a44b542fd808a153c43a4295897e120c02285ad07fe087425f848305fa01142da86f50df61bf437f86910d9e1ae433388bf0eba1d7c46284d10a660a543d78331080a2304213824b02ee17742b1844908960dac1b183af021614942e888cd09c207742cc850a8ac710cc25188c6890712fc0228821090512fe25482fc890701142dd889d0ead0bf602282fd090623242388cf4890701142dd875708ab153446142fd808a0bf4195c2dd11a50bf62a5854d12c90116022816a82ab16c437a86f70c7e055214ac46709a9011619584830b3611542d886f319fa129c0228941193e1cfa022c32b08aa120c456859b0b621bfc33386fd0d721bd4348861708ce14cc72e84d1065a0cc43a884d502ee0bf43c3890d01ca10142ff86b1097e275c2198563008a0d8c08585250ba2253c14a86e8919f02540488240915b12a4456448388aa166c2d886ff0cce233c2a587511291115619584a712320cac25485bb0b36252c47d85b10e861bd437986a519fa1154241852512a1120e29d88f1090623ba22ac995132e115462b49518df61b3c47a853f1075252e251832a88ab26842928454928b137c2ac867a8657166c4a585b10dfe199c3798cfd128a0cac48e494b8b76166c3a1854d11d525162cd85b10dea163c7dc454195722afc2a08aa0927b038c03949338cbe392c12149278d0a23dc1d349198b3616c437a85bb0b1e3b9447949098b7634f247bc29f04220bc45f4800691c7152c78148cf8b363c0a45ac533100d22b62cd85b10dfe199c3a8892a914f200423388049143084436e489d8a96232a449cd1b00b9223e58f8f7b0ad92226060828b078608ea3ccc83b038221e23b9c7991281054e01481528ce7138c3b9425788ce095a308c0e50c2101d62b78074836b06a40da417f82fe19ca2e0c4c516d1150e1738542864b16ec73241558b22055205bc553016d09461b28324816716ec05940758b8201d20dac01f0369069e12881a690ab152c45046dd9c1a1b72425c34f00ae0e3a413c46b08ee209a0c1c1831d2120be42284671081208646484671189202e18088368ef3305c50446c18ef20e620a9c031003a1b74360820f02a6035a3f8c2a10882054c08347d796ba1f5c5f547e78b763cc42338a148fbf27ec2338a108fb703a411f47d98fb2223c2a688928fb3153c2aa89b48f97045c00147c78ef208ea3dbc33b067a061434147b181d603e23d5ced10f551df6220877c8f5707c412e823a8f47166445c479991ba0bec478478185920c5c15e477f913a119c44c477d8b563d4a3bdcee300b91de6197823e8eeb1b543c9477389ca133a3b8c25d1f2d1db62c48d528ecf030c06981988dc715341e886e28ecb3b44763823a8ec32c540a0474b9e2205aa3a3c46f08d61ff23a0c5970962229a005c18d0015094e2aa82528e730c3c19e47318b7233fa395c5b90b762872370c31701ad123e1d18f9e86571cfc247832a838b0c2437084b1029a0712394c54b1eb5172e25885ca8c0708fc68e86028e471644778471d840e05aa389c6bd0da23c9a274c43709d11c360608d128327030c06981928e071c0c38683e707ca2cf2386ccc907d62cfa033c06715a20f941f58a448e072d0466983e9199518be07580a880330064317462d803218b2315c0190c55188600c862084ff006413f43a780320e9a080c019020113a600c84e88c530064314400b8032002a378c0191cd11b9e00c8dea8dbb006474b464580321912189c01906251b5600c89f28d9b00646c146c18032385235bc01919991ace00c8ea28d5f00645f14699803237da34bc0191bc91a5600c8d188d0700646a740d78032035a01ac019006910e600c84388d031b2c33d4361821a1ff212bc36d04ae15c42b9830506c109ce233827287230f441c8467986da30f233bc9bf1e56272a339c2e902b506c619b8ff080cf06c4520401980ce00645fd4345868a0dba1f6c58b07d919962a687de8cbb2e1452881fb16e5196e5e98b96890f29940fc8a6280d704cc0988b5080cf1e04035859900cd01ae32d877480cf1d940358067079a0d7c32e8771090e05aa32ec5330ec9196e29687648cb316f437646559c660e6a12bc55104ad194e2a884db1689190e0ff8a9c8a8709941e143918f160e442a1463d988a08f231dc049010118d6590816116d518ce2a08caa8c5f024c65c462d8b56117c641858b0c55027e20083e70852362404f462b9dfa27c2310c3a708a5184e22d843d0991069639c81a5160a0fac5f24611880e10ba307c04b03a9182e3d48fc90a0118161fd8bd88c0701440ea45fd99f616322fcc5b90b7e26221edc41907b517de0458d5c899f133c68b45f5909e17be0e0888c8bcf16e413545e3950a000a2edcd291be1176673b81628bab17544f38555116917562a985511145173e20c87d88b8b136c3b341438b8a050c78b89208b8b1ff44028465100111a608b8b6c828711cc23488fe820b05740ad81050062034c1d584628253164461e411b8b7e04a207fc143023600bc22080ff0bf6354a2d4c34b141d15fe21b85fa8ac7119c3b044b785f612da2b0c0ed1c01040e081815b02fe39ea2afc58f1879156e00d8f928a8b1adc37b8cf88a7f137c33d452385a6050a290c5690ad9147e52a813116a9))))) (q (q (q (ReplayFast.packedGroup 6 0x10414481050942082672d825883d30b240f4410580820a2410481050a8e3d143b68500841304142a385010b02010419985870ee216241634105820a151c0208edd045e125c104828503e2085c186c337057908be08284970412010419c82178a8e18bc2558797169e124473a4105845e35041048cf7008203c419c83371dba0d7c10b862f0a8e0a94142849f162a07c440d873b1952330c08284e1134a0c34608422f9a823b7424b820900820a341428b1503e20d7c317849f02ba206c39d894f14da219a104c0410a8e3a546aa81a39dba1ac2020c5250082151c0d18209094a08bc11d80250e821ac46ea422f8592090c0e48f19003e3cfc0534209848608242c085011e7e2f620d1c22f0e02068c0e483428e03151c1a080410c471294290c4a104f310dc2d58f1a845f068c2a382c9045e305412ccd210ead041608285970f4508be187833f0393120c6978520834712940204105982a34843a140dd861e375202dc2b71669010602d8547020a010411d81c9034603720e4c2c901bb3d1478c8483043501062a3810501ba01040d1cf451aa6162414e85010c16226c0a240dd8a8e0b24020cf4504320ca4054811709de2cac7e9800317022e545cb80410346091c06e827d0c8e188c0e441058b560414104ce9504220c3c14c87ab058d04162d58e95061e0a6412c405b84f2151c280858909ce1c0402d823b17e615b202dc54704f214042c485810b0e082424f82790a8e14042c487010592045c02d858109e2056c262810480b7127c13c85470a02162438081170a02139427380a91e7e021402d8035045e3c2c3ad4701861e1c0419d473985920b92380c89f0e0109e679f8bd91e8613ec2a384971a823b7419480a9133a1ce410c84d31eaa09e24cec5470152127c24b85ab1dba0d7c19482c91eaa267414c821904f1267672d858d08621cec4a785990b5e1bd434884491255219e32d88668e77165c73786f50d221cea13ccb2b1fa62e5c52f8b8104f22e524bec817092e0b240a2415f9232057a3a0c243056e0d0a39cc8b30e7206245f7470185320c3c387454792fa1d0429285470b5a2494487853312d2127c48f816b0a9a0f44380892a92fb151c3a0897d121d1d063a0899d08d633d24cec741118625f60b5854d13691d064be85250a8e3d140f982951a4205ac3a082891e8615343a485d1107d25f62a3897d136a16b4299896893370b74486497d8b361d042d786f50d2214cc4cd883f107a0d9424f897c93370a542a38f450e8214940f9899b05123d0c3a485d0933702a4785891d111a253c04e81e1165d1d060b5852508d614cc41e890703c224346dd8f1304a91c460c784d88a8f14cc2a340ef81de090a2a3c711052a26fc25285471192230423887408a8f129414a89bf0b3616c437a86d313862684292839909422674102899b02d615341e8854693871c4414a89bf0e833d0c1cc82890cbe3e0c2e84711894a1c44422883d107e109425088430e82213a4dfc4a5135a26f669089b597f21d5a4d6cd210a4a26742cc89ac935f3b840b549ad97f21d0a127c24f107d1d1e3a3892493570adc0c48191066a1404729858905d926a660d87429343244c23888fc933b241c238893a933724b42388900892b373424a497d8606210a455c75501f2030410d489f9da23be244dce4b1e7e2c5244ccf470ad902a605489f512f91cee44f873b11320c0c44d854d1155209e41389c108de207242fc7d908d62262418c5510aa620c2419c8330aaa217a4cccf4f18b907ee63f8c5303f62a9a4cbc50d19052656430809d10691c963928a9903f22ab214bc749052e05024c4cf5905751c4e3898cc6930f2fa40ac49839a3a391a4c0c1c112a51a0626e8f5d0d01194e1b6865292fb18bc2b6473b913215542a7830313b902de26d80b68cef1cec33b497b8b2237a24b5cb1d16cd0406080845c916f178c5b848a5914a22da4b2c57112a5142626d850892b7282c4b98a1f1352280c258871e916f27a42aa88b692b316e42de8a068f4f16447d147a5931e27541ac89628b93068409687a68b07035475d435d8b0616041ae44458dde38b476a86c30889070e2cf85c903861c622e3c5b90b8d1d567db823a8e771e944ac89f6845f08bc39d875492b30d941b489e68f4b0d9c1b489d88eb31d6410387a491a7234c56049538b223b623f3c5b90fcd25460248d1092970d5422f44bf897e08b2319c0bf064d142e319850a8a8315044a583bf078232ca4a5caaf07762aaa2a0c541156124660c0845a8d07131426186828cb7196c51c48d399c20ef466e48ad869634b21d9cba1174a0ecc5d4489d981a2972410cbad1f8a2e8a3ebca4d03f2293a3bac03107191d7e0be8db68ebb19cc28046e997ce2f7c53746b189ce140232dca3f03f61f5a321cc9102622f2a319c63315360efc64c463387820eec54b45ff850a0ccc10a82ea8ba317445ee8a8f03fa316a2e8cc850c86311a2b1ca8f18ee0edc63845458a8a07f432d4545971e04b45e64541940232ea285ca9d19360ef465044e198862cb41118c7c897f12fc0fe8540897f328c3198cae890703040688194846b08d4738411b8b26046a22ac03b0072000a134c26908aa301455d445598120ebc55a444b81aa36c20ecc59103b10ffe3788774865716642cb87de85fb11c42a289c6852b05ac14a84a7008a) (q (ReplayFast.packedGroup 6 0xc4108b7516e62dfc5c18a4d16fa2de404489950f72228c16c833501c221f41388b77001a1a2203ec4190a66045c1b68537079a1234076874900fa15ac00e802104861c841ec8fa916ae20845c1866f16f91066299811706da155c061841d0832064c29b86c11e8612342b5882100063ea44f388a313da2dcc11087128cdf12044ef440f894e127c2e784d9056e129408b804b06da0eb4265856b0a66090c29b88a5004612347d48b7b16e62dfc5c18a4d16fa103c070866f1ecd012e2b584a5094e1364299872903a214b47e787db0356075402583cd083a380a4dac4551c7d0ec61d88f6b0cea1a7c23d48b789323dda2e4c5c90bc7178c45b4961803e3e52287c11712c2143c5ce42ff923624a449a82ff128d26b62fa8948935706f412b498b931600920a8c30902a126a62c889048ac7158c7c483c1076a2a2a4d2ccdf175526860768d0e904f1294413499d8b6236ec4ce48e9802a242a25bc901121a23a425b88d4933b16644e7498b85aa0b4c0c58b348fe727243f9496d92da23a24c0c1cd039600d24bec45500e525ee2ce85c692cb14cc4b285011c9615b24b2cdcb0ad9254e3ed8b3492a303a419748e3939a27542ac89d091571e6447948a788be116c21e8d30914b0f2c7aa489d9962325c0fe8ac0913701640298c5090d328144b781e110d1226643e8f2d07a521f620083e50e0d21c63008d95081e38dc066413382662f44098c13116990b0e5df8b4b10e20b0c53048719696292a437cc27162e308c3138c248a3f2d2428f8133025e29aa432cf83163e08f242ccb3b05d91dd600e877481df38440778084887310e422943b7947218d41db87be8eb31d643f5483590ca216c439885910de20d4511887084a7225413a82528c6b18d45fb486792d61e5c1d887be90bf1a5c12148338f520962418ced103e23dfc06087c690330ddc1c184fb0daa18aa140c01f039a028c14047f589ce072c28047e7807a29ea3edc7db0f8d1ede32f83fc8f5f34743ad47a3853218aa0dacf7f036a07c23bec62502e61df23cec4df06491dfe2128d5a8efb32d40a440ff894a03fa182c59106d20c122f1c0030bc6089c5c847719e461fd21d9c3b311391db611f824303560372329c369121d0a3e3ce828e8aef1644329457589520e2c22944f789b625ea222c5b912a50c1622285750aee0c1427b475b9d961d52335c12902d50d1633583448e8f10fc01a474582fa3c6a3a0ced703161882068c0d101a615a239dcedf02d50aee10282ba8e730b54012427f8e5209fa23ac8a708de11d449047298066359a380c55313011b8e2de89368ae705ac60d88e28ae314b476b856f890634bc2b48cb6889b00c40ac43f1998e05aa1f0c1e112850db60aa804104f20caa12cc25918a10a3e1b6844c82ab0554279891c82ab0f842a882dd0b1e05541b3890d07e21d0c2b98599129e12841478937095a34140b543f18b7a128449b43e18aa20b741f881558b1e05542b8856f1de10b9618782da84f30f8448a4105830a09e207fc0ff020a0b92360c74917b20f32319c0310ef9188e2dd86e28c430a2436045bf85920c3c01244919ee60c821f8c36d1255095e2488041129224741f886211282095c40784750b6a1bec270816a891f32dc2ab872884af095c4958551091e239c5fc81e90aa226a2247c58f0b7e3b9c3ab87430dea11c460d8891091e2432310c49107e201044a4816b123a0e6410284a5125632dc1b685570575151e0608633067d12461f88547092117be7828c568a8f05ac6dd85198df613861448f050e511246020891507c20b7203ac07512ca1d0a1f8c04109220fc442785ef00ea247444688a50b1e347c74687451dfe253a1f8c3f1092301044a48041110a165c2dc84910e85125e1b6836713810fc61f882dc8923155448a43f18aa6154443e4341906220ca195c2dd129101062928040851b16ac2208f1a813f037c04f4259809e22aa020c547008214cc12c4209886e1882020c28d0412125c02085470b5a0cac2d886ff0cce3d1424882f50a660cb4414428d8412127c7a280410a8e124417a8341051a0cb428c86630dee16c42cc83f10a9a288224bc9b50082082414685471e8a124417a87ae89231eac38782db0b1222246288bd90a010a361f088ea8413082414685ad137a14cc40b4209893e0a34299820910be20642dd87430b321d1a146c53305190d0672d8743062f165c4c5428d851a26f4195877f062d0a3614680410ce6140424b889b0682050422d8e4309863eba18bc7e70e850a363ae889b062e3b7424b80410a8e0504386876703e239041464317892e010444d8341062e05021a0ce411c36226218bc4d708b50a362d58f570e1d085e06a8d6c83930f2c28040418a66010207fc2c9031e03fa020c1c90512010410b89ac850b0e141bc83fe84b32c647cf8a0f0ce60de4280422f818a0c5c3db4217894a010442f822f008207242a385ad042e19cc1468284842f151c10b81c984b2151c1a084910b5610dc29281c909420cfc18b8f1a8923129412c43418a8e09641a0862284b3096411d80410a8e16b4248881709c23d145f98cb689c3090c187833b13560cfa248c2430e921ce44be875c84b316b4020825912d10a162808d0f12f909662a3804110be1ce4117c2dd104d085e1648104808314940204105831e134c4a881468083) (ReplayFast.packedGroup 6 0x30746958a9507360f04647403f8002132c032827e80270f8c1fb8069085100060308c89191e09ec5e5800108060f14645400180c2322402b803f0026322c000816d01710d161f38b2c8027018464483c504f500066488c8f04f60eb403280010026177c17f893d15290bfe69a8c1c8027365430083970026048a030c061183909fe7d085e90d1e09fc3834061991e0184649840519221334032800d17960bfc0ba8c03024a05e423e8195097604dc3558a951b663e8217fcc8f179609ec0328df105fe349c64585e51f420f2454a4061983a34d460e8bcb191e019454a8fa10bbe1804334806104410bfe2ed839c84ff00341f183eb01f22cb213dc03f1c1e25a464842718c762a5205ccc3f1805010e1cd8fc7165900fe228803f152a323c5e58065191212847d085df0c02010a01fc03f0171091e00683bb0782322454a8057010102e66958c1c808730746f88125180500fe01f8c8b09520eb46488c8f0886019400680f9165a010c644837107962a5459880b91a4e1a7c6468479099a324c45b8c031be22f2a021c39d00860fac1a2403f89520eb4647844300ca00341e483c5152a3224250803f1f42118407c85e1191a1c0c336824684973e841f2834717661782123c34706dd08866f88c0281730ee41a48409180e0e6a032cc8f017204ac70880648173019405c8c89025600342f8417f87ce343206ccee904fd02e60328b2d0256003404283c91922189c645409f880e101464a864519250186092847d09320f4c646400d881e0f3c54a864300c202ec061800d0182307435b8c81079e2a541ec8edb043a089c1108c431cc631f2034c401191901963218a9480c3003464783e307ce0fac6468f7d191100366478c93001a1334648400d991e324c20283d900c2322c2058b2d183a03b40788a95190200e40328c8d07ce003404f8271160d01960768a95007203c46408065191e10141ec80d900d210a4583868b139217b4375821d04420bfa034cc8f01860f8c1f58d511911019664a824b01120194647840507b2036412686110d1219f40ba8bca80c3323c649840500c205fc6468353072a2cb407380eb152a320412682470172325463e868d07b636cc05083f704f632244e48068872b324c6478405072a17cc34780b8872b324c03083d102fe3234647840504960d4c1ec824d0172325434683db1b660f8c1ca82710dd505fe647840508321a2c33f817f049732040788c1c82ff323c125824d048e321c64a8c7d07620f4c23e848102fe300a20cc3d9191e036421483e7165a03ac7418c8080c30184207cb2d081703a460e40b987b2323c06c842e80c3323c649840507b203640448bcb00c205d405c43b180463222006ca950072017c6408089191e10141ec80d901820f9c04f8429160e08741108689139231f42fb800d1d6e300c1748c86817319f405c868908fa10a41f183e707610f666478c9107820f4654a83cf81da30721d8c46119190d8676d87cd043a088462182ff84f631f2147c76d0675083e1b088fe834b10cc42a415382a6035c0ac820f05dd06362cf83090b9506262d0859d12f104861d68501002a139439b407d8b1e14cc292899d0fb236fa025cca1197607f4569400b80fa002c253804b06da12940c484d9094e012c005836d0ac2005439b80330042144c20e856b039e380c3ed407d8016012c25388fd02d615344cd404b8016129425384d90aae012c0de81210ac201f4298856b03a21f6c10289050e2605aa03ec07d031313fc1c3407d80fa0052090c189009606f424f84a5094e24d448d8929024210cc147816a8313012c005849f094a129c26c8947126a246c494890b08660d9409086191116072c2b0884d0ad613fc29288310a821f6c00a850b03fa374423080668243129c48d84a51252002c4858365093e24d421985bd19ce05ac2a683d10e7a1c2c0b08b328097012c0908947094e1294005804b024219dc24f8557126a246c1c8816a8243002c22d807d8e6e168c21f845c809714c425384a51e8a14944dd800b09b215ac485804b056e386c4d082430ac6246c426888b0ba21c9404e83b50772291a025c00b0a02139439b8d8c8017069409084a7093e002c2e784d9056e01f4095804b06da129426581890a66090c3a9853700460f2c7e48fa9152231d46398c7908aa102471f418989b201f40c6818f031238ea0d2c4d9094e002c15b804b093e12942b5836d0a66090c29b8fa905fd0486253849f0016173c26c82b700fa04ac025836d094a04840c4836d099614cc3a9853700460f2c7e48fa908162a2c4da8c6e83131364253800b056e012c0c4412182560eb4265847b0d3636544388f67024206262b58242824314cc29b8fa91791002e26c807d031a2da409584a700960db424f84cb0a66002c29b83cd0d8204f42b582431f5231846338c5f07623192005c533031a0db420e800b119e1a6406b82670fb5002e230841d031a063c1d681731c7614dc1e48fa90f0a002c06b826703121c0c09c8121104106264f38edf13d9048609580670e062ce4169897d034a0a941e785df01ee056c3008bb7024101f626c84a7094a012c2078419022e0db424f807d07b215ac12187db0a6e14b41e482671da21a5c0c482d9004e1fca1ecc49f094e1364252804b081e01f4230856b02e614cc08b836d099614dc1e4848d1f52))) (q (ReplayFast.packedGroup 6 0x1fa43f685590fd5004e78280e30a6214cc26184c50d3203f4292894d004e05440098a0f1c8219cc73c40138026141461741518a4a129c12e84a5036903f62ab80fd0a620b4c08cc2d9094a0462092c25d036904662928533004e18cc339860b12ca050207ec6831e09038e29980e3098a130c34c40e38a4a129c0208d71141e372c01384ff094a089400a87d90586050416e881c807f05ac2ac8954804f129c071803f09ae002c2b68235093e13f4298802705a60b640c380fd06460abc15a85fd05e103f629880e3007e149427f84d7001615b401382d31efe01761a88e74804f038c292803f09fe135c005856d1efe08d41378951094a127c29985610a62009c0c38119129a017407e8123057a255a091c2eb05de0a845f7405d85ea0c8c07b805d0e050466298803f09fe14cc2b0849f094a254426b800b0ada14947bf80e3004e061c11a829502320c8c3c681448233038c14a803f09fe135c005856d0a4a3dfc15e40278326045c0d883dd0e06009c15e8295103d038e26b800b0ada00fc25285330ac213fc298818f196e0cdc19c81170a1e038c485848d1731038e252882717fe1fda03ec53300fa038a01fc5310a4a1294253849f007e03fe673807f129903f66628cc11566330c1e088e281ef27b44f789930ab216745af407f9236255403f893481eb031c064856881c721745fc89b7112a263c04e8275145a094a06fc4d7001615b206dc771100d03360758f3e819712343e540c5821a231205cc14d09a2059424484af09660cb419882f9045617aa04fc2c901fd01fe311816a80ef052c17a8b2680e705ac40380698952128c253880110060694402406583c20002030c531100d011e1aa845880870bec190403f894e0db201dc54f040e0a4c0a8400d8b320622004c029005e18b2003c0c5030213c401a4001983a00041f1800d1912323c004804319190006032803f152a001c1d68001170e00ec64780e300e617a434780091ef23232006cc91000e0eb40008b87007e2a5401d8009191a0194223824b191d001e01f8a95000e322400683bf192100360328001000e39fc5c38c891922111c40a803f0289001e6478009191a004c0118c95081a00fc54a8c910782003464984cd000d003601f8047183a0004006817d028a0652023c4cb007e2a546478009191a004c0118c95081a00045c3803b00ca38fc648403f802600fc00983c900022e1c6448009191a323c1f28c91088e0eec02387b71365011e0008e7e800f30740048c8d00022e1c032803b01c6001c0398c890bd21a3c21483e300870f9c15b8b2c8073107c66c4013991600246468bcb0072010c7b38013191d010e0008b8701ee002464683490812019400686710cea19fc69383d51f5603346f881c7054a324c6018c8701261a546dc822c8073323c1f18009191a30741f383e5165a0adc6444013876a3242004c009165a004c0238043192632440008b8700ca003405383f7191e32241dd84cd088e11e40008b870d36180401c40138086004c649404380122cb41fc804300423b8a021c009165a0034053403986e62f2a004cc1d007210540008b87191e05846018bcb00122d0c649400981be1014004403f801a3f7a01ccc911916323c1da8c8b192200045c38065191e037c0b08c03179600fc0218c93099a00e2021c499082e348a01fc065099600e46498499019600c468d4039880621c46fa4013992200045c38a95007601945138c8e801302240008b8700ca003407b81751b16091400c8c1c800f3e846ed887c80032f2c64782ff152a000407e8c03001232240328e331f4100060048c891922003400083ad077e09c2000cc1d000e300c6488001099601940068df10c12349c35085e508f2110c0098d251529004e0328042800f002464480071926004c09284a1022e04dc54a8c8f080a00fa009c00709b20002003c0010302032c0038c8d094a11f408b8c1d0012322400084cb026e323c44c8a948013323c0048c8b1922019400683b500261a346d98061191a00e4596839b00ee2a5201cc3f701f1004e0048c8b007201a464883b50806015c00084cb00ca0bfc54a80e3002610a459683e307360e3c2f2869f09fe0db423d407780ee1c52034cc91076a100c1a68119191a01843468069152a01de09b8c1c80d3000426580e300260d14214406199220ed451e4039991632441da84030002132c0068039069a12a46468bd9165a037c0bf40398886322c64883b508060004265806508f21a6c34e8d950d1a3d9c646845b0982105c7bb87e507c62cb406f84288013015c648800109960194006806100122a541e3807f1a563f242218bcb191e136412384790d3617042608601000e0882004cc8f00122cb401c8c910002132c032806907c60f9c64684611c7e10142608c9280d3019464883c1073617a434785e10bda036c00084cb0852101c2008c95191a025c1b08c81013e3072004cc9100ca00346bd80f907ee0f8c6478c8d080201a454a80e30782004c346868b1b6619fc7cc807300ee310c0048239046e0f5401184be80d3015c00683c701010186032800d01ea03f45e58c0302da018459683c5024618243478013162a2a52009cc8f001a03e464880010996038c1e0801280c32f2c07e8c0300ca01841d683c70caa2a52030cbcb01fa300c0b680f5192201940918d270bca) (q (ReplayFast.packedGroup 6 0x91c02b4101807a045c5078f8080af015c73f81311c1e0b3c165810105860cd419c851f03f601ac0fe8a5f14920a9c1108951094e050a110ce8914b6295c00183e907fa29741dd895c8203383c167806080af168c70782cf1c82032406180d30836015c22e8bc3086e33ec24d81fb0672181432d405792c2015c08041318b46383c167822d046e0d2c09882211f2104c670782cf1eaa04c211bce0f059e3d542d182368263293c5c7813100c108b62d18e0f059e08e4116823780c208dc125cbc5022d08b65898a930f1e02f45c28003045a089c5b742398472091e042808301863f4211cc0610472283c11b8f81022d08e601e8237949e04c45c7413382661742116cb8d00062e2c18e8b88845700bc00e8d4d0dcd089639b8cb68443133c79e4207840e0efc1dd8ad4840f33ac1e08aca84072de45c083bb16fd071e0e38f848403164442341ff8ef2305c2a889e283bf0a642ff82be80d701ac5338ab080d701ac2a2413383f604cc0ef812f090d07ee32e87d703fe07f45b741df8266299a0eec7bb1575076e4378c2883b322943c78e7e83a73aa44f38a031436188c50f41c789521dd20dac54b1e0106c60868840834b0d9c329419393620182096cad317ce04b45d7406980d21dea004c01d00110586538886482a3164433c412184da0a0a081c3cb126503fe21f894a81f715541f940dd8562227a058ccef12e101ce27f86051e85012e058812b024a24fc016811901ba24ec2cc804b127201cc254816b08ea14642d7404b8a6600b408c8f73023202c409580ef024a24fc4818477108a01bc56d8119005a049449f8903009601047a183fb0241012e08c802d024a02c4422893f01ba240c23b806f127616642d786fb0c621bd4369869105120ca410e876b0ede06f427f8e09040608040ef81dd01fe24840258ac901ca0dac1b1827d0dd2191c07d85d281ff037449d84a1095224b4489816b09be199206ec525024a24fc01689411b761bec08c82891272123c0b540b1900a049449f80b101ba15cc0a840dd824a24fc08c802d0592250401282f5092102c6092893f005a02c429980ff127102c64028103108a049449f893b01ba00b42b989390232095c46481e10162055448184ff034a24ec17a8125127e25040b5855906410376092893f023200b403982c904ae1d0449c802503960372081c119005a201448184a902c224e4251812512d2248449f893b0b32211408188c902aa07842d780b10dea1bec37986910d9e192c652835f0326069659a813d0a15064e0f082f5055215ec1714103925a10cc08c8125127e1664402802d05121dbc15285bf0592040c2d7894111ba0a0476b80250dea1bcc2d9814d03160bd43528cfd0216074c5da8c0b0916020419084b914ee15746d34161824a24fc01680ff8ae60b9407f4125805a058429b811902560494077c0bd01dd055653881f70731049608c802d0a5614dc481884500de0b2c49d88c903c202c40928b35025615ba092c33504c229e2058c02504c20002016c02d12760544058812502aa24fa058c0b102d600b449d84a9120624840ec8150824b00b409240b1805a14b449d402d816224fc14a8503016224fc44886fb0d9e2504478816b0ab20954021832103b6237417a85ab0059062617a8e92816325042818537120606242d28531127205ac2ac819301623af438b863f0b8a12a448940b185ea02c43b94193920607644904189919223c44a08845030f009c0b5417f8a9a3bd20b6c16b0b763b920b0cbb1100905462928938824b14ac49d4119824a0464298893e824b05ac49c8fa71dbd0466441816b0a9e0b744a040ff91221bd41f788dd0b1e3b9a039c91302d613742a8893f128226ac63440698946224a030c0ff00e6201c009806900c201ce0a887fd09de01ca07fc7ff02a2203c3fe83e30232201c07f8531101903fe2d6880d0ffa058407f88070026201473786fd0d72271c3ff8069900a05ac0348807101e049440685970b5e1bec37986cf19fa165c29288090fde137c2ac82550db207842838c57095a1fec1c98f09100501a60a880690ff904960a887fd02c22034298807302a21ff40b0880d0a56202429881250ffd058607f8471100e004c40241518a6e203407f88b482331ffc27785b90232201c07f852b1019049640380ff101a14dc2f387fc81ff16b407f411984d6202207fc80f09e62032071c2bb02d502ee7768955007e23e454188e48027127c00940278ab2251438d873e8027004c01384d880fb153c16e402d85320b1a009c02d0a4a004c3418027067e00e42b64013895a004c26284c3005a02ec292853100fa3d2407180ff094a14cc673811909fe35c41d588e88233129c29888bb129a3d240928f451aaa0464091825f1e6618cc71c4119906a07ec4bd88bc81ff14cc339896480fb14942998f3f00fa380458a875c8153255c58d407d894a14c4253852500fa010407f407d8986129c01680bb0a4a14c405485331cb6131401381bd094a304c6b887a900fa05641d583b68177130c26286990176149479f40bb8986131434c84a701ae30d43e3402d8026129c256802b003600a401680bb0a6214cc04084a5071214943c28a730ff200543d640138026155c2b685250a62155c00d802b094e009c07e80411b8e0a547a6811914760244014802b01261294419897481fb) (ReplayFast.packedGroup 6 0x2184032896680b710dc16284a91f6a09bc0148e7f0942013402383cd026e04ec70785fb08b6117c2c2835d124e060c19e8295129a255c38180f6809b1184783845a805312a4026802900fe016c7a1407f809a0dc421b82c500fe2284254807f00520df421b82c50eb60db42ca85a30b4e02ec4a6407f894a00a41b8837d086e0b14254804708a2233c3aa81f90bf6021c115807f0b461d9c291408798a2086c060860480ff233c21b82c509521fc414b8100805301341b8837d086e0b140148c370db900a61be8437058a38bc2508029022233545a7815b08b605e41e381408053168c25484a11036011c0268029037a0dc41be8437058a00d40d58ea900fe31ec04340bb98f63aa405d40878b4e168c4a6837d06be011c25284f712e6282c5018a1f031a261203fc29500ab0a244a9402986e20df41af84a9086e00ac01484a11c1a17ec02a807f010e0a5202ac43700a901fe2d180fd0f7a1f8c3e983910fd501561518982809b12a402383c510d6015403f844b009901fe1b883c510d6015403f837d0e6604441b88437058a011c1d386cd042213a46418261037501fe21b82c50952011c46787551b72150c13283270422041c01a4055878a21ac1b8837d086e0b14254804707960f5c25284a109920154064844b1f7601fa075c68500ff02dc01a4055899234c42c18bd90666078a026cd791d222f64359823c808f011c026805900aa39fa026c437020a16ac71780479f3e011c1e2804c808f12a4023807f0b5610dc73f8113119e1d5407f8ecb074d0136254804716323e7c20d810500fe10dc7158f850ab60d2c1d38035141e05c4029804d0e1e090c3578140808f076c07584a9020a01fc2d58437094a1284228879301b223dc2bf84ed00420d5c0238d311c4103ae254810500fe16ac21b81ad1cfe1e4c1bf81a1119e13a407541f99cfe0dfc467803483eb12a45ec8e7e83b7076c03f8793020a10dc7cf81f50a2e13b20fac07f0f26076c27584ce83b701fc2d580fe81b3036412c41058a6601fc339879281d713b44c180d9803e1d6a03fc589053a041406c8cf100fe39fc2db811480ff0364082858919e201fc14e81da80ff07d408280d909521294075829b05322c6425084ad0a4a20c429080d10f0201fc18b85b10dfa012c25b86b908e2134203fc94d00fe00fc51a41f58a6603620edc1151cfd0366082829d05360a642d58437095239fc06c8258820b041414d829d03b6024401a82850e520dd414c8889014d076e082829b05323a6c628410585360a6444d40eb85320a6c07584a90042006c44d82091cfe34e412c40eb894a03ac0ed84a905321c343b38b1907861adc3ed40eb89520a6c14c80eb0942041424183c303aa1d52075c1db09520a7414c8589050a14044a881f505920ce424180ea83eb16240ed829d050a1404254895105120a3a0edc4a515b106b61b88e7e82c305842288116834316ac1e2863882c300bc0148031074e16ac31c83c508820a743ba8eeb0c6504ce2728f38826307c476386b0825b05ac2a7887a82031a6412140eb878608fa073c0e70799036e26d8700817b0e8431c874708bd02de0d681ab130e34fa02bc061041e151452f40239f062c7c11d400380ae14dc70785a3059e000c125852b0201000e707883d00060b3c03080b7017a21040d8846d14be2694011856d06722db205ec83d0952129441f8125084a11cc09640b79c1e20f416780611cfe21040d8846d174e0da4052c531108d000e70782cf00c2384445280a5107a2c4c042878f010602f40ec8c4d018600840d8852b1e86000c10183ab105a089c0ed40a59c1e0b3c2d188a51c220b2c41b80610a5e14d41e488490402211c052824b0b42136c73f81b1000602dc19a845b08be12b4218858b087a0bb442187951071015e2958056818b0e340298242816f1efc3cb896b0c4e18d2052c2e108b5015e29b8e0f059e0b2c02b8109014a02dc05e80db018a13fc02c82f703a1036e05b805101b613fc3948ab681b7383c05b82cf017a029408482cb018b39fc0cd820f018a078428540b7816e0a2406d40c5818a1fea06dce0f059e04c470880a50212036a05bce0f059e04c470880a5021202dc06dc13300c102de70782cf1c220264137833901d618bc31b84a9033604242548fd305861d7406d80b70f3d04c60848e0f059e04c419c8b1303f104c67a180a50212383c167813100c204cc0428083189a030400f82131c1e0b3c2d1810901da083c09880a5067e0ba417380ff02c23d5404280c30756219a0b0c1090cb504c608485a31c1e0b3c0768fd316560684097806081db10dc73f845f0b521172052c1091c1e0b3c16581f714ea07cc53881f5163e007c01980c101aa020c03581610e5a3f4c2e4806080af383c16782cb00ae07dc53a81f304c229c40fa8b1f003e258417580c1010601ac0b085e300c2147c43a887706122232035c23b0149015e2d18e0f059e04c402b824b01da01ac70782cf0b46092c22d8061058603a4685406b9c1e0b3c2d1824b01da01ac19c81fb03fa246432d41fd88be10f467d865a83f714c414481d080d7383c16785a3049603b403541f985860182035c24b03f6000c22f858b086e07e4030806b03fa295c52c8a5f0c4e29720fcc4ff1c3103b65898f551526021405e80ed00c2076c0fc8b5a80af168c70782cf0202)))) (q (q (ReplayFast.packedGroup 6 0x199c37e86b90dea1a94348861702e224dc495804b11f6239c3c3846701720c0a018c013007200c402b80470955015e144856d0062023401c8057050e02847268f4309fe0ff202bc0310e4e015c144856d0072004c0548073166a1fd43af8e0700b9015e144856d0aae00c4299808d0a4a14c400980d50186107402d84a905020204039813100fe0b2440b801500ad01fe012826905ea034202dc7c717e6007c053805a806332dc01884ff1e8614940668072806314cc298812705aa0a24018852500fe00e439380130fea022409d865f1e860ff40e684390955022604480310a4a099c35f8014824f0224018852504ce14cc0128ed702f60c9c173814f13ea107403982690ac203de32f8f428113155c01885251da214c4299883d11820224012800105ea07844a68321139d0226298803104ce155c01c801301120bd4299853101a3242c190890c81130b543938b3513161d7c0c2819280ff099c6a4856880630a241cc823f0a4a00c4066832e80630e6429984ff0a6214940aa8289047e197c0e68013009600e43938329043a12a4143856d0aae03446db803102b2260407b841d0c5215a459a807f048a08342ca8bb7032a04ac044850b0a82063446986e9054e03cc09385af0c0e1bf432486b904fa109c26a418d88e2267c10384b110d1022641e88c112d2022444e40f780720a242b6852501a2004c6db845a80630a24299856d002600e429280d11b6e00c4112845a807314cc2518289007208fc07b86208073067c09084a3094200e4046818c807332dc292843d033e36e41448039093a352466c419f894601540cf81a184ce32da0cfc2890a4a15b40688289094615b402a8525033e131c7014057822e015a0cfc2890ada149439389f50327257c06b418d9baa365c0d1418382d6221c2a7816b0b763c044a7405780ae20f20bcc4a3025d05c60a886f50b1e1aec16e86e282bf11c4490415b85320c640f6870e82a3056c253815f02e236ec0ad85b5094a05e44dc89d302a227020bcc46b13b627fc24b855e82e3056c00985b51b76241423584a513f1057e296889082b716d40ad804702be0466238811882bf057c2d885991b7605c40af8dbb0a5224320b8c533139d057e0ad80470b6a16c42cc8dbb02be11c40b8852d117201d450c4171920a01d444b415f941a01d4458415b8b6a16c42cc8dbb0b5a267c29687de82a734740eb8d5708a50226486830911a9005e0448016828f02242ee402394e2008a079c97112f203cc4b74141834a067a09bc0031d5504ce29b8934825f07441b6412580b6183a08fc01318f504367068152820f004c0e841058a66004c40b409d92360274445408b8a9e0792004c00902bd022604580891b761e2207bc5250199023e1878e95046a398c19d82c901750236009830f05320a2459a85bf1a5e15b4292814e81171bd430b8e5c81131e243c18107024a04143ea808b0112023436d861f02c902363c18105021a0234045808f0f9e122425287c4811b023c04680f6821b1e0c047808d0d52004c07b87e10b221c2c2a884a70f69041e3c481050116023c72e86150d4639cc3b441058f12128c2dc8783020a1ed425087c51cba164c30f85c30aa214c43f04105820a1e0c24f8124820b1e0c082854d0a9614c43d941058f06023c04681051cb215243bb852f0942149c3d9890504a21f0a082c6db0c3e397207ec10d00c103de2a4852b0eed039e4bf8991193a27aa03ac55300ea07040de836d095220bc3ab85bd0946210a03ac55300e902ee1888483067d02a618a86e080a702a4228803d015202ec6958053008e12940cb81130272128407b8573120a039c5cd870308e2278205dc04705a602ea07bcea912b2256c4aa804b121603dc258893481ef03dc4b385510efd03de38f88f881cf1184134845b1a62020205dc0a9007a011c51980e7120a02ec2b985510f49039e01e8c3101ce30bc1da8c3281cf30c406c8c2d077630ca06cc34b0d4d02ee4828573136d02a601e84371cfe1284054845b01b20d7c1a583a9071601641b68959129a31ec05d40d988b622b422e40a9894239fc2528053007a011c69880a902fa06044ba876105ad02a601e84a5094234c421b8e7f1f0a014c0238159033213242c18f1b0b0a3a2c14a80a8818305f422d405380a603e405f803d086e12942508c4b1e35014e048803d086e12942508e7f03ea071c71580531a6200d41a58dd90a7102ee3d381d2810f180c11d407f8dba1134177404d8a3a239201ec03d009a00a402384a505aa15c202dcdd3048500f6252804d008e00f41be805b052a251a02dc4a9009a016c01e837d0052011c16b8ea9032e30cc2288b63032e0b5c5dd812f103e204c408882b0aa20d6202dc0470ae5013601e84370b460f1422f403d8a6639fc01e80290df100f6014804700b60b4402380290afe12a473f804d0f6209040fb805b094200f41ef87b106da01fa02dc289009b12a473f80470052090c3a4811f0326013400182d50325013616882d6805312a40238437058a00a473f84a1009a016c397808704121fd447b80bb0182090c06c80f90b4e0332060ce0b03c61d244a88146817702ec0f1832f12a2151a05dc24301f2047c2a34087873e04cc394824301ce1b0202dc289086e0b142548fb50052011c179805b0746128402682950a6e01fe169894d0e06) (q (ReplayFast.packedGroup 6 0xa4254812e81e702e42b9804b1246232c4a484670b3616bc75986fb095a12c43678017087a2d844a18949108e25140b540e780ca02242fd83a30c25038607081c88017135c0058cb681c313c437840dd9512087c55140d583621fba00ac015079a0222003c02f134e0a340038d1681a3007c01084ec819b062c0c28313021903162518016808702e429280b900020314044801300ca163c72f85af0dea1bec367816b019a24240dc8042819b242441640c5895202e406280130112046405c80c50942149472f8e5b04b5031600080b88187153c44640b98ae602e4022c045119502e604485731196030c05c400f801e05aa061c573129236ec37b80c1893e005c253858f04f2196205cc9491b761bcc67e85b9009602e414485ef002e128449184a3122a0d9413c82728173252402585b90b361d2c0b340b186f20e1436a403788e6022200bc0c1006e005c49a88430b6e231c2958937030e24c2041c3050111018e1b48088802f005c03180170ae605c42a884a7122100de0308037002e018e009892e806f03040588937025615cc0a886f50dfe185c3338c9d11b6018c2548037123e058c237814b0105018e058893700c616e46108910816302e40998088810702c447780630b5e1bfc333832d05ea3a9459388c6803b297c5498083010a31343cb801d017e2fba05cc0170256210c0378013125e129448f803706d211b43064017816202e4062801702560b4200bc0b9018602e4298892f126e16e400b891f0a5624c413584a91221005e05c8531125e031446389370096030400b8842818b02e406285b700c1031605c80c3016204ac0cb884300960eb4239806f1502197c041878f010a007405f81590f2d030e29b8088818302c447740b9926a0acc058829502d6396c0a886f50d7602e42a58001125d02e60b5854f110102c60018935126e165c2dc816b0e8606d42a7892f00622202056c5330111005e232859f06d20c0438f87510cc2198c31f86910c9a113c224810b021e15e42be843509ea0aac15681bf002d02861dd8088812f144c29c409186720cdc73d408d85f635ca044c089011a241a044cbf9012e0874486859d01420ca40b584df0ab202242518901012224144d4854b01661e8438285c70e6211fc41e85d702ee0a2434081a681130224298816b014223f42a6890d0ab2025c2ce8905135202cc398820505ea0152050c16b015a20f436580a1121a251446040ad811214c4482859102d90286486859d011214c448289a909b602b40b5854b064a02843988205031102b648680a98ab205aa050c96d0e61025e044853117f2241441e80db10f502462988088811b14ac044c90b0112163c5fc808d02a21bd409686ba811b242c5fc88c10b3604b43a14089811200044824089921602062c78bf90ae6054437b83ef0dd901ce0a886f50b1e26ba032c46b02bd015e1b681bd02a21bd431f83f104f1010e0b581830a7e21d2020c54f02d500e62de86ba804f245c06240018a6200c40138525000201cc00980310a6200e42998525008e339c2168c1511221bd437f86bb0cce00b40b580410a9a039c48e88eb0ab2010a020c8d705fa235201cc065002600c4013804100e613fc27e81cb039a149402384a302e200e402b82910c56024404b83fc80af054437a865102d6015c21d85590a7a3d0447040738082009c27e81cb039a01ca032c041004e13f40e581cd00ca01ce51d87a280cb1494298894d0062017e47c88e512aa00fc22b40418a6200c40138525000329c41698001052a01ca013c52500be1fd43d580410a6614c4018801301020a54169894d004e12a45eb80651049009e00980310a4a14c40208081004e0a5402f87f50f560b4c000894d001a00ac2808589003213942c08587094614cc0448bbb18560a9c4bb89790ab203ca044c5830e121f04231408180be140401388cf00821394034852507fa028c378807f8a6618ca02fc041004e00ac46785310062004c27d837707020e0c08186cd0032017c30581611ec2045a02fc027119e01041c183770d9a0e0429880310056004c00c805f05b20414619405f802600c402080270056233c1c183770d9a006408184fb0a62149409f82d31032084406e81ba80331c343b380190332216418d82ec80570a2c7d24027808201fc0178525004e1ac41218e4b094605741fa8241036e3f04018856b09ce00cc015805f0a6614c4009860b0102205c0448e41020203044c640898ece085c5438148810302041d587670f2d02060408aa90e1d020618f82d302dd01fe0138c5080bf12a4020402780be009c02080a30122140437885330a4a18ca00bc175002d017e1fd8040804f14c4018829512ae0c7c299865f008214940138b1f07f60fe41698cbf1982266465e80ad1565009e292888f0a6200c414a8957008214944a6831f002614cc10e82950952017c4cf882510522f5c01389fc80bf2b042e88cb1192e338402f883d10e6214c42d886d04920384211811d096a051a020c5330eba01040238f450026149427d807f18a20a640238791095501fe0668bd8808314c401882d30a4a14cc447807f126614cc00980410a62149400080b1109a00044a681e112c6259c21281dc80ff14943fa81f30a6200c41698041000201ce4a6805d909a078446840578ff2012c25888ef0086236a01cc1510dfe) (ReplayFast.packedGroup 6 0x3624f80170b7a129c0098005094a05ac07484dd01821c8a005c019094e0064144800b01be2cd2005c031001600341c380b90032127c04482890ada09b401280bf03220d0c0138399047e014429c874903aa2c2c28980b70f520c9c1d982c90159009e144856d0aae00c40718004804b0a242b685570062002c00680b9000a038c3e340198016003401880050512006405c84ab0ada155c29c8511087a05ac15d80868033002c00c828900620094006800b051200c401380210e520bdc0158604803300c400c80f6804b15b404b8014801b011c25284a100160a24018800d0ada14e428987c904c500362548025166a002c16a818b001a00c402a853900b63d0c053801f0099016e0d5804d8ace32da006c025166a1284005872700620b5429c80cd0aca32da005c16b00160a242b6841d083e116a005c2890ada14b47018031000a14b400582890ada3364270861b073208fc028872901321b74251804d02c9002e65b852d0512034c0058343001a27d416a830f00b50036296800b05120d0c1648031000a155c0738f5d0d96003402e8508801700c400285570a5a0a24005818b0f8e03ac102841d0e2606f43608f428017034c19a800b0ae1034e29689f5004a2cd4144852d0aae00c400280f101a6107400587c7032a081409e898881e30a24075ce030f8d0026254800100110016002894680bb001402e405f800a017a074c005023d0276002809c809b0014026403f800a00fa065c0050195039e002894c81cb00147d440d1800a2e7a064c0050eb1030e0028a16818300147d840bd800a31ea05cc0050ced02d600285f8815f00142ea40ad800a1232048c0051179023e00287bc810300143c2407d800a1f7203ac005123501ce002899280db001447c406b800a2392032c00511a1015e0028928808b00143a74043800a22ba020c00512a900e6002888a805b001442640298532163200cc65f1b960492002c005094200a2002c02d000a00c400b801902a21bd42c78039005212a469040298052006600c8004805300b4002803102a21bd435280290b1e2fe40b58043008201f435d887f0096348416f80c4808705ac5fc8d3d111901060b5804b0062054437a858f121221dc43f808f008a03141b6402d808200a400280010086348400084a3002e00b40b580450185010e0028001052a054437f86670dfa1ae4014804300ae14cc25184a90112005c03288ed1242372474288a880af00140008d21008301cc14a402980260016002808106550016002808100822212002c00501022522002c16b000a36ec37b8081018100160258029000a0a541448dbb0de633f42f7801709460db402b80550342365a02bcd790242365c31040058052001400b82dd0946015a002c4b11b4a01140ce806105ea02040238005166a10aa014cdbb0de633f437b859701021cac014829900d6005c62b835b0a761d0a035c02900d60bd414c82db0e1e10f405a406b8052128c1b682991b761bcc67e8d61095a16ac21e87911c5e3a0428b80d080530a547b982950b5a0c8417a8b3500521ce2021c84f00d60004021404588ce39bc37e86b91d09010e2dc858f008a01b402181510dea093c416406d8a6601aa022c06b015a36ec37e86b9008a11c42518e85002d01ae0408846808b012c0408013108d0066299804280130ca402940078942005a002c06b005216ac00280071e1e07a40ad80af03d600640cc4007800a01ac022802900da001c0048f0d04ee3dd42fd84ad01720222004c337030a01ac022802902560ae403a8bd5195a265c28d85150f2233440048cdb182209342088cd701ca312203ac1eb057216ac03280e7011203241d480bd00f20f340a2837b1095001e03a8e1d1ad6001c15e4075862a12f2036c00500d6011401485ab0e1a3cec16082bd1ea20a6c2fd808903663a0425680b8800f06cc1f6400580d601140148139059200142d5876702a21bf435c8007178612b40be80e709a2012a003c5ab000e162c3a28f74800f055c3868f3b0b56001c00f8e61003206640be81b308b500660d988a6800f16ac03886d5000e39840f58034800b00a400281790e9605c2002c02905320b2403585ab00e2011400c80e901e2229c1d18027000a143428d87910e1e005c17a81510dfe199c1968073082636940ff406b8052054437f86670de633f42d585ad00d601b403a829905b60bd419680ff09da1e4400b8171082636944d185cc80eb01b4035870d03e201ac3868f3b005201140a886ff0cce1bf435c83511cea12b402580f311b224ac64e88ec80db01ac3868029003e00bc019829b00da06bc0d487910e1e03ac79d406d80520a6c035870d0ece040403a804502a21bfc33386fd0d7201b473d870f0eca3e5c137843d0662005c0b888ed0826012c25880f280db05ec357885e80d701d401482c903d2062c036801f05361d340488ed10d5a01ac31e406d80520b2403a810300da0b241b680a30f560c34121410380520b24081829d1aa5040e0c28029020216ac01a843f03aa0db42518f1a82031ccc03ac029020212b45fa801700ea2524258804a80eb01d402584b111190406022802902a21bf435c8101009601d4079887e8203054437e86b90096248c079c46709a102e60328c4f0095011601485ab163210dc0be84a11e3500a6014818f0ae60112014c0f30172))) (q (q (ReplayFast.packedGroup 6 0x16e438286d10d9233f40b58025005a039c6a582990a7e0192008c06309f1001e673802a800312a400a8001000a007c003805100e9001e33580048003004400f84a5095214940038001002a006c39a837906be10dc7a9858500ca039c2de802d03c200340258075013a010401a81c50ec601ac1058a2a803739fc00f8015002219cc2288501000e000400d86e5005e0a7c69f81ab17d23e3200dc52501ce00040b584df0035007e299852d002a039c01e80e5000a136c25480af088a010200dc16b00ca00e4020806b007e00ea00ac537002a168c29580ec802b00442d18137094a006c10e8113086e04ac29b85310b46000c008852b0952383c3998023000e11443d7813902762ee4104845d08be1d541d28353095a016470180bf01f215b413780150096007c010802700e6017461d4027987201c45a38ca70929008601a80511871007e479894916ca232a00ac0670029006e00d84a5003d006e00d80030a62004400384a90b7a0d042b6855704021c1467e884f10761cfc41b401b894a004400185310042007c00d402191563e9c4d68f9b0e3e12c4003401f886e168c0018d8f1e8e001c02c845c8037006c09d8e0e803714c40e8801b0a62074421b85370b46007c2e8805d0142117c54484a901b1007e21b85a300223dc43e88d69018e01341d3401b8a6e2a3463b807108a231aa00ac8eb123a1c7c4614011802214c400a8b191f3e106c00d82c9013e001c1178058802b006c008804700c200541be83811eaa129400f8093012a149403e808f008a03d445980e7006a01bc01b401f802216ac21b80b109f6163200ac437008e16ac0088015003e14042718e7f002a004403f8114803f34740e74015802214cc2528011070a007c00d8047004e008400a804f1cfd00860088385008e007c3728e7e802b0e1400f821900521494073802100c200cc00a856b006e01bc016403782d62b5c552855901210056019856d145e0052014c52500c212a4068806f005200ce5898f3f010900a60148a891546290403a8223006a010a014c087013a290c03a8efb00cd006e0088037003e006c0108385094a082403080290092065c019805f09520b64068806f14f9017e0cb82d9186100de25484a500be01840198047032e02ac03d803900ea012c0208555006e025c761407b80ea00d4025405f8052044402f40298b5610dc01980110ce600a402384a51cfe1e4c05880c9153d017e01980110ce610dc2d5802901020ffc026805f01cd00ce29980118b56011c21b84a5000e12a400880030b6e054c0cb80330a6e0764030804b0b2216f401b8c19150217d403784b10682026a019c033002216dc00184a9000e12942d58047086e14ac29b8089019e0a6403d84ec8113124c0cb85bd0432012c48a8949006a12c46ad8a31110a1c7446f407b869e1f9a019c0110b6e10dc00f803312c201ea008c0470b5610dc0a984a9008e02bc75480070b7a00440a5870b0c3a02740b2402783d23a540ef80bb04290046254804700221cd465a8e7e8023011c07284a9008e001c01c80af1d5216f4044806b05320bb445982f105ea081400880268113053404e8b0880f714dc2ba40798c7e07ba03bc003094a015c03b80990006129405680890e2202040c780a302121e6c03d8079098602940c08e2501c2039451f40a581ae0c446a3812281470424312879a8113129400180ad0146000c25280ad05920194035859300820c2404484ad090a005a051c10909a50266001800a80ef129404c80030256132c009800b000a039401c81d10aa6129c1c380b918da13e436286c70d0e190402b809d00ea043c07d8233165208c403b8e3f0cbe081406e4099894a000c05640098012039204bc09d14510226015806d0012129c252809d09b2063c0b980ca805700ac2dc80408057002401c800d0d7619840154087875e022203bc421011101ce1de808880e30efc044406f80de0222034c46d011101761e0808880b71194044405988fa132200bc49f002d01362d3807080130024035800b00da010400685b900023aa4046402b9b9200b2006c16b0a9e152c0268038801305ac2dd800100820014754854b09ba1aec37786b50dae003410280b3007e039c004801702fe01d425384a900963a1429689688013002c000800502d63aa42a585bb0dde1b0c03684a300ea00247d98056801b002c75485bb000a152c385861d0dda13740368041001a0bbc175814b05220a64032859f06021b7c02c80170942128c01581bd1b9e059202cc0410b9610cc02584a500ad01562ec80771ae5014e052802c80a30d9c0444031822e065c3cf8b6c804b149400280e50e75003600684a9001a002c0008052801b0034028823b04de00c417a816b000202f4012405180620bd40de816b000202f42dd800b005500d62128088805700146738027060e00aa018c03100021ccc2518b0b0e5202dc0348035014601641fe403182d60004002854b0016128c00b85bd001a08ec1378ce7006101360008004804b002c2dd8ea9004900c617a80259a1201b2006c16b0b760bd400580250112003400080051d5202f426e802706ce1c8a006c00d004a022417a84a3002e002c0b585bb000212a40028ea90a961bb4349804b1d520014790802b9ae623b2013cd7300e5009629680e700023aa4002820502d6152c00cc03f0f39) (ReplayFast.packedGroup 5 0x1e000800b0032001a00dc78b02d50066031866a802f002c00b800f003d005e00680230036000426d8021004a018c01380170aa600a427c86bd0d9202a433d8019000a00aa013c00f0002007c0b5802100160094031878b0d7a1b2426e800d0046009c33d8019000a00c4030856b162600ba018c0050002018400f8021004a002c031806f00d203bc5648e31070e0fec121402f80de01a456d402d801a02a44a1802d07de16442dc8ddd0152008a016c0a9001a2332004c063000d0016002800880570184017802d043a045c015800f001607440198007109e01a42dc8031170208a41138e488067087400781d100160184017802d022e09d403780330382248c03481351b9100ce5b98b13149900c6198866118b2211a017c061004a00b408b8021005e002c0378069003900be0088ef7009500b6016800d0336003c06a830b0f3d00b607e80248057164c0034003800600c2014c0030f31009e001843a800b0b340024025800623b2011c00311e90086001883a803f000c479401b800623ea00cc003117d005e0018878802b0f8446540138006202c41d40118006065a003c007001e248a003c0111242001400b85bd0a6e14ac4928007094e243a008c92b000616e44768011108221fc62c8f14802316440088013002a152c4314015800623b41ac88508027000c00280110b7223b42c888630b6e152c06a808d00aa215a008c003000a23b42658013118a004429b80050b2216e42a5870b0d72132c09481410b6e03140a18e848023001400185370b6e065c08b80ef1046370c00840138b220fbc1ac401180de292a007c5310009003629580048007000c002400b8a6e0012004ce0f0009001e2a88006800b0004002400780a21e9a002c00700160014673800d001202b401c8041059216e403285c30cae003c008806a80130024003800b001a0044035805702360312004c007001600146738011001202b401c8041059201ac032864f02d50026003800b002a339c006870b0c3a02740b44005800e002c0088009000e002c0838009002600640de801b0a4a0012009cce7000e002c006801301cd0066003800b001214cc0e8401382d6030c00c4009801201042dc80070016007c0168039000a036c07380130a5a006a00fc0130012012c02b853300b63192009c0070016039429280e7008216e401c8ce7001a1bbc36b801302d6030c0454013800e002c008400980260024003807716ea002c08b84a70efa0274592401b80ae00344b48082800f001c0364015816a004602085b90002015c0068ce70dde1b0c00a801b0a5a149400280e50021006e01f80e6802b00340008ce70082)) (q (ReplayFast.packedGroup 3 0x24005884100d2016c0298061009600140098ebd094e1c5c03c883e801f000c4244009800e000c00b801100c2001441b800f00a600b4004873f0e2e18fc00d40118002001c2dc8003001a014c4208849002215dc253883e80230004001812b0022035423440098002002c0044007909e000e0018007001e00344a140038016000400b80030096007c003800f1292061c465800500c201bc3cf81170039000e00780170a06001c4a480a900060014465801506020062001c001000e132c001801f8002001c00789491246007c0028061001601a200fc017000e232c180800d005a250c00a80198e7e070c38c857b03cd) (ReplayFast.packedGroup 0 0x10006003400780070152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24443 : (runProg 6 (evenMask 217) (s24443,get4 s24443 0) p24443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h110 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s24443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4789 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5788 u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z7320,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422⟩,⟨⟨(R Z190 u84 84),(R (R Z5200 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1210,(R (R Z6789 u16 16) u108 108),Z1210,Z1210⟩,⟨Z2310,(R Z7578 u28 28),Z2310,Z2310⟩,Z3665⟩,⟨⟨(R u65 Z422 65),(R (R Z5355 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,(R Z6906 u75 75),Z1560,Z1560⟩,(R (R Z2611 u118 118) u122 122),Z3866⟩,⟨⟨(R u71 Z746 71),Z5545,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R Z7091 u108 108),Z1755,Z1755⟩,(R u121 Z2955 121),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5865 u117 117) u127 127),Z1079,Z1079⟩,⟨Z2031,(R Z7427 u16 16),Z2031,Z2031⟩,Z3489⟩,⟨⟨Z289,(R Z5264 u117 117),Z289,Z289⟩,⟨(R u121 Z1280 121),(R Z6819 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7623 u104 104) u108 108),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3732⟩,⟨⟨Z514,(R (R Z5375 u26 26) u90 90),Z514,Z514⟩,⟨(R Z1602 u127 127),(R (R Z6941 u16 16) u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2659,Z3895⟩,⟨⟨(R u1 Z814 1),(R Z5616 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1796 107),Z7145,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u57 Z3033 57),Z4404⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6723,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7489,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3534⟩,⟨⟨(R u71 Z321 71),(R (R Z5315 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1390 u75 75),(R Z6852 u108 108),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2428 107),(R (R Z7736 u28 28) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3778⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R (R Z5402 u26 26) u90 90) u127 127),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R Z1657 u128 128),(R (R Z6996 u28 28) u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2735,(R Z4162 u84 84)⟩,⟨⟨Z877,(R Z5671 u127 127),Z877,Z877⟩,⟨Z1836,(R Z7203 u75 75),Z1836,Z1836⟩,(R u62 Z3181 62),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z6749 u16 16) u75 75),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z7524 u28 28),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3615⟩,⟨⟨(R u7 Z340 7),(R (R Z5335 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R Z6886 u16 16),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2525 57),(R (R Z7787 u104 104) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3824⟩,⟨⟨(R u14 Z657 14),Z5447,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1713,(R Z7071 u16 16),Z1713,Z1713⟩,(R Z2849 u56 56),(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z926,Z5732,Z926,Z926⟩,⟨(R Z1923 u117 117),(R (R Z7273 u75 75) u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3352,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4794 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z5839 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z7334,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),Z6798,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2320 u46 46),(R Z7589 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3689⟩,⟨⟨Z440,(R (R (R Z5359 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨Z1566,Z6918,Z1566,Z1566⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨Z794,(R Z5586 u127 127),Z794,Z794⟩,⟨Z1760,Z7099,Z1760,Z1760⟩,(R u121 Z2962 121),(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4887,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1089,(R Z6041 u16 16),Z1089,Z1089⟩,⟨Z2052,(R (R Z7440 u16 16) u108 108),Z2052,Z2052⟩,Z3503⟩,⟨⟨(R Z297 u78 78),(R Z5276 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1363 u28 28),(R Z6829 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7648 u28 28) u108 108),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3739⟩,⟨⟨(R Z519 u43 43),(R (R Z5380 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,Z6951,Z1606,Z1606⟩,(R u116 Z2695 116),Z4010⟩,⟨⟨(R u65 Z840 65),Z5641,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),(R Z7153 u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z3059 121),Z4430⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z6731 u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z7501,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3550⟩,⟨⟨(R u71 Z326 71),(R (R Z5320 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1426,(R Z6859 u108 108),Z1426,Z1426⟩,⟨(R Z2451 u127 127),(R Z7742 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3784⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5407 u26 26) u90 90) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1672 1),(R Z7037 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2745,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R Z889 u26 26),(R Z5692 u127 127),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u116 Z1854 116),(R Z7209 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z3233 u64 64),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5170 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z6754 u28 28) u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,Z7532,Z2255,Z2255⟩,Z3620⟩,⟨⟨(R u71 Z362 71),(R (R Z5340 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z6890,Z1487,Z1487⟩,⟨(R u121 Z2547 121),(R (R Z7808 u104 104) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z5466,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1726,(R Z7075 u16 16),Z1726,Z1726⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z943,(R Z5742 u127 127),Z943,Z943⟩,⟨Z1931,(R Z7293 u16 16),Z1931,Z1931⟩,Z3359,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z5846 u127 127),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R (R Z7358 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z6803,Z1235,Z1235⟩,⟨(R u110 Z2328 110),(R (R Z7593 u28 28) u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3708⟩,⟨⟨Z470,(R (R Z5365 u26 26) u90 90),Z470,Z470⟩,⟨Z1581,(R Z6932 u16 16),Z1581,Z1581⟩,(R u116 Z2644 116),Z3879⟩,⟨⟨Z804,Z5603,Z804,Z804⟩,⟨Z1764,Z7107,Z1764,Z1764⟩,(R u62 (R u57 Z2970 57) 62),Z4340⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5062 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z6301 u16 16),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R (R (R Z7448 u16 16) u28 28) u104 104),Z2083,Z2083⟩,Z3512⟩,⟨⟨(R u7 Z308 7),(R Z5297 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1369,(R Z6835 u108 108),Z1369,Z1369⟩,⟨Z2404,(R Z7701 u108 108),Z2404,Z2404⟩,Z3757⟩,⟨⟨Z555,(R (R Z5392 u26 26) u90 90),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6972 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2703 116) 120),(R Z4131 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5652 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z7173 u16 16) u75 75),Z1820,Z1820⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4528⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5092 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z6737,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2180 110),(R Z7508 u108 108),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3591⟩,⟨⟨(R u71 Z330 71),(R (R Z5325 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6869 u104 104),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z7750 u28 28) u108 108),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3801⟩,⟨⟨Z625,(R (R (R Z5413 u26 26) u90 90) u117 117),Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z7042 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2789 62),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5703 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R (R Z7228 u28 28) u75 75),Z1879,Z1879⟩,Z3319,(R Z4636 u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z5188 u84 84) u117 117),Z162,Z162⟩,⟨Z1183,(R Z6764 u16 16),Z1183,Z1183⟩,⟨Z2259,(R Z7548 u108 108),Z2259,Z2259⟩,Z3644⟩,⟨⟨(R u71 Z368 71),(R (R Z5345 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6894,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2581 u52 52),Z7820,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),Z5492,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z7083,Z1740,Z1740⟩,(R u57 Z2939 57),(R (R Z4290 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5770 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1949 u46 46),(R Z7298 u16 16),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3378,(R Z4754 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4845 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u117 117),(R Z5856 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z7407 u16 16) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3454⟩,⟨⟨Z247,Z5258,Z247,Z247⟩,⟨(R u121 Z1274 121),Z6811,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,(R Z7607 u104 104),Z2336,Z2336⟩,Z3715⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1590,(R (R Z6936 u16 16) u28 28),Z1590,Z1590⟩,(R u116 Z2648 116),Z3883⟩,⟨⟨(R Z808 u78 78),Z5611,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1788,(R Z7129 u28 28),Z1788,Z1788⟩,(R u57 Z3020 57),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z6716 u16 16),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z7463 u16 16) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3522⟩,⟨⟨(R u7 Z317 7),(R Z5306 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1378,(R Z6842 u28 28),Z1378,Z1378⟩,⟨Z2417,(R Z7714 u108 108),Z2417,Z2417⟩,Z3762⟩,⟨⟨Z584,(R (R Z5397 u26 26) u90 90),Z584,Z584⟩,⟨Z1649,(R Z6987 u104 104),Z1649,Z1649⟩,(R u116 (R Z2716 u84 84) 116),(R Z4148 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5662 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z7185 u75 75),Z1827,Z1827⟩,(R u62 (R u57 Z3125 57) 62),Z4545⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5113 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z6741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7515,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3609⟩,⟨⟨Z334,(R (R Z5330 u26 26) u90 90),Z334,Z334⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6878 u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z7763 u28 28) u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3808⟩,⟨⟨(R Z647 u78 78),Z5438,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1703 65),Z7055,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2836,Z4248⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5715,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1919,(R Z7262 u75 75),Z1919,Z1919⟩,Z3326,(R Z4660 u117 117)⟩⟩,⟨⟨⟨Z182,(R (R Z5195 u26 26) u90 90),Z182,Z182⟩,⟨Z1203,(R Z6780 u16 16),Z1203,Z1203⟩,⟨(R Z2264 u43 43),(R Z7558 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3651⟩,⟨⟨(R u1 Z398 1),(R (R Z5350 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1555,Z6898,Z1555,Z1555⟩,(R Z2586 u52 52),Z3861⟩,⟨⟨(R u71 Z733 71),(R Z5508 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z7087,Z1746,Z1746⟩,(R u57 Z2945 57),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩,⟨⟨Z971,(R Z5778 u127 127),Z971,Z971⟩,⟨(R u110 Z1959 110),(R (R Z7303 u16 16) u108 108),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3385,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4791 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5826,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z7322 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3425⟩,⟨⟨(R Z191 u84 84),(R (R Z5201 u26 26) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u120 Z1212 120),Z6794,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2316 u46 46),Z7581,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3670⟩,⟨⟨(R u65 Z430 65),(R (R Z5356 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1562,(R Z6909 u75 75),Z1562,Z1562⟩,Z2613,Z3868⟩,⟨⟨(R u71 Z751 71),(R Z5562 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z7092,Z1757,Z1757⟩,(R u121 Z2956 121),(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4864 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5871 u117 117) u127 127),Z1082,Z1082⟩,⟨Z2035,(R Z7436 u16 16),Z2035,Z2035⟩,Z3491⟩,⟨⟨Z292,Z5266,Z292,Z292⟩,⟨(R Z1282 u90 90),Z6821,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7633 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3733⟩,⟨⟨(R Z515 u43 43),(R (R Z5376 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1603 u127 127),(R (R Z6942 u16 16) u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2665,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5633,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),Z7146,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6724,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2136,(R Z7491 u28 28),Z2136,Z2136⟩,Z3545⟩,⟨⟨(R u71 Z322 71),(R (R Z5316 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1391 u75 75),Z6856,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2432 107),(R (R Z7737 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3780⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5403 u26 26) u90 90),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7017 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2740,(R Z4164 u84 84)⟩,⟨⟨Z880,(R Z5683 u117 117),Z880,Z880⟩,⟨(R Z1844 u52 52),(R Z7204 u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5153 u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z6750 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z7526 u28 28) u104 104),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3616⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),Z6887,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),(R Z7798 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z5452,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1714,(R (R Z7072 u16 16) u28 28),Z1714,Z1714⟩,(R Z2850 u56 56),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z935,(R Z5734 u117 117),Z935,Z935⟩,⟨Z1924,(R (R Z7274 u75 75) u108 108),Z1924,Z1924⟩,Z3353,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z5841,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z7343 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3434⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5206 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z6799,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2321,(R Z7590 u28 28),Z2321,Z2321⟩,Z3690⟩,⟨⟨(R u14 Z447 14),(R (R Z5361 u26 26) u90 90),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1574,Z6920,Z1574,Z1574⟩,(R Z2637 u52 52),Z3876⟩,⟨⟨Z801,Z5588,Z801,Z801⟩,⟨Z1761,Z7100,Z1761,Z1761⟩,(R u121 Z2963 121),Z4316⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4903 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1092,Z6049,Z1092,Z1092⟩,⟨(R Z2053 u56 56),(R (R Z7444 u16 16) u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3505⟩,⟨⟨(R Z298 u78 78),(R Z5288 u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1364 u28 28),Z6831,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 (R Z2396 u78 78) 110),(R Z7691 u28 28),(R u110 (R Z2396 u78 78) 110),(R u110 (R Z2396 u78 78) 110)⟩,Z3753⟩,⟨⟨Z546,(R (R (R Z5381 u26 26) u90 90) u127 127),Z546,Z546⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6955 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2697 116) 120),Z4042⟩,⟨⟨(R u65 Z843 65),(R Z5642 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z7154 u108 108),Z1814,Z1814⟩,(R u121 (R u107 Z3060 107) 121),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z6733 u16 16),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z7503,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3572⟩,⟨⟨(R u71 Z327 71),(R (R Z5321 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,Z6860,Z1427,Z1427⟩,⟨Z2454,(R (R Z7743 u28 28) u104 104),Z2454,Z2454⟩,Z3786⟩,⟨⟨Z599,(R (R (R Z5408 u26 26) u90 90) u117 117),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R Z7038 u16 16) u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2777 62),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z897,Z5696,Z897,Z897⟩,⟨(R u116 Z1860 116),(R (R Z7217 u28 28) u75 75),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z3234 u64 64),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5171 u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6755 u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R Z7541 u104 104),Z2256,Z2256⟩,Z3632⟩,⟨⟨(R u71 Z363 71),(R (R Z5341 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6891 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7809 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨Z705,Z5468,Z705,Z705⟩,⟨Z1727,(R (R Z7077 u16 16) u104 104),Z1727,Z1727⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4285 u26 26) u90 90)⟩,⟨⟨Z958,(R Z5746 u127 127),Z958,Z958⟩,⟨Z1937,(R Z7294 u16 16),Z1937,Z1937⟩,Z3372,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4836,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1070,(R Z5848 u117 117),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z7367,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3449⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5254 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),Z6806,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2330 110),(R Z7594 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3710⟩,⟨⟨Z481,(R (R Z5366 u26 26) u90 90),Z481,Z481⟩,⟨Z1582,(R Z6933 u16 16),Z1582,Z1582⟩,(R u116 Z2645 116),Z3880⟩,⟨⟨(R Z805 u78 78),Z5606,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1765,Z7109,Z1765,Z1765⟩,(R u62 (R u57 Z2971 57) 62),Z4344⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5067 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),(R (R Z6309 u16 16) u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z7449 u16 16) u28 28) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3517⟩,⟨⟨(R u7 Z309 7),(R Z5299 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z6839 u28 28),Z1372,Z1372⟩,⟨Z2405,(R Z7707 u104 104),Z2405,Z2405⟩,Z3758⟩,⟨⟨Z561,(R (R (R Z5393 u26 26) u90 90) u117 117),Z561,Z561⟩,⟨Z1637,Z6973,Z1637,Z1637⟩,(R u120 (R u116 Z2704 116) 120),(R Z4132 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5653,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R Z7176 u75 75),Z1822,Z1822⟩,(R (R Z3094 u28 28) u64 64),Z4531⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5100 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R Z6738 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7511,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3594⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6874 u104 104) u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z7754 u28 28) u104 104),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3803⟩,⟨⟨Z637,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z637,Z637⟩,⟨(R u65 Z1698 65),(R (R Z7043 u28 28) u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2790 62),Z4200⟩,⟨⟨(R Z913 u84 84),(R (R Z5704 u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R (R Z7244 u75 75) u108 108),Z1893,Z1893⟩,Z3321,Z4644⟩⟩,⟨⟨⟨Z163,(R (R Z5192 u84 84) u127 127),Z163,Z163⟩,⟨Z1187,Z6767,Z1187,Z1187⟩,⟨Z2260,Z7549,Z2260,Z2260⟩,Z3645⟩,⟨⟨(R Z386 u104 104),(R (R Z5346 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1499 u125 125),Z6895,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2582 u52 52),(R (R Z7823 u104 104) u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3858⟩,⟨⟨(R u7 Z722 7),Z5497,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,Z7084,Z1741,Z1741⟩,(R u57 Z2940 57),(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R Z967 u84 84),Z5772,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u46 46),(R Z7299 u16 16),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3380,(R Z4766 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u117 117),(R Z5858 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),(R Z7411 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3455⟩,⟨⟨(R u14 Z261 14),Z5260,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u121 Z1276 121),(R Z6813 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z7608 u108 108),Z2339,Z2339⟩,Z3725⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5371 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1591,(R Z6937 u16 16),Z1591,Z1591⟩,(R u116 Z2649 116),Z3884⟩,⟨⟨Z809,Z5612,Z809,Z809⟩,⟨(R Z1790 u43 43),(R (R Z7132 u28 28) u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z3022 57),Z4380⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6717,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z7464 u16 16) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3524⟩,⟨⟨(R u71 Z318 71),(R Z5308 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1385,(R (R Z6843 u28 28) u104 104),Z1385,Z1385⟩,⟨(R Z2423 u43 43),(R (R Z7723 u104 104) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3763⟩,⟨⟨Z586,(R (R Z5398 u26 26) u90 90),Z586,Z586⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6988 u108 108),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2722,(R Z4152 u84 84)⟩,⟨⟨Z859,Z5665,Z859,Z859⟩,⟨Z1829,(R (R (R Z7192 u16 16) u28 28) u75 75),Z1829,Z1829⟩,(R u62 (R u57 Z3129 57) 62),Z4546⟩⟩,⟨⟨⟨Z87,(R Z5125 u84 84),Z87,Z87⟩,⟨(R u71 Z1158 71),Z6742,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z7518 u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3610⟩,⟨⟨(R u7 Z335 7),(R (R Z5332 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,(R Z6880 u108 108),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3809⟩,⟨⟨(R Z649 u78 78),Z5441,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1704 65),(R Z7068 u16 16),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2839,(R Z4252 u127 127)⟩,⟨⟨Z917,(R Z5716 u127 127),Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z7266 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3328,Z4666⟩⟩,⟨⟨⟨Z185,(R (R Z5196 u26 26) u90 90),Z185,Z185⟩,⟨(R Z1205 u56 56),(R Z6781 u16 16),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2267 u43 43),Z7567,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3658⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1557,Z6900,Z1557,Z1557⟩,(R u116 Z2589 116),Z3862⟩,⟨⟨(R u71 Z739 71),Z5516,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1751,Z7088,Z1751,Z1751⟩,(R u57 Z2946 57),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z973,(R Z5782 u127 127),Z973,Z973⟩,⟨(R u110 Z1968 110),Z7308,(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3386,(R (R Z4784 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4792 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5830,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z7332,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3427⟩,⟨⟨(R Z192 u84 84),(R (R Z5202 u26 26) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u120 Z1217 120),Z6795,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2318 u46 46),(R Z7584 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3675⟩,⟨⟨(R u65 Z431 65),(R (R Z5357 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,(R Z6911 u75 75),Z1564,Z1564⟩,Z2632,Z3873⟩,⟨⟨Z790,Z5575,Z790,Z790⟩,⟨Z1758,Z7096,Z1758,Z1758⟩,(R u121 Z2957 121),(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,Z6029,Z1083,Z1083⟩,⟨Z2041,(R Z7437 u16 16),Z2041,Z2041⟩,Z3498⟩,⟨⟨(R Z294 u78 78),(R Z5267 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R Z6824 u104 104),Z1341,Z1341⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7639 u108 108),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3735⟩,⟨⟨(R Z517 u43 43),(R (R Z5377 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1604 u127 127),(R Z6949 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u120 (R u116 Z2693 116) 120),Z3915⟩,⟨⟨(R u1 Z823 1),(R Z5634 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1802 107),(R Z7147 u104 104),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z3048 121),Z4416⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z6725,Z1129,Z1129⟩,⟨Z2145,Z7494,Z2145,Z2145⟩,Z3546⟩,⟨⟨(R u71 Z324 71),(R (R Z5317 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1392 u75 75),Z6857,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2434 107),(R Z7740 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3782⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u1 Z1663 1),(R Z7018 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2741,(R Z4168 u84 84)⟩,⟨⟨(R Z885 u26 26),(R Z5689 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1847 116),(R (R Z7205 u28 28) u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3231,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6751 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R (R Z7527 u28 28) u108 108),Z2253,Z2253⟩,Z3618⟩,⟨⟨(R u7 Z344 7),(R (R Z5338 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1472 u30 30),Z6888,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),(R Z7799 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z5458,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1723,(R Z7073 u16 16),Z1723,Z1723⟩,(R u120 Z2857 120),(R (R Z4266 u26 26) u90 90)⟩,⟨⟨Z938,(R Z5739 u117 117),Z938,Z938⟩,⟨Z1925,(R (R Z7278 u75 75) u104 104),Z1925,Z1925⟩,Z3355,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4797 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R Z5842 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z7356 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3439⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),(R Z6801 u104 104),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u110 Z2325 110),(R Z7591 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3691⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1579,Z6921,Z1579,Z1579⟩,(R u116 Z2642 116),Z3877⟩,⟨⟨Z802,Z5591,Z802,Z802⟩,⟨Z1762,(R Z7102 u104 104),Z1762,Z1762⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4328⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),Z6057,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2054 u56 56),(R (R Z7445 u16 16) u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3506⟩,⟨⟨(R u7 Z304 7),(R Z5294 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),Z6832,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R (R Z7693 u28 28) u108 108),Z2401,Z2401⟩,Z3754⟩,⟨⟨Z548,(R (R Z5390 u26 26) u90 90),Z548,Z548⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6961 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2698 116) 120),(R Z4048 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5646 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z7158 u104 104),Z1818,Z1818⟩,Z3071,(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),Z6734,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),Z7505,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3575⟩,⟨⟨(R u71 Z328 71),(R (R Z5322 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1430,(R Z6864 u104 104),Z1430,Z1430⟩,⟨Z2459,(R (R Z7744 u28 28) u108 108),Z2459,Z2459⟩,Z3787⟩,⟨⟨(R u14 Z609 14),(R (R Z5410 u26 26) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1692 65),(R Z7040 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2780 62),(R Z4182 u84 84)⟩,⟨⟨Z909,Z5700,Z909,Z909⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7223 u75 75) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3235 u64 64),Z4624⟩⟩,⟨⟨⟨Z160,(R Z5176 u84 84),Z160,Z160⟩,⟨(R u71 Z1175 71),(R (R Z6759 u75 75) u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,(R Z7542 u108 108),Z2257,Z2257⟩,Z3633⟩,⟨⟨(R u71 Z365 71),(R (R Z5342 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6892,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),(R Z7818 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3839⟩,⟨⟨(R u7 Z716 7),Z5471,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R Z7078 u16 16) u108 108),Z1729,Z1729⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z961,(R Z5748 u117 117),Z961,Z961⟩,⟨Z1940,(R Z7295 u16 16),Z1940,Z1940⟩,Z3373,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R (R Z5849 u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z7399 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3451⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5256,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1250 57),(R Z6808 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2332,(R Z7596 u28 28),Z2332,Z2332⟩,Z3712⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5367 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1584,(R Z6934 u16 16),Z1584,Z1584⟩,(R u116 Z2646 116),Z3881⟩,⟨⟨(R Z806 u78 78),Z5609,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1768,(R Z7114 u108 108),Z1768,Z1768⟩,Z3018,Z4348⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5071 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z6345 u16 16),Z1103,Z1103⟩,⟨(R u57 Z2091 57),(R Z7454 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3519⟩,⟨⟨(R u7 Z312 7),Z5301,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1374,(R Z6840 u28 28),Z1374,Z1374⟩,⟨Z2411,(R Z7708 u108 108),Z2411,Z2411⟩,Z3759⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5395 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1638,(R Z6978 u108 108),Z1638,Z1638⟩,(R u116 Z2706 116),(R Z4136 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5659 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z7178 u28 28) u75 75),Z1823,Z1823⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5102 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z6739,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2226 107),(R Z7512 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3595⟩,⟨⟨(R u71 Z332 71),(R (R Z5328 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6875 u104 104),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z7755 u28 28) u108 108),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3805⟩,⟨⟨Z644,(R (R (R Z5417 u26 26) u90 90) u127 127),Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z7044 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2792 62),Z4212⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5707 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R (R (R Z7253 u28 28) u75 75) u108 108),Z1894,Z1894⟩,Z3322,(R Z4647 u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5193 u26 26) u90 90),Z164,Z164⟩,⟨Z1193,Z6772,Z1193,Z1193⟩,⟨Z2261,Z7554,Z2261,Z2261⟩,Z3647⟩,⟨⟨Z387,(R (R Z5347 u26 26) u90 90),Z387,Z387⟩,⟨Z1553,(R Z6896 u104 104),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R Z7827 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),(R Z5502 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z7085 u28 28),Z1743,Z1743⟩,(R u57 Z2942 57),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),(R Z5773 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u110 Z1955 110),(R Z7300 u16 16),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3382,(R (R Z4768 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4848 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R (R Z5859 u117 117) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z7413 u16 16) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3456⟩,⟨⟨(R u14 Z267 14),Z5261,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u121 Z1277 121),(R Z6814 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),(R Z7613 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3727⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z5372 u26 26) u90 90) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1600,(R Z6938 u16 16),Z1600,Z1600⟩,Z2655,Z3885⟩,⟨⟨(R Z810 u78 78),(R Z5613 u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1791 u43 43),(R (R Z7133 u28 28) u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z3029 57),Z4384⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),Z6719,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7469 u16 16) u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3525⟩,⟨⟨(R u71 Z319 71),(R Z5312 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1388 u75 75),(R (R Z6844 u28 28) u108 108),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2426 u43 43),(R Z7733 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3775⟩,⟨⟨Z589,(R (R (R Z5399 u26 26) u90 90) u117 117),Z589,Z589⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6993 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2723,(R Z4158 u84 84)⟩,⟨⟨Z864,(R Z5668 u117 117),Z864,Z864⟩,⟨Z1831,(R (R Z7195 u16 16) u75 75),Z1831,Z1831⟩,(R u62 (R u57 Z3130 57) 62),Z4548⟩⟩,⟨⟨⟨Z88,(R Z5136 u84 84),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z6743 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7522 u28 28),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3611⟩,⟨⟨(R u7 Z337 7),(R (R Z5333 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1458,(R Z6884 u75 75),Z1458,Z1458⟩,⟨(R u57 Z2512 57),(R Z7772 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3821⟩,⟨⟨(R Z650 u78 78),Z5443,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1706,(R Z7069 u16 16),Z1706,Z1706⟩,Z2843,(R (R Z4253 u26 26) u90 90)⟩,⟨⟨Z921,(R Z5728 u117 117),Z921,Z921⟩,⟨(R Z1921 u117 117),(R (R Z7267 u75 75) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3341,Z4668⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5197 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z6783 u16 16) u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R Z7568 u28 28),Z2295,Z2295⟩,Z3661⟩,⟨⟨(R u65 Z418 65),(R (R Z5352 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1558,(R Z6903 u75 75),Z1558,Z1558⟩,(R u116 Z2590 116),Z3863⟩,⟨⟨(R u71 Z740 71),Z5519,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,Z7089,Z1752,Z1752⟩,(R u57 Z2947 57),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z976,(R Z5784 u117 117),Z976,Z976⟩,⟨(R (R Z1973 u104 104) u118 118),Z7309,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3388,(R (R Z4787 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4793 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R Z5837 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z7333 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3428⟩,⟨⟨Z194,(R (R Z5203 u26 26) u90 90),Z194,Z194⟩,⟨Z1222,(R Z6796 u28 28),Z1222,Z1222⟩,⟨(R Z2319 u46 46),(R Z7588 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3677⟩,⟨⟨(R Z436 u75 75),(R (R Z5358 u26 26) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1565,(R (R Z6912 u75 75) u104 104),Z1565,Z1565⟩,(R Z2634 u52 52),Z3874⟩,⟨⟨Z791,(R Z5580 u127 127),Z791,Z791⟩,⟨Z1759,(R Z7097 u28 28),Z1759,Z1759⟩,(R u121 Z2961 121),(R (R (R Z4309 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4867 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,Z6031,Z1088,Z1088⟩,⟨Z2048,(R (R Z7439 u16 16) u104 104),Z2048,Z2048⟩,Z3501⟩,⟨⟨(R Z295 u78 78),(R Z5273 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1358,Z6828,Z1358,Z1358⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7646 u28 28),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3737⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1605 u127 127),Z6950,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 Z2694 116),(R (R Z3988 u26 26) u90 90)⟩,⟨⟨(R u1 Z828 1),Z5636,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1805 107),(R Z7148 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z6726 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z7497 u108 108),Z2151,Z2151⟩,Z3547⟩,⟨⟨(R u71 Z325 71),(R (R Z5319 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1393 u75 75),(R Z6858 u104 104),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2438 107),(R Z7741 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3783⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5406 u26 26) u90 90),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u1 Z1666 1),(R (R Z7027 u104 104) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2744,(R Z4172 u84 84)⟩,⟨⟨Z887,Z5691,Z887,Z887⟩,⟨Z1848,(R Z7208 u75 75),Z1848,Z1848⟩,(R Z3232 u64 64),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5156 u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6753 u75 75),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z7528 u28 28),Z2254,Z2254⟩,Z3619⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,Z6889,Z1484,Z1484⟩,⟨(R u121 Z2542 121),(R Z7803 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5462,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1724,(R Z7074 u16 16),Z1724,Z1724⟩,(R u120 Z2858 120),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z940,Z5741,Z940,Z940⟩,⟨Z1928,(R (R (R Z7283 u75 75) u104 104) u108 108),Z1928,Z1928⟩,Z3357,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1051,Z5845,Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R (R Z7357 u28 28) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z6802 u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u110 Z2326 110),(R (R Z7592 u28 28) u104 104),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3696⟩,⟨⟨(R u14 Z458 14),(R (R Z5363 u26 26) u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1580,(R Z6922 u28 28),Z1580,Z1580⟩,(R u116 Z2643 116),Z3878⟩,⟨⟨Z803,Z5596,Z803,Z803⟩,⟨Z1763,(R Z7103 u108 108),Z1763,Z1763⟩,(R u62 (R u57 Z2966 57) 62),Z4332⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5059 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),Z6245,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2055 u56 56),(R (R Z7446 u16 16) u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3509⟩,⟨⟨(R u7 Z306 7),Z5296,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1368,(R Z6834 u104 104),Z1368,Z1368⟩,⟨Z2403,(R Z7696 u28 28),Z2403,Z2403⟩,Z3756⟩,⟨⟨Z550,(R (R Z5391 u26 26) u90 90),Z550,Z550⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6967 u108 108),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u116 Z2700 116),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5649 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R Z7163 u104 104) u108 108),Z1819,Z1819⟩,(R (R Z3092 u52 52) u64 64),Z4524⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),Z6735,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z7506,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3589⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1439,(R Z6865 u108 108),Z1439,Z1439⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7749 u28 28) u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z615,(R (R (R Z5411 u26 26) u90 90) u127 127),Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z7041 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2781 62),(R Z4184 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5701 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z7227 u75 75),Z1871,Z1871⟩,Z3318,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z161,(R Z5185 u84 84),Z161,Z161⟩,⟨Z1182,(R (R Z6760 u75 75) u108 108),Z1182,Z1182⟩,⟨Z2258,(R Z7547 u104 104),Z2258,Z2258⟩,Z3642⟩,⟨⟨(R u71 Z366 71),(R (R Z5344 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6893,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,(R Z7819 u108 108),Z2560,Z2560⟩,Z3840⟩,⟨⟨(R u7 Z719 7),Z5486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z7082,Z1734,Z1734⟩,(R u57 Z2938 57),(R (R Z4287 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5752 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1945 u46 46),(R (R Z7297 u16 16) u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3375,(R (R (R Z4752 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u117 117),(R Z5852 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),(R Z7404 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3452⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1251 57),Z6810,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2334,(R Z7601 u108 108),Z2334,Z2334⟩,Z3713⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5368 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1585,(R Z6935 u16 16),Z1585,Z1585⟩,(R u116 Z2647 116),Z3882⟩,⟨⟨(R Z807 u78 78),Z5610,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1787 u43 43),(R Z7124 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z3019 57),(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5073 u26 26) u84 84) u90 90),Z35,Z35⟩,⟨Z1108,Z6713,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7461 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3521⟩,⟨⟨(R u7 Z315 7),(R Z5302 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1376,(R Z6841 u28 28),Z1376,Z1376⟩,⟨Z2415,(R Z7713 u104 104),Z2415,Z2415⟩,Z3760⟩,⟨⟨Z583,(R (R (R Z5396 u26 26) u90 90) u127 127),Z583,Z583⟩,⟨Z1640,Z6983,Z1640,Z1640⟩,(R u120 (R u116 Z2709 116) 120),(R Z4146 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5661,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z7179 u75 75),Z1825,Z1825⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5105 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z6740,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2232 107),Z7513,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3596⟩,⟨⟨(R u71 Z333 71),(R (R Z5329 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1445 u84 84),(R Z6877 u104 104),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u110 Z2484 110),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3806⟩,⟨⟨(R Z646 u78 78),Z5429,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1701 65),Z7054,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R Z4240 u117 117)⟩,⟨⟨(R Z915 u90 90),(R Z5713 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R (R Z7261 u75 75) u108 108),Z1897,Z1897⟩,Z3323,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z166,(R (R Z5194 u26 26) u90 90),Z166,Z166⟩,⟨Z1199,(R Z6774 u104 104),Z1199,Z1199⟩,⟨Z2262,(R (R Z7557 u104 104) u108 108),Z2262,Z2262⟩,Z3649⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z6897 u108 108),Z1554,Z1554⟩,⟨Z2585,(R Z7834 u104 104),Z2585,Z2585⟩,Z3860⟩,⟨⟨(R u7 Z725 7),(R Z5504 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z7086,Z1744,Z1744⟩,(R u57 Z2943 57),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z969,Z5777,Z969,Z969⟩,⟨Z1957,(R (R Z7302 u16 16) u104 104),Z1957,Z1957⟩,Z3384,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5862 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7416 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3458⟩,⟨⟨Z270,Z5262,Z270,Z270⟩,⟨(R u121 Z1279 121),Z6818,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7614 u108 108),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3729⟩,⟨⟨Z499,(R (R Z5374 u26 26) u90 90),Z499,Z499⟩,⟨(R Z1601 u127 127),(R Z6939 u16 16),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2658,Z3886⟩,⟨⟨Z811,Z5615,Z811,Z811⟩,⟨(R u107 Z1793 107),(R Z7141 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z3031 57),Z4400⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6720,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7470 u16 16) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3531⟩,⟨⟨(R u71 Z320 71),(R (R Z5314 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z6847 u28 28),Z1389,Z1389⟩,⟨(R Z2427 u43 43),(R Z7735 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3776⟩,⟨⟨(R Z593 u75 75),(R (R Z5401 u26 26) u90 90),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6995 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2731,(R Z4160 u84 84)⟩,⟨⟨Z868,Z5670,Z868,Z868⟩,⟨Z1833,(R (R (R Z7198 u16 16) u75 75) u108 108),Z1833,Z1833⟩,(R u62 (R u57 Z3131 57) 62),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6744 u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z7523 u28 28),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3613⟩,⟨⟨(R u7 Z338 7),(R (R Z5334 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,Z6885,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7778 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨Z651,Z5444,Z651,Z651⟩,⟨Z1712,(R Z7070 u16 16),Z1712,Z1712⟩,(R Z2848 u56 56),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z924,Z5730,Z924,Z924⟩,⟨(R Z1922 u117 117),(R (R Z7268 u75 75) u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3351,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z189,(R (R Z5198 u26 26) u90 90),Z189,Z189⟩,⟨(R Z1207 u56 56),(R Z6786 u16 16),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2306,Z7577,Z2306,Z2306⟩,Z3663⟩,⟨⟨(R u65 Z421 65),(R (R Z5353 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1559,(R Z6905 u75 75),Z1559,Z1559⟩,(R u116 Z2602 116),Z3864⟩,⟨⟨(R u71 Z745 71),Z5537,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z7090 u104 104),Z1753,Z1753⟩,(R u57 Z2948 57),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z982,(R (R Z5785 u117 117) u127 127),Z982,Z982⟩,⟨Z1977,Z7313,Z1977,Z1977⟩,Z3390,(R (R Z4788 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24443 ok24443)
