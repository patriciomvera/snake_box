import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863185889493046) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 8265060184905422045248) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8191246158425383026700) (lf 7449731143) (lf 7449731143)) (lf 208914994790492)) (node (node (lf 1155211) (lf 9150593950447406153752) (lf 1155211) (lf 1155211)) (node (lf 1396180759832092722) (lf 9372062998708729348180) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 53332287332377) (lf 891813892429758502) (lf 53332287332377) (lf 53332287332377)) (lf 3293467)) (node (node (lf 14161240211) (lf 9150449846254446313516) (lf 14161240211) (lf 14161240211)) (node (lf 9445602264933595545776) (lf 134702523793446) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9371954918371161129118) (lf 3490125)) (node (node (lf 53330676293649) (lf 139651667968076) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964745) (lf 891813890416492552) (lf 48933166964745) (lf 48933166964745)) (lf 15168258218) (lf 3473789))) (node (node (node (lf 1204363) (lf 1144019866924613643) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 9150593972437638709312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448521) (lf 8191120065332397817882) (lf 14027448521) (lf 14027448521)) (lf 140754602934462)) (node (node (lf 7527046280383705464964) (lf 15301640232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136901614297241) (lf 1103473177297993736) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350219) (lf 101166478983210) (lf 122610379350219) (lf 122610379350219)) (lf 3457321)) (node (node (lf 1499283) (lf 8265096202707324796972) (lf 1499283) (lf 1499283)) (node (lf 15235342531) (lf 134703463465030) (lf 15235342531) (lf 15235342531)) (lf 140752589668572) (lf 3359067)) (node (node (lf 12013887651) (lf 126459138850916) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 666609712812425228) (lf 14027399305) (lf 14027399305)) (lf 974931) (lf 94567328481320))) (node (node (node (lf 9463472261) (lf 10200875032) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 8412724213885960978504) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 999910174259494944) (lf 14295916691) (lf 14295916691)) (lf 3449251)) (node (node (lf 1695919) (lf 1026937269984591912) (lf 1695919) (lf 1695919)) (node (lf 1548461) (lf 1103490769752735756) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 909831590682116158) (lf 6510321741) (lf 6510321741)) (lf 3473719)) (node (node (lf 10404368998033136959498) (lf 109963377180726) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 112713432342661) (lf 134704133947472) (lf 112713432342661) (lf 112713432342661)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 1368103) (lf 8265042165009354391606) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 6272586616372495335436) (lf 44535388921925) (lf 44535388921925)) (lf 1108019663920054450) (lf 1008900883859898412))) (node (node (node (lf 40134926016521) (lf 123155503644696) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953460911) (lf 8412724216084984234060) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 101166076330020) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (node (lf 140200551833759) (lf 134704133701664) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913153249393756454942) (lf 7674755366246876266558) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260741)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 828753600028393480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781927) (lf 3391859)) (node (node (lf 22542605918217) (lf 8486511180285328752694) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 828753600296828940) (lf 121510062301325) (lf 121510062301325)) (lf 16712130743) (lf 15033171975)))) (node (node (node (node (lf 155655) (lf 1026920779927552054) (lf 155655) (lf 155655)) (node (lf 11068532857727317475340) (lf 9371864829330008408128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 999876090472939532) (lf 14966989007) (lf 14966989007)) (lf 2007261)) (node (node (lf 1155085) (lf 900814488306286632) (lf 1155085) (lf 1155085)) (node (lf 12416639155) (lf 9372063002007264231514) (lf 12416639155) (lf 12416639155)) (node (lf 66526963769417) (lf 999900283486847014) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 1243039678253408260) (lf 8043681230626878980140) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1153027620096901296) (lf 134701315194918) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 53332690018385) (lf 3260753)) (node (node (lf 87046201075363972919787536) (lf 126458065109076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852041) (lf 7305766411889671651336) (lf 48933703852041) (lf 48933703852041)) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 1597587) (lf 1008916274136809483) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 9372062987713613070400) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 7674701303260138422298) (lf 15101206733) (lf 15101206733)) (lf 17249067233)) (node (node (lf 385055) (lf 864791188308672552) (lf 385055) (lf 385055)) (node (lf 1116998273120780440) (lf 1103489669972656136) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066907) (lf 891806190613872682) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 18143619751945) (lf 8265123224305089069100) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530236715075) (lf 134702925807678) (lf 55530236715075) (lf 55530236715075)) (lf 1859683) (lf 3539291)) (node (node (lf 55528357404707) (lf 139653412798566) (lf 55528357404707) (lf 55528357404707)) (node (lf 12175202411205714526218) (lf 6493920523659648335884) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 679987) (lf 126453166161960))) (node (node (node (lf 10000375941) (lf 7527046284777389129752) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 9371972920119112007752) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 747687704002871332) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 2214731789) (lf 1117012562409111592) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956087) (lf 134699570544652) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 891820490707484740) (lf 14832853197) (lf 14832853197)) (lf 3440955)) (node (node (lf 10403094669) (lf 123157516910646) (lf 10403094669) (lf 10403094669)) (node (lf 117111747289221) (lf 7305541231908302716936) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 3506533)) (node (node (lf 56628540153895) (lf 7822338321638029361206) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 7453178237092054122508) (lf 59928820162629) (lf 59928820162629)) (lf 2040053) (lf 1144008871808172043))) (node (node (node (lf 79791760605864921497911300) (lf 139648178307096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953460881) (lf 9371972922318135263308) (lf 12953460881) (lf 12953460881)) (node (lf 1098995421161226388) (lf 7305793448880598712356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293455)) (node (node (lf 1204243) (lf 7084369473998944649260) (lf 1204243) (lf 1204243)) (node (lf 1144019871287591070) (lf 1103475378200330276) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862875) (lf 999903577189843006) (lf 140202833862875) (lf 140202833862875)) (lf 3227975)) (node (node (lf 4228112411) (lf 119860189937736) (lf 4228112411) (lf 4228112411)) (node (lf 13490512067) (lf 7674593206973476683784) (lf 13490512067) (lf 13490512067)) (lf 15504023753) (lf 3408249)) (node (node (lf 1333088032240467976) (lf 9371972910223507357750) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990906280989769868) (lf 828755799320117260) (lf 990906280989769868) (lf 990906280989769868)) (lf 2023655) (lf 15301640203)))) (node (node (node (node (lf 286739) (lf 900825487919087680) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 9150539929242110165056) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 7674701299961603538964) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 9887797121270329483274) (lf 1144008871808172072) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416639143) (lf 9150621011627589025888) (lf 12416639143) (lf 12416639143)) (node (lf 12691792317210304249880) (lf 855775194571587622) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162407)) (node (node (lf 14295441557) (lf 9371846803936382615596) (lf 14295441557) (lf 14295441557)) (node (lf 5033746499) (lf 1103489672254357546) (lf 5033746499) (lf 5033746499)) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 3422904355) (lf 125358956118106) (lf 3422904355) (lf 3422904355)) (node (lf 13490512069) (lf 7674728314962298044424) (lf 13490512069) (lf 13490512069)) (lf 13503584176538181550126) (lf 3506559))) (node (node (node (lf 872488965) (lf 1026932874555457612) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 9371864833728054919240) (lf 4228243499) (lf 4228243499)) (node (lf 14027399313) (lf 936853181466918944) (lf 14027399313) (lf 14027399313)) (lf 17249018049)) (node (node (lf 1302673) (lf 981890277923356712) (lf 1302673) (lf 1302673)) (node (lf 4228276251) (lf 1103463281961631756) (lf 4228276251) (lf 4228276251)) (node (lf 999920078253867162) (lf 855780692129726512) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522861)) (node (node (lf 10330573015638421438472) (lf 9150593961442522431532) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042086981) (lf 1103503967650562116) (lf 55531042086981) (lf 55531042086981)) (lf 15369789635) (lf 3318163)) (node (node (lf 125905692565667) (lf 7822284278442500816950) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893214411) (lf 7305577262904345001996) (lf 13893214411) (lf 13893214411)) (lf 2007251) (lf 11543863340))) (node (node (node (lf 13221666949) (lf 9150359763266782461976) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 8265096220299510841420) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734814781461) (lf 7010555471708161441828) (lf 46734814781461) (lf 46734814781461)) (lf 3293449)) (node (node (lf 3288473609) (lf 1144037459110920232) (lf 3288473609) (lf 3288473609)) (node (lf 8523341855) (lf 1103489670777962516) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 936857586492899398) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 12684796045) (lf 139650191573046) (lf 12684796045) (lf 12684796045)) (node (lf 7822338331541218279556) (lf 74772696530952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13208400242012121219142) (lf 3457383)) (node (node (lf 88859811120685952419553286) (lf 9150503894947532996662) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 693631315811188748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121147495) (lf 13690830855))) (node (node (node (lf 900803498022609028) (lf 8412616101106624823320) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 417827) (lf 8412697198885266473044) (lf 417827) (lf 417827)) (node (lf 1827027) (lf 891802892078989348) (lf 1827027) (lf 1827027)) (lf 3227925)) (node (node (lf 1220755) (lf 9150404810258172526636) (lf 1220755) (lf 1220755)) (node (lf 35738356162593) (lf 1103489671851704356) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 999906875724726340) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 12819095707) (lf 136352864600136) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 765686709349597192) (lf 15503843527) (lf 15503843527)) (lf 2040037) (lf 3506553)) (node (node (lf 10994466657705893576714) (lf 7822320312737077985344) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 7010555458514021908492) (lf 5436465227) (lf 5436465227)) (lf 1693419988264583256) (lf 16644137080)))) (node (node (node (node (lf 1138821) (lf 1008911876090232839) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 8486484164185122619456) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 7231889373497756303386) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1720444884563509310)) (node (node (lf 11610988677) (lf 13690830888) (lf 11610988677) (lf 11610988677)) (node (lf 12819292327) (lf 1103458883646619656) (lf 12819292327) (lf 12819292327)) (node (lf 12765570287955625001034) (lf 936839987864404006) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309863)) (node (node (lf 1253523) (lf 8412634126500250615852) (lf 1253523) (lf 1253523)) (node (lf 14161584323) (lf 134701986283568) (lf 14161584323) (lf 14161584323)) (lf 123710025212113) (lf 3539285)) (node (node (lf 15235063971) (lf 125359358771296) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 936823495189987336) (lf 13490512009) (lf 13490512009)) (lf 1712305) (lf 10200743943))) (node (node (node (lf 1409392645) (lf 1026940568519524363) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 9150539933640156676168) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 999906875724562464) (lf 6107603027) (lf 6107603027)) (lf 3187075)) (node (node (lf 1433739) (lf 954875276826345512) (lf 1433739) (lf 1433739)) (node (lf 172627486654490) (lf 1103475376589717516) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510321755) (lf 936845485422542896) (lf 6510321755) (lf 6510321755)) (lf 3309873)) (node (node (lf 101715094446217) (lf 9150620983040286703660) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 1103503967784779846) (lf 117111747289283) (lf 117111747289283)) (lf 1876069) (lf 3490145)) (node (node (lf 1026915284114751620) (lf 9150449851752004452406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 8191020978444014092300) (lf 14698537163) (lf 14698537163)) (lf 2023603) (lf 954857688331354156))) (node (node (node (lf 581639) (lf 109961363914776) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 8265123241897275113548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632900) (lf 792723700276658212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3244301)) (node (node (lf 5436219409) (lf 112161729380396) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117047) (lf 134701180551200) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 7674728344649111994430) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 120958896783508) (lf 119859653066816) (lf 120958896783508) (lf 120958896783508)) (node (lf 8412670172896167501956) (lf 7231862342004387381256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13208400242012120989734) (lf 3309935)) (node (node (lf 126456052375714) (lf 8412697182392592056374) (lf 126456052375714) (lf 126456052375714)) (node (lf 121509793849541) (lf 6125057699778824273932) (lf 121509793849541) (lf 121509793849541)) (lf 7986798647) (lf 14227767307))) (node (node (node (lf 106507) (lf 8265096191712208519192) (lf 106507) (lf 106507)) (node (lf 100067571941522) (lf 9371954912317672259668) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023623) (lf 7305703377987562766374) (lf 2023623) (lf 2023623)) (lf 3162395)) (node (node (lf 1269907) (lf 7822284272944942678060) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 134701180977188) (lf 106115691389105) (lf 106115691389105)) (lf 14967070879) (lf 3244363)) (node (node (lf 14966841503) (lf 123158993305676) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 7674638242969750470664) (lf 48933166964805) (lf 48933166964805)) (lf 15235375275) (lf 3375485)) (node (node (lf 783720904639398026) (lf 9150485886046581620800) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 7305766414088694906892) (lf 5302214727) (lf 5302214727)) (lf 16712130745) (lf 900819990360948790))))) (node (node (node (node (node (lf 90117) (lf 981884783653765174) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 8412634137495366893632) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 909804097925365772) (lf 7449862223) (lf 7449862223)) (lf 2105589)) (node (node (lf 1269899) (lf 9371981900930087698456) (lf 1269899) (lf 1269899)) (node (lf 1396180759832092710) (lf 8412724223781565628506) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 66526426865737) (lf 909828290939273254) (lf 66526426865737) (lf 66526426865737)) (lf 3326235)) (node (node (lf 1220629) (lf 9371810775139363586092) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 1103486373450989606) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1843297) (lf 3178833)) (node (node (lf 10625612834976808763408) (lf 119860995244116) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933703852101) (lf 936849886690279432) (lf 48933703852101) (lf 48933703852101)) (lf 7315693645) (lf 3506557))) (node (node (node (lf 1335435) (lf 954873077803057159) (lf 1335435) (lf 1335435)) (node (lf 846773498580074636) (lf 9371954901322555981888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206735) (lf 909828290133966874) (lf 15101206735) (lf 15101206735)) (lf 140204243140798)) (node (node (lf 385041) (lf 15435874344) (lf 385041) (lf 385041)) (node (lf 136902151184537) (lf 1103478674856214536) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733439179) (lf 855777393594843178) (lf 121510733439179) (lf 121510733439179)) (lf 3522857)) (node (node (lf 1499295) (lf 8412670155297269645356) (lf 1499295) (lf 1499295)) (node (lf 14161633475) (lf 134704134553680) (lf 14161633475) (lf 14161633475)) (lf 1153045214564942032) (lf 3391835)) (node (node (lf 15235113123) (lf 136354743648356) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 6051198665889813790732) (lf 936859236700815496) (lf 936859236700815496)) (lf 974899) (lf 327691))) (node (node (node (lf 10000343173) (lf 94568200896536) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 9150593976835685220424) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 114355115524128) (lf 1794259) (lf 1794259)) (lf 3514795)) (node (node (lf 927837191354318986) (lf 1035944469373550632) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1564735) (lf 1103496267310956556) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 936853188446388286) (lf 6241820749) (lf 6241820749)) (lf 3522871)) (node (node (lf 14698143899) (lf 112162400469046) (lf 14698143899) (lf 14698143899)) (node (lf 125908377215173) (lf 134705073340504) (lf 125908377215173) (lf 125908377215173)) (lf 13134604257418382180388) (lf 3391845)) (node (node (lf 30239321546787) (lf 8412616117599299239990) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 828747003226963980) (lf 44535388921869) (lf 44535388921869)) (lf 991349) (lf 1026915279751708683))) (node (node (node (lf 40134926082057) (lf 125354526933016) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 9150593979034708475980) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 101166076510244) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (node (lf 864796144030826654) (lf 16442392608) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357932668928030) (lf 936853182003937342) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342661)) (node (node (lf 2214846491) (lf 139650862661696) (lf 2214846491) (lf 2214846491)) (node (lf 12027736542807803314182) (lf 7010510420318724866056) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15503777959) (lf 3162487)) (node (node (lf 26940786663433) (lf 9150593966940080570422) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 7010510422517748121612) (lf 121509793800333) (lf 121509793800333)) (lf 17114783975) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 1116992772475125814) (lf 155659) (lf 155659)) (node (lf 11068532859376786243596) (lf 8043735284817523802176) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 6272586620770541846548) (lf 13893198023) (lf 13893198023)) (lf 2007229)) (node (node (lf 9887652990688889487364) (lf 918828887084204072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091751) (lf 8486529217773582450784) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 101166210727974) (lf 53332287234073) (lf 53332287234073)) (lf 3277089)) (node (node (lf 10268876947) (lf 8265042159511796252716) (lf 10268876947) (lf 10268876947)) (node (lf 1597507) (lf 134701315375142) (lf 1597507) (lf 1597507)) (lf 53332690018337) (lf 3293521)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 7674701293364533772296) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 1597603) (lf 1144024264971190283) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 8412634141893413404744) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 936833390794637338) (lf 14027432081) (lf 14027432081)) (lf 17249067201)) (node (node (lf 647199) (lf 1008906378532012072) (lf 647199) (lf 647199)) (node (lf 136351858475160) (lf 1103496267042521096) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 936842186887659562) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 48930482233365) (lf 8412697176895033917484) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 1103490773510832196) (lf 46734412161093) (lf 46734412161093)) (lf 6913040483) (lf 3162463)) (node (node (lf 55528357437477) (lf 139654620758136) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500821782538) (lf 828743704692031500) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 13651122103079349665842) (lf 136348770959400))) (node (node (node (lf 11074117765) (lf 7822194189957278826520) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 9371981927318366765128) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 828755800930730020) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 3288473613) (lf 1026943867054456872) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956063) (lf 1103472078591655956) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810651) (lf 936856486981271620) (lf 1810651) (lf 1810651)) (lf 3506491)) (node (node (lf 12684845205) (lf 125356540198966) (lf 12684845205) (lf 12684845205)) (node (lf 125907840311429) (lf 630578720528236552) (lf 125907840311429) (lf 125907840311429)) (lf 1099004218327990436) (lf 3539301)) (node (node (lf 56628540203047) (lf 8043699250522946633782) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 7674539165976971395084) (lf 44535388872717) (lf 44535388872717)) (lf 2007269) (lf 12214255627))) (node (node (node (lf 79791760605869320014209030) (lf 7379562404179991855128) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 864788446912544912) (lf 9371981929517390020684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 7674728330355460833316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 1812111379) (lf 7379517379178834346028) (lf 1812111379) (lf 1812111379)) (node (lf 9371810785588483047582) (lf 1103478676735262756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195679) (lf 7674737355146901635140) (lf 123710025195679) (lf 123710025195679)) (lf 3260743)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (node (lf 13893181639) (lf 747672310840082440) (lf 13893181639) (lf 13893181639)) (lf 2040039) (lf 3424633)) (node (node (lf 1333091880732508168) (lf 9371981917422762115126) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 990904631520952460) (lf 7010528436916257636364) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577781943) (lf 15301959780)))) (node (node (node (node (lf 548883) (lf 918839886428602432) (lf 548883) (lf 548883)) (node (lf 103915460059301) (lf 9371900858127027437632) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 7674755343157132083220) (lf 53331750395977) (lf 53331750395977)) (lf 69826438225983)) (node (node (lf 11611021453) (lf 12214255656) (lf 11611021453) (lf 11611021453)) (node (lf 105015642841255) (lf 9371981940512506298464) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 7305793449980110340134) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 14295408773) (lf 7822338316140471222316) (lf 14295408773) (lf 14295408773)) (node (lf 5570617411) (lf 134702523875376) (lf 5570617411) (lf 5570617411)) (lf 12986944728738600517664) (lf 3424597)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 882780299661443080) (lf 110514274869385) (lf 110514274869385)) (lf 13503584176538181550126) (lf 3539327))) (node (node (node (lf 1409359877) (lf 981901273039798283) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 8043735289215570313288) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 104459510726688) (lf 15101206673) (lf 15101206673)) (lf 2105569)) (node (node (lf 1433745) (lf 1008911876090232872) (lf 1433745) (lf 1433745)) (node (lf 4228210715) (lf 134699569905676) (lf 4228210715) (lf 4228210715)) (node (lf 999920078253801626) (lf 7305793455477668479024) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178801)) (node (node (lf 10268876937) (lf 9371954890327439704108) (lf 10268876937) (lf 10268876937)) (node (lf 97926090784102505085681668) (lf 134703328641092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892579) (lf 3342687)) (node (node (lf 125905692565637) (lf 8265006136212335362102) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980291) (lf 7453151215494289850380) (lf 13758980291) (lf 13758980291)) (lf 2007219) (lf 819749699509993516))) (node (node (node (lf 13221798021) (lf 9371720692151699734552) (lf 13221798021) (lf 13221798021)) (node (lf 35737416572945) (lf 8412670172889455689804) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076821) (lf 7231916400593078714404) (lf 51133264076821) (lf 51133264076821)) (lf 3326217)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 1103490770289606676) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 122058139484248) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 14832279693) (lf 109964048269376) (lf 14832279693) (lf 14832279693)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13208400242012121219110) (lf 3539303)) (node (node (lf 88859811120685952352403462) (lf 9371864823832450269238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 747674506507845644) (lf 114912724082885) (lf 114912724082885)) (lf 8121147447) (lf 13690830859))) (node (node (node (lf 109960827576452) (lf 9150485864056349065240) (lf 109960827576452) (lf 109960827576452)) (node (lf 417811) (lf 9150566961834990714964) (lf 417811) (lf 417811)) (node (lf 1728711) (lf 936838888352776228) (lf 1728711) (lf 1728711)) (lf 3277077)) (node (node (lf 10403094675) (lf 9371765739143089799212) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 1103490771363348516) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862815) (lf 936857580050448454) (lf 140202833862815) (lf 140202833862815)) (lf 3490121)) (node (node (lf 14966579355) (lf 139651399532616) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278210) (lf 828759097586614280) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1876169) (lf 3539321)) (node (node (lf 11745468587) (lf 8043681241621995257920) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 7305703363693911605260) (lf 5436465223) (lf 5436465223)) (lf 206716307161204) (lf 17046683659)))) (node (node (node (node (lf 1204357) (lf 1008911876090232843) (lf 1204357) (lf 1204357)) (node (lf 846773498580123812) (lf 9150566950839874437184) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502259728) (lf 7453250302382673575962) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140754603131102)) (node (node (lf 13758472325) (lf 14227767336) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925158) (lf 1103463281693196296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 828759099868315690) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326247)) (node (node (lf 1302681) (lf 9150503889449974857772) (lf 1302681) (lf 1302681)) (node (lf 15235326147) (lf 1103503966308384816) (lf 15235326147) (lf 15235326147)) (lf 141302345490641) (lf 3178841)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 999873890375893000) (lf 14027399365) (lf 14027399365)) (lf 17248690353) (lf 10200743947))) (node (node (node (lf 2483134469) (lf 1144034160575987723) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 9371900862525073948744) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 936857579513495584) (lf 1745107) (lf 1745107)) (lf 3195139)) (node (node (lf 1695883) (lf 1008918473160097832) (lf 1695883) (lf 1695883)) (node (lf 172626681348122) (lf 1103478675124649996) (lf 172626681348122) (lf 172626681348122)) (node (lf 6241869909) (lf 96764405940272) (lf 6241869909) (lf 6241869909)) (lf 3359031)) (node (node (lf 101165338624136) (lf 9371981911925203976236) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840311491) (lf 134703731114058) (lf 125907840311491) (lf 125907840311491)) (lf 13134604257418382426180) (lf 3514795)) (node (node (lf 125355399856260) (lf 9371810780636921724982) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 666609718046916620) (lf 14698504387) (lf 14698504387)) (lf 1859795) (lf 981879282806915079))) (node (node (node (lf 1122313) (lf 112160387203096) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681310224) (lf 8412697194487219961932) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632852) (lf 855785095276511268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260685)) (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117039) (lf 134701314785312) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 882809986475393086) (lf 69825498701915) (lf 69825498701915)) (lf 3178821)) (node (node (lf 120958896783500) (lf 123158187999296) (lf 120958896783500) (lf 120958896783500)) (node (lf 1630279) (lf 7305649318299359805448) (lf 1630279) (lf 1630279)) (lf 15504007367) (lf 3342703)) (node (node (lf 126456052433063) (lf 9150566945342316298294) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713566560397) (lf 828752500785184780) (lf 112713566560397) (lf 112713566560397)) (lf 13798732086666477748278) (lf 14228217940))) (node (node (node (lf 221195) (lf 8412670144302153367576) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 9150611997831264501844) (lf 1499191) (lf 1499191)) (node (lf 135254830104774) (lf 792724799788285990) (lf 135254830104774) (lf 135254830104774)) (lf 3195163)) (node (node (lf 1466515) (lf 8043645201829859950636) (lf 1466515) (lf 1466515)) (node (lf 106115557171377) (lf 1103503965503078436) (lf 106115557171377) (lf 106115557171377)) (lf 140202699612367) (lf 3342667)) (node (node (lf 35736342749209) (lf 125358016593996) (lf 35736342749209) (lf 35736342749209)) (node (lf 40136939708425) (lf 792708307113869320) (lf 40136939708425) (lf 40136939708425)) (lf 1851594) (lf 3391869)) (node (node (lf 1417261) (lf 9371846814931498893376) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7453340366678639755276) (lf 6375989323) (lf 6375989323)) (lf 17249018041) (lf 918834384642424839))))) (node (node (node (node (node (lf 286725) (lf 1008906381418037302) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 8486421113790339317824) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448523) (lf 936825694213242892) (lf 14027448523) (lf 14027448523)) (lf 2105565)) (node (node (lf 1400971) (lf 11543085096) (lf 1400971) (lf 1400971)) (node (lf 105015777091763) (lf 8486529214475047567450) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972287513) (lf 936849888703545382) (lf 48933972287513) (lf 48933972287513)) (lf 3178785)) (node (node (lf 1243006692703223812) (lf 7527172396562072010796) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1153027620231151792) (lf 1103489671985922086) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 53332690051161) (lf 3211601)) (node (node (lf 10625756950164884619280) (lf 123159530176596) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535120437257) (lf 101164197281800) (lf 44535120437257) (lf 44535120437257)) (lf 7315693613) (lf 3539325))) (node (node (node (lf 1597579) (lf 954873077803057163) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9371972915721065496640) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 101165405241370) (lf 14027432137) (lf 14027432137)) (lf 17249067257)) (node (node (lf 647185) (lf 16643981352) (lf 647185) (lf 647185)) (node (lf 105565532897432) (lf 134702523547656) (lf 105565532897432) (lf 105565532897432)) (node (lf 121510733373595) (lf 7305793452179133595690) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 100066162573458) (lf 9150539918246993887276) (lf 100066162573458) (lf 100066162573458)) (node (lf 15235375299) (lf 16443179096) (lf 15235375299) (lf 15235375299)) (lf 140752589668560) (lf 3440987)) (node (node (lf 8338730055520019054755) (lf 139653278580836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (lf 811091) (lf 1138728))) (node (node (node (lf 11074084997) (lf 7084324427007554584600) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 9371954905720602493000) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 828753601907441700) (lf 1728707) (lf 1728707)) (lf 3547567)) (node (node (lf 1187857) (lf 1144030862041055272) (lf 1187857) (lf 1187857)) (node (lf 4362592311) (lf 134699570364428) (lf 4362592311) (lf 4362592311)) (node (lf 15101305051) (lf 104465953390654) (lf 15101305051) (lf 15101305051)) (lf 3359035)) (node (node (lf 14698111123) (lf 116560447045686) (lf 14698111123) (lf 14698111123)) (node (lf 117111478853765) (lf 16442572888) (lf 117111478853765) (lf 117111478853765)) (lf 15369789637) (lf 3424613)) (node (node (lf 30239724216359) (lf 9150485880549023481910) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 7010456379322219577356) (lf 42336231399437) (lf 42336231399437)) (lf 958565) (lf 1026915282369413164))) (node (node (node (lf 79790579942186610048679940) (lf 126454038577176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953460909) (lf 8486529206778466173004) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364932) (lf 7674701308757696561188) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244303)) (node (node (lf 14027202705) (lf 136350985551916) (lf 14027202705) (lf 14027202705)) (node (lf 1144019871287656622) (lf 134705073340448) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913288357382577569822) (lf 8191291221909447508030) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162439)) (node (node (lf 4228128799) (lf 112163608428616) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347334) (lf 7231871349203642138632) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1108012517094375590) (lf 3252619)) (node (node (lf 26940786647049) (lf 9371954895824997842998) (lf 26940786647049) (lf 26940786647049)) (node (lf 990906280989769924) (lf 7453232280287582666764) (lf 990906280989769924) (lf 990906280989769924)) (lf 2089207) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 1144014369366392843) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 8265096213702441074752) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 7305649324896429572116) (lf 14966972619) (lf 14966972619)) (lf 1810621)) (node (node (lf 9887797105876965343236) (lf 1026915279751708712) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819308727) (lf 9150612004428334268512) (lf 12819308727) (lf 12819308727)) (node (lf 66526963769369) (lf 7231979452087373643814) (lf 66526963769369) (lf 66526963769369)) (lf 3326241)) (node (node (lf 14295408787) (lf 8412616112101741101100) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 1103478677137915946) (lf 4765294659) (lf 4765294659)) (lf 53332689952801) (lf 3342673)) (node (node (lf 2885984291) (lf 139652204838996) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039078920) (lf 855758701897170952) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1648378493358686254) (lf 3441023))) (node (node (node (lf 873787397950750852) (lf 981896874993221639) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449485359) (lf 8486421118188385828936) (lf 7449485359) (lf 7449485359)) (node (lf 15101206729) (lf 101166210138144) (lf 15101206729) (lf 15101206729)) (lf 2105593)) (node (node (lf 81605370723245044590002182) (lf 918839882200645672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1116998273120780440) (lf 134699301928968) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410684874907) (lf 101166881636400) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 48929945329673) (lf 8412724198492798189612) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505183301) (lf 1103496271069052996) (lf 55530505183301) (lf 55530505183301)) (lf 13060754226330580041762) (lf 3211615)) (node (node (lf 55528357404677) (lf 7379562420672666271798) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175256455500754599946) (lf 7010429357724455305228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023669) (lf 139646432772107))) (node (node (node (lf 13221601413) (lf 8264916047727113371672) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 9372062992111659581512) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 7010528450110397169700) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 5435957261) (lf 1035951066443415592) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 134702523645972) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 999906881764573252) (lf 15101305045) (lf 15101305045)) (lf 3522875)) (node (node (lf 12684845197) (lf 126456051843126) (lf 12684845197) (lf 12684845197)) (node (lf 125908377182341) (lf 891787497707929608) (lf 125908377182341) (lf 125908377182341)) (lf 1892455) (lf 3359079)) (node (node (lf 88858040197222780681601030) (lf 8412634131997808754742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 693631314334793740) (lf 59928551661581) (lf 59928551661581)) (lf 2007253) (lf 12885426187))) (node (node (node (lf 110511187435657) (lf 7822320290746845429784) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 9372062994310682837068) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 882795692824231972) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178773)) (node (node (lf 3422724115) (lf 7527091331768779194412) (lf 3422724115) (lf 3422724115)) (node (lf 1144019320927797406) (lf 134702523777060) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321423) (lf 891820484265033796) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 6375858207) (lf 125357748158536) (lf 6375858207) (lf 6375858207)) (node (lf 15503794375) (lf 7231889363602151653384) (lf 15503794375) (lf 15503794375)) (lf 1892553) (lf 3449251)) (node (node (lf 1333091880732491784) (lf 9372062982216054931510) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990906280989720716) (lf 7453250294686092181516) (lf 990906280989720716) (lf 990906280989720716)) (lf 2023607) (lf 15435874315)))) (node (node (node (node (lf 548899) (lf 954868683447631936) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 8265123235300205346880) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 765696601867157530) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1720444884563640414)) (node (node (lf 13758505101) (lf 12885426216) (lf 13758505101) (lf 13758505101)) (node (lf 12819292339) (lf 9372063005305799114848) (lf 12819292339) (lf 12819292339)) (node (lf 52233044189211) (lf 882796792335859750) (lf 52233044189211) (lf 52233044189211)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 8043699245025388494892) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 1103486374122078256) (lf 13356277955) (lf 13356277955)) (lf 12986944728738332016672) (lf 3473749)) (node (node (lf 11476967587) (lf 136354072559706) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 7674737322161552801800) (lf 14027399367) (lf 14027399367)) (lf 2105553) (lf 83565568262155))) (node (node (node (lf 2483101701) (lf 1144030862041055243) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 8265096218100487585864) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 999903577189629984) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2105537)) (node (node (lf 1695889) (lf 1026926274868150312) (lf 1695889) (lf 1695889)) (node (lf 172627486720042) (lf 1103472078054785036) (lf 172627486720042) (lf 172627486720042)) (node (lf 990912328639266970) (lf 882802289893998640) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211569)) (node (node (lf 12416393365) (lf 9150611975841031946284) (lf 12416393365) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 1103496271203270726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859779) (lf 3408225)) (node (node (lf 94569074278532) (lf 8412580088802280210486) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698520779) (lf 7674512144379207122956) (lf 14698520779) (lf 14698520779)) (lf 2023651) (lf 900814488306286603))) (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (node (lf 91880723694654925561987088) (lf 8486457149184428113996) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 7305703376888051138596) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (node (lf 106115691372719) (lf 134700107235348) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810645) (lf 12348932184) (lf 1810645) (lf 1810645)) (lf 3440961)) (node (node (lf 103364428988556) (lf 112163071557696) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670170696942895236) (lf 6493992579054663139336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13208364209366475784230) (lf 3244399)) (node (node (lf 100067236438178) (lf 9150539923744552026166) (lf 100067236438178) (lf 100067236438178)) (node (lf 121510062301387) (lf 891789696731185164) (lf 121510062301387) (lf 121510062301387)) (lf 8523800679) (lf 13691347020))) (node (node (node (lf 109961364447364) (lf 9371846792941266337816) (lf 109961364447364) (lf 109961364447364)) (node (lf 12282388643) (lf 8412724220483030745172) (lf 12282388643) (lf 12282388643)) (node (lf 1827015) (lf 828755801064947750) (lf 1827015) (lf 1827015)) (lf 3424537)) (node (node (lf 12013707411) (lf 7379562415175108132908) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 1103492970386636836) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070927) (lf 999910174259609674) (lf 14967070927) (lf 14967070927)) (lf 3162443)) (node (node (lf 1564831) (lf 116561923440716) (lf 1564831) (lf 1564831)) (node (lf 1646665) (lf 7231916385199915925512) (lf 1646665) (lf 1646665)) (lf 2040009) (lf 3187075)) (node (node (lf 11611234467) (lf 8265042170506912530496) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 855785093665898508) (lf 6376005711) (lf 6376005711)) (lf 1693419988264583256) (lf 17046790270)))) (node (node (node (node (lf 1335429) (lf 1008911878976176192) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 9371927879724791709760) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 7674611231267590848538) (lf 114912858317001) (lf 114912858317001)) (lf 140754603131070)) (node (node (lf 112711552835717) (lf 14630469672) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115288719513) (lf 134699301470216) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955624935450) (lf 7010555475006696325162) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3408169)) (node (node (lf 1499289) (lf 9371864818334892130348) (lf 1499289) (lf 1499289)) (node (lf 13624729795) (lf 134702926594110) (lf 13624729795) (lf 13624729795)) (lf 1153045214564942032) (lf 3227993)) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 74774173384712) (lf 114912455598217) (lf 114912455598217)) (lf 17181573296) (lf 10201686040))) (node (node (node (lf 4630618117) (lf 1144037459110920203) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 9150566955237920948296) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 108857557303328) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 1433759) (lf 1026932871938015272) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 134702523580428) (lf 12953559213) (lf 12953559213)) (node (lf 6241869901) (lf 882809992917844030) (lf 6241869901) (lf 6241869901)) (lf 3408183)) (node (node (lf 1269787) (lf 9372062976718496792620) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 134704133767248) (lf 125908377182403) (lf 125908377182403)) (lf 13134604257418382426148) (lf 3539297)) (node (node (lf 1026915284114751620) (lf 7527172402059630149686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 693631310576697356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763) (lf 981879286095626284))) (node (node (node (lf 22541666230281) (lf 116558433779736) (lf 22541666230281) (lf 22541666230281)) (node (lf 106114751783085) (lf 8486484170782192386124) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726246480931749908) (lf 891813892295540772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293453)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117023) (lf 16443179040) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 7674737351848366751806) (lf 69825498701903) (lf 69825498701903)) (lf 3195205)) (node (node (lf 990895282450497676) (lf 125357211287616) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 56630151028807) (lf 7674584199774221926408) (lf 56630151028807) (lf 56630151028807)) (lf 15504007335) (lf 3482023)) (node (node (lf 1035927981531652258) (lf 9371927874227233570870) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301381) (lf 7010501415318493364236) (lf 121510062301381) (lf 121510062301381)) (lf 17114800375) (lf 14630469643))) (node (node (node (lf 352267) (lf 9150539907251877609496) (lf 352267) (lf 352267)) (node (lf 1396149973036711974) (lf 9371972926716181774420) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 53332287332425) (lf 855785095410728998) (lf 53332287332425) (lf 53332287332425)) (lf 3244315)) (node (node (lf 1728659) (lf 8265006130714777223212) (lf 1728659) (lf 1728659)) (node (lf 141300197695665) (lf 134701181157412) (lf 141300197695665) (lf 141300197695665)) (lf 17114587343) (lf 3391821)) (node (node (lf 35736342700049) (lf 126457528238156) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933703852103) (lf 855785093397463048) (lf 48933703852103) (lf 48933703852103)) (lf 1851562) (lf 3416479)) (node (node (lf 26941055131685) (lf 7822338327135587500096) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 7453376395475658784780) (lf 7449731147) (lf 7449731147)) (lf 1153058410315284664) (lf 918834384642424843))))) (node (node (node (node (node (lf 548869) (lf 1026920777309929483) (lf 548869) (lf 548869)) (node (lf 11068532859376786292772) (lf 9150503900445091135552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448519) (lf 76973196640268) (lf 14027448519) (lf 14027448519)) (lf 2105533)) (node (node (lf 1663115) (lf 864785690750451752) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 9150621008329054142554) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 101166210547750) (lf 66526426865689) (lf 66526426865689)) (lf 3211553)) (node (node (lf 10182981044251920580612) (lf 7822320301741961707564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231119024) (lf 1103496269055787046) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 53332690051105) (lf 3244369)) (node (node (lf 10625756967207516225552) (lf 125358553464916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 7231979435594699227144) (lf 48933166948361) (lf 48933166948361)) (lf 7315497005) (lf 3359103))) (node (node (node (lf 1335443) (lf 1008916274136809479) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 9371981922920320254016) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 7453340374375221149722) (lf 114912724066449) (lf 114912724066449)) (lf 2105599)) (node (node (lf 253963) (lf 17046683688) (lf 253963) (lf 253963)) (node (lf 136352328261814) (lf 1103486371437723656) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 882798991359115306) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 1253401) (lf 9371900847131911159852) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 16443179118) (lf 1613893) (lf 1613893)) (lf 140752589652176) (lf 3490139)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 6272559594774731063308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811059) (lf 123151745089547))) (node (node (node (lf 13221568645) (lf 7379472332187444281368) (lf 13221568645) (lf 13221568645)) (node (lf 855780697969082534) (lf 9150611991234194735176) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1728659) (lf 7305658340891777351716) (lf 1728659) (lf 1728659)) (lf 3383707)) (node (node (lf 1140957193) (lf 1026940568519524392) (lf 1140957193) (lf 1140957193)) (node (lf 8523358271) (lf 1103503963892465676) (lf 8523358271) (lf 8523358271)) (node (lf 14832853205) (lf 999903583229689918) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 981871590588432522) (lf 119858981978166) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 5460866824533992112136) (lf 125908377247941) (lf 125908377247941)) (lf 15369789605) (lf 3457381)) (node (node (lf 56628003282983) (lf 9371846809433940754486) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928551710733) (lf 7305604284502109274124) (lf 59928551710733) (lf 59928551710733)) (lf 958549) (lf 1116987274916986924))) (node (node (node (lf 79791760533807327459983364) (lf 136349643374616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686289) (lf 9150611993433217990732) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 855774095059959844) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260687)) (node (node (lf 936845489248239752) (lf 139649520484396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1144019871287656606) (lf 1103473179177041956) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101321435) (lf 936853183480332350) (lf 15101321435) (lf 15101321435)) (lf 3211591)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 7305658325498614562824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1892581) (lf 3375481)) (node (node (lf 1333091880732508196) (lf 8486529194683838267446) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 936861435992506508) (lf 8191102043237306908684) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114783927) (lf 15301640199)))) (node (node (node (node (lf 548875) (lf 900825483422728199) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 8486457142587358347328) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972615) (lf 828753600833699860) (lf 14966972615) (lf 14966972615)) (lf 140753864720572)) (node (node (lf 81000834017446539126980612) (lf 1116987273641295912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 9371972933313251541088) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426767385) (lf 7674701309857208188966) (lf 66526426767385) (lf 66526426767385)) (lf 3195173)) (node (node (lf 10268876933) (lf 9150485875051465343020) (lf 10268876933) (lf 10268876933)) (node (lf 5033730115) (lf 134702523826218) (lf 5033730115) (lf 5033730115)) (lf 53332287299617) (lf 3375445)) (node (node (lf 2886000675) (lf 123159932829786) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 7305793433487435923464) (lf 114912455614661) (lf 114912455614661)) (lf 1648386740299874350) (lf 3473791))) (node (node (node (lf 1089541) (lf 981896874993221643) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 9150503904843137646664) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 104465953177632) (lf 123709085524113) (lf 123709085524113)) (lf 17249018081)) (node (node (lf 1187979) (lf 954868679756480552) (lf 1187979) (lf 1187979)) (node (lf 136352328261784) (lf 134699302109192) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253867210) (lf 7674701315354766327856) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457325)) (node (node (lf 48930482233353) (lf 8486511174787770613804) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 134703328460868) (lf 55531042054213) (lf 55531042054213)) (lf 1876195) (lf 3277151)) (node (node (lf 10773348921001831055364) (lf 7527136373262611120182) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416455883) (lf 7231790286609372577804) (lf 120410416455883) (lf 120410416455883)) (lf 2007267) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 8412490000317058220056) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 8043735291414593568844) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369429) (lf 828759099465662500) (lf 48933972369429) (lf 48933972369429)) (lf 3260681)) (node (node (lf 2214731785) (lf 1117015860944044072) (lf 2214731785) (lf 2214731785)) (node (lf 8523341879) (lf 1103486372243030036) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 107764488454212) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 14832328845) (lf 136351656640566) (lf 14832328845) (lf 14832328845)) (node (lf 8412670172896167502018) (lf 936823494652723208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61029808136231) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 8486421108292781178934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 8191048000041778364428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523817079) (lf 12886040640))) (node (node (node (lf 83572548509828) (lf 8265042148516679974936) (lf 83572548509828) (lf 83572548509828)) (node (lf 450611) (lf 8265123246295321624660) (lf 450611) (lf 450611)) (node (lf 14967005383) (lf 7674737337554715590692) (lf 14967005383) (lf 14967005383)) (lf 3195157)) (node (node (lf 5570207763) (lf 8412535047308448284716) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 1103486373316771876) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 936856480538820676) (lf 17114603743) (lf 17114603743)) (lf 3342663)) (node (node (lf 1302683) (lf 126457259802696) (lf 1302683) (lf 1302683)) (node (lf 15503777987) (lf 7305676339897124077576) (lf 15503777987) (lf 15503777987)) (lf 16711999689) (lf 3473785)) (node (node (lf 1400875) (lf 7527172407557188288576) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8191120057635816423436) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981890277923356683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 8412697187890150195264) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 828753601236353050) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1720444884563640382)) (node (node (lf 112711552868493) (lf 13422362664) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388647) (lf 9371981942711529554020) (lf 12282388647) (lf 12282388647)) (node (lf 52232909840411) (lf 891803991590617126) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 12282175635) (lf 8265060173910305767468) (lf 12282175635) (lf 12282175635)) (node (lf 13624713411) (lf 1103489672657010736) (lf 13624713411) (lf 13624713411)) (lf 12986944727638820388896) (lf 3490133)) (node (node (lf 12013838499) (lf 139652607492186) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 891787498916200456) (lf 114912455614601) (lf 114912455614601)) (lf 2105521) (lf 774702701744422923))) (node (node (node (lf 4630585349) (lf 1008926169741606923) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8412670170690432434248) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 107758045659168) (lf 1728595) (lf 1728595)) (lf 17248821441)) (node (node (lf 1302667) (lf 1008916274136809512) (lf 1302667) (lf 1302667)) (node (lf 172627486720026) (lf 1103473177566429196) (lf 172627486720026) (lf 172627486720026)) (node (lf 1810525) (lf 891809489148756016) (lf 1810525) (lf 1810525)) (lf 3244337)) (node (node (lf 12416393353) (lf 9371972904725949218860) (lf 12416393353) (lf 12416393353)) (node (lf 117111478853827) (lf 134703462678598) (lf 117111478853827) (lf 117111478853827)) (lf 1859747) (lf 3440993)) (node (node (lf 125355869642914) (lf 8486367065097252634678) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198019) (lf 666609716570521612) (lf 13893198019) (lf 13893198019)) (lf 2023635) (lf 918828891312324652))) (node (node (node (lf 319495) (lf 105563317338136) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 9150539935839179931724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 7674638258362913259556) (lf 51132995510293) (lf 51132995510293)) (lf 3195149)) (node (node (lf 5436088337) (lf 109962706092076) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372703) (lf 1103472078994309146) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 7305793463174249873470) (lf 1810637) (lf 1810637)) (lf 3522881)) (node (node (lf 120956615032972) (lf 116561118134336) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172895966150788) (lf 828752500516749320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13208400238163494748198) (lf 3285391)) (node (node (lf 126455515504802) (lf 9371900852629469298742) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724082829) (lf 76973196181516) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631) (lf 14227767303))) (node (node (node (lf 109961364504713) (lf 8412634115505134338072) (lf 109961364504713) (lf 109961364504713)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 828759099599880230) (lf 2023647) (lf 2023647)) (lf 3522841)) (node (node (lf 14161191059) (lf 7527136367765052981292) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 1103496268921569316) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587355) (lf 114356591984720) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 1826975) (lf 119860458373196) (lf 1826975) (lf 1826975)) (node (lf 44535120453701) (lf 7305703361494888349704) (lf 44535120453701) (lf 44535120453701)) (lf 136354878750920) (lf 3219847)) (node (node (lf 11745452195) (lf 8412616123096857378880) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 909828289194442764) (lf 7449747535) (lf 7449747535)) (lf 206716307144792) (lf 864791188308672523)))) (node (node (node (node (lf 1597573) (lf 1116998270033264704) (lf 1597573) (lf 1597573)) (node (lf 846773498580123788) (lf 8486511185782886891584) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448525) (lf 765696604954247194) (lf 14027448525) (lf 14027448525)) (lf 1153061708849987774)) (node (node (lf 13758734477) (lf 15033172008) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184567) (lf 1103472077786349576) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765561280206010400794) (lf 855785095679164458) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3424553)) (node (node (lf 12282224787) (lf 8043735273822407524396) (lf 12282224787) (lf 12282224787)) (node (lf 14161600707) (lf 134703329247300) (lf 14161600707) (lf 14161600707)) (lf 123709958095056) (lf 3277145)) (node (node (lf 15235080355) (lf 139653010145376) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 5682263784414951669772) (lf 13490495625) (lf 13490495625)) (lf 974947) (lf 864774695634010119))) (node (node (node (lf 4630683653) (lf 1144039658134208523) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 9371927884122838220872) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 111056580591648) (lf 14295916739) (lf 14295916739)) (lf 3350935)) (node (node (lf 1695903) (lf 1008922871206674472) (lf 1695903) (lf 1695903)) (node (lf 1581245) (lf 1103489670241091596) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 891817192172601406) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 6107160603) (lf 105565330604086) (lf 6107160603) (lf 6107160603)) (node (lf 117111747322053) (lf 1103503968455868496) (lf 117111747322053) (lf 117111747322053)) (lf 13134604253569890156580) (lf 3162467)) (node (node (lf 125355869642884) (lf 8043681236124437119030) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (lf 1728691) (lf 1008900880973791243))) (node (node (node (lf 40133852274697) (lf 119856968712216) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 9150566957436944203852) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 936849888569327652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326221)) (node (node (lf 14026940557) (lf 123156845821996) (lf 14026940557) (lf 14026940557)) (node (lf 140200551833775) (lf 134703328296992) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701855) (lf 891817185730150462) (lf 69825498701855) (lf 69825498701855)) (lf 3227973)) (node (node (lf 120958896734348) (lf 126456722931776) (lf 120958896734348) (lf 120958896734348)) (node (lf 12027628456416746422278) (lf 738665111585325064) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16577781959) (lf 3359091)) (node (node (lf 26940786663461) (lf 8412724203990356328502) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 6494001588452941152268) (lf 114912724033677) (lf 114912724033677)) (lf 2040055) (lf 14630871130))) (node (node (node (lf 614411) (lf 9371900836136794882072) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 9371981933915436531796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 882806693175001126) (lf 66526963769429) (lf 66526963769429)) (lf 3277083)) (node (node (lf 12013756563) (lf 8486367059599694495788) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118384) (lf 1103478676869480486) (lf 869299194305118384) (lf 869299194305118384)) (lf 17114587295) (lf 3457357)) (node (node (lf 53330676293657) (lf 136353133035596) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 882806691161735176) (lf 44535120453641) (lf 44535120453641)) (lf 1654954) (lf 3441021)) (node (node (lf 26941055131661) (lf 8043699256020504772672) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 891789697939456012) (lf 6375989319) (lf 6375989319)) (lf 893021) (lf 918834388870463542))))))
set_option maxRecDepth 524288 in
private def p27713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e63ba8678819701e406582030076022a73bc08302e639a273ac1930375199e2b181d6815b02b433387570e5e1382692c0471a4939ce02280729cdf01047374e718cce02b2737c1371bd539b61cc80729cd7039420380c29cd3039472c46738eae19ca374c2f10305199605686650eca1ba471e4e3f9b7e1922330c0ad1c7e1982733c05500fe18f47214e6586220eb20e8c1d1015936a61178da89cc704bc0c24e618dce1bde3bb86f69cbf021411d80c29cbb015405686610eea19240348005037d396e13380c29cb310240614e57818602040ad4e55815a198433287750eca19243748067000e0d7a372c6e50eea1c0c20d4e53847a030a728c3850829393e6f181889c9b049c0924e4b84f60bb2724c031011d19a605686690b231cc43ac85909c8f049c13d81249c870fc402a83111c85391602a8e4386fe0d82720c093044538de71b80ac9c7f1dd438184169c7b01541bf83649c7710ac0614e3981be088a71bc6650c9a01a2335c66b0159139630984e49a5f14346974e358c9a1c1a719c661015938c62b381b69c5f07ec12b41bf837e073a3b0c77d0ec216aa716c05503c200d40324e2b8c9a1ada714c2f104b51a66286841a83a31a640e84db9815a36e40c446df8eca1b7a713c1b7037638960ca821e9c4703c46f646ef8d9e1bba710c04b042a387e0ca81b48cc7198c0564d2f815a106c69786609c3b03741354e1b9bc6060a70cc265043d37160c98dc49c2f0154063808b00ce385632686588d431a846b9c5c31ae51a86350876e9c27093c17b4d69809e012c0af469f9ad21a7a708c2c705e5383e3c586c78efa1b1a706c13300dd382e38686cf0cbd1aa60ba82e88cbb1aa4398865c9c13037410c826a9c0f1dac36a4e05847a0752701c5f31c0318043b4877d0ef51a863ae86a103cd37fe3ae86a08c87190c38b4dfd847a36826b9c5cf0be51c8e3be87228d8b35cc362476b8eda1daa6fdc669015937e621685268beb170c2e785f5087212ec3b4845b0e231df43884d799af21b126fbc4290b3937d60b882ec9be709bc16782b68f0f1e243c38d868cdf19bc3bb864a9be30a841724ded82ea37b26f7c4050b3937b614681249b7b015c3338697015a16240e946a783e202b46de86a68d4b1dd43524deb81b601ba6f4c0e3074201da6cdc0411b35379e0bc80c29bcb063c2a781d28d2b1d9434a4de38d1219363b2864c9bc31e243624ddf817e0bb26e9c6a71ba6095a32bc7770cad369e6d382569a2316ac3008d110ebd36666cc86188c8f191c3c386189baf01f402b818f1bae07c46e7c6931b9b1ddc35346999b9e1a52348c0571bad18fe065820304ad18f637780ad0c7e19aa31cc6910d3218e431e86490dda37326eec665015937366e680689bb71d943744dd98d321cc43764dd7831e073a6eac0451a69374e3bb86b49ba3021c20280c29b9f1d9433246b98c7a1ae26e6c00706c1372e0208dc98ada01ca6e3c0651b4b02b46d286489b8b091414581d48cff1d5c33f4dc3871e0d4a6d9cdb30d2137063ba86908cf71ddc33d4dbf8eea1b926dec7770cc536ee34281849b7336943424db7816209aa6dac0f1024936ce3ba86489b631a1c6d7c7770cdd36b631e86989b5704d409241bf8d3202b431e8668836f06dc00e81be828f020c0a34da9831e07320a3c0f9028d369e05686b31b4b1dd43304da3816202cc1764da1832607526cfc19303ad36762e78d850c2d34a60238d289b37036c0394d998f0e191c3bcc7790c01365e04181469a0f173c68342e782f21482172c2e7017a0b926cac0bf05d1364e313861c8d87173419f84d308c9191632286c29b2317342fe4d8f833a067c2e04d57857e135c6ab46438c861dc26c6cd771b0b1e1c3238d849b1702541f64d898ba217c26c3c5cf0c3135766ae86c48c831dac32086d505e536163b385f09b0709241794d81882216726bfc275005935f62f085c90c620a7c2fe4d7b9a7600b26bcc6470da135de2eb86189aeb05fc17a4d738c8e1b4417a4d7185ea0a046b7c6d10d771e2435d4d6d8a221c443be87349ad7173421d84d50222119a6b4c6410da9359e26a860e9acb13243074d6388561672389c76d0e2535862ee861c9abf1c9c39d86ca8e431e243904d5d8f121d9a6adc6410d7e0a026acc26904c2030a6abc09502b5345e2d78d169aab0afc3074d53848607e26a8c4c9076a0f926a7c5110ed61db439b4d4d8bae0b2413f4d4b803600a41a84213832a084c0fc4d4981c201ba696c31d1a59351e3158d45857a183a6a1c5e906e535061b9855b0abe170269fc5c50a8634f630087450eda1dfa69dc1970332170269cc4cf07d11cae3ba872a9a6f133c1f64d35874201ca699c5c90bba17f2698c39f00e534be3ba87029a5b021c20583bc8a37146c28c860e9a47021c18b8d229a57101c1c7831506e534a6071839d00e5349e20485009a4b038c1ce80709a470f4c20283bc9a431804179877b0efa1b4a68fc5b11a3b135c68dc2c10c1d34662d88d17857e345626b860e9a27126430087211a231e243bc4d0f833607e2686c5c30be614f4685c7690e871df43a146af840e1804357875d0f013426267860e9a0f17cc30b87671a0b1e243c34d038b8612242fb4d018b86174c2fa4cff887e11040164cfd84de0b1415a4cfb833609040ee4cf98392079a2f8c5c30be1) (q (ReplayFast.packedGroup 6 0xa0a7bcc031078602327bbc04f02293dd611f826a9ee71ce43b14e85807e3a127b8c0850486030a7b7c671020d19be1c384550cde019a7b6c0ff1b2e13dc1724f6b847e0b8a337c66f020d3da607f8d968f071e0c3254f6780a615240dd4f6580a600b27b1c6290c353d86113818d03fa07c27afc0c1016a075c00e80729e8b102c7a24f5d82e23d6e12182e29b1b0b3c6c64f5989ae027c0af4f57861239a42934f558a5614f27a9c74d0e813d4639c87909e9f13442904f4d8c62183a7a5c4cd08c93d2621e84649e8f17247a14f45863a0dca1acc09f04450d3e1a7801f06b13d0e316860e9e83037c0504f3f809a0f6c18b83509e7b10a42934f3b8e2e1d8a79cc4db0972144a79bc4c7087a119a79ac7691e253cce38887430a76169422c43d189860cc41e84f31858e0ae2797c43b08d137e63198df89e5b10ec2334f2b868e152a772c3b51dc93ca6319860e9e4f1c94792c76b0be53c8e26c84b09e4314bc2bd4f1f89920ed42574f1d88763c6e26a8464893b136c24e4f198e2e1dc42f84f178e26116a78ac5a905753c4e2e785f09e23090c1744f0f8ed217c2786c6350c1d3c2e193853a9e13044c2354f0788221442782c4430961396e12f8e5a9e0710a42914ef989763be2780ce0705e93bfe08884669dfb38042f84efb881210cc0614ef98872127a6fac2431be9003602b86ed1bb636b46ee800d039d3bde03f83fd0de93bd600d81b49caf135c6ab82bf1cad3bce26484b49de3013c0dd4eef8cae1b9a71fc3611c7e01a2776c5cb03753bae299857a9dd300dc1bd8361196738fc0334c03980632dc1c38cb298070dec1c08cb497fb300c2a78bfc89eb13d422184ae8a4b179430e451f8a4a181428f4d3181c2011c6984ee785e2059470d4ee58886131427384ae9dc704ec092408f819a00f41e5808e9ba707f46e94ee1806a01a273fc5371cfd3b7e2f3861a9dbb13bc28e431f86420c7c2e04edb880e0dca76cc1151daf13540ad4ed588761192769c43909313b460c58e2d1b66073275dc0e11d753b3e31a83029d9b0e441b94ecb87ea1bd2764c17501850bee17d860e9d8f38540464ec58712019c761c6530e1a106a760c17702493afe2cb860e9d7b35bc1794ebb826e37b400d806e9d7305d411f82f9051a0b8a75bc4b90c753ad61fb86609d6708cc6ee4eb1818210d2757c17905c53ab6269860e8b37166c3074e69847e05e47344eab8a661602361c43b0d853aa628784149d4f0c341af4ea585820882751c54d06e53a860c2808d0cae1a1a74fc31906a93a7626186009d3714bc2c04e998ce2196232ec0d50072197274bc3cb011934d60718d348cbb07fc32e4e95805606ea749c50f03093a4620384349d1f054c0a88e809d1b15c40db4e8b80560d4a744c00706bd3a1e02080db1a693a0e06b8e829d0b11540834e838a1e36ee37a8dba9d03165430741bd9a7606f2733c64d00d139962f2861a9ca305d46da4e498072022a722c1b503321602719c31507220d52714cd3d0a81385e17782e29bcb19c40824dd981be0f7c0504dd7862a0d5232ec08b0cba07c26e9c227031a374c0f84dbd8c021b5c17a431986360c642e04d338c4a34ca3c4c6290f0b1794277861a8d271a4c3c1c65701151e066ec83608eff00c404541bf80ae06fa0e8c05703a11df611b8dbc8ef70fe4733463980b218e23bbc0d31ca11a661fa86988eeb08ac714476d80fe3992272c40309c91d9602c8de48ebf01e470b475d87e639123adc0791c911d661178dd68eaf013c0da406980aa01a2032c05500c9019e02a806680d70154035453f8b8a14fa2a0c5c50a81073602b81cc811f01e404741f180fa07c20a0c07b02810d8e02c836286c301641b0408b80f2022a1d4c07f07510d7e02c835e86cf01641b3436580b20d920e9c05703a5073e02b81ce874f01fc1d343ab80fe0eaa046c0790119024603c809088bf171c22f445d8b8e117222dc5c708b50eb603f83ac8be7170c2f945f78b8617da22cc5c708b1150e2e285428a77171429d453d8b8a14f23a7c76d0e9d1afe3b686be8ceb1db433a47458eda1d1239dc77d0ebd1bf63be86fc8d5b1df4356471d8eca1c72338c7650ce1176e3ba85da8a5b1dd429646f58eea38ca36cc7750de91b5e36c86d68d9b1b6436646b18db21ac2351c6d90d4519de36c86768e731cec39c47278e761c9a38bc73b0e2d1c0639d87008de71cec37947518eba1d4237fc75d0dfd1bc63ae86f08e8f1d743a345ab8f1216aa3a6c7890e991b3e367875a8e671b3c399470d8d9e1c32371c6cf0dc51cc639887588e5f1d5c397471f8eae1c7a345c7570d15005e3bb80168dbb1ddc36e468f8eee1a3a300c7850c011d8e3c186008ebf1dec300473f8f02180231dc77f0c01176e3b185da8b571d7c2d5452d8e7e14b200bc63b002d386e06780551c3536a602b8da89b23177c6c84d53810a354a109c08504250ef604383bc8143020405041f9810a07e2687c0851a1d119e2e684668a97172c2a5446d8b9a11b2234c5cd08d111962e6846488d7173423545fd8b9217f2711c1351c4537560718dd49bd701046f54e1b9c36019273fc5350059055e15e821a82ab055c30681549cfb08ac06a82f104a91ba606a86e89cf7140473cc44309690c1e313862085ff0c1c30382fe8df71b3c37d4d49808a3522706c0431c19) (ReplayFast.packedGroup 6 0x3fa2828c4d702bd412e25d843908b136163b484bb0872412a30acd850c293fc60c58ff08c8319042fb4f739ee6145a827c1b50a95413626b83eaa0971c4422c50498c4e183a823c1670309411624a8140a0870f4c69190419e6e0d4281fc4c907d140f6304815ea077078462a503980720324046503789aa3cb274cc6710cf90bf601c80c91d310bee17e82faa06b19ac3868418a067062c0e650318c8617da817c18f037d1a4611786909da30784768502d8c66149a815c7871ae540a61bc8b769fe3077c7f8502788763d2a7d4c4bb1f51317e0f08c5ea04b134c76a45ab8b561d9a811c4ab1b2d4086295853aa03f407c0f081e51932166463d501f989231cc0f1859918b140762698f2ca03700c46e3501986f6332a80bc5cb0c1d40562e78614a0270ed42bd5011813e0fb231ec63d06cd403e2fb87671a0a40361638d86a0170c441d350098c6a355274cc08d1d32041a5c0ccc9170138fe00a80051c7d401e1df83569daf161476b500589723662664c37f070a3322777c6491b7e0d7a774ceef011931e61868ee8988f311c0f28c78a007077c0f08b7aa0030b246bb8fff85e63ff636b87929eb30b047ac4ffb841a09aa7fcc4cb0c1d313e0f181e1189d3fde0df8ff5802a0d9a660c60b19813fce32786eb06fe0d7c00380669fe308a40df46398c72073a6b8c1691ae13fbe265815e9fdb0c341bc835e9fd7062c7f4c237039d3f9e78d81149ccf399c3834fe58082036c03846f98dbe1be27f1c6270c353f861ed8fdf862e0ef27eec0b1016613dc1764fdb8bce1872254c4a91b2d3f6627b8d969faf363c0ea4fd5888a0c942e04fd3895634b27e8c22f03a53f3e26483af09e93f360f886ab0d9e16325f8cbf10b193f2e0bf8f010bed200631488009f9304f415b4fc783ae008c0614fc58ed21d0c29d4fc38bc6186a7e0c587079d3efe21d8fbd8bda17022a0c5830a81351631b8d449f77010c03a4fb989a2148a70cc5e705b238622a0c32d0a7511462d284510a813ede1da83ea8e0314ac2c1853b079e1c043a44fb58bda11ea7d9c4b909b612627d6c2c1013e087a755c5850356093c10547d5810e021475547b38faa1ecc3f84f178bc6364a76cc20317d11ece3d98f9a9daf06ac2a145139ee6144a3eac7d50f61395e2678f168fab20443de87d4903f1c5c22c47bd89aa0afc3de47db89ae0fa23eac0bb017202dc0408083057e056c0aa8e57096e132c08187d48f8b161c40f47c18102020c76b47b39db21fc43ed88310f651ef62e68f0c8f73021c04287c48f671ecc2e982bf10223eb43e087b9097e11fc2f887690e220204041815b02aa132c0818fa90f791f162c18e9b0f893ec60408019010a008c0dd82209f5f0204042821e90630af44184fad8102020c26a815d02220aaa408c2bf10213eae2e985f298a313347964bf18e6237ea3edced90fb61fc25eec20103fa2fc23f5cbdd03fe31423d2c7a503561faa78bc087010210a41f4481f810e02142c2881e8fb70afc05d80b9016e020404182ab102205540ad8e570206044425b84cb0fab170c3f287d50fb61f7c2c38f169db30a8c15f8ed89f5310e422d4fa7810e020c2638fa69db30204010801901063b640aa4fa7887a12d2776c081010a0882722c03100c93866315861e9ab718b47d14cc19dda0882650c73f0e8e14ea64fc221184b006401181ba906302040428e18903f3a6c418481d810e02142bf48058ba6201240ac6c70d7920266ad878c900b0a042f888038c8a1dca400c4ef0a411ffe26d849a8f8f00c40338e150eb50f1e01080b7024a0204041881f0f8e1ffc7d383c68fff1f1c2e18021016e04946b580bb0172021c040808501060b8c15f8e57102205540ad8103096e132c40a8801100a1ffc401843908fe116c38b87630b063a6c40448158b86021c042826f0ba61f6c3f287df087211fc22d870f0b5614a42c043c7878e1fe615f8302878f021c2e18d6b0102021461287f90582087c4088249194220545fa8cc1163a183c25b84d71a420f1c3ea47f9984a35ac3fc8811102a327c400847f1009205640a847f10392046040808309a2056a3fccc251ad618343fc8c9f102a11fc241881d1bf2204264fc5d304de020404282c5193e2fd414086bf0daa0bcc0ff87b08ff318346b5880108fe120c4028df90ff13286650847f102a0b144004ca1903a0b144024c25810a020c6128ca1056633123e3c021016e049440f80b91f52181c16082bf05c61f1a40fc0810106202e09a81548f8f021c0408019010a3e8c405881f0f8e0b1464f8bf50402391462d4fa9804202dc0928081010605540ad81350c0a3e8c3f84fa78c0a181c0ad4fa58102020c0aa4fa38bbe17f27d0c2bd04ca0c2278bc47f08723c5c31d4f9f9e7611627cec5c31df93e6e2ef86310bf93e66120819b03ad3e5e11e8d9e9f2b01340504f938342068c2e04f9185823d02730c3f906220d9c73083ac9d9b0c547664f8f87fa0c442a7836699eb153c1b24cf180fe0fec37a4c418a12138a61ccc410a12143c61c4c4199e2143461b4c3f988233d42868c3e988314242878c409f1b037410880a09f17175430b4f8784763e1a7c4ccab047632e27c3c20d1f0b06540fc47878f0e1d9a7c1cd0b0be53e061e183c1175d3dfe7008d009efb0c441fc83811ef732cc1af4283854a17f213ec27d0b46))) (q (q (ReplayFast.packedGroup 6 0x18c8bf8ed68e6f1d1439b5191849e081a8c7c4bf22394636358874aa31712fc25c8982a31306ac42046778cee1cf28c3c1c90aa5461609a8158a3070cfc89c4427803a009c08a441d883a109a8c0c32f12c945fe3a486f3071945f60ac815b22f7012408a5179891628e28bbc0bf086945d6242896aa2e7111487151718b863bf287ec17f21fa18028b7c4450b8145b66d786e68a2705fc289516b8656104c23e91699ada412a389c7250e26412a8b3c04d02b93dce2098f72a2cb132c7a3516386563e7a8b0c4d71e8d457e26084bf12e929be260909e94b3296453746ff88fa0cac2098459079e1bfc38a515d89b23f0a8adcf1920954566195904a9a9f353c2f85157803a00ac1a84a6f94de130425c8a4e94df294425e8a6e8fff10e43ff5153a2a621f28aac47f0906121c43750a189ae026c8505153890212145214a7994f2122451d4a15942a28328a8c5d11351453e12782f2a11f423c4b8899d08fa262a847d14f211e12244b3514f92d6120c4c24a15891227c2440c4bf0976285243ec88110e611f443e514d8b9e174c2e889eaa297122442c5149891e25aa8a3c40d216d33a626084b912ed30d66748ce50a1e30d2674c50b0a1230c2619cc3319c6143467450498b9641228a2c4131f81450e24684891ad621d27b9c48b1ee544e626a91389fff3ffc30b5141827a127a89fc5830ec544f62e785831c0544ee0818f2ca273044423651378b0a3f1289ac4c10972296a544c9db14360b24544513392f212f44c7513180c604c2897c99b0972264a1a4c4d301360d241f6512d8b8638027bfc5c31efe27a2895c4130a212a0e53084bd150544a60288352a24f2a3c2608a68a24b131c21e912380a6013c23551218592348288fc24f1a41447648f84b91241446e2c2873a903f207c3a44d8b89ae362a88cc4bb0986296a88bc4bb098625da88ac58306623e7a889c47d065e1162888c7450da9443e0298354a21b10e47cf510b86623cca884c4bb097e263a52cc4bb098612fc52c4f03899e3c0a883c01d1c0944162f0829f0535440e261873e9a1b14ac2e88d0ca20311fc4cd4d838586360a87fc1ab11353dce0bf8f72a1fb1b5c7094f9f8b8e3e7a87dc4831a0143e62f4836d08f543de2e885f29c07170c70150f581c209aa827c02b003e413a879c63b0e8a414a827c325062e413a878c54b0ae60d42877c2490435332e2098ccaa1db414c6858f129e6b3ccc79a470188261c02875c5831f893cee79d845ea1d334f429e50e78bd21702872c08719fe11942338317021a00b2438c489091a21c2871c5e50b813c2626983491e11438615e8f4ca1bf170c2e289a2a1bb0b1478050db85923c0286cc24302e20ba286bc029003e0452866c5cb013e0b0426b90cd2133183c2cb9098a1ab009c6cb50d3827a056a213c427018543461578aeca19f175c1648616a19b172c04f82c109ae42ca865ce5b0b394326315861aa18f17a42b24d5f9abe3be2862c7170e91430e2f18564a14f429c3c650c18ed217da85fc5df08f542f621c8fb2a17725644ab895b12c2258c793c4391f66173c79350b9888e170285bc5dd1fc542d67998768a1673a041f650b1803e06ea857c6330a4542b62d6860ea157098c1114f4d8b923d323c3c7870be142a602983ec9e033c0468050a78ed635ca852c5c30b8e262a851c265207542861a583eca13f1cec3b48d72a13b11f423f8a46a137177c2e050998a92088a84bc1950375424e707861695cb424c284850f15c93bf62e78efc9c0338042fb50958b9e174c4a8509395c614345a15091854e2c92847c47d08fe25c2846c47f0902219a835c5e91f253f2e2468fca9b1b175c6c64ee382ee3b8a7f9c0d320d52f760698ff28fd72f743f54701865a1c02731c0cf1cc531061fa8c409edb05e47b6465d844e19723bdc0d30ef53ede2648fb69f7f17347df4cf5880233d274bc0cd1d2d127625c849c8d33035c34c477581aa1dd283ac3fd07591db61fc876c89cb05b4272476584661d923afc0310ebd341e2e18d06833b067483a506980a641a2831c17320c5404626b90109f4318d47d0508b859235da6e5c0db1b9542260708e6c8eb7031c3ad50878a9e1fb283fc62b20fd04060b98100a0ab157482a50858c5e3e8a3dcc5870f713f0e3138fc2a1070a8c7cd4d618c4a3582687c2411a1d18e62a78638a10306ac3d14f4b887a3d2a83fc2d91fb541f60d585851ea941ee11e81daa0f306ac2c281e91eaa41de3a1869c9ef7009c00d81ba9cab3954001800f1ef541d614381d8a0e7064c0ec5071801e0d7a837c0d10c7139f609480331dcd38fe0fe8e7c8c7338fc31c4fd1831e3f42836c5e5088613dc23d445b8e22116a3c1c0e50a3d12a6018878282030404254506b8712143c20d5069841a15240ca81b8a0cf1314832c43d096118562e78614a07718d42ce4783818e1e0c03244ad820212b46cb4fd982e20a3407c8df51b2e110c7ec85e508f5311e62381e320753b7e1748edf05c5418e20684ab0a01418607c8deca0bf14d41d9857aa0bb13441608f28a0b7007c18b8fe69b5703c41448daaa0b30afc82bc62b060541562da85af0b76363c11e81d68dbb0e0c1e5803d019a0fcc1868fed0dce376c36e87070666120420a4071808e0e7c03850538b0614ea7e2c5d10a563f142f945ab8a5616ac2f94fe98a9e) (ReplayFast.packedGroup 6 0x8ec6db90d503f131361da815b20a203cc9094a7394e631340279216989b14bc6268f2094e7276c646852f22f229cc0af8607240648ea64eccbd199a184c6674a7393b6323429791791e4243c400e815f0c0e480c5394c4d8a96014487847eb8fd632745f58203189948260439210a1e3482487848c5897e23128bbc2c7056d28766cb80f320a1277679089dd0c0e48d48bb9179143a14bc2ce857d07a6152c850ce1f009e055277ac4bf0a2d28764ee923522ee084e30383b50a5e16742be83d30a963bd410980bd1b2d27762b39235076a0ecc043828f0bee1da429789db22f2172c740857d07da42840f78f99064e48dc50e89dd1afe1aa291bc3b502b607bc1d285f70ed21b1c09e8f31217548d691a904f1e4148d691a852f22ee48dc3039239247729cc0ca857ca473181c29790f1003a29ca91bc52f13b645e42be92371c3e013c0af523793b645e42a590f100a2057a91ac0c10a5e15f47c290f1003a07e2919c0af017209aa14dc29b023a0aba918c2c512a148be26c91e4a45b35fc7de51bf828a46fa7dec4431f7939ee73d84b2a43f030490f522b9c3e15f28bbc9db191a45e4147852f244a09ac21583ed064e0fa41da9177245648942fb857d0ed207bc0fc8d0f13ba0684354522ba2ee092478987730dae3842912c23b0af945de646917724330ed47905177851e3c841d290ba991b14bc90c8f21209e43c42be801d150f08ec0fc4a1983922862539c59d0afa10d405981f894bf02c48bb49dba44a135c26586052409232651e8a87119229cc52f89db065607246465229849e07b26dbc0bd1b6d489690c92249eeb478c7ba5227a3be0aba912c28f09ae132c91052238036043c8e552218a5e152c790857d062e08ec1de921f816a09aa147c5cb057e470c31a82bf0b96359c1474e97807a3a5a147c635057e172c147860ea40b3c8454092039bde3c82147c4d7099618d415f91790b9648141328fa1060a14bc90182ab051e0a142e090a31e4210148ff5203857e099410f8635060a090c7d084d7053a0bb405880bf240548760b780f90249486e05980c1086a167290ccf87151148560b88d96a40b481477a92151eee043c90bce1f151148569028ef5099645e40aa921382de365a77ac0271de9481631a82bf0b9648143075211862e00b2907c317241b37bc1de520b89b240aa904c3170a95481e00e802b21e148168bc82bf14ee132c26b8f21209e14bc54490f1077a0074849c0c103f12a0682783bc94ef09941114a63950229b2521ca7714c60cac5214f738e22424c7b95203886a428a900c5bb0af947fe19183bc951314bc2be4a0789aa3d224eaca0714b22a2416489e309b627528fec52f0a9547ee23b8d3aa3ef103c1b949ed858a27b28bcd1790a5e47dc2a551f9858e0bd28fbce210af947d6472914f114947ce1dd8f2099ab04640164cd3998a334c3098cd4a3e3050c25851ef8bd635fc2e049b9858e26e250dcd05143547b631991eb89a2149a7b9c98d2096265a6bcc4c11ee5313e163914f1af20ae2454c2cf058e22a25b9cb7316ae313c62251e9887a47228f1c0b301620ba2354c5ed023a0abc35450b98bda42e28ecc90b08fe241a8bcd1d70b9615147908f3f07b63e5405a8fe1087a3e5405984d522f212c42be91d903f135fe13a91e2824304846bf8fbe9bb301346ec51e7858e341a8f2c4432391476623b8f9296e747645b951e384ee00b28f0c409086921b68f0886d091a28d28f0c48708fe21ba8efc11d054d47762d08458a2f3052479b515382fe13048a949b9859e26e2354c6a90535454e209851690fb454c43e917914ed476e0a284b49c1f0b1c30c8e0f05711aa612186a8a3af14bc790857d03ea475a8ecc1e503be2d828ebcf3f009a43928eac2c71f95439626a90e4a3a717b422382770b81288626a8cff005a04342334a0794b2281c5104a79a3aa474c53c4a81949a0cac54050939302263419589729b0b17dc4cb8d851319285604f87da94230b1c84982b893f328544fc8a1108fa288250aca15090611fc4fa51d5949a2a0423e8a94a3a7120c23f8a4494370b1c30b49dd8d8e1c444ee904b19fa275a4eeccfd13b9281e50d8a06943b28a45138a13143a36146c451d1858e0ad25b9cc77189e2dca8e7c2790631395602c8e54a39b014408a516b859e26c250dca1b09b628824eac9db13a227544e2916b13c503de35f878c81eb03d407b85c0a397365c0aa51c9899612ba8e3d1611e8e132c1de51c584de35360e48d4c940f281c50d8a1122d627e28ddc41323752a464ad895312b225544ab84db22d5233e46781c91521470e2688f28a383024c0ad51bf889612c28a8c5f31ae645428dec2cf127d46ee195847d19dd429e8539014a3730b246ce51b789a235128dad19f091e235a429cd6b10a546ce42e848f12cd211e8d98483090e211a8d9c907091e212a8d8cec108f50bae05980b105d546be2b6897ca35b08fc1754edd85920bca517c331145d1e1631787848c5318a476e51ab89a23d1a8c6d0ff11b5082e8c6820a9ffb3ff430b50af89b242ba517c32f145d46a61978ed6a34f0cb476b464789b2191a84fc5c3213d469631a8304a34718d46ac8308a3431c34346519f91b635ac42147878b9e1e1a8cec6ad0da5466e24685f6a333431482551978db219528cac4fd0c35464e3138fdaa2ff)) (q (ReplayFast.packedGroup 6 0x2a562e2911a952314447a8861894df171c79d42638b8a1cea12ec26304ba030a536c4bd0c75298e2668800949b0b7416d80c29487136c6bb4a29812642aa4eac04700e92326026805102a9221e2be8d0f0ac90fae040808707d51f066bf90b88e2702541f444b581b60282220cce9226506c626581b0851f12ec88641b38cf6192a0d8d1c9096a13d40b980c2824310f42208d9682170484160828f23fa06c408587c103660f3626a8cff08c90a3e09082c1021645e426a85cb2131042e2b38121058245e408584d7051e1c4a085c10b02420b048bc83cd0e261b460af815b01e63dda1e6c10b22f2132c26883cd0c0a14bc2be8b7d1f0e00a42ce8f7714be472a1e6d1fd1a9647341e68fdf1e410f3605f91ca821745e4090810b079a0a3e26b82c10a921b42085d17902420b0444382230366087c0ca808517ea27542e581210582183c8bc8887043e470c1118f9902160a3c79091df0b2a1524514811d119229b454a8a4d14c6332a464c2e5119128a6831815a93ab45e409082c1110e088c10f8f9902160a3c30284cb09a214bc5be8f2124060c8c7a2920f0b3a297c788850113563ed4464c2a713aa32744648cc709b6290a443ca6f23fa152409082c122f21c4c26591790a8a3c848788317110d27b64f68a28879b135c160871282170f340858a9094df29bc090410b824206c40d984d7058245e4297857d0da2021419d802d02163d62548c4d702420b048bc8712879b04848bc82c1051e0f343898a6f043e02140f781b10366172c8e18f2117ea423c5484bf5a3e63352548c3a5217617dc3b48f730d8e056c09e8f3094df083454447138446172c75f43cd985e1c4c79084cb09a229bc7a2828f096e132c2688a910c0a42948bc852f0afa2df40f78f870b3a0c5c22283b714be14046b98f111f6a1da464e86c7211e33f41638efd12860f345fa47139e4245e48fe84cb062e0ef4389835094df29e45374c2f851e477a5bec4cb0c0a15f47908f8724192a062f6916e94df3dcc86049db930a412c4c74887877a1c4e05f922289d7044429081550202119a109c713217904862b381210c66276c79e8212867b48942ce4213824218cc4ed85cb0426470c4438fa71e6e3d24028814b067a419c29384eb0a5e288477d81f70af9221e14788870241084e090863313b6214c109488f89ce3c12109c1210c66084a439d117130612f44ba4845858e0d3690585208427323490241218242084c4ed908f068e3b52090c213024229e44d59143133d048610989db108a04847a4908e82432114147821313b6172c297888f089a3e9c21e8f37067a0d3408882af00ea04840a584b509620e947a284d914de258491682e5058e32fc5be8c2f025e0e044394a6f864e40ac1638d730ed233348da4121908a223c1a689db1e6e044419e8fa70a5e45e40ad81212439223e8478212908b21142978a6f0a95211614789db22f214bc5448a6f1e4232f4540920721251b462e590b28427159c1099179111e1b4421483471a6d1b463688845135524e60888f36908b223c1478213110e1b44297884512c617dc3b986d71f4e172c19e834d11ce229c8a782c5245a2542447c6d1042645e444784291a6e34e419383b51b0a26aa447c6d11356239c85289810b0e3804261898c8da3084c4ed917912721b44214834707d91b4649c828f0426221c66786d1224a485a368c52f0b96152c19e834d111e269c45289610baa0b1c8fa86d11a0a186426c857d20ce07bc09e8c4e911f3e9c4478900999f24e41478213110e14bc6678845908a152a667c939069a0cf414782130b96221c2978cd3058e333a669cfa7199e0b3c916893e999f173c2f887671a0a1da43638d8709b215f483381ef027a0ae2443c52f0c6629bc2a588871e4124e610989db127210a48164939842618cc4ed8c8d240a18cc429489183fa0bca429c4e70a412116892922a842714bc49c884504260c9c1a389ab10a626044cf85c30b0e13047004853927a24744998891122217dc209876f0de20e34031885291e30cf421f846a908b159c42245a38b461862422c2130a5e387c297821313b6333c4228213051e276c8bc8f2112c20d3419e83270a5e172c1d28087197a223c4ce82c712e225fc8fa841309821b4c37e8fc0911f223c91688f0997b0d3465e860719a521162978213108a387e795857d1c3e10ec78448458a5e084c4ed8845199f152c7a48a6f9e422a245408195212524e62a5821313b624e2422c28f22f2276c1098845199e3c4c3b986d7058e453c44f88990b86161c5374cd3a42e221a65eccbd1511333e1939179051e276c10988451e261da466683a51e4133364ad86fd12aa254c2609144997b2a0406080bf03f2009c6cb815a908b14bc422854b197a181c7a48a891f0e481265ec57d1c3e326e089815e927315f470f811308d92116789876f0de20c9c42282c711be11347e5919e910f4884907484591ee23d444388fd08260e340318d6b108923c649c88f1238a1af43638cfd03de15f2626c4bf131529ce303815e93bb0b1c8a7421393ba26ac29789db22f2172c5398f21189a15241f685991d0215f410990a0989b29cc297854b0696276c1479179076a0ec41e98c4d0c0e32f4666859c9897326c76c8c4a999b36dc9128f750a0215f40aa81f9004e045409a8cd2997b0ed4297857d0426) (ReplayFast.packedGroup 6 0x21c74d4efb89ee399274ac2c71ffa47e2710cf9920aa15f270ac5d110c9335670a875a960b2c144c54b33876215ea582c33112fd113e01180850032020466087b2878f2bdc2cc8aea86d311d41d142b18562040c3048603089e04ec1b485270a4204741e3923886d30ac408e908d06d22c142e485cd211e069c1588103089e04ec2d6860b0c0616c415383c716660e5408d847b08120974182821b0446037c7b84b338562040c22785c902760a9c846836921462c162e585c9160a11fc588c9a3114a06ac4724b058b962bce44f89990356237a1b4d08d08aa0ac4081844f0276049c2e585c90b9a04741e38369036e2a7c56c8af10066033c582908f06ea0e441cd806715e62bdc32486530a1e0fcc6df870d133a26641b290eb1d512c1630486030a4e14841cd84751df50da61588103089e04ec3048603078e48fc1b44aa980a63a541aa43698562040c227813b211a049c1b484550b920a9c08186090b96182c2e6815f144e3d6404c8b1100662aa454f8e9506ad0da62e485cd211e0ac4081844f02760a9c177908d08aa049c304860b245600cc1b4815e8ea7155c3a9827c86d3172c2e68f59013211d41b483570b962bc45988adf155208640dd8167162e064c70d81e316092c462e58cd515e22b7c5548b2b1c4208640dd80cf16222c5c0c98381044e2c1491d8b3299ab0bbc2e5860b0b9a0d5c1a7802b06ea06ec66a82f91fb2086a66aca9f15b23354577523f8a4e148491cc47524723bea91dc1e30c714236158908d0b9a04744a2508da11a16b42e485cd0b62262c23d85d309b217cc3b38d050d7648ec91f898d059e361a91fc6030b5a187291dc5cd0b92262c2e982c3246f09bc14050bb8a1e2b62846d08d0b9a11d485d89848ea719143a950bb95ca17242e68395211d3bee0bb85cb0b5e16b430586030b9215dc77d85990aca0a441228305054d42361588103089e180c304852102ee149c09d85cb0b5e182c2e4811d08ea0a9c1e392390aee166418290c7048a3bea28ed0bb00cd113e158851d08aa113c1cf8137163d1476158923b246e1474158850f026e4234591523d9b7e1c6a91dc13715b948de30486030a4e42361d0844f820618243058d9b02bd0ac622782b08b5706ac46d451d8b9a2612227c12d0256040c304860b089e057a229c2af15b9113e6f58a9c85630ac42e488668563172c2e485cd10ba42344318861089e114c241923710b221a428e85cf09b2139c42f856d10ca35cc81585ab0ed21c8c158849aa47318246fc451d8c1216b430185b108f60e5428e52378c12200291ac35b08f52cfe32b903895cb2b94570850b0a1e2cfa916c3db06ad3ba60668efd07863ba2915c391155148962958ca0a447034c5fa520d804a4832173c6090c060b9a910c5af0af9485e27e8fe2a13b17242e6908e951b29ec84e8a8ca423120c90852139482427451b5211891229d2907c5cb0b9a375a906c6090b96173400c808707d20d5a724c03f1c91461e2ec9186a1df0b1467e82f303de43ba6b3c5cd0582359a905c2451fad481e7998f0e852717042b28d8f052548165ae838118dd3a2e00e8e8a8527091414981d4a38b4714796520389a60d1c23247c18f8200b230fc5e509fe187a8fac2cf0ba633a44018d729e6b0cac26185831e6947ce2068eeaa3cb110c8ff4ce9839233a28efc50d030d095686a81e504a9473e2e684c70c1d405626d9014a39b00e4064808b0b0e40e237cc60d043d0cd618783a90df20cd225ac0410969472662884cd238b014423251bf859e09bc15a51b58a6615f28d5c3d700923d02513c60b0c1205624dbca27059e26da31cc4010c7146960b280d70cd5467e2ec81c9198d45e64a581ab11a5435601a90d4a2df00d40335145870231528a1c02506a544ce15f815aa2373e4c0fc5117881a12ac7ef510d881a3f7a878cf931aa5095671582548abb15742e050d583ca019285dc64f0e3e124285cc03100cd42ce31b84cd0a4d42ae00d90aa856f09bc15b4bc180fa01ec5e050ab80520d4a850c02b0052473a84cc6e30cbd424e16091aaa0df18bc2934d2782ee349a749c0d71d2530ce61a8c32a0cf066c12081d4a0cb010c08a400f801e00540df4ea986fa3aa282dc40307ee1442779c3b51de5413626284e9096140b61f884169f9317147ce859f21d13f062f2861b09ee213620683bc90973f04426847f109524c64928931090221427e0c48d090e24827dac4d307d937be6f7857a9bcf10ac6f3478f8ea21e3a7d3c3bb095d3dd615e826523493dce27b91e49ea308a483748098bae20246bb4e3780aa38da7a4c5631d993cee01980eb019e05040d980669e6f0ffc7f64e5981c605e472c4eff810a09040614efd87f20c441af4ed981d6058c0a041a383f2068c2bd4ebf8a16059c731466f806619ba724c30d06f2387e22a83329c03131c8324cd582ca33526c2c0d100d135c61fb81810cc1352e1378fc88a2b1dcc36b87710e72060428a82f781b20bda69bc3a50af533a6137827e99ab033c0c18de300cd334e09e8df2999f13546aa4ccd89a61192665cf530aad331e13782c504fd2f761f98bdc997f027c8264cbd89aa3bfa64ec0c91c91223e262888e991b132c8df4c4f8646416a2d5c5c50b5530be0b18d708f03153c3c08fe897eb0e1401b80668d2f1a5c3278065000a073a5bec0451af5)))) (q (q (q (ReplayFast.packedGroup 6 0x1f47b081fd0d56373436786b50cc64944165825887b3441c03943239b422e8a0e9c2331f99028e5dd8bb9080608ec135820d041e028c5d18ba503160f6411b83230b1a1d5434a81d304f62eac8e382a687b32e945dd82370b7616dc05f83ef081610345d8856517723f8c2a782e90b1a2eb43aa86130d2a26dc13d81d281473e642cc8bb50ac608ec7cc8bbb07ee1534135820f06462ac45d885970c1e128c75d80bf077a0efc1ec8baf061a0ddc1b086ed1bb61cc4383858d0146105a75dcf990b6e2ec402c8bbb07ee153475d84ad175a2e7c11c807b0b1a1b3c8d28ba09d77397c78891f31fc539d603e902e9ccf077c0f18ba3168e38b664f8dd51769327e2a7840101b22edc5d0811706fa327c3834e0986fe18e23acc1df03fa1d626d9c475177133068308baa99671e045d54c9f9bb60d9263ccbab182704dc5a0cb47165b0e045db47819742058c0b38165173e2ee45d6847108ee2ac43c0920b17491e0623a8fd9174e2ec490e8137168e2edc1c0812717761d9467a800719651d96200854f031e01f411b805715621e041b081e303c21bb46ed86ef17522e8c6d686530eca09ec5a08ddd165a049c63c806717422ebc017816302ce05945cf8bb9175a020c07c847708e20be469d8f6d063200b25a0c0cf17412cb690e8b0f973e058c5d04ae195ea0e645708bb095eb0384578cadf00ed2b866988baf01c201f411b80570a9e10041868ba117563aec09b8bad00ee0dd41d0836124562ed256fc137175528962a7830d08020d9a43ec2c10126057a43cc87917260dfc677487986ee0dec5cc486d90fa21b48aa848f091221e2427c84f13db161c43b49eb8b0a160c48e48498b0621224dbc9b7058a27aa4f4c9e9058a28924dac2c7059e26d2474c9ed11d20b3c48149ed858e0b1447949b9937227b2566cd0113d126ce16789b2959714ac2ab493d927a24cc23f892689f313e4565493187ea3b12480c8f911fa11fc480484b909624c2565c4cb23e12b26313861e9587135c1f24ac19582304c1e28bb495830f2c1e08bb2957f034c733902c956703546e9475ba4b62c92349c5cb1ce9023e3498265011e494c08e92568d27099c1328e0d0d2604dc566826504ce383434981370eb51a4e2e482af1565045e1f9850f06fa106a047c2650b92489c34981170b9a0994047917b156749743adc2b11649023e56e80cf011e1a4c1088b0f031a049c2cc8b23164e2acc324916f17ea0dd41bf875b163d2ace11981fb0d4a07c23add20f16411a4e1328693157a1d6c55882b115891d6e09a8ab28d271a4c565875b01a61a4c305808f006a172413281fb024e0abc559808b0cb2376c326806903c22c0492a8563164e153459083f706c91d6e2e482650eb6049c157859916451d6e34981fb0eb52ade20186f48eb71d7c55f46938c16023c0d382210b9617240fd83750b3215dc2a6875b15862d043498b0720ce0a445914693818e00d40f086931fd51d6e2e485cb06ea15dc047826501a60e241bf8ab70eb62b0409382af16492b062e485cb0aee38b45848563166d1d6e1c4838506ea172c2e681fb0c96195c3ad83bf069e2cba55bc54d15662b2456081270ac62adc0f08e2d1b663faa56bc05306ad2b2e0fd875e957f16645614ab38b920abc55e47c78b924342229c30f04bf0f0481682198e0a1bdc1d4408f84be099404780cf018e2b647048ab2811f1664047926715ee0e2457c408f811e166408b85cb0b9a097c13281fb04322bdc5968ae11c12083402992611586330480387c68433023c08b826503f60864565845315be498c55f4453841a33042e585c90b9a09940fd805306ae0efc56b8ab308a61f1a56bc5cb00a606ec0c9820d022e099493085cb0b9a33041ab83bf0c12182c2e4826503f6056c3af8ab9156e2b5c3838695157a38cc1538ac9158209ec3b24ad78d32105c56383ef02e6327a565cab524be1d7a10cc08f0b96173410c8af1009a2b2c18b922c959708641088ae900fa099456c925f00aa2bd41f8926500ce00cc565814915ae058c910866b04662bf2910c3f1244149961f8865324431c347f98af8811f023c1089220a4bf1724932408f83f6099412f859924be023c55a9267841a4882816c3c12059023e08b85cb0b9209940fd808f06ea0e142bb8af7041a46d2047c0370b92498c57b808f0cb219340339265824e4342931c75f24c3173409381291eee497292fc0370b922b645708e09070a2acc04786590c9a019c229c12708a5327e2e5860b04ce396c72f8081193d045e07882650b92045c157925f1649045e92f8265022e42462e49090a4bf0994158811924bb17241578acc9d8b034c762525b85622b32569c2b115a5496655682b11535495e2e482a71549411e34590469c17382c20b52559f323e5c11052538b920abc5524cc18056007c660520f809a483a928c2330b1d0f8606f83e123c1493e28080bb018549364eb82c51425492e83e8896a493160c482524781c249160238072a487038403b44a187b212848865241803a00ac1aa50e78876439a752c4d11bf11fae16387ea9abb34046ae8cfc9cf702040428ea4817702ec05b8087010639ea314c4d10c5148fe7788154a477376c77e47eb810202143f540b9817202dc3d982e2a473021c0428580a4571bbc8d2508d86220fe41b34ffd805600a413c4e9b810a) (ReplayFast.packedGroup 6 0x2cc6cf8ba3018a01bc1458cfb04aa2e9a2c9c03524162e8207ec1e304522b7c010806f0c9a1a540358e4701f9157656f841a89cb2edc1168adf070213945d28e670c711396148907285330e547a28edb064215ea0eac381070e2ec46958bae8233059c678400f850e2eaa006c00d001e0d9a07ec1e31b0a00140e64021977603e45cf802101fa2ea411f8bad04763f6207ec119174a2eac07d80fd004e0a442ae81d882330084059801b0232078c7338b471cda2ec208ccadf0232008406080f9173e01ec14c802903aa2ee420184e5168e164c5d8872f0a9a0e641b9472f9742015c56f8dfb0d7239d45d382430eea2eb22c9cadf0a9e3fc47168ba289cb046402b80f9173e01ec14c8ddd1bb637ec6d684e51762153c7fa8fe889cb046407c8b9f00f60a6401080c101fa03ec0148ab1083a0dd46a0441d9cba38dc2a6803724b9075670b805715be046401080f9173e01ec14c8dfb0d7236b40ea8bad07571dd45d041d584862e9c0c78fe924d1046607c8b0e80432e845dd8e1701f22e7c0b1841d1776008403783ab018603140ea8ba500ae01ec14c8dfb0e6204642c9441d8e5e2ec41d580f9173e01ec14c80290a9a0dcc23a83751d9a0e541cc8bb717722ebc5da8ac1168d046607c8b9f02c601ec14c802100de0eac06180c503aa2e9402b866b0e1a1cbc5d880290c2204642a6837308ea0dd41ca8bb90d322ed208cc1d5174a03e45cf807b0532008403783ab0186031420e811909ca2eb2397cbbb083a008403783ab018603140ea8ba501f22e7c03d82990a9e10045d08163001a3fda272ce4b03a11076010806f0756030c06281d5174a015c07c8b9f00f603f407d829900522ac420e8bb11a820dd41c8839507322ebc5da8b47176e00dc5d081632416192475d86f4883b04645d681d5174a2eec7338bab1d722ea21d5c3ab24be2ed491d8ba0875704645d683ab17560eb6146878087570fbc0ea8ba500ae03e45cf807b053237ec3988bbb0756102c1d643ab81f22e7c0ea8ba517662eec1f7807b0532015c33586fb1bf61cc479083ab092e2ee420783ad9762153c2c643ab87de00a400d83ad07560c4418783bf17622ebc1c88352823303e45cf81d5174a00840378bbb0232031492f80c3176a101c204840517622ee45d984971f1e489c2724119977603e45cf816903aa2e9402b807b053249ac70b8e711bba1cbc6ed8119083a2ec45128cf5175e0dd44ea8b40883b03e45cf816900520084037847517722edc30984e51882124c24b8bb517663b6c20e8d2ca4d717a407e80fb156214cc2e04e178806100470b526988ea2ec20eac6b503a9157655885e90ab9075601381d4853349a4112802703aa49a45dd8239053149a65d29267846e2eea932c16d0f020a345d652638e1a26da907c40b24ba483c5a34cc182d605b45cf8bad241e049c660520f806e24c628489309583015428483f524be1bd43818777241e0efc69684930159066e0cf819b0af908661fb841117662b04907830f043149860b38d2e9cd70fdc20083fd176a2ec45d980871cd549461fb82391bb948865d68165174136160f18d849b8b10541df8dc51a59483e92f841117662b041f884149b8b124c270436186c22e942cc8e6717510d86186840106f215341b08ddb00b216645d480d103ca2e8c6e28291175a419c3c08231174d482e067812f00cd19968d2837f24be100402c823300fa1bd4324920f0cca153c5d28f97174600d490580688ccb01f4119840100b2497c332520f80b2497c33586ef241d2ade11981f080df48845a3806f06ea2adc5da80b1176e49141c18baea44301bc55b8bb507122eda037d251156e2ed492f9221174201bc5d2805702c208d40bb8d2f1771497e06b8ba0a4bb3b345d74ea786ee3a9a55bcab7168e0e840588af0a4b704dc03b4ab7956e49460ba8bac956f45545d080cf02de2e7c03d8177177201bc5d281e300de2e9411a805702c21dd45dd8ab70d65488603d816f173d2b7e06a8ba0816f034486a406f816e2d1c35a806e816f488405b8ba1019e01540bb8bb902ea2eb456f816100ca193435a9067174e08c408fc403177502de05e80b7156200d401b8ba3175e064c0eb81d50bd60a5c08f8f649fb30acc5d3406f817a0754058801d023601ba56fc0b1017a3f6435a81d5003a2b7c037523b81aa4552916c40117753f6605e8b47245a367c7ec522d968e01540b0854d0ac62eec5d8840102ea05bc0bb8bad173e2ee45d082390c2601ec0678668a44f1cbc3755221976e04bc5d0520f8a9a38f2905c23d1f2e3f660ed8fd917450ea618783a8a3e30fcc3838ddb1fd9222610e81fd03ca222214cc2991759089e11381fd04ad471e0728ebb1769385e6d98bb084ab089c0fe8e1704a946960b38ba09a5f0fd469751558b322ea257ac0451746077c57a8ba8a20f16645da50d187322bc27afc3990ac63d7c1b9502f8032021c0578bb300e60e845da83991f9a2ec2803c0e101853fae0b2822b0de908c603e82311bb93f660f08bab05222e927b2c3191ec93f367e680d724761c1c08b8bb69f9b0df45db4f6d9752079406c822d1f32095c0fe8ba69e230be45d54ebb87ee2eea570ce531cbe2e945708ba6993f034c03449b781b2106a3aacc9f174a064c3aa8ddb094615340ec86b585222eaa251c37f059710041b24259844e)) (q (ReplayFast.packedGroup 6 0x3c56f80a304822e9c0cd8bb5027e2ec41bf81b903162e8a09fc13f03362ed40518bbb0182003c56f8187168e3d242b18baf1e8a114c5d9413f81462eec007819b176a09045d3807d044a2b7c0c38b4706ea06e45d18217027e08845d8413f827e15340c5c6b520e504fe09f818a842f003c051822504822e9c0cd8bb500fa08845d88217043108865608db28433061c0cd835b0745066e0518241174e2eec0078adf030e2d1c0cd837503722e8c10c8bab072a0e6c5d88bb7175e0d84272421984822e9c1228bad0432088435983aa844301f456f8187168e01547f58ba084332eec2008395176106e601a81e500d2194435c82268337028c120819b1762158c76d8f45064216020cdc0a304822e9c5dd819b080209145d6800f15be061c5a38055037209645d14217830e2d1c0f28ba30373064c7b3419b830e2d1c5d7837b0336028c1208ba7001e092435a907311122e8a0cdc0a3048246d2051c06f01462ed46e88bb30372066c5d841b981462ed40378407018600942b183951db5066e0518bb500de0e940cd8bb908123bfc2bf419b801e2eec8d2822d06220fe403f8adf030e2d1c02a8ddd1bb60d9c1168adf030e2d1c02a8ef70c920084037854d1b3e2e8c86a86b51c99028e0078187168e066c5d880a30a9a2eec116813f031607945d18bab052236820c5cadf030e2d1c2c7802f000e00dc01a875d175e2e8c376854903261ae471781b8827f061c5a386491b7e128a051c19b1762003c1248187168e367c5d1803503ca163c32886b91eda2eea007cba9001e028c3ba8ba4814745545da8ebb17762ea410c80a3174e08bc8aa8bb524be061c5a38055027e028c5d3818f17562ea410c80ab244208fc17c826b177607ec0e9413f80fa2fc2051c187168e04fc5d581e1174645545da925f1752003c02a806f1cbe028c834840f08160be45d78bb917662eec5d08bad070a01fc11b81651a5d04fe8aa8bb524be2ea4007821900de2eac10b8e5f027e0fbc207840b17462ee45d98bbb031601fc11b9265037d085e5d59155176a497c5d4800f0432061c5a3805500de2e9c03e822f0d221a546d68221042e030c1f7840f1bf649945dc4217810e085c3d44221974e01f492f8187168e015411f8bbb175a488492842178ab6160209fd155176a2ea40078187168e01bc72f906908162ebc5d98037070a2afa007c599001e2ec410c8187168e01bc5da925f06fe0fcc10b8bb31c86376c383813f174e02147298ba5082e2eec7c08237144a41a40f08ba2827f2ec410c8187168e2ed410b8bb31c861bb46d6925f027e2e941178fd10ef609ec659413f976208640c38b47176a085c5d98e430dce1bdc007806f1ca62eec04182330eda2e7c09f877a842f003c03780871ca62e945d88d59030e2d1c5dd8bb5046e28940f08ba30b2e2ac405182210c1e085c54481b68443061c5a38237144a07845d180a3174e19945dc8bab06fe12845d7830d0ec9028e11d8ffa801f2ec410c8187168e2ac41f782fb0c1a16443c0859917762ed45788ba520aa495411085610ada159c57a8bb3081a2ee43328ba70146003c2e04af5830e2d1c1bf925f1c86376c383902d082e2ebc1df84d5069d2bc60fd83ef030e2d1c11b8a2503c22e8c1068ba7031e074a512c187168e497c704478184ca1642110d0671bfa08822c8c2191776061c5a38599176a0dfc92f921f07de0154010806f0b222e943c08ba317560be45d08bad052205948338e4d174e45bc32682308b23061c5a3837f07de08dc5d582f917422eb40b2877b176610345dc86990c26164438547819c623e5a17dcab10f020bec90f478183f608641f78ab11776165c307820f042e2e9c5d1818d03a50bee17d8baa8b1f0dfc64f4219a20e08645dd8781174a153c5d8854d0b1e3d145d983fd00fe08dc0c38b4700aa0084037925f144a08ec72f826b081e08345dc8ba303c2062c01a91a51bba371c34a8e4703992b861c485091d86327a512cbbb0f022e942a78bb10a9a163c7a2857e88a70ff41c284528b1f1e045d28bbb046e01bc1ca8bb5144a397c23a8ba7177201f456042198f022e942a6806f0b3209845dd8bb5046e153c5d8858f06ea0e445db8baf144a030c04382190a1e2e82512c40f08162ee45d9807f1581163e92f806f1cd6061c5a38055144a3d142078bb3177201fc7888bad0c2605b433586cf0b1d2b061c88baf176e0dd40c38b4719822b02512c0c3004a0dca3c0d1070a9a3e645d3806f177608f47e387751762061c5a390550cca2ee420685808eeb08f40cd46e59b1e075a333c22d1bb9061e0c38bb50742038c578418797420084037818702ce058c5dc8b9f08ea2ec47e690231765061e5d0806f030e2ea4070902f0dca199c5dd8bb9081a2b82372cba117663f343ba8bb08ccf13640c38ba91a622ebc33384110dca0e64844831d176e147c7af8383116e2bd45d246e587ea061c5d48d31175e199c92f8bb106ee0c34372835e8eeb061c5d480e121a1061e010806f1562061c5d88bab073204dc92d812500ea02d42398289003e35020c3c187175e011c1cf8bab026e01d2333cba10a1e2eda0c3c30d06ee2e841f9925f176e143c5d58ba1004204dc6f68bad06be0bc4375868b030d066e0cd86668e5f1ad483d42558166367c5d186510d7209545d6829119f62e9c71f8ba084ab) (ReplayFast.packedGroup 6 0x7ae0e481ea93c30b047a3435985820d620dcc63709a20afc7ab81b89257130c88548b78986458a455c48322b1222629591868ff3171429585831a7a15023d4c52b0a811e0e3198f028f03120c79a4189831233ca3bdd1250379066e15e8635033506660cc85471de11dd61a78355009a34e23b6c07900aa031c80d476582ce05943c3475d83620ee427c80c28eab146c30783e104451cbe2e285c7146d1c762e485df23ca1702376c57302151a9e03e86a68d6b3ff418f46b381e246c234bcc75056631f20eec24503b9119629581d4863710ec796846500a20d4c014831b062a11ec0bb8135024a36ac7df4695864e3c72348cd6f04fd19be2e98e028ccf13dc332c4431e3d18e63a791868b2700f4199909901191646294857c8b1f0b1c8b88f130f0e1dcc283855c8ac31234789455d8dae47e22adc2a11f4513966ac863500dd138e73f85808947130489544a182563a4a23cc12b1d09114e0948f3a883b0ff41d4441780a2435c1aa43ad811207fc62543ab92da0d9e4b283658662259a052c4910e361c746df868906be02ac052818486c70ffc285835f247a12421b0c2c5059e27ea191c40507790c861ca8e90861b0fec28584e086030e1c75f8de324150bee0958e931b623a12175c0eb0cdd0a260ad804902b109ae3168d9084b30af48e742558bca364a123c5870b0624aa120c5e30bba15da11dc3b50afd08ce02280748417082c29e422782f23c5a110c6331a1108664c8889d11ba41f44c941d58662414a0e5c7890395074616081588397173c4cb41bf82e6365a0dcc6370ff1066e132830083172e6c5ce86131719062643c8385172d061e3138efa827f10ec901411f9be60b3c09e8f230f0d0466164914e81fb0ed42c040a381aa199a037c2bf060901a63028a72804305c40aa401581ae3b2a007c04d241100361d88eea800b061c5a38ba1000a04bc5db400580422e9400a800d001e00145d080c5030e2d1c02a8bab051a2eb40b282350dea01f40348ba6801b00148e3800c80d300845d28187168e01a40f08ba3000a00345d080e5176a0314059806f20d22ebc5fa865317761c347358ff3176d01a60108ba5001e370400a827b1b522e9c002800d018a061c5a38f871746499c768402f8a1a138a010c6b5002b00340108ba50e5e17a400a4021800a00345d08021176211d45dc816701ca2ed41fa8bb70a1e061c5a383890f06003c0628055005e028c1b688b7138220a403440a3919a27843f68069838a1bd2017c005001a2e840728bb500422ec45db850f08ea1e0c5dc800f018a061c5a380550a9a483c5d98119038e072c4554021801e36fc002800d01ca2ed40c38b4706fe33d45dd4015801e36fc002800d01ca2ed40598187168e2ac4397854d1fae11cc5d891c71c79003e5db8005030e2d1c006800f174a1cbc2f48649174203945da80c5015e00845588389025e164c5fa8ba3175e37f40c982971ec9003e38d8649000a00345d080e5176a03140c38b47001e07845d18bab176e0e24097850f24162fd4248802f175e11348348549174e38cc1178bb107e639541d69220801f00140068ba101ca2ed40628187168e2edc1c4812f00d500360c38b471752003c5d281e3001a2ec4239847908ea2edc5dc80150c921c0c0348bb507ea0e24284855c80d3001406280af030e2d1c0108ab1174204bc03590d500ca07545d1802f06de35ea00acbb71752003c5d28229030e2d1c0f18005018a01a41c48bb5002a2e840ea868b025e153434b4069830e2d1c5d4800f174a03f434480158e5600345d8847517722edc5d48187168e00140628ba1025e059c285818917560bbc1788bad051a0bac308811f09c500365d4800f174a08a40c38b4703c600343248dbf1b8201a40c581cf002a0d8a034c187168100360c38b471752003c5d281e3000a0314010806f001a04940938c7900d500360c38b471752003c5d281e3000a03140578021156217b40068bb908e22edc1c0859300d201ac5d18037044234ec7b28bae801b08a40c38b4703c60ffc8d28005018a062c006400f804201bc00786b50249003e00280b3156204740078bb108e611e47eb400f823a049c5d48005018a02cc0c38b47001e192486a8322801f04740938ba9000a03140598187168e36fc5d58c131b422e8c0f290d504aa15349168364800b00145da81b9027e2ec40518ba5001e061c5a38475176e2ee41c4850901fa1c1c2ae4005827e2ec400284750335001610c8bb300fe001400780a3174a08a456f8219176601fc0c38b47037204fc5d8840703c610742a681d5176d00160dc800f01462e941148187168e078c56f8055004201bc0df81d1000a09ec7268dc6843304fc5d88217027e2ec41b680a300de04fc5d88dd1001e09245dd8219048e0c74043840700422ac46a1847308ea3e4c311802d005e08645d6813f176206e40078adf01462e9411484751772184c0b68473063a101c0c38b4703c601545588d4104421eb46e34221804201bc093812505122eaa10cc13f1762101c0378f71072a46d47a24217872a3d120dcc13f176211d408f8bb8833746945dc418b8a9e2eea09fc187168e2cb400780a3174a08a40c38b4703c62b7c31c8bba8147003c56f8187168e028c112824117762e9c0cd8bb507ee04fc5d8837f03722e8c3aa818b0a9a16320c5c187168e))) (q (q (ReplayFast.packedGroup 6 0x21c41b089ac90e30b1416389c6851f0a3c26a86271d9621c46f285dd06353b3e2e28ca09d9721c41478ecb0bba09ac1468d929d970a3c438826b087632f41524ead8c4e3ab46c94d63848638e2667c2691ac5291e3138a4090e321c4313828f14831734667490f8c4e359a438cecf10b23b2c487887093ef270425c89be921f189c77d8ed090e33b2c0938627051e359c7818f0f13ee21c42c2890f091a242a4fbc9f70b0a23d44878f11121527de4fb8a4714823c460bf90dc9e1f3c0c33789709e070a3c3138d671e06189c4b6858511ea23ac487890b1fb60b0c7e54f039e0625c4246896a9e0744b44b84ead9d5a38e2438ca4710e2290227ec4fd018502e616c80b9149911b626a846708da10fc1a9804d02bd3b464b584b912d13b3e6b5828e9d97298c1474e319a1a25ba275c4d509d632f40888f2f0a4e148402683df020238c2761c26919d32e6c6744ebd835641f41278eb98e961a8c67c4ea785860952736c53522e50a3e14784f71ee63f0c7a2906c84770ed411d9013034616d4513c2431b2513ee15f84cb0c4e207430785ad0b5e13ec6c990c90af629342558269144e470489991ab0b3939762c292489c77179c7b144e989d217947b14d8989d2394c72e83070b6e179c2be8f5d2099351e7cf85a11f39207e261833115be167c2d0881f20a51cbe4958f0e8d27121c736428f92ce0a3c2e486930c4e1cbc68e896d12d212ec46b856b0b0a25bc31d874524951d8e41882651c7640ec6a3842b083e0f545268ea70af50a3e4b389690d263af475c872f211e25b4147858511ad0a3e4b884bb08720a3c3bc863b0ec60c9c390876b0e7236244b5896f22ba29ca75ecde70d2538ee40e86270b5a16bc0478d930c3615f46f7859d02f2090c71d4de78582189c68e808f1f5e3eb42d785ad1b2637bc0f9859d1bce186a65fc2c1013e32fc0ae83a522813aee77585769d7320043494e4b89b23ee2400c4cf1001221e29988868a4713642914de5857e135c7a647559bca19f2349c6931c9617742e486271b2642dc71c8ead21c20af41328da121461d541f08ef11ef634ba725ce4b12c93ab612181a31cd643c2725c9670d2625b419884c30bba0a4c6c990b702f238e412182e31d5a392c4b44ead8662160c810896e9c9710e485b84d90e821d2439087170932412c1d281a31a660a848498cc09c7315fc725857c8d2715dc149cfc31e2e05e42f186270a663bac8da91f31a5a39ac1de8f712186221c149801f04ce1a4c3058e390b393a9e2da8d929ceb11fc8964e6d92564302735c5b7094e186a51cc5d11c051dd63ba8d50945f28e45178a469ccf11247d3802c9cbb16d47294e559cfe1702729c4e91ec5393619889f09c9714d44264e4785b24162666c33919992e3e5b2854f171d39162c18a6c9c8718d46b34b7989b22e825b4c1df15410b365b48b5d03be2de20e2c26f038a0b3413f4e3f898a3ca271ec13d13d138de1f9835e9c67124c0a04891858a224467e4e3182b23e440aa4adf8b062b7a631c5830a5643ca62ecc6318b92dee5ba902916f5318e2a78c629c5f07945b54e2d899a37e270bc05122cd38261708ac899d3293412a4803858a33a440190f69c0f11fc46d4dfd881647926f1c8db11ae11f446f4dc38c1640f26d9c2c1044536c617190c905d92f2603c807f1791129e253840d23fd1f0654087c08893112c224802c9b570fdc20d404b809606ea0f8c18f045e07c20d9ced9036634226d0c5371b3f07d42be4a2d945a29541978a649b2317347564d8f890611fc4854d7ba13e26726b7c8a71a7b06ac4734d3ba40212c269cc1751d9e36da49ac93502a934be0aa815f09964852684c033019e04a403249359fde051a105c585049e06ac105491b9236299c2c38934923716142c1891a99e30ed47754ceba40616ec7954cd18baa136c30c46918d220bd2660ccc11897312c8ba898499832164430847d10b932ce0f782b898f30b1475e919e9897122c2408966902b27a440a919e98830e9477546c5858a1b144f44c13891644c25fac5e5062a46541b94bf18ba2264a5e0cd7f005a14dc7df4ac18b062b025ddc01922852ee61638bb4975340c45d44bb789b6403a5dac2f51c0e35ca5d9c1f30afd2ec60f791b4975f014c2a48e32975b031c72245a3858e168c8bb49e9858a0ada4dac9b513d12eae1678d768eff058c3bf492b8b0624aa229c16308a50c0601b8300822f035c08b4ba9897e444a5d3c5cd21cd2e960b5904494530afc5144b4789a22d1a5d1c3f920152e8631b8f4e84b318d412c451987e63a9a1ecc0e107b10f8628c83e0973f031c85c415784ca055a5cdc5e5242d2e5603c8bc0972310ec8e44b81810248320a3c16f028d06c622181b0850718b414144eb89a213aa5a3c60710a51bfe25f86fe94ef0af453b4b418a06463a3ffc4bb0ffd1c0626087008df306dc0dd81950df12cb61c78e9090f3013c6bd477f81920612334c1ff0efd05c60b88f7082db05b430986688313062443c838106fa0de45c8418983122cb41c3838317292cb66758389171d06260c48cec961f2e046684af5848a076a578c3151b852b7e260833108fe481a560c5c30c763e743a2859f0a812afe7138222956313042c1873a94e7144424c8411074a2b0a51bd0b50bed0c6e18d8d90944b1afc13f49fb8bb233a227dc4fb1fc5) (ReplayFast.packedGroup 6 0x296a817d05f005940b6121857ca053167c6374ead8c4e17940c38eaca047189c756cead0c35201613782c51009185682d84dd0c29299e2c186009367299c16389b294d3160c2c289168e27135c1da87130eb9296e5348587126d091e1238a5a9f6b17149124e5d884a0cfc7da4b4b89b21992546c4c3222913c62788b4a94f73d145128a7494df0b3c16389ae88a31cfc5378f9f0e8e1142533ca23058a2792512c5350af5185e2eb8617144a1e3252bd21324222a323e2c7c50b0616144894a2b9cba28ac2c3890c94a7295c5338a7a8f8b248c2c38a528f734934163916a8f6f1f143dc87b694cf0cac1978a6694af0cb41978a5693db16144f64c6f8b8a43a253ac3731e8a03044fa44f5877213d2530ca7506562982528c32d065e29425ffc37b18dd13c65ff8c0489db13c42768d58a03f078464c5019a03e40641bd838519b9407e66c8b8706fe335a428c533174d211e4238925090a2142034c0691a5e0c1280dc4d509ae0d3a80ccb8906ee2e2a5ffc38906fe2ffa80bd0671511402e2668d4496cb2d9c1bc8b649edb46d45448576939b3db44e650038afa15fc0438e7e9c5f38bc8018b5f03c63162717cc7b1c5e3122802cb5f18e60dfc6384ffb8cee103c7f14ff7a03e07841c28c6c9c5701441aa4ddf869e0622032c22900c936e60648db8999333245b5406581a2078c12d8e2b00c9332664a837b192d2d765ad8b5d06ee2d625bfc3870702300c0f28c68961f2c3c5bf901917052dfe664837716fd19de0608dde826319dc0984e3b8b8e1cfc3a3832f0a7616947cf44ef89de38ea31ec4cb202d12f642d84bd10bd188e2f3862286270164189863c9feb28041988a0c95c30fd45704f8f8be61dac7c74ff18e861c4429d85a508b93fbe241872e90e33ea4825810310e13fae6cd8b609c9b0cb47264e419cf6396c72080c29fd3236c25f88de9fb3217423f88609faf07bc8df4fd19fca3eec0af4fcd8ae61e240854ea784923a9c1794fc7848a09527dcc1c912bd0dbe1b785769f5f0b048774a33912a06ac46a44ff9466267a27ec4ff09f93e9e2c384c31f3b0cac6a34dab851e28ea40fc47f103d036606c8daa900717444014669818e19a2017c3f5005d3aa606b8ea89ea3035c7a84f978c6e47aa7c9c5e523292f2603d8bc894e712e45394f8f8b8a18ea6e3c0551b8d097e1f8825e989f00a4627431b8bbe0c6a570c0d315c11d76221875c875b09241d6430d82ce0c32175c12d05d53e0606a8fea802b059c00a402f82ce00ba090c12119793aa61f98ea89ea3059c8ef4d8f83c63d4208fc5ef023d24868ec8d8f09122482541d13515050c6618c805106ad3dfe4da858511d121fe241848f10fd3db619789c89ec71224247886090e30c9c43848bf897e232a0a1c0b1028522ee45d88bf098222e27afc99b097e26227abc97d098626227a7c60704353d360a2888e9e7b227c23f889a9e7710246d84e6589fe399279ac9991e4711fc4c349e78ba617444f34a9385560afc5cd8ce90162468a538d11914a612f45384a7f94fe11fc5494f11a2022622787c4d51ad617a41b6843b0d663cb2768d15f130a130c4bc4a7d94d2130c53e4e47a2e23dfa222c029088a46c271ec9e508fe275a6c6c2bf02ea0c126a5c0b3016202d417684e482db100c0b64b4188fe45c2524d0490215087e06f821e948b13ac362c5ef0d8921ee247848310f528d64ad84c112a924a65a0911d097624a216fc2df2325233626886371aa9230e46684bf118528ce163895a94633e642be4a218856107c06144eb8c6613aa4fbc33714411316262860e8513006c0504143857e132c0a18289014244ca27cc44309f127d60d1857e917712fc26188ba8843108421880c293e70b04025c21b0096087a4e1c08f1b6d270600d80991a5d26fe243848310b126f62e784b909b6353a1a9cb9106a6409a3bdc43d0ef5250614e8e4691d70a740dc477b8b9a1dea435c967097625a2404c4cb1c7a3c122b0c11f12e1149e193902688db18cc214834d899e149a08fc34d057e18d42b0811f101225ac43581111b2211b2435c48d10b1202615f866f1e261d9c6828809059e25ac5218ed112d1202678987690c6a270c4e0880904b2364447589bd09822a52404c9c11e261da42e789bf13ee136c54a8d4f101223aa08fc561211e15844a0866f1e261d9c68282cf12d6290c4b484cb1e261d9c68282cf12d6290c4b487690d8e110c08f48098822428a362c2ab037115861a689410cde0d8616789ac869b25041a6866f06c21b144fa8d6b10d612342b08d8d0ece136c76889f28d8b35ac42c91d512d50d864a0828f06c20d34337863304de135429084d9101119be1478972869b25042e9828f06c219bc1a686c513f227d46c685f109b2136c3b489f30d8e132c6a58f048d8b291451a8a312056136428584db0d8a28cc09e84cb1e092916518847f12d50d361478361128219bc2688633069928c613788048cdf174c1478a49147619bc53c8a451a0212fc3b48f9d0d8e2a542c182b7122228c409e8a3f8582214e04f84d702b519be31984d10cde160c79e8a308cdf13443378853147d19be25d866e9e0713643c14ed1859e34146f08d7709b23b4415b4efb89b64012768c13d1c013b2e31b806e997f18dc1844b798986427a0dcc81103722e824d6cb79205521c626b8cbe86c3)) (q (ReplayFast.packedGroup 6 0x279471e84890d86271a534c5852089299631a82bd138129865a5878694a335cc3b986d72056143417a44c9876a132405d84431f9e39e478f817314a20fa404b8bb3249d29465d98a20841f10a431991b50b3a023c1078220948b236c49588dc911b161444649cd884a428a4e0cd650b5e404a4dfc63719d126b669b8fb292570cbc84946238586188a491c6270b39247e2dd8e6a923307244d04529a04e14a47df490d8a6647ba479c1ef23a122d60c388b491df170c7c7859f194123ae2dd84b0917b1224560488da2e235bc7e447c3937e46ca362c52b199519de29a90308c6f18d4667443f887e33320b6c23902d9185606b926084bf0c3c12f44b385822702251c4b31ccd0d8623f8ba8838b0dec5974061995a01842f7881d09f6095416e82db05263b0c83441c3830e0a4a030c1c300c232b44d28981038a267c40f8e431319071631b81c3195a26944c0858300c229044c68331098609940e28869090e28da0e2c2bd197e0712173c5cd201507168db82bd1d96086c12182e705d9070e03081c51062099431a8d67038625d44bc847f213225dc123cd811379070e03081c30c6a359c0ab81f304ca071453b8a29106235cc3b887390ede1bc43b486fd0e86173c1b090d11bd6128c40f8247113621744b3848d0ada3182251c98514ca21821b0c63500de0cae33b8ec8838701840e18f75051a3e820e1ccad12f632b41958999195a22844a581c321810cae6568361129507167ba82c31359070e65681c280c332b419581c513d6229c4c08d3d00c2267c260829da052380a030c1c500c2260447388a706560a742758869094638b44b944a3865a123c8bf841121650a76453898d11ce2604198881f1dae267c3a487170946121c0dc829d10d1128e261833123ba1cba0e2c7bd03890e2e6b98365952a1da2123c5830f52091a0e2c061065632b40e283651ae61da47688a9486cb071445e8d730ed21d0c2c281ab06ca41f454a856d1ead07166b987690e86173c46c88db0b061cbc0e2848711d6210a195ccad134a32b447087bd195a2732189c5ef0aed01863de8060848f130424484a308260cb426d83cf1cc20e2a030c6c5195a091c3628cad00c226940a1c98d1302207c4cf4061995a1b147688143111a01820e2cadf06622bcc2a140619da2018485a897a80c335cc3b887390ece1aec3b786f10ed21c442e78ed10a9a2ddc496892311de246430a80610ada2432030c7c30e720cac251841307160e3422c84df00c2071418946c591e632b436284eb114e22f60e986371ae61da415f84d1117a226c44c892b09860cc47f882b10c1d22f645e88c109864222479c8f30c6e2902479c91f195a269426888f3148a3b5c4c68331130123ce479891d124e174c39784831bf22442522c7470ede42542f943658e860d942a1491f948a32b46b987690e86247c4e68ed71d4a0d961b2918112e90d968d38364939b25ec2c3909f12f6130c4c3491f923e0ee44e64a2d8662150a4e6d09f11b6130c46c491f91de248c48c84c30386427a0a1c7bd028522ee915835e911b0ee484f4143911a4534656814314d23e0c79a83c991760f2479e48bb9eaa3c421e4caf30356381a19ac5ef211d050e4468cad0286091e45d9089114d050e44681431da244b20f5d1a10d31050e656888d14a245342f883b90f6e27ac3e2876f1bfe09240a1891f048e0cd41ba89ed065626f451689cd070a07aa1dcc5850b06236219ac7c50be21dc439c87690e22091c7d4803f133217fc30a89bd1e4e0f2419a41438c6a050c8738d590b5e0ee2528c6350bde01bc2bb903b07422bd471749ed94a22982446c5ef195a3a942bb442f885e01b407341d383a62232259c083010e12ca427c42d1f2d212642789ed10912dde5bb892c94d31f1423f8a5994d2266248fca59229a17c43b48743123e391c8108f331311247e2f887690e221f1482582470b0a247a873c2bf1ff118f6160863c9f3b130c2418f9ca1c3129c2bd50dd8b8239ae735857a9b2b03046ca50d5988e2d9c5ad50d1857e0a741844c9b89aa326a65fc29d197d0ee61dc857aa0af0b6482b50c39ad6452c43050c18982427a85cc5ef0dd942d62c3909e9abb357444a42bb84de0aea84cc4f91452132c16084f50eba09740f9821a99ab26144bc896b0656276a656c5ef0a5e47f437686270af60c5c7e04bad8906116251dc0e1044521fe66a8bac8c1b1834111487590fe28ec243887498c33e647174b85970a31840f081e5190e388465650938906412a532c4870e5d222e2c1858511d9074e2c185851115070e1678d730ece1aec3b486c71a0e40ac20185cf23ea09bc8df827f03de070c8da81d30b0e2992844c5cf1ae6380c3b4888d152a160c445488d911a161c45e506d9a5a3baa6e7c2c323252dde23f892283e336a46e781f096cf311c5b381df16ed41a6313859d084215da82cc207233a453a6b1c73b0d7a467a45ac6270bca358c12a48ad916a22b4459881f115d358e7858d630c3541562ce84250aed332e2ec81c9199641f2826c1df04fd41160d58c6e98c70cc4631491f922a1cbc48f419f83b2419c0cf857c94a7039421a4a27944e3c2a517ca53145d38a62e28e289e17189c7858d9283bb077430e503d8afa15fc29a83bca0630edc2bd4f0b9d5e186a52dc84d0af50f9651083e48a5314a478549eb93d6) (ReplayFast.packedGroup 6 0x3c7a1acc3c90c3e24041ac89dd1ebe12fc440d11120f9199e768866709450f261e48ed0875f0d640fd8a45075e2bca1e4c4a30792404a2cdc8bf11810d6625183591da229947f444af813e3edc0a283b5202636842bf85bb0b7a16bc2da81f31de612bc7b28222897f26641d7c4bf130d0d667688929138e22047f48ddf013e433416084b701fe3ec4685859b034e0d6404783af0945166e599918a875f166c1d784f91cb5342e08e832a966717dc6858b32910324a44e38fe91bbe027c2ff8dff11020ed47db8eeb064e3f1450f4dff9fd2379c6594b338bfe2ccc2a14cb3933e214e1608d73058e1da43b986c70dae214c1798249027a32cc7d64ddf9bbe43344cc4ddf897e377a224c44923b600b26fac2df0185112e2b4810a828b05142258ef29bbf43344c341f58582088c10d809903e924a62e4862d1bbe24a425b89e092533fe44944ddf85823fa230fc957097e256a16ec2dd0c3d12be26b8a151cee12ba6cfc09f14ed21f6302887c9b1f033c6dd4d819bbe0a3a6b6c571051d359664c8cb903c62e626aec0331d8930f6255884c9877465c0464b4f80fa3aca5a6cb4d18762d3c1be8b5098770dfc1c08c42969b30ec5a683891879354605a8637077923462f788d09a970afc2e5862b1a292346468908e9a7b135418d40f78bae09fc07b8d7698ab4014902838906fa2d6a5aacb5518aa0e0462c4d378ae21bb268cc2c712a503ce0af815b01e64192667ca3312b93336318806e99870e7c4ea4ae595ca225a1f4c081010e0fa2235c46b1dd6330c665c02b003e4392661c533247213542e6843b0bd34714486459585821652235d1b50b9a10ec235906b022604348da90670a6648e4775802d063a431a235c56d0a7203fc2e685330876135423590ab1d1617a413c85c0994f153c6c74ca1836e15cc0cac1951aa63a340db8255021523ce2d388f30b21326e2e3910298d711c48fd4c618ed21c8c4d6477787e20f043bb43d587aa183a626cb7119520dec6534b75849e41625b3cb7f16ce0de45ba4a3b9bd628ec03b4bb381663ac25b3cb6718a908be57a8d60831f063c11786a697531c8c24c4b8589b635b47d44b4b8b92189468e4a73864e29ca1a5c95d02fe218a19dc33b069635fa558c5c515612cce1938fb68427404450a8327074a084a572c1ab11ad2b06160916494a33e7c2d28ece91670af482b48af915e12fc4594a458a722bcc25f90ff1fd1289e44e81ab11b911462e2832f08a10d168c4884284830d141204a0d89aa044c70b8468868b044c1a2846886830d0404d8fb694170cbc4ba49f78b8a130c63149c7989a267249ecc6918d60dfc5ae48d1a18612348a448c5918a2342440c881141524064cf84bf1319166e2cd83e883eb07d418448e981c60fb2446c2e11441214689c8cbd068a16ec6cf8cfe8b2b026464d43eb865e0cb44fe43cd8b66470a012c019004a0d541f543358c4e16746c9861b02f22882120c9f7079903fe07f85390482027c16084d70b3216546d083591ace3dec0dd815f021e2cca120c0ff0a72090404f82c106b22d2c7134241811e165c68e40ff81fe10ac212824100ee17bc05c82ad085214e408f85991eda07bc83381b71ec62dcc6ae8892848335ac07f80b90a7217bc21285770a66404c19a8241144e3db219ac0ff084a14e408f8429138e1da438884a3152a291207fc0ff0c660d3207fc5ef01720cd41568a0d138e1da426b8539111a240447487d50a6646d449e85cd069210ec42885e90342446c817833d021a03fc3038158927b14e408f8f6301720b945608f7f198923a62f785390aed22362f780b9066a0ab4506856d11d21b0c19543358a720cd408f80b9141a0b942f782a7036e2404446848915e626cc62d4901876a3aea446c0b9141a14e419a811f138e1da43888d6b094622345224335a30602e450682e50bde14e415381b70ada2b9419a85851efe24f44808c5b198629445794ae58bde02e41538a0d11d30b944e38ae511d23312572cd510a7206dc172839f198a2e14454c8a9114d2836313859d1b6e3dac12a48e9817214e47bf88e9141a2b948964b77808e0d525a5c4d7013642a23bac3b50ee90ece1d9802c96670b047bb815e941b44b4686912e9417282c25c8a0c95ef10f47848ef3028a39fc8094ae58ee61b5c3b486c715ca12e44a3889112b12b963b986d70ed21b1c4ad889112912b0613184a3a212462c4c243098996323425140b981722b04181c2bf0c6a364205ccac106061d8c181862b15820afc2f78af706120aac5728f930172025409a905095ef0c0c5728269173602e2572c3030c562b0426b82bf215a18724e3cd730bee17cc2e989c689cb2b7c43c430395820c0c04f84d7226609947ba8df51f590f2631a8d16866b14e48a68f8307910cae7ec8487091a2612181cac10c6a345c1818b7702ee1392181c303158218d468b92391a9640b41954303958218d468b8ba90bde2d2c5998539036e135c15f8f0d06060aac09384e502c22ecc19a8ae506ea2bcc57d8ad915ee07ac7494bb38a7206dc5718af916862cf42868af296670f5c2bd44e58c6a345c91c8b3309c92ea656086351a323c7c56084d7028e44ca0e2c1c5166d2dde0bc902d05d92d2e2368ac095bf00ac8584ac18a722b040308f7b057e09946d081bb0132013c0344ac18a7227960db8060938f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e045809119060dd463f830f089a000c76a815317c200f41e283330db61b8c6df86531dfa2e7c640839716c1024601d84050116281c66583bc81170e6c01d8001165a3204643846300a2000c5808a5f176637446418e811f222f84045807316c100ee0008b01077e00ec21f80911902101c81283df067e0144230834717c2350c6c882c1037a01cc622800316c2166463b8b73018b080c43f4091a04a321c00183df07a62f84641809102663492048cb6101170e0418883f91dde2e7a01dc4d30c0e00ea001c003185901b60fd81ff040631d46508c4480772c04740402f984a139200ac0cd1c160232003c3cb0b25000e2398b610002321c0958e0d181d00060008be101ba31dc0018c89185a022c642850d07ea032c00392630d19001e0008be101ba31dc06d8003191230b40b3808b190a143400380c501623d440c282f1024e31f414a84488003000c6448c2d02ce022c642850d07ea032c0628079005e105438287030e12195c3458f51030a02340938001007600c400a8c4516c2352463b824b012100be0458c85079631fc017808b190a02d41df83c31fbe320a017c493185a022c642800319120fd400380c501621434036802f18f901b60018c89011632140368f5105e231dc0708b611d7e321a036c0031912022c64280cb03d500be07d8167052a049427081270e661a340c24003811632140178c7f000601b45b092230c9236fc28c84be80db12fc0178c7f01b62f8401e808b190a0f2c28c86e70cae157a001c127005e31fc003808b190a11d464083f301f63b0464382950dba31f40018be0805f022c642802f190e03a40368b6106be04bc616406d81163214616850f01b62f840708c77008e001c2dc85bf0196022c64280af16020a5407d8475236232040368133181e00e47748c83062e48245be81a1075a08746d1862912150d7e0748007011632140588b61185a0a5423a8c8117ba1a2c7498163182e3f747b440e9985a31f40748b6101c2011c17f8c8701d22d840708c7705e208ac0b2800317c201e400380cb0116321405880af0a1e0d7c093812b181e11d46da8c811afe016418588ba86bf01e46dc8819101e10bc3cf40e982ca000c5f080cb011632140188c870a1e02b6905864f0d16398a001c0cb0116321406280db01ba2d8463b8c2d05e2059464380ad00060e62056c50f025e393c905400781163214003802f87ee322a003cc8701d22d84616812f011632142878ec51916001c64380ad17c230b40458c850a1e037463b802f019603643838ddb08ea0d7c640439980aa3e041d740ad985a03a45b08031190e00bc065808b190a143c905812f0c96193c32b868b0efe305c1cc8c7f08360efc1e180ac873303a45b08c870062032c905864b0cae022c74b8c8481d303a46408475005d03a606d8be1185a321c017808b190a02bc580839918fe011c2cd83bf0786320c18b84a7221a30f42498c1702c618540a080e908ee395230ac6830e1a045a2cdc08b190a0fcc6168c8701963aa438387051bb6195c744855f81b62f8420dc0c501190e6661680db17c2022c64283cb23e23aa2165cc17015b445c64140a98a922dca017c02f01163214644850d185900be64480a9190202b45f08c8b185a0164065808b190a0e6434c87070e060b2c395858b005d0b2e0658ddb05950e666168079011632140658614815b02a46408c89011632141fa80cb018a106c6168059011632141fa80cb0e0e1c0c6ed839920e20052054c0ad01522f841ccc0dd01f102a664480ad01522d8407080f9873231da054c0f9190602a40458c8507ea032c062855f0c92194c395870d1b89157e61680310196157a07cc08b190a0fd406580f90e0e19341cc8c7701ba03845f08c2d16c200c42afd20b190d0e661168c8a81f3032c0458c85018a10541e18be101ba26dc63b40ad8116321464483f5015a2f8406d80f916c230b40458c85019603141cc8473825e321a1ccc0550e0e1c0c32680150006019a07cc0cb01163214062841a815b30b4644816700f2022c64283f5019603141cc86f5015a1c0c2498415077e0f0c07c43998196022c02a8b610732147c41340cb8116321405a8b0106ea321c1c1837d18fe320418a855f019611cc6a0455f81163214271cc8706fa12fe23a8c808197022c6428c87070631fc1c48b61008e0df46408315015e35fc616850f016a3b342af80e10a3e032c17f8c7d060e26ca07ccd2d1905032e05880b3015e35fc6d8408b9916321c06280e501c6037c5f08c2d019631fc5b08031070e482c07c864b0cae31dc0598669011631d40fd8f84894712ac0a340f9897e192a065c0e518ee08b40718b6100aa037c5f0803100f230b40628b01094632042008c870702482c324864b1b7e3e0437a865718fa059c0b18c89182e032c07c80e3015e138c77185ed052a31ac7b244e381f202bc23b847106be0c2c43c44bf8cae31dc065c0cb1889128e23a80e316c230b4643812f01ca31dc116805501be2f8403c80c51912142c20181671b7511266168b61025236d460743c98c4a177485b8eaf0c390ebe3818ff286b3110c87c4341a2c21bb205dc66709460d6437684b701763b4482f83b5028a3bac2bb8425068240fc2718449012a07dc0d843598ad615c41d783590b36230c46285d51da20f2445782c70bfe3d5422187410c8e) (ReplayFast.packedGroup 6 0x56063831d0816005460b8071191205ac01d8c0f01d602dc5f08c8700063a1433686790282124c1de83d7190a0bec61640c780e232246438c810076303c00a8c1701d602dc5f0800301ba03ec63f406780e232241d28b6100ce033c6164071818e31fc616803b181e321c00a8c1701d6000c742867102c60bec642817700e1031e05b80fb17c1005600a84a31911029636f87071d5100560528c85190e000c2848c2d02ce035c0c2868d0e1a031c63f80150d31031e06b85090006059c0c2868d0e1a0e0c34c40a581b602dc5f080c719120f5c6438087074a323461680a502222d8406780668223010425a8da100590296285803b181e000c1858317063a31fc640845506f2029206dc0b717c2031c64483d7080a321c01d8c0f00063f8469683bd18fe32041858c2d08aa0de41b140c787ae12ac0b98c3d0052365a05bcc2d016e322406384a3182d031e61680b7191200ec6078007190e03ac0b1817700e219c423c80db18fe1a1c691867b1c6501c63448070816f0e94063803b181e00e4643800300022c0406481670a163a840038185077e04443448c7f1bb63cdc6408397016d031e5b080c700cd02de2058d2d086a2d1c71f406d9d0e2f82033cc87190600ec6078b610066000c03389311909019e643803b181e2d8401980030002101405b806d086a0dd403386491b7e0e6c0008c8718fe3cdc1908c8080db00ec607803300060efc1eb83d317c231fc1c3806c816f2d8405b8503190e00ec6078033000631fc1c384550a39045e01d8c0f0066000c202840719063df464040b796c2045c6228003000216642148c7716e6322c068822d016e194435c863f04ae2f840fd8f94822f0e6c01d800100a615242118429019a0d3c5dd8e8b19fe119a074cc45040631dc2cc8006819b0f7421a808d899a0d3a023c317208234b200ac37d01d23202003cc85019a00ec60780390006321c00a8c7f0706115474b80070cb2004c7b74015990e3214066803b181e00e40008117062a04cc64183c307e2023400a865f06ea0e243868b610832011c6e4850923ee3222099c117062a321c642803b181e00e400180e90266322428483f5002a3b141df8b611a5a011c1c99040826711d408bcc87190a00ec607803919020df41f980150786320c18b8c2d07e600ec607803906fa00541e18c83077e0334001850f022e1c2434581850efe059c60b8c3d191103ee01d9037007603ec02683db062e15cc1ab40fba06e3cfa074c375000203a492280fa81d30dd418b840b1e8a00ec00081331a5a12940748c85086a159c628834e81d310441ba803b01d23cb4023835082670dd400083d3248a03a207dcb6101f60dd409983d301d104ce7a28d2d1c02159c1a740fb86ea00046438389190a348c1e984ab111e478206dc03b181e03ac0018c8701f63a145b0811118fd01c60008dd1080a036c63b8e5f00e1036e01d8c0f01d6058c33e81410926322c00180d5030a321c6918c7f0076303c07580031d0a142c3368c891b7e11d406d8c8082230c5c023839d208503ee01d8c0f02c6128464280cf1d7e0bac6448c7f08ea348c64084930702114a06ecf3722da3a12065c3bf07860d440268be08093488c71a8776807b00dc905403b960200ec01e8be100020124065803d17c200ec0a88b010441032e82e80a0815734a45b0403d8076140c01e8c7f01562d8461680fb190a032c0638003173e03743279047191103ee07d8c17029630b40558b61007a31fc028803b190e020c063850300060004088813319020e045cf864b0c9e195c34581851d7e05946448c7d081205c47348c750cd231da099c4d1071e42145248af0822300c40638b01077e023428d865b19121a2c75f40fb985a02ac5b08031018e00f463f8051011200ec2688503000604f43bf815b0d121a1c303864d0cae2e7c04683bf23d6321c1c08c811a56159c57840e9990a2d84065c389190d02ae0008e0c807b00f40648c2c807b321c000803d0156305c01d850300060e1c5cf864f0d161dfc61640919a5a11ea01ec03b00022c040a58c2d012232041bc803d079632147068b610602146c644403d807a000c000806d015738345b04091985a00f401d8503000602441df808d0cb61a2c0c2816701950246616803d0076140c0018091011a195432d86d90d160614055816719123f4c1d48c8281230f146418d2d00762c040a58e3e80db2e7c0638ec68077024401d8375000603a45f083a10b322d8463b806d0ebd03a60488b011d1d036e2008fec819711d464440a9844a030a048cc85190e02440008e0d16c2321461680cb191202a463f803b06ea037406d8be081bb035c0018031173e192c32786570d1602347bc877f077e0b2a06dcb61019632246438c850006052460b81631d261a2c23a8bdd1901032e6438c85007600047068b61185a0dd40f58ebe8153321c00080a9191230b4706830116c102a6193803b000238341b4403b8076356c8478c86811715dc2cc80a880e308fc34b403b800600ec6428c8700e2022c065811110dd032e01d8c850122321a045c00107060e2463f8b6100a201ca038c375190e00ec642844d0006000421d808b190232f478e807116c22f7438f84910123143c616408b87223c7201dc0010076022c63f809119060c3c0658e9123c23224640844d0006321c1bc83631859)) (q (ReplayFast.packedGroup 6 0x18d412c89c110ba216c261913c82b7160c3d487450b8a29b40c3885e828b216c26084bd1b122182099c7f910c90126433813310ae35cc3b4874310860514024886482a7052c7794145908614e405c8d730ed22a5429985eb028a216c25e84c310ba1dec0304145828a1734809885f09722334430414590ba12ec809885e82670bbc4338d730ee61b5c3b38d050b9e210c2c288571c0640348fc80f90a0e218208bc86723ce215a088c56b10c9041e4448f53204103f62b88fcc81f7487c6f740f9a13e18cc25b884481d317b414d40dda2f2224a06dcd6f134903665888aec81970d1443140c7896a03ca05bc18105ee3bd2056c2ab010102ae1638a60812310e4630406d8f3a01b4052809081530b7c7048a20814b0b7c313859d111a3f6a048c06d0122219c07f88630ace0294432885510820aac0e4800115ea0bfa052c09110ce03fc431856710ca2154154901701022102048c8550f3a15ac432806d108208bc0e48001054a40ec6b08637083e2932036c06d10aa02442b58d6110ca210411781c900020be4152409180da215443380ff10c6159c420907b05562194040c1c9000101b61248627100201b483f8fdb10c2219c42b82c30c82122419586c310b101b640088610492179c3ce857120fe3584036886310ae0b0c17082f30da62a544218b9b1cb501c676a885c80db12e442f8503017601b43ce8af680db216c25e84c11ca62182033c2df23260b841f2404d828a0ed481f8713013639fc81781f701f9012683e8840808315c4431403f887221c201ed1e5012100ee1198a3a802b33ec83d821a80130b647ba4007849e0b247ff4003870e0e246298d2b18ad000661680030012059c01e8c8501ae14340c286890092002401e8c85000e2f840208c7f0002019c1df804d014200fc26c8015190600ec18a80cb09aa47a40a381d080cf00f40048c850a1a035c00a8c8307f6059c001841923420612024c03d190a3204024837d190d012600a8c830622376c01e8e371909011e0cb8278808300fc01e800717c20024642850d002a320c00180491fd500fe004803d190a143406b801519060fec01d8c0f06ea010463f803f061e0f0420a87070dbe387c6434041808e32041ba803d0012321428681670076303c1c98c8700822d82023c375007a00246428167002a320c0018311190e38dc375868b1d2500f600a8c8300ce31fc004803b181e321c0388c17007a124c0a3403d80ce31fc0048c870076303c22a850b0006020438d803d06ea124201ecc8701021c6c01d8c0f002a320c004806718fe01fc1fd816700da00f45b084550a160c3c001800116020c34248872d06f21bdc64083a7077e0f140234081802a320c004872b0619011e748804717c101c6075849708f23a6476c406d8b3203e2033cd2916c2019c60b808302de321c0678055002a320c00483fb02ce01fc00180010a16045c0548d8e80cf2d84067803b181e015400a8c8300120fec0b3807f0006125c0d98ed90cfe19e47388685030609340404041806602b2004c015190600241fe8c8a8013322c0338c7d02ca321c00a8c8300fe00ec6078239001231fc0208be100720324003806d01560154038406d990e322403680a516c101b60208be1000e00ec60780c900ce31f411c816519120054641807f08ea320402c86630cae37540748c9c8083002463f8c8900022c04020837509c632142048dd907be01b2020c06718fa08e40b28c87002a320c03f803b181e01045b080550066033c038cda5241501060048c7f00ce31f411c8c87191200045808475190201640208c85081237641ef839d00db0b0428d84348083059400a8c8300fe000c741400980ce31f411c8165190e0054641807f0076303c001832708aa00f45b0804100120164640807117c201b405b83c1190a3cbc1cb8822816f0054641830f0076303c01f800306661b84339810680e30f1417e4041802a320c03f8c8700ce31f40b28239007a2d8401d8c0f008201b45f080c9078a2cfc331406d86ea366a020c015190601fc643806718fa059411c803d16c2010406b80c900da3212020c015190601fc0b28239007a2d84187803b181e115401f80031bba198c77b86710dbe37343428333077e0f145f08041096a07ec3748e8518ee00447c68ab718e900f602a8387019e369401e4067990e322400a8c83000205e403384091ee231d40388c7f061e02dc5b08055070e033c01e86490c9a1b646458b4f20ea058c2498147182d02de645803b00e232240bc800100ce10247b880b71f4a39a205bc015190631d463f803b181e00045808c7707423754622818d1ec219743558be10df610741df8047086901c603380ab1912321c03880a5870212fa038c03b181e00cc64481790002019c2048f7118ea321c905864b0cae01c45f086690103166463b40718c9636bc32486a50076303c0198179000210247b88c75000637640fd8c8b156e00440824067990e00ec6078003190a143c0338d5d16c1019e0038be1190e321428780d719120054641803b181e138c0388c8100ce31fc1e080a50101019e1cf806681030f047244067800e019a038c0010102322c0bc80151906103c0618225047e31dc06c870b04be1cc463f858d062a0e4c75140679b362f82023d05d0969005601d80b717c2019c02080c7002a31fc1ed8393008d) (ReplayFast.packedGroup 6 0x6048da81f31f86029413384fc8303019c4cd816b0ad626740388cb312b505160b580671336159c4cc80ff028905ae033899b010201c4033899b02d6070c4cf8979236a07bc2e28583030225248df86cd0c021104160916508d626720c0c9790b06019c4cd81c3133e0604220856b1af50606033899b0fca05ac2e68eeb098e10f41dd85e882d725e4033899b017626142b389990b060cc42b5856d02d62672040c5671331019e2a6895b00e207ec3f08067133e1754040899d22a21da43b387730d8e341435d86d703022524867908b0b1247e47088cfd198e059c06a818e830306042a6808100ce26748a887730dae1da4363895b09fe0bcc124818300e2368454489990096160c303905512f1060e4cf895b03de3e648e8826d0d5106062a6808100ce26748a887730dae1d9c68287690d8e170c4cf895b0fc21f8c27f8d071b0e16242c591f91c221cec0b3824901aa39c433f818103de474415c8273174906060388da1151227ca0adc327204902060ad857512d615c44cc80bb0c5a01c42e48d1d0101056e3168d6700e102063fc897880cf01c40338b4b00ce17742e4862700e21f946c985750ae242dc0bc82c11f263d1c72d891f0b3a0f841118f7b005e34ba033c99d0ba2056c4c285f30ed21d0c363806712f211944cc80810bce172c313852f1512364c790861b03de0b0c25382b504da1702040c54d033e02020b9c5cb0c4e14bc86e4067933a17442f987690e86189c03887e5219a0b0468e84d7013e266404782230a5603fc0d3806682b7243c038413f9b26360c19a406785be179c29f83271b260cd403382e10762396a038c13f0af601c44ce85711332056c4cd88df113e41f43a586a3036e2bcc2ba896b0b7a14dc0b9818121060924024806303d207040e48949053e44145b98d531b36060a0b9c13f00e226742b8899902b6266c46f889f20fa1d2c358858515e6256c127820703de15fa09fc071133a15c44cc815b1336237c44f907d0e961a8c0db8af30aea25ac7a2817312b604fc127894903ce07b462e8063054221820b9c15b00e226742ba8571113e25ac4cc899b11be06340b99078831b056c038899d0aea3d142b881b715e6227c4cd81c912920a7c62e4183875a2f6a0c0c071133a15c44cc815b1336237c44f907d0e961a8c579857512d607b40b9c06302e3420c430415b80e205162b5899c827f237c44f824f0a72237c44f8af31d7241f2040c949113e0a9c0404071827e266c2e888df00e216142c3899912f22a2490c852f1942263c795854b02b62614193915a80e304fc4cd814502e202ec29780710ae606545444171827e28e44cd416f822202e20a2c145133104fe2b3899902de25242e988df0b0a04fc701416f8ace266446f889f15e605bc2c2907f1e2e256c1618bb116e905be2b38af3113e237c4cc85850bde267c6b987690d5a46d409981ef2322256a0b5d08f1a8d056e2f78cad0ae633ac8474111a0fe17bc4cd811122a21da4388815b0b0a237c31a82bd14ca36444c78985125627344b5415b9a1a069c2f781111b3e14e4579411192f218d429c8133133604441988a411309054e05d909e828b2bcc6864133933a41fc4cf89990266427c09fc46b017504ce2c2858311be25e431a907f0ada0af4532899f12d636444c78d73130a190c4954111933a174408885850b0617cc46f89790ed218d415e8a650e22364468589da82233f144ce40f988760902056cffd1cd901de7f2807713aa23a2038cf2b195901b6558876880930104036885b0092218c020800910ce15ac2ba886502b62162024c85b008203f42b3886110ca13042b8857310ce216465685d102de104c6a784d900e23864839804880e303f443084c10ae2219c2b388650ba215cc42c841302de353c26c85470082159c4328627151228c41838ca103e63b7c1708049908202b442a4041822201240b58153008221740b58859026601c4197800910ce17242678ee510be210482587151e521d1c1608ed710850126088885b028a15c407c804910c9045e86287a88223045c42d816b0221045e09f8863022e01c20a2c867028a054e433810b0012218a08bc4d301fa10a4431800920de219a088c3bf0222218407e8633099a218c004831b10cd04461df8859022e34dc43140718012219c088813302d6216426b852b0012219c31685c90c1e0b04421858502a63b3c71d832700e1054e43084b90176217c21d8153203904ce0b588590f3a05bc43385710bbe218c0b88cc1026610ec21f901d09a647146f2810d17820a0a0b8c46d02d621640b788670ad621942b8862d10b60124266831a82df0024244886301fa21820b5c57510ce0516004857310c504ce430811790b6130429c813301f3218c004856b10cd0126431800910ce15d442c885d09861fe2004c5ef0012012443480f920fe02e207cc5ef0012012443488430b0a14e4036814501960a72004c0f90012061c43440f9801221a4036885b097a160c1498e151c0500260048857058e40ac08b84d910be136c430878301f2160c42d4117801217bc42b82c70f361e6408b8d7320562ed43b4877309b2100c0b386d70cca384442d822d01aa2ac46dd400981720024434816f02d6217a0b7c0b9001221a46b987690e221e748518f7505860b5c16a902b0842136c42c886112560b9c42e416b857a))) (q (q (ReplayFast.packedGroup 6 0x273c3fd87fd05d6272c80a87ff137a3ce4668858b02d235c2175cf130ee61b5c53787871c220b9e26c82491b420b6205bc47f2372368478987671a0a422c26f84d90ee21ce482d82c914861dcc36b86bb01fe02dc76e8249045a0b6452e882f105a27ec6d342d98582132c0fa8d6906110b5e48e88ed122635cc164847f0ed21e1c36384d909b62454154c4cb19a63c120e8c0b901fe22d20adc2d703a20b54154846b1352056c89b42d785aa0aa40e882d701020b6453584c106ca35ac8cd888285b311ac15442d785521a5489b42d585aa0b5c03081fb0a7206da16bc2d506060aa216ac2a905ae0b641c580670f9e12e416a42d985ae173c2c28a351c050b5e2e785f30ece34142c28e0301020ad62c7850520190aa605d81d10b0a020484f8e75131907460408585055217dc3b487730e861b1c36b82b5017613040e8846b05ae25f47aa88911ad6250c0248dcf1f950b5e07f85e705be207409f41d1810212e405d81d10f9e28d416acaf712b1026e26b8ac307da026c04342b585520d942fb42a985521da4040848d009235ac05d8a948553020424680490a72122414790f71ad60a8e2b68f1083a302e404081d10bee1da454a8a47017507462468941009106d62e6886d164905660e887370f51020e6d081ba805b00b426a82c102b210ec78d82c1051213540168a0d021a06d452482c11f6239fc0418a3f2251020e18b857a805b00b42cb8d66805b40dc0a482c10446044c0868083052a00b4151862d051213545248ade854713542e6860e843f006410f417385822e6c0b942959c4a088a144cf1d06860b047d880f99b4203e210fc0231d3605c210ed1230375085604c8222840b24f45ae838517fd06d616084d51e8d06c604b8d36830311ac2bb417183763bb20aec43b030205c413b815d04ea06c4904811d1fcd06c60b885bd0af5021e04383b28303044c0aec59502b905ce72d822282bb05c413b82750b7a0b040ae8eed1e5e48242c081f309aa359c43e81b102b209dc0918d9682bb05c413b82750b7a05cc160843b09aa11a40ae9209042a16020b9c17104ea09dc041802d09aa23c40dd4171a06e17b47df810d0a5e0b0421d85cd005e3bb40898e54812f025c2f38255052a05ca092cf73242903ce70490ca812f3a6c10e85671c120b7c5cd86270ae628840798bf506e63d14015801f0a620f9c2a58097036903ce74d821d012a15c474d82df1c12288410e8b9b0c4e15cc2f385cb1a96379c6c587db064e0d1c2a4854506760e9405d91d31f7a438c6cb843704aa248c1618249200e186c0aa84d9020603cc092845d13150496387872109322652079c0bb01e6117438c87170dae1dc42fb82f313f103ce05d898512ce3154244912d0c8213c410288f88143166410f403d8a5629a2010cdeb01e5006e3188f9b0546006c02485c9057e379444c82b502ae15ac2b88575114634f4450889711360d3c2958181237622742658e80803715ac00d8f9b054618c42b885751bca34f41a7812502e200844b781890b323332010c5750ad6008401e8373016a02fc7cd82a31afa0282092c56b0aea00842ef8d7d024a3fec1b941259f360be42ba81250b924022092cd7d1f36177c15f82a30c6236346da8125088e11ec49a83e10b39028690e8db5024a0a240aa403d9db6428a010c5df1f360a8c6be85c90d6a111200dcde51f360a8c15a81570aea15c42a682a90c62177c6be85c91a7a0d3c660802105aa006c86b8ccd0b32439c0788db51d8202fc01e8373053a062461f8c390782259200dcf9b0546153415485710c6215d469e82b51982008416a8157069e3e6c151854d1afa33347ba82690b3248740aa80a10036007c0928ec1017e0dcc14e8189075630e216acf9b05460be47178f7b1bd900862ba8631057e3e6c1518deb02e23eec7e880750042132c00d91ca856b3e6c4088ba109da0ad47118ccc8597088c02286f8856b0afc7cd82a31afa134490e8158855335f457a907b19990a7e7bd8f76853b33cc67b854f193109e66648b65070e0e04649426d8186187411f859c84cf317c5c1425f88761aca12bc1df16b109366b0823f079109066018b7a844b093c031817f03da1a7c70940a382ce100c051421d973638246fa42078ba63c920fbc881229d07ae24584851309001e2eb800683d3059437441e7903a26fa0c6c0bf031907462459152837b12ec76941b383823fda0cdc5c518c5065e2418fa6832b16d452d4069857e01a20c7c2c11c8106360608f3a83070dd4423418189020754198919882e3490c037416f841e15da099c8cf13c50206038806702ae26740408127113e04444a480b9055626642b3899b03920602088c157133a019c099816f022226620b7c57300ce055c83f810a8267159c0ab813300cd02064308157133a019c0b78183017202020b7c157133a019c0b8857302de26620b8c86102e2055c4ce899b0ba2060c03380b91332055c4ce80670c6a01c415e8a4909aa18f44688f1919a9060e038806704ca18d4868417182e22664866807082e3055c4ce816f00cd055e03381710ad615d40388067057a049c6be81570076060a0abd07319f6055a0c1c07100ce15ac2ba896b113e018c6be899b12920724093863516d6359c660418183362bd4000416b853e22ca0a2c7110e4600fa033c067133601c43f2816b028a) (ReplayFast.packedGroup 6 0x17dc24484831ec635ac4c240bd800a01ec3b485f30ba21fb46b987c90f1215a43df8d030f6901f603d8769000a3eac3e5407b8d8e00a403d807d1e6227a415c87f31b9e1f2a053c5ef089501fe07e8096805301fc00287cd014e00a43e680051ae641fc3f9407f805201fc00240a7817200a440385d30be6001203fc56721ee1fb2014c7cd0ed2029c014807f04b21fa4356807900fa1ebc2c29081041101fe3f487d90c6a1bf487385af00fe404c3e9407f80fe01e42c183d080531da43de87230051029e3b480a70b9603f483f8769022218d4391807b00fe1fcc24e90e70fb9029e363807b00fa0aec3e5402980f601fc3ec8ef90fb9002e2e28a66800b1fbc0e882a90f9a029c002800b005201ec03e80bd05421fcc79882c70d8e1b4c17991f9017e093c3df817f0f2d02fe3d38d750f2902f603d807f00f22fdc0928c22814f002c00280a705ca172403d807f00f202f440682c5184e2fec0a6814f1e8502f60058005014e0b9403d807f00f20b1c613812517f5029e03d807f1042206c3fb82cf1be61b2c36687270f2612746bb922f102d00163e680bd000a136403d807d0182383a002c07d000a02fc0538079024a2fba05fc0bf014e0404092c14f029a3d1a080c0a7000a02f42ea800b00f201f40808beb05ca0bfc8308be88203184c03d807d14221f3205ec00b0fe500160148579000a02f468780790c5a15ac19e82eb0fda07e42ba82d7005629d205ec0050052343c03c82f70ad61fb410b82d6800b029c0808125034215e400590d90052172403c85710ad61fb42cc85750532001425680bd1766177c88d40bd8b92404c7b4909a800b15d46508d0f017a297c0fc9161003a052c69a8005050a153c5fc8bf317aa435473e8b48850b2f645ef8bd317c60bc466741a18af2029c014862d067a16740fc8027034203ec6db8d970cca1c72092c57900520a12080c57900520a1403c800b02022f5c03c850b180d029e053802900f601e42bc8125179e0a1617b82ea824b049403d807905ee2ef45e6850b05090bde20283d701be15d421a4125814e15e4014807b00f204945e582eb8c5a167419e8e1c850b00a40384125814e15e4014862d00e201ec03c850d0b3a0cf470e8bbc814f01ec03e8b951842049460e8029014e01c2092c3d7080a40f42be84cb11d5029e03d807d014d040603d807d103620f450880c18baa02fe2b587ec814f143460a400ba16e02fc01480c102022e548a386250b92002c053807b00fa13dc7f08c19207a305426b860f07ae054460e8c0b05f6307a080d1470bba172403d80791a1e15e46b0817921e23dc42538095177e2f4423790c7210e2f1a060c0bf094642da05fc6250052172405f80c11ac200a403d807f00fa306c12189f4818305340a7860e817f358403c807f00fa2fb45e48d53004e0492014cac105d600a40a38bc880532b0408080c1017e451c1748147005242dc175807b00f22f3c5e88bc50c261fca080c101037f0b048b04101958247fc69690bf005305dc56085df05d6172403d807906020404206884d0a0200a47ea80ad037e2f0c1428d608203177c2e48bc91b2e3da408080270b820bdc280890f05fa14bc3f442f780f201fc060840f0a660bdc3f643019696140420684090fb50bfe03c807d05422fa217bcbfd03ae2f92175cac105d6189404f82f71ace0bf605d87d90fba01ec03f8ef90b8a1c9c89f87d285ef15c43f442eb8fe60b048b2862d1ace02ec04f82f705d60bf441788330b8e1de42c1857110710bf63e6807b00fe127439486cd00fa3cc217bc07b00fe01f440d8837130a357c79842eb80f601f46f082eb102e3cc441d42eb9bc21c8403d807f00fa3c5424f42a989a2278415442d797ce30242a78c00855307443e687af00f203f43f4856b0fda14ac10587a283a3006c3f7416982fe3ce208fc153005a05a42c1815b02a602dc08f890b065a3f14235892e823f05a405b8539023e130445e416982b602e405b80ff02d2241447689170912201447b4169805a054e0408169103e02dc29c811f02d20cbc1b085a508fe17dc3b487430a7e069c0a987730dae1b1c21c80ff0172056c0e882c121de272c45a82eb13a5074648a818705ad05a607f897502d202dc29c811e82d302ec45e4153817602dc07f80b902b617bc4fc815302d227f44d889f10b0639342e984131f8a17c450787690dfa31041e7416981fe02e440f88f7102626bc4f782c10ba60d841f585f10b4a10e43b489ff03a21d0c36384cb09f213d4504853f1cb6069c7eb821a82a702dc05c85ef13f202ec07f8a011fea26142c18a36816f074405b81690552054c2b682f682a7160c0ad90f721d634343b487730662069c36386d702a6249c7d789d685ef0aa405b8081103e2622154c0b70b06056c0168f1d1e1e0c9c7e288e282d302dc2c180b902b605a40168f1d1e1e0c9c7e288fe82d302dc0e880b902d2288c40f8a1282d305a405c895682d302ec05b858301720cc47e28b410ada287a05bc0b903a203fc0ad8539016e282450088f7135e0a244fe847f1e261d9c6828a6f1756290c26c89ff06b228148fa88ac816f03fc0ad80b7005a236205bc08103a20dd407f815b017615b44c080ff05ae02dc52a89c921ee0b243b4902b0d8e136426d82a9149d02de07f80b908fe3c4c3b487670ee21c8c6828739016e)) (q (ReplayFast.packedGroup 6 0xb7c05387730dae1dc439c80bb003e03044c2895705e609244918411084205c428840c18f12030423f8080818303042f286270c36136405387710e721e2405d818d082206562888080831b20745cd80f281831e2405d8285003e1e2404a85e50c4e186c40e82df014e1dcc36b87710e721da43918743017603044ab813f0f8903064fa83a5012a13640de8187003e13643088081018211fc288841112463a9c45888fb2352285a077c48304d902560458294803f0254056801e812b007c6a5801f046232b200fc62b05ba007c4f284fb003e025483f80ee812b0afc6ab8095143905c6244828e803f0afc27d862b2146065416d81710b5a16d48568d1d0af6087c1918dd1080a097400f80930df228a20b8c19505b6428c83f82bf031a1d8c6d0817104ba030c03082cb1de2024c034419589f618ac162806f0ec6097433b861d032a1882165cf7b00c10b1615f8fb082e300640b842bb8bde1e2452b420d8c56187431b8a4c812f40044a2408ba19a022c2b980ad01fa34dc5448255041a07cc4918a5f012e0b8a115c3d50b3906c6115889482e7253c0e488a48117433404540f38c4e03ca045c08b01fa06c2045c571015a0a9c07e85670ae605cc8fe808b248e099e6cd8db282e73e640ed907b1e9e486a045d1fd195a15cc2b8856701fa0aec000813301161eac08586271cca05ca045c001134e072404589c513a2104c13342bba3fa15cc8eb40ad9a6e18d431e883100fe172c6748f21015a3542154c90f052907d60fa84cb09f213d472d42a3858200ea115cfb9127d07a60b2822b03d21a2c1044295852a3c84827862705460d1c7e042a3951214bc650854a852b0a54544862701fa095404b8e651eb50a567908a891d3603f42b9823123fa0a54761892284633a6c118429587a62ecc8ab81f8850b029c3b485c30e7502fe05f898c84db12244c240bf8976265a053c0bf22a202fc05385f71ae615b477587d504da047443a426d8b9a10ec6288b91121a047462740bf8f12029e2f7826d050a02fc13682850be617446b9829504da029c14242958ae6292a142c28502ba17dc2f985d11ae60a5424482a30ada24ec0ad8a96854725b40ad8910852b2a3c0ad8932850b17dc2f985d11ae617bc53c856d14fd09b61368081012e17dc2f985d11ae611fc24482a31b5509b62fb8081091a35ac024425988fa38ea118cce904d202cc2f28187066a3e1471c90c8800b001475a4227800a36ea0b6c00502d908660028dc6842f001481a4213800a198200bc005002d082e002866a841300147384201800a198a0ffc0051bb907460028dfa839b00143be41af800a369a0b7c1af0a7217bc44b8ae50356072c4b3869302de25920d7c1cd039611ac0d741cd824e14e4147897312ce1f0c3498965085207342fa8969039f0ed45128774839b14e414789731ae61da43a187c312ce040c7ac88d70b0a150c22b912c8397057446b41af8b0a38c20d0c911120a2de44834015a0e600520c2c367029b0cb450540af815e15ac513814d049202bc30880c10c4a264c46e85851eaa1d2c351889d19f2251c0bac1ed00c6053e2ad8048829b006c0578611018214e42b5895911ba06dc5138219113a1d2c12786a3029a07b2001c0032289053602d8c5900062d52094c2271f8502be5a580ae8213366c16540af815e18942ee853917360b047d88f4701cf04041368e5b01260b2c073410182ea2b22057c6110182177429c890f014234cc08081091b2502861ba80a114be13cc85b40a186ea1e2409280df01ca02bc31290830ab60b040b980a1052a35847ae923e82130dd40844125a3c242da084c2a117360b043c4843514a6037c1118f7b053e34ba080c9970bba032600d82828183265c06080c9051e15d44ca40c98ae635b451e40c192d203042b980c881df1ecc67440c981de1f7c06440ef928202e44c840c9a0fe17bc54940c1818225a40648573132103264bb85830a7203240e585f31c061da44398743121e11ac10c40c992ee160c2208e030ada2fc2060c0c1051e1f7c4ac856d0192264c87b87730dae03b675380a4819303fc4ec856d150a200c46340c18ae625a205fc3750215028e051820104062c32051cae903fe2baa01cc31d064a1592009c129000a028c0b380c91a12193c34581850c96195c81c84c11d7e47343478daf0c92370425480391c36193408281090026004407780ed0b8e01e464d8a8d0c8a1d440d78101017e092c6e383ff09ba0304140827d0bb2073a060cdc1039a0302080c1671c36370402a8ee70d5e08c41ff84dd058a36a4060c0c10ab2167c2aa40c18a5a44b42ed8d10814700140b38d090c96195c81c91cd1b5e00e470d864d00aa100c051876d047202fe17986d700f2042205eca8b119607244ef407d80762c3a03dc4d720920d0203cc5c71d3900a60a282130e6a3c1a002c00500f61da42f985d10fda159c03e800500f61da401485f30b3e35cc03c80bf107e082c3d6407d800a01ec3b4807d0bee35cc05e80c10f921e243df848d023a1e5a060c0c1017f001403d87690be617443f68789017e15b414740c1800a01ec3b4807d0be617443f685f71ae6057441a84830ada20aa05ec00500f61da46b980bd0fe6001403d87690be617443f68569000a01ec3b4807d018217dc0ae8789104a11fc41440c18f1202fe002807b0ed2) (ReplayFast.packedGroup 6 0x2b14018804b1a4e124c61d8ba28097004c20485ad041a02a484840138b5a16c4009847a806f07141c383811655004e30486030a42012c06180db0246004c06c80c5080e00dc2e585c906dd00de01f85c90b9a0dcc2a68563006e0e1c43682b1026a2b4201bc0d100aa17245978b09168a00dc0b68b29051a0aac153812705de0192009c0c50246036c06185cb0b9a0d3c1ef8d2b062a38ac887812f213a2b1456a801315c5012e091803f018600142e585cd1632012c1a78429213904be2b180a2818b2d0c0028b1b024600fc06d80c30b9617341c3838116622ce41a783df080e2ebc7a483bf08522b1c57d80a30189048e2d685b108f6046e1ca80c281b3030c08d839501b1046e01f80db0c12172c30185c90b9a2c942908387070206d458f8b21037a04ea062c1eb0189036e06180db155a04560028aa30c1617242e682b1153603c48bd8f771532088c54f82031096060c216803e81b72a9409a925881b316b42d8847a81af001458181e31629031e04f8ad681870014301859c8147028c0618a9f03c62b9a061c1e516d1028e0028aa315d6078457f4035800a172c30581930069017600280a315762ad40fe8ab8809700145518387162d00d602581b6800b030c00285af218e031c01a805d0186048c08e80050c12172c30185c90b9a0dc41b68475007e099429081b70b3235644368af90f4a1e845c081b31611031e02e811d000a182430185c90b9a031c1b68475248614844368aac818f030c00285af218d030e02e82910186049c01a85c9018e06e40da40c78ada0012061c05d023a0122047c5cb0b9206dc06c405d806a00142d7808f04c209a42278ce90ada166406380d7218e0dc402e80c281af00d417c803f0b9606dc00285cd1c0a0f642b1801d00560d54102901901ba0b3c06d40c7800a15b401f80350b96023c0db85c90b9a2bb458880b9130e120c5924035806a023c4e185c9054e172c2e681b715da2c4466780dd018246b406d82c9163900d64e185ad0b66172401a823f047a0a6a01ac08f243e48cc803811d0b9606dc2e48034817b17341954005800a038404786090c1617342cc8d311c1a1d6c09b8e6f07da031a02ec60b0b92046c09182ab1a71001605e800500b9034e4f5873a80bb172404785cb036e00d63e39253055e032c56e812f164900162d78269000a48e467440058b9202f42e5808f036e00140248b11153e2b640978af8800b023c08a85c90b9606dc12489e5077e001454f8ae7078e2bb402a857701a60be457e837515b22bbc11b8164800b023c08a80bd0266172c2e680db00ba463402e808f0b9602f40658115090e001404785cb0196121c13d811502462c2404785cb13ca078401a90a709b21e0c16a8884806b078401a823720661a6c6e086ef0c9218242e585c90b3215dc1f483751ab233d464f836b166900162e5808f13ca0efc2e4800480bb023c2e580bd019627941df85c9022a17344c3848700ba00165508aa500ae0be42cc8577153a2a9c5558aaf06ea035c3b282350009017604785cb017a032c2e68987090e27941df811500aa2c9417c81a100c601740f0859916062b6c5858b07047205960b280048343172c45041338b92172c0db82ab154a2bb40008b1103c202e445040bd8b9617242bb85cb011e06840db811d089e09a46748115049218242e48df9017a2c4457383c715f242ec09940bd8b3218246fc85cb011e06dc09385cd017206fc0e580bd1e462bca05ec5cb15ce2b6428780bc8397172c2e68b071e4602f20dfc5cb036e2cf45928af916122ab45a280d307ee0be406e81e101b600d411b821905a62ca20d0c11d022a023c1248599034106f60288dd68343172c2e485cd036e0a9c92b800116462bb458880dd006a0784667909101822b8480080da822b08f40ed81d7003a009c14885cd0eb6047408a4091921e042a01fc091007e25ba014c4db0051065626d8c411a2500fe2b5803e812300fc2b8896d0c5a02440ca89651ace27dc4b34195837e00fa048c03f0ae202444b68897007a235a0b7cdad03a10246048803f1ada25ca048c09111ae12dc4f0803e8123225c01f857112da02441778d1903ed024601f862d096e17246aa8952807f06342b08971031a0654147816f0342135c0e58025012206f41608213007e12bc4b4421393f2214c53c403f817625c405387690e461c4401f8dab01760efc4b880a70ee21ce43b38d050ed21c8c388803f12ae261441184db202a3ce44de902b0a2a08e482d8165042506f64b880a70ee21ce43b487230e220a3c48889071242242c47a81bd1212073e21c84db14e6412a0dec0ab12e1024626b8971014e18d468b82bf0122027c1328a7721a21b42048c911120e242c8098091121106864b8818d02de0654053876912da06840ae89051562242a0d0c971031a05bc053876b12da170c05d863b0b0625920b7c195014e1da44b6816f009213ac23681a120ba0b040478cbf0cde25b43638743030a25944a988f320a506861478a2b034106564b6828f02b616140b789730092427c275896710d6130c4b28429039d063604a810a82e3243c06041539dca1322060c7890182054c05d801f0bca189c6c9861b02f2136404a8f0b1ed6090c49191b50822279c2f987710e72061c71c842505760652060c5e50f12189c30d84d9012a364c17082c3103a)))) (q (q (q (ReplayFast.packedGroup 6 0x6fe6528381189906f60dc838706f631340fe8c70837306f40dc81fd16e20de45b741bd96b207f45b641b996b60de45af418983120e8c01f41b584f238bc86a8b6716fe0de412b408d8c5e0d34046906e800b001411541b3800a1ad20d0c0051a35066e00286e4805f00140174197800a24320c9c0051e1906460028e3e8307001472a4179800a0c620b6c005204505960028eac82830014262413b800a3fe2099c005119904be002905c824700143e0411b800a088208ac0052141042e00290f081eb001488d40e9800a347206dc0051d3d036600291d281af001454040d1800a3ef2063c00501e903160028d44817b001418f40b9800a3a02057c0050c1d024600285c0811f03c48014073803e17bc03980c1021501ce00f85ef00e60a540854073803e17bc04840379b362c3a00fc03700e600fc018801f011e028e002905d023d023e047894501fe222c7ce8942811f03042e985f301fe1da43b387730e861b1c35d86d70772023c19690eb0a82150c2d38fef0f720bcc13f875919f9023e2e985f30ee61b5c3b486c70e8625d4197854311222362039c031023e023c05180ff17223d3403940a3807e00c400f8957065e120c08f808f09d2028c07f834f0e5e282427482e514de336a051c5cf0ba626ea047c03f0062007c00480370182255c241892b0e2e1dc47898d01137500de018811f006e044c08680ff00e7409c1a98e8b2412289201bc03118a2047a018c01f12ba00c46b5803109aa00dc2f28f2d04be394423a8306806f26944a5801f006200dc03388d121b635ac1a5403792960b2400f85ef006200fc27582ad05ca01242478cc48063007c01f803112ba049c06087e7129626944c382c9090643ec78087871b3a1da43b984d902ce100c36386d71dba0354116822709b62024004403181822694024894b003e00fc43d80c100621d9c682803700e6436c845817f09b2019c4c388e1032e1e0c4bd4073803e257201bc01f12ba001401f887b018200c43b986d70ece34143b487111dba436c845824902fe13646d082d90012261c25d904b028a41744f640319e262b3200fc03f0172007c4d28d730ed21c4400282bf0c6a3c345208ff909ae261c00488ab12f50026004801b12b2002401880368087044405d847d08b100c600280090c5a15ac4c9803111ba346c68e8d67096e25dc0cd89828063002444e80af132e0b1c0fb4011891600fa004c009132a265c060890f0552298c0214009811e00144ca8011023e417446e8995001200444a38959113a093c0d58073006100464ca80a70ee61b5c3b38d050ede1d443b486c704f6173c00480a3018a23ec3dd8bb91c22479c8068167045a035420180bd04021a9c33d8011032205048bb40c5932a029c30886ed132203143b38d050ed200240ad8959152a40347818872818b00244ac80a311ba2654047846b014e1dcc36b87671a0a1dbc3a887690d8e09ec2e7858502b613ac4c9804913ba2ee470891e7201a1624686817d1ba6059c12580bc811f184404740a3805a028a061c09f1cba15da05ec2c723a20ae42d3827304e20504340867f0e620734104858d016f01642ab40a38116265405387690d8e1d0c004899112b2260c42988f303aa25da004c0050c6a26540518009017202dc05387690e863474721898308ca25da05bc005016d002600280bd132a028c05c82bf132611ac13286351306434400486931a2a25da05ec005132a028c05bc539057e279426b8f0c8147265400f808f8dda2642039cd730ed21b1c5d891be80d7114401f4065865e00fa02ec7730dae1da436391f91c222acc8e8404b89b2188a021c8dd02b6264201bc571132100d60d59228801717142c1800b1a423b3c69f86450b4e4132018cd730ee61b5c3508edd14310096367820b00ae09f200ac0d502ce06ba002c0050186038c1d080051b3601cc0218dc280270e0c01f40058062004c304860b0b9200141469185055500160028aa516260094018801506ea00d4593804b000100c601b80150b66172402e80e9006101760028037162a00545818229154e034406b802506ea172c2e682ef04b61adc3268d851dc201ac0198aef024e0a7c567403784aa00943058037000a172c2e68065085a0e8c02e8065002a028c04785b3002a172407488a8811f213c01240658b5a00542d985c900ca0a6c002860b0c060c12032c0250c160014301830500c9004e00984a30b5e15ea02ec05315be06dc0638e26809710046534035806e2cdc5698e231641005601280c30862004c20485af002a3bfc2be4015802a00d40028025018610b4009860b0c0605e455383050096019200ac015006b012c01280c30b5a180c732856d03ba008c7e38420802b012c01280c3084a10b42188013081200dc1ba80050c1216b430586030b9216c40bb8eff249e09142b681d9006a005400e80271e8246c402e812700de1d7c1538abc80cb172c2e489b9016e26d2025c0050c1600942b68f99006a086c061842d023a0a4459280bd011d00de08d802480630a9c58e4025802611d40188025007e012c1c08389006e10a459a404b804a030c08a82b1153604d45524031a13a0096556801308ea00fc2e585cd004a00c201bc03f0b961734018c34f006d009601f8037166e172c2e68609004a00fc1bf83bf0026001459e8b1908520f4c1ef80d11676) (ReplayFast.packedGroup 6 0x17ac2b3808102162a1c2b69193007e051c24480ab048e1814303827704ea02e470b809a801f01a42df80a70ee61b5c3b485eb0ace01c42e1804d001e27948da810b23261cec07689ea801f01a41608eeb0faa09d42df85eb0ace01f43028037001e0a1c01c8597042a065a007c07d0b2e003a01bcd690375003e1608eeb0faa01a413b82750446024c04c800f1afe0c741db856d086a00dc01f407d80d217ac14b82c1015e14cc2b284cb20d9013603482750ace12dc2df80bb009a029c3b38d050102070c03c406980d214cc5d380d10bd6024421b807d08da020203ec533001203040538567002e31844d240698a6603445d385eb012210dc07780690ace030400480a70a66055c52c8c6113d501a629980d1174e035c2f580910faa36840918533236a036404c807d00c23e1c027c04f00d101f604c82c10ace005c5388009086e029c3b487231dd615b41d28dfd06460d3c24f813d00fa043c0aa407d807e17bc157807c81df04bc29980d10bd602442b3853313ca3bac31980fb23fd01ce361807281db005c05f80c393ba238205fc01712b901e600b85ff00f102ae00b89a48147005c0518a8f13ba24b2051c01723aa05fc709893680f3130489382b5140501b603685ef014501c62f7807100f2028e15486ec80f3005c4504071802e2284036c0c1217101763328008809b08740304017809a00b400b404d802e028c026812f002d013605387690e8601740d3806d009a01c40eb8955009a01740d380a70ed21d0c03881d7018226040388017010211fc05387730dae2edc8078e1105ce0022038c0a700f21da202ec0a70ed21c44038803f00ba0024495804d0ed6170c722897480bb01c401f804d029a17bc00b804d05820644055898500e200fc077813b099614e4053876900ba0d3c01f8597017215dc1118cb519de372c2098b9303ca22e2055c0170582064405d8071007e03bc09d80a70ed21c44197845f020621f400b82c1027639ec2cb821b002e07cc3ae40719d4a02ec0268071213e03040a1407180e2005c0268e7b00da03042c180ab12ea04444aa847f201e13640fa40ab8b062602038c0c1009a029c3b585c3001239144c085c3014e1dac722806d009a25d4088895508fe2eda036c04d00c218d400b82bd009a01b40388583015605040ab40ab814e1da4036807980e22ac44c24071809a25d2036c1a7002e0134053876900da00fc03883310182260431a8265057a04ec06290d100120444195824680e31d0c29f85430a56160c8d7406d802e0af405387690e221d0c0268061034e064c25b814d0a7e01742d28bac80bb1d0c2a1858312e9013600b812f002e017407f80a70ed2019c036861100e201e40268153001101e6429895680e3005c29c85ef00f101b602e8067002e03fc05387690a7217bc0368009009a01c44c6807988d6030a038cde7002d01b66f382c10fea12ba02ec017057a135c0c9404d897211fc0a240178a72005c4f28635003f0afc26b80ae802f01e400b804d00ba007c05387671a0a01b40ad85c311ce0ee403882b50e7501e60b2804d903a013400b815b0a7217bc03c890301821b0c0c04079803e005c02680a70ee61b5c076815b11cd013600b801f00da1c8c3888079084a1b0c04080a70ee21ce40ad8e0709ae0fa40268009176e073c4ab4079802e056c03388d511a22edc0558008802f007c00b842909de01e405f81fd040a235205fc01f09de239c03cc017003e395c214905f00da1d0c2c2807900da005c00f84ef152a1614214905f1d4a00fc38885390eea002405f892b040a255a03cc3491afe14a200bc01f002e13a42f3816c803f14e400f406d8a721da4053801f803e3a9408f405d823e056c47e80a700da23da00bc1fd0b8601e46b5846b009206a400b88d512aa01744af41a98b86260447389a900bb43dc89b876b03d5005e00b8e2d0a7200fc00f848f065a029c87687690d8e23ca00bc8d90fa225f416390f71a1a44dc0fb8bb903ba40ac68381ad035205ec0be842d0806162c01f805d04020ca4139801680f307f403c895513020b1c0f1889880f3081c03c89570f020cc401f90eb0ada257a03cc5c303a21b4c36a86d70e761dac03c80a703aa2512103c98d0662130c47741d1840e074484f84c311b5081e29c801f085a081616381dc83a3029c84f87690ece130c3a18d050fae0b1c8068e1123ce2ee40ee840304a2092c0b3842d03a200fc39887a90b1907f62c1858511b2161407f80a70ece34142688633085223544738523201907ae1938a6d1e9600220f1cd730ee61b5c8a788d883bb427c81584b7215d075e2c18a2c81f315cc36185c3001203e40eb84eb10ee212453641d781f215cc36185c3150618ec52c8849001215cc3618725197a214421b85b70b7626b40b689ea83ab0b240ea8009040e1b243c682b7092a361a0eac5d31e4a0b2425b86c90f1a0adc8df8d87027a07bc26c8d3a82af21cc14240038f0a055c00d847d12ae15c44c3856b0f0a075405d81b706ea378c2c2824f04c61a7436980351d4e000a0eacaf308fa07362d5898682132e6c1ba8625121e0b047d880af1cb62d2c08480a11b01031626880c4839704ec160823b123506fe31a81be831f3d3c0f9818e838b0afc0c941bf858204ea0dec8e7114e25444b18ebd135106e60dc81bd037e07f4634838118d9)) (q (ReplayFast.packedGroup 6 0x6542ea8082806f012c0308069000200c402680050b0a160c0178067025e0b0400b80810012003401b84d7013e17fc21c90d3008501360008d36809701bc15f802f0b0a161c002807b00cd010e24d87290e4e1b343c885a2801b13640064037805a013a00cc3a10c5a038c92d8fa2800716641d08dd504cd000601b800105be000c0218d351ac242dc00c8e588087010c177804d00020b7c00190f51245000e0268001006e15c40db8575007e010c04d87890c4e29ec0018c5515e62d340bf807080070134025800105be27d401b8575013629ec2ee8fe3103a15c40db803f0f12166405482f703a605b400183bb0956066c0aa91290369013601b85710aea00fc160862701d201340508fb113c217745cd80e6809b00dc2b882c1009a2e6c7d880f300010136487803713c2189c07482c10aea15c43c48599024a037c6b0860d157e3dec7bb84b2809700043c48081009a00dc2ba85710086026c313804b01d2243c4c3855b007e01244ba81591311012e01b85710096228401b8627009a15c402589870ab613540218575007e0bbc47080490696384c36a86752276304a025c04b0b8a010c02680370aea00fc313807f11b613542ad804902fe122c6bc806311b201dc5a8407f808600dc2ba803f0c4e06ac112814e8097171402180370aea00fc313855b009205fc2458d79113208ec00484b90a26012c6de404d806e15d401f807f08fa189c3c48571009a03a41609165001210e422680bb04b222dc4bd407f8f120202038c55b0195013601b8575007e1e240218571089a02ec04082590b8e189c04a88e121fa053a01bc09b0f12020c000808b00fe00142958037089a02ec04c8789006e113405d80430002022c03f807105be179c313808f103a04fc7f1800913ea1b4c26c8439074a2ea201bc0710002022c03f80050136028c2c280370099028e045800100fe01f404d8083000201fc3c4800500e214ac6378037017501c6000808b00fe01c40338001011601fc04d80830f120014295807d0145022e487804f0c4e03a404580050136020c4fb80668087010c030907f0001010e052804302d60002021c0a5121e189c0748575007e029c1f582c1027600244ab843901361e24000895f12aa045c02140a78ae22572052c571000235f44ae86270f1215c42ba800105be35f405389f5074a2074667803f0102225446a870120fa25543a580a50d4609240ba40a78136257a04ec95512fa250c75e88d8812b007c2b888a0810f0cb401f40038b764382000c0010bba03240008575007e021c0c385dd0ae2026c3138fa3045e0254080861b013a04240538137028e000c08a88c906a9000e2b881b7000617741208d61021606e444240a78002177431384710c35021e04380010bba10ec65e8282813b06cc8fb4095810e0934000408780360002001c0031c5d000604d862700022bd42924001812a026c04180870002079c153409580ce025404d8083000a437c2c180a700fa01bc04e801f00ba358c03040a7800a160c04d80830a561e24051c081098231ba04dc09b038502763c486271ace02ea04dc62701d23c5c04d823f0bc63f0c8da80f508de221a04dcf170252189c2ce841f08563dc48da409980fa31ba039c413007d01be062863501d202648518bb314be099403990d100de02b40df857705260bb2039c635057a00b404c886d007602bc024803f015a03a480d80731726018c00f40998ada020c15e819309ae00b425b80ad000a14ac03380790b063b3a049c56d0105001600289a2811f00140e54087800a05ca041c005134d01f60028b1080f300145824073800a28ba038c005123501b600289b880d300143f84067800a25fa030c00512c10176002894e809f00144c5404d800a2492018c005135500be00288e4803f2294002c06d005e00141328635003e018416580830132013a00bc2c1095d001600b8031000a269201cc1a7058204ec2658038800b00bc0978017000a257201cc4f509f2396c0c74005802e00140388067134247548fa8049023a252a017c06d0062005c4d2806d000a005c4d0802f23ea01c2017c06d005e005c4a5402f806217bc376802f09ae07140188017017e00e44d2402f8062029c3b4802f13ca013401c80be809b005c2e18a7d01a500e605387730dae01c400b80c2806f1b0c2bb402f89aa07142f780310dda00dc361802e806f17bc01886ed014e1dc439c876b0b8600dc00480391c5a020475b87b713d60134424848d02d202fa026c017024e03e201cc5ef00621bb401740378bde00c4376802f0bde00c437680a70ee61b5c3b38d050ed201c42e189391c5a020403c873b1092028c05f4031800a17bc0608171006200dc2f384d5012a0b7c7f1857713ea1b0c253846701ea023a01bc03102e2030426a801d02260b7c23381f9240100c6060807302e20592017c0050625003e06a81e8801b136c02e4005800a159c00b856d0061001600280690bd60034007888720da2d1c1e6400f825e0012006c00500d209d410791b50c662a1c6fb4005801e00342999239006e001405480f2800b159c053800f19e2002401b80810ece341400b800504ca26944ae84db20190016007806904ee09d47758087006e02742df85eb0ace00bc1608004805f18143038223005e057a01bc00f19e20024034827704ea3bac04391b50b7e) (ReplayFast.packedGroup 6 0x4048804d00860dcc03a80231b4600b45bb800e8047025c02380ad00e9003e093801301860234007807f23da033a007ccef19da32d461b805907e6003a009c01319be338c0538cda8027004c66e808f19b1004e00980a519ad0016016801d005602d40218373009a49040c480e501be001471382c1036d001602180b500560dcc002802d009a025c048804724820624072842b01be009c14885bb003a00ac0118d7f016a02cc0d291e51b66068a013c01d0056008c6bf8097004e060a002c04d016a00ac0218373000a000405981db016201f4013806100ee017406481b7009604849208189005e039406b80cf0186027603f8e2e8097024402580b8800b10cc002818880c3024405a802b00860dcc016809301724904030818901be202a027c09d009e38ba04ecd6521aa027c166408d81860194063401b80360272002c08d000903ae00d81bc81cf006c0d840d98036365206bc01b1151034e00d834a81a3006c51940cf803626ca064c9e10009031e00d89b4818b006c66740c380361ee2060c01b243d02fe00d91e281733e8c00240ad8542001204bc5e10009024e2ef8004812318b400240898036255a043c01b05d1020e00d82e480fb006c171407b8036257a03cc01b112901c600d895c80df006c4b1406d803624fa025c01b0549011e2fe80048067006c46a40319232252a010c05d03410026002801f00da0024150804900f2006c010803112ae0b1c6714031800a01b40048575000a007c1508049090200c40bf8c428063006c024889500c62e646f5823324860a8c6028c731972080c46a40098042002403685030062019c308801f182230c4672817719c604ac0248137171601540678033009630a40b180eb008e041403d866d0ce20fbc207840d1b7e07fc66e8ce719c2162c846404b99c611d48318cdd1efa3382023c0eb0eaa3b62018c4d900ce30ca010c01b003e184414682e48013001400d8611003e011c0048df10091005e01b807e8013006c00f8127054a01b428180bb00f2040c01b800912ae226c0bf806300e1002603680470586140c05d80790206005c02e80210096002426c851100622a42023c06d008e01bc03cc037002101be00d8047020601b428180bb00de136c00b851112ae1cf40bf855c80df011c037802100ba01b4671801b1856049c2138c4302fe01e4160815111aa1d5c6028c730566080c6558f8903f101e6078917c8043006c093805d003e01b40a5814900421b445cc8c73188605fc44a8291203d01be00d8047024e0a9400f40478092001400f82a100da019c6718047113615d403f4047800a006c00f806d0542019c6718c3509b204e45c5804718ca01bc0f2807f012e255a023c0050bf617e40cc80c7008e024405c854902f2347c0db40718262145a037cb8b000a31940f281e1195e323c2b7907a80db47b4040403f8132019401f406b8b0a294201ec005007a15c44a5406780360b1c8de406181920012027c0a521a9006e00d8004808715ac00240198032001201bc575000900c639a85a108b500be01780311712026c66f4031811e028c5c6402f99b62e1c04f8cd6803f356c002400d8b060032002c02d000900360438fb4800b0034037801f006e02ec017804f0086001401e80930061013e006806f00d900de099800c8063013c01b908f00d500360308067000200340178031214a00dc05d873b0da60222033c04f00c201f4852807900ce10a404184bb00e21e0a044c9dd003d020e0008031058e18cc07e8e4b018101e6000807880fb01840278001064e429401b8031001a0b1c017807d0106130c88f801e810702fc0338083084a0fb40448001001a00bc01882c7003e453c8ce8eaa80fb01940c6800480db013403e4069823602ea028c07f209500b601680ad036e01a40568051005a35ac00087bd055a01b4172807d18b502b60568069031902b62b9806900020a2403e81b70f7a01a402882a705ca01b462d406980a2177c6b580c880a301442b88051031a15cc028c4d500d215d4316831b1daa0ce400d815d1e5a04341358001036e01447118bc124661ec43e787eb0fe901a67968113021a02b478e833700d22f02056c7bd1ad63cb40ae82af009201f40db8fbb015a007a03cc03109860efc03c80fd09a2001401b873f0e8e1de46f081c500c223cc29d40c1800a00dc39f87471b32167c29d40838086020a05fc0430009020e01b805d096e000400280bf074a3bac041800d003e00f401740bf89a2000400285c5096e1de439084d5009e00c485e8080817311bc0c440ad80c62d5a055cc47013e38ba03cc0fd000a149c03c403f871a00fa054c35d007d029e1bb803e814b0df401f40a386f600fa050c37f007d027e1c0803e80bf017c01f409b870e00fa031c063007d0266242803e811f0de401f408b871200fa03fc47d007d01ee249850080ef124c6cb400989620022038c4e70011017626580088097110c004404380021bb201cc6331bed005e25d8b84801b01bc0308d3721be00c4034812f0102010c004800d0982005a006c0311a6e437c0378061025e0204021800900960b1c002803700d21de46cc8de1001a23cc0168079007238a2021c2c7006e12e477d85a10085005e00b8066809700c401b85a10bae175402e80830ada3bac160815302ba00fc1d2819100ce013c37f80808087))) (q (q (ReplayFast.packedGroup 6 0x254402189a90a5600dc4c680650006119429f8981034e31e4124819f0031003601680010086001c4d4852b006e2634032800300c6012402e8951001a14fc0f28c78801b00040218007135200dc031804900ba2544001800b8e821aec8cf4009805a00dc0008007131a0194021800311ce03ac008805d00c60122003c02d006e010c001800700ba0124031800b0012236c4c4800d20f90026021800b000600dc003805d0092018c032801111c614ac2ea8005002614ec2ff82c700123e2a009c00314361d02008ced7001b41dc01a400b805a00dc0038043001600347ab82c100d10036016805d009226240328099012229442c1801e8017000c163800500063e2c3c986d7000e017402482f502fe0162004c02d006e175429580050f1a1d3c2a880a90aa6071c02b87930dae1e2c3a1800700ba01240018e951c2200340bf817b02fa077c04082170a7e00242148184800f001c00e802d000e14e40078003006e010c04880110592433c2eb878b0f1a1c443a7888913120194009808108da002c4be4013805a26240288020802302444a6800d01d2250a003c02d0a72003c0218011017600540018007219e004c471401591a600f44a640118a72003c008846d005a17fc01b8043030a006c7ab84c3020e2512008c02d006e010c23681850772006c01b8043001a004469f4003806e000c02680708007010c03d8003000201ba001c02d0a5601e40448065000600cc2c280d10a861d2c35187490de61d043a68539036e17540028551230e154c1ad806d038201740248063013200fc0f68411049231b4661804e80070004026806f008601ec0028037002a000c0364015805a01e4044805d004601249218014804b412c015402380ba00b4024809100e201e4044803700ca018c04c82c100762e4c0578aa9069e0f8c306401580c602645ce40138f1e2222007c043000a26840078005002600542c18091003f03a44be4019806e02442ce80390032027404040158b8a175c0028015059200743bc91211b3236f435d822d01aa100c0b380250b19007625b80c8802b001403d4013800a003c451807b000a0b244718585023206ac5ba86d303de1d0c2c8853c802306ac471400f800a010c4a64005806e013401680150022224c00880050026016c3088083003a019c007401d80221844041854d000a004c02d8599003a019c017401d80b64904554807c8027153401b80110025001601b854d00220014009c04b1e8a024414c857b0afe16742de804500c20b041088934800b00dc0088091000a00642ce8d310c22020c0338012800b01340028011002a184406e854d1b4207640418023012d001600e803700220014308804d036e15348398da11ece020c0178b8f005a0232002c04d00090076008804b006e024c03a804d0a9a2d7c0458b5b03b2007c047801d16b200b406d401180ba01242a68011006e010453d804d036e017404c804700a604b404d809f181a31a4016841680a700440208037009a0264023854d14f606dc05280770115011e02a802d0399010601b801100ba1534020804d019606dc0238a7b18e1011e2a78077189101160488093053202f42ce80c106e50106008804d036e029402082c7018a2d7c03180788083153453d80a5008a018c0204045972e2e342a7804716d501062a68a7b009a06dc052805f008a15340078cdf18ce16642a78cb11922374c7cc8ca28023153401b8041014a004414c802d1e8a15ec29a91f7008a147c625818b00c601e41638c33010100460528041006e014c0318011172e153c03b8b6a8023004402cc12f0101014e020803700a6026402ac02d1135014e2c5858900ee014c2a78059014a010401b804d03f602443088b6b00be028c0508c95053a166463d81af05a2324405f80d9019a0682029c58b0b1200540528041006e07ec2a68611172e015402f8085192e014c06c8cdf058e01e2042c0471c42337c65b82d1035d014e05281fb012218440f88ca9010a07cc0298599196e06bc0b082d1010e337a029c04d031216740298e5b18e205840b79032814b00dc02e80911bd2490c2ce404180ba184402040979712153c5b1408b96a6153c5ad4015806e0054001c04d00e209ec2ea854d0c2201e4073808b006636840ec808300ce27ec3608c910ea22b2c04f80a516c6000c647408b809a09ec2a681fb20f21b140d581b70146027c0168c4918da49040ec4015806e0054164808b0232072436a86bf04f9022e016804d1142226c2c2806513ee3ed444c846d017500562c4858b002a175404a81c9059209ec2a686110096049c02688e10fce36840ec80831922205463c826f185e094c07b86910a16089a00ac5890b16022c29582c90baa025c00a9236812f015c02c87528117022c2e2852b04de17543b086bd1a99022e2958093059216242c585d5086e16a404581c91a9a03dc36084d90ea248d4565408b8b520b242ea82810d8200543a88057016d01f60ec80aa802b191435f87930daa186417a801505e5014e0299096803f067400f40778522007a03ac137003d018609a801e80bb02b400f40478516007a022c28d003d00ae02e80c8804f3d6450a9011062e38aa002ce73008a00140dd400f804e003c04580a51711009e5c58cdd013e338a011c067246201ba007cb8d0142337a002c02b003a02d400280e301c2) (ReplayFast.packedGroup 3 0x13409788e0800b003404087890012001c001804d134a0014005894b00ba01240318cbb24862e72006c04d0019002e00281c900150036001854d000e00044d285d5000a003402e894b0062002e164800a801b001c00089a50006034c74a4009800e00343c48009010100360168007009a26944c3800d00ba012401b8098801b000c003894b0592010c00789a10062002e86786170f1a169c31c4009805a013400b8986800f00b429c8001008600dc003898d13520194004800d00160174024809900221c543a386f108ca00fc4c08411004d00460168001004a2632005c001000e010c4d4800312a2002c01680070002)) (q (ReplayFast.packedGroup 2 0xdc001889b00fe025404089f708da2262002c0031145000601680370006226c0218095114601944fb889908da02ec000802d0006226c0358884800300b4001889b006e020403f80bb0002229c02688a100ca00ac01484db22d201cc44c40038006001c02680431341000e01b8003000a093c0068081000e) (ReplayFast.packedGroup 0 0x10c002802d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27713 : (runProg 6 (evenMask 217) (s27713,get4 s27713 0) p27713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h119 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,Z5601,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z7019,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4887,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5788,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2255,(R Z7590 u28 28),Z2255,Z2255⟩,Z3447⟩,⟨⟨(R u65 Z431 65),Z5245,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1654,(R Z6410 u28 28),Z1654,Z1654⟩,Z2451,Z3677⟩,⟨⟨Z778,(R (R Z5372 u26 26) u90 90),Z778,Z778⟩,⟨Z1827,(R Z6841 u28 28),Z1827,Z1827⟩,(R (R (R u117 Z2771 117) u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u118 118),Z5636,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2062 120),Z7340,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z296,(R (R (R Z5082 u26 26) u84 84) u90 90),Z296,Z296⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨Z2323,(R (R Z7648 u28 28) u108 108),Z2323,Z2323⟩,Z3512⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z5270,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1701 65),(R Z6542 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2503 u80 80) u108 108),Z3733⟩,⟨⟨(R u65 Z854 65),(R (R Z5403 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1863 116),(R Z6886 u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2940 57),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z5687,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z7476 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333⟩,⟨⟨(R u71 Z332 71),(R Z5151 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6074,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2362 62),(R Z7735 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3577⟩,⟨⟨(R Z621 u14 14),(R (R Z5315 u26 26) u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1751,(R Z6686 u119 119),Z1751,Z1751⟩,Z2585,Z3775⟩,⟨⟨Z917,Z5447,Z917,Z917⟩,⟨Z1925,Z6920,Z1925,Z1925⟩,(R (R u121 Z2964 121) u125 125),Z4228⟩⟩,⟨⟨⟨Z160,(R (R Z4792 u26 26) u90 90),Z160,Z160⟩,⟨(R u120 Z1217 120),Z5732,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2171,(R (R Z7527 u28 28) u108 108),Z2171,Z2171⟩,Z3382⟩,⟨⟨(R u71 Z366 71),(R (R Z5202 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1598,(R Z6330 u80 80),Z1598,Z1598⟩,⟨(R Z2423 u43 43),Z7782,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3637⟩,⟨⟨Z705,(R (R Z5350 u26 26) u90 90),Z705,Z705⟩,⟨Z1788,(R Z6808 u28 28),Z1788,Z1788⟩,(R u116 Z2648 116),Z3835⟩,⟨⟨Z973,Z5489,Z973,Z973⟩,⟨Z1965,(R Z6961 u28 28),Z1965,Z1965⟩,(R u121 Z3048 121),(R (R Z4285 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4348,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1101 u30 30),Z5607,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),(R Z7035 u119 119),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z247,(R Z5061 u84 84),Z247,Z247⟩,⟨(R u75 Z1370 75),Z5837,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2259,(R Z7594 u28 28),Z2259,Z2259⟩,Z3471⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z5250,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R Z1658 u80 80),(R Z6434 u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2459,Z3692⟩,⟨⟨Z783,(R (R Z5377 u26 26) u90 90),Z783,Z783⟩,⟨Z1836,Z6849,Z1836,Z1836⟩,Z2842,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4487,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z5652,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2070 120),Z7365,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z314 7),(R Z5089 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1443 u90 90),Z5998,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2334,(R Z7669 u108 108),Z2334,Z2334⟩,Z3524⟩,⟨⟨Z557,Z5285,Z557,Z557⟩,⟨Z1715,(R Z6586 u108 108),Z1715,Z1715⟩,Z2507,Z3741⟩,⟨⟨Z871,(R (R Z5411 u26 26) u90 90),Z871,Z871⟩,⟨(R Z1894 u53 53),Z6890,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2947 57),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,Z5697,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z7497 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u7 Z336 7),(R Z5170 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1560,(R Z6098 u119 119),Z1560,Z1560⟩,⟨(R u126 Z2382 126),(R Z7741 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593⟩,⟨⟨(R u78 Z683 78),(R (R Z5320 u26 26) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1756,Z6724,Z1756,Z1756⟩,(R u116 Z2602 116),Z3782⟩,⟨⟨Z926,Z5454,Z926,Z926⟩,⟨Z1936,Z6926,Z1936,Z1936⟩,(R u126 (R u121 Z2992 121) 126),Z4251⟩⟩,⟨⟨⟨Z164,(R (R Z4798 u26 26) u90 90),Z164,Z164⟩,⟨(R u120 Z1228 120),Z5742,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2186 u108 108),Z7539,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3388⟩,⟨⟨Z387,Z5209,Z387,Z387⟩,⟨(R Z1603 u93 93),Z6354,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2430,(R Z7791 u108 108),Z2430,Z2430⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R (R Z5355 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1793 107),Z6813,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u116 Z2695 116),Z3859⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5498,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1974 u118 118),(R Z6972 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4291 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5615,Z1105,Z1105⟩,⟨Z2030,Z7140,Z2030,Z2030⟩,Z3211⟩,⟨⟨(R Z271 u14 14),(R Z5072 u84 84),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u75 Z1375 75),Z5845,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2264 u43 43),(R Z7601 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3498⟩,⟨⟨(R u78 Z479 78),Z5257,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u1 Z1672 1),Z6462,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2475 u64 64),Z3708⟩,⟨⟨(R u1 Z828 1),(R (R Z5391 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 Z1847 116),Z6858,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2850 u56 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4532,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z5662,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2075 120),(R Z7456 u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z320 71),(R Z5119 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u29 Z1459 29),Z6030,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R Z2344 u125 125),(R Z7701 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3534⟩,⟨⟨(R Z572 u28 28),Z5296,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1729,Z6618,Z1729,Z1729⟩,(R u121 Z2541 121),Z3756⟩,⟨⟨Z897,Z5433,Z897,Z897⟩,⟨(R u117 Z1900 117),Z6894,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2952 121),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,Z5710,Z1196,Z1196⟩,⟨Z2145,Z7513,Z2145,Z2145⟩,Z3357⟩,⟨⟨(R u7 Z340 7),(R Z5177 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1569 29),Z6138,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7749 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3614⟩,⟨⟨(R u78 Z695 78),(R (R Z5326 u26 26) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1760,(R (R Z6789 u80 80) u108 108),Z1760,Z1760⟩,(R Z2634 u52 52),Z3789⟩,⟨⟨Z942,Z5462,Z942,Z942⟩,⟨Z1949,(R Z6931 u119 119),Z1949,Z1949⟩,(R u57 Z3020 57),(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4843,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5762,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z7548 u108 108),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3415⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5220,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1614,Z6370,Z1614,Z1614⟩,⟨(R u107 Z2434 107),(R Z7812 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3656⟩,⟨⟨(R u71 Z745 71),(R (R Z5361 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),(R Z6825 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u120 (R u116 Z2703 116) 120),Z3863⟩,⟨⟨(R Z1046 u53 53),Z5588,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z6983,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4441,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5627,Z1114,Z1114⟩,⟨(R Z2054 u56 56),Z7335,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u75 Z1384 75),Z5954,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2316 u61 61),(R Z7623 u108 108),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3505⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z5262,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u65 Z1694 65),(R Z6518 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2482,Z3715⟩,⟨⟨(R u65 Z847 65),(R (R Z5397 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),(R Z6874 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z3985 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4627,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z5670,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z7465 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318⟩,⟨⟨(R u71 Z325 71),(R Z5138 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6054,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2351 62),(R Z7723 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3550⟩,⟨⟨Z586,Z5305,Z586,Z586⟩,⟨Z1743,Z6642,Z1743,Z1743⟩,Z2560,Z3762⟩,⟨⟨(R Z913 u84 84),Z5441,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1911 117),Z6898,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2957 121),Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4787 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),Z5725,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2157,(R Z7518 u108 108),Z2157,Z2157⟩,Z3375⟩,⟨⟨(R u7 Z344 7),(R (R Z5197 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1586,(R Z6294 u80 80),Z1586,Z1586⟩,⟨Z2401,Z7771,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5344 u26 26) u90 90),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1764,Z6798,Z1764,Z1764⟩,(R Z2638 u52 52),Z3824⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5482,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1955,Z6946,Z1955,Z1955⟩,(R u57 Z3033 57),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5773,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z7581,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3441⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5237,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1637,(R Z6386 u108 108),Z1637,Z1637⟩,(R u107 Z2440 107),Z3665⟩,⟨⟨(R u71 Z751 71),(R (R Z5366 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6834,Z1820,Z1820⟩,(R u117 Z2764 117),Z3873⟩,⟨⟨(R Z1070 u93 93),Z5596,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z7002,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3106 116),Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4340,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,Z5602,Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z7026 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4897,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5817,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2256,(R Z7591 u28 28),Z2256,Z2256⟩,Z3449⟩,⟨⟨Z440,Z5246,Z440,Z440⟩,⟨(R Z1655 u80 80),Z6414,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2454,Z3689⟩,⟨⟨(R Z779 u14 14),(R (R Z5374 u26 26) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1829,(R Z6843 u28 28),Z1829,Z1829⟩,(R u62 Z2789 62),Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4473,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u118 118),Z5637,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2064 120),(R Z7356 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1439,Z5986,Z1439,Z1439⟩,⟨Z2326,(R Z7656 u108 108),Z2326,Z2326⟩,Z3515⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z5271,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1703 65),(R Z6550 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2504 u80 80),Z3735⟩,⟨⟨(R u65 Z856 65),(R (R Z5406 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u108 108),Z6887,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2941 57),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4768 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),Z5691,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7479 u80 80) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3337⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5152 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R Z7736 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3579⟩,⟨⟨(R u78 Z629 78),(R (R Z5316 u26 26) u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1752,(R Z6690 u108 108),Z1752,Z1752⟩,(R Z2586 u52 52),Z3776⟩,⟨⟨Z919,Z5448,Z919,Z919⟩,⟨Z1928,(R Z6922 u28 28),Z1928,Z1928⟩,(R u62 (R u57 Z2966 57) 62),Z4231⟩⟩,⟨⟨⟨Z161,(R (R Z4793 u26 26) u90 90),Z161,Z161⟩,⟨Z1222,Z5736,Z1222,Z1222⟩,⟨Z2180,(R (R Z7530 u28 28) u119 119),Z2180,Z2180⟩,Z3384⟩,⟨⟨(R u71 Z367 71),(R (R Z5203 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1600 u93 93),(R (R Z6334 u80 80) u108 108),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2426 u43 43),(R Z7787 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R (R Z5351 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1789 u43 43),Z6809,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u116 Z2649 116),Z3850⟩,⟨⟨Z976,Z5492,Z976,Z976⟩,⟨Z1968,Z6962,Z1968,Z1968⟩,(R u121 Z3055 121),(R (R Z4287 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4364,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u30 30),Z5609,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),Z7056,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z268 u14 14),(R Z5062 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1372,Z5838,Z1372,Z1372⟩,⟨Z2260,(R (R Z7596 u28 28) u119 119),Z2260,Z2260⟩,Z3472⟩,⟨⟨(R u78 Z467 78),Z5251,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1659,(R Z6446 u119 119),Z1659,Z1659⟩,Z2461,Z3694⟩,⟨⟨(R u1 Z814 1),(R (R Z5380 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z6851,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2843,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4511,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z5657,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2072 120),(R Z7388 u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z315 7),(R Z5095 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6010,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2336,(R Z7678 u108 108),Z2336,Z2336⟩,Z3525⟩,⟨⟨Z559,Z5286,Z559,Z559⟩,⟨Z1723,Z6602,Z1723,Z1723⟩,(R u57 Z2509 57),Z3750⟩,⟨⟨Z877,(R (R Z5417 u26 26) u90 90),Z877,Z877⟩,⟨(R Z1895 u53 53),(R Z6891 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R u57 Z2948 57) u61 61),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,Z5701,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R Z7502 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u7 Z337 7),(R Z5172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1563,Z6114,Z1563,Z1563⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7743 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3595⟩,⟨⟨(R u78 Z684 78),(R (R Z5321 u26 26) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1757,(R Z6727 u108 108),Z1757,Z1757⟩,(R Z2611 u118 118),Z3783⟩,⟨⟨Z935,Z5456,Z935,Z935⟩,⟨Z1937,Z6927,Z1937,Z1937⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,Z4826,Z166,Z166⟩,⟨(R Z1229 u84 84),Z5746,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,Z7541,Z2187,Z2187⟩,Z3390⟩,⟨⟨(R u1 Z392 1),Z5210,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1604,Z6358,Z1604,Z1604⟩,⟨Z2431,Z7798,Z2431,Z2431⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R (R Z5356 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1796 107),(R Z6814 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u120 (R u116 Z2697 116) 120),Z3860⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5502,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1975 u118 118),Z6973,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3059 121),(R (R Z4292 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4428,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,Z5616,Z1107,Z1107⟩,⟨Z2041,Z7158,Z2041,Z2041⟩,Z3231⟩,⟨⟨(R u78 Z287 78),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1378,Z5846,Z1378,Z1378⟩,⟨Z2295,Z7605,Z2295,Z2295⟩,Z3500⟩,⟨⟨(R u78 Z484 78),Z5258,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1674 1),(R Z6494 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2477 u64 64),Z3710⟩,⟨⟨(R u65 Z840 65),(R (R Z5392 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R Z6859 u108 108),Z1848,Z1848⟩,(R Z2851 u53 53),Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z5664,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),(R (R Z7457 u80 80) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z321 71),(R Z5120 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1461 29),(R Z6042 u80 80),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2345 u125 125),Z7705,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3545⟩,⟨⟨(R u75 Z574 75),Z5297,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1734,(R Z6626 u119 119),Z1734,Z1734⟩,(R u121 (R u117 Z2544 117) 121),Z3757⟩,⟨⟨Z909,Z5436,Z909,Z909⟩,⟨(R u117 Z1903 117),Z6895,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2953 121),Z4196⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1199,Z5711,Z1199,Z1199⟩,⟨Z2149,Z7514,Z2149,Z2149⟩,Z3359⟩,⟨⟨(R u7 Z341 7),(R (R Z5193 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,Z6142,Z1572,Z1572⟩,⟨(R u126 Z2391 126),(R (R Z7763 u28 28) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615⟩,⟨⟨(R u78 Z696 78),(R (R Z5340 u26 26) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1761,Z6793,Z1761,Z1761⟩,(R Z2635 u52 52),Z3792⟩,⟨⟨Z943,Z5463,Z943,Z943⟩,⟨Z1951,(R Z6933 u80 80),Z1951,Z1951⟩,(R u57 Z3022 57),(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4847,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5766,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z7557 u108 108),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3417⟩,⟨⟨(R u65 Z418 65),Z5221,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6374,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2437,(R Z7823 u108 108),Z2437,Z2437⟩,Z3658⟩,⟨⟨(R u71 Z746 71),(R (R Z5362 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u67 67),(R Z6829 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u120 (R u116 Z2704 116) 120),Z3864⟩,⟨⟨(R u117 Z1053 117),Z5590,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z6985,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4311 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u118 118),Z5630,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2055 u56 56),Z7337,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1389,Z5958,Z1389,Z1389⟩,⟨(R Z2318 u61 61),(R Z7633 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3506⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z5266,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u65 Z1695 65),Z6522,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2488,Z3725⟩,⟨⟨(R u65 Z849 65),(R (R Z5398 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1856 116),(R Z6878 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u120 Z2924 120),(R (R Z3987 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),Z5671,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7469 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3319⟩,⟨⟨(R u71 Z326 71),(R Z5141 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6058,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u62 Z2354 62),(R (R Z7729 u108 108) u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5306,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1744,(R Z6658 u108 108),Z1744,Z1744⟩,(R Z2581 u52 52),Z3763⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5442,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z6900 u119 119),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2961 121),Z4221⟩⟩,⟨⟨⟨Z141,(R (R Z4788 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1207 u56 56),Z5726,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2159,(R Z7522 u28 28),Z2159,Z2159⟩,Z3376⟩,⟨⟨(R u71 Z361 71),(R (R Z5198 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1588,(R Z6298 u80 80),Z1588,Z1588⟩,⟨Z2404,(R Z7772 u108 108),Z2404,Z2404⟩,Z3632⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5345 u26 26) u90 90),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1765,Z6799,Z1765,Z1765⟩,(R u116 Z2642 116),Z3825⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5486,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1957,(R Z6949 u28 28),Z1957,Z1957⟩,(R Z3043 u43 43),(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z5777,Z1341,Z1341⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7584 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3443⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5239,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1643,Z6390,Z1643,Z1643⟩,Z2441,Z3670⟩,⟨⟨Z764,(R (R Z5367 u26 26) u90 90),Z764,Z764⟩,⟨Z1822,(R Z6835 u108 108),Z1822,Z1822⟩,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),Z3874⟩,⟨⟨Z1076,Z5597,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z7003,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z3115 116),Z4325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4344,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,Z5603,Z1095,Z1095⟩,⟨(R u71 Z2007 71),(R Z7027 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1368,Z5823,Z1368,Z1368⟩,⟨Z2257,(R Z7592 u28 28),Z2257,Z2257⟩,Z3469⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z5247,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1656 u80 80),Z6418,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2455,Z3690⟩,⟨⟨(R Z780 u14 14),(R (R Z5375 u26 26) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1831,(R (R Z6844 u28 28) u108 108),Z1831,Z1831⟩,(R u62 Z2790 62),Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4475,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5642,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R (R Z7358 u28 28) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5990 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2330,Z7660,Z2330,Z2330⟩,Z3517⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5275,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u65 Z1704 65),(R (R Z6554 u28 28) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2505 u80 80) u108 108),Z3737⟩,⟨⟨Z859,(R (R Z5407 u26 26) u90 90),Z859,Z859⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,(R u57 Z2945 57),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),Z5692,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3339⟩,⟨⟨Z334,(R Z5156 u84 84),Z334,Z334⟩,⟨(R u29 Z1554 29),(R Z6086 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 Z2377 126),(R (R Z7737 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3589⟩,⟨⟨(R u78 Z632 78),(R (R Z5317 u26 26) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1753,(R (R Z6698 u108 108) u119 119),Z1753,Z1753⟩,(R u116 Z2589 116),Z3778⟩,⟨⟨Z922,Z5452,Z922,Z922⟩,⟨Z1931,Z6923,Z1931,Z1931⟩,(R u62 (R u57 Z2970 57) 62),Z4232⟩⟩,⟨⟨⟨Z162,(R (R Z4794 u26 26) u90 90),Z162,Z162⟩,⟨(R u120 Z1223 120),Z5738,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2183 u108 108),Z7534,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3385⟩,⟨⟨(R u71 Z370 71),(R (R Z5206 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1601 u93 93),(R Z6338 u80 80),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2427 u43 43),Z7788,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3642⟩,⟨⟨(R u7 Z713 7),(R (R Z5352 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u43 43),Z6810,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2665 u119 119),Z3854⟩,⟨⟨Z982,Z5493,Z982,Z982⟩,⟨(R Z1971 u118 118),Z6965,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4288 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4367,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z5610,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z7088,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z269 u14 14),(R Z5067 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u75 Z1373 75),Z5841,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2261,Z7597,Z2261,Z2261⟩,Z3475⟩,⟨⟨(R u78 Z473 78),Z5252,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1663 1),Z6450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2463,Z3696⟩,⟨⟨(R u1 Z817 1),(R (R Z5381 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u52 52),(R Z6852 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R Z2848 u53 53) u56 56),Z3883⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4521,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1139 7),Z5658,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2073 120),(R (R Z7413 u28 28) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z317 7),(R Z5116 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1445 u84 84),(R Z6014 u108 108),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2339,(R (R Z7693 u28 28) u108 108),Z2339,Z2339⟩,Z3528⟩,⟨⟨Z561,Z5292,Z561,Z561⟩,⟨Z1724,Z6610,Z1724,Z1724⟩,(R Z2530 u53 53),Z3752⟩,⟨⟨Z883,Z5431,Z883,Z883⟩,⟨(R Z1897 u53 53),Z6892,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2949 121),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4777,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z5707,Z1187,Z1187⟩,⟨Z2136,Z7503,Z2136,Z2136⟩,Z3353⟩,⟨⟨(R u7 Z338 7),(R Z5173 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u29 Z1564 29),(R Z6130 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 Z2386 126),(R Z7745 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3596⟩,⟨⟨(R u78 Z686 78),(R (R Z5322 u26 26) u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1758,(R Z6786 u80 80),Z1758,Z1758⟩,Z2613,Z3784⟩,⟨⟨Z938,Z5458,Z938,Z938⟩,⟨Z1943,(R Z6928 u108 108),Z1943,Z1943⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,Z4839,Z185,Z185⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨(R Z2188 u108 108),(R Z7542 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3412⟩,⟨⟨(R u1 Z395 1),Z5211,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1605 u93 93),(R Z6362 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2432 107),(R Z7799 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z5357 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1799 107),Z6821,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u120 (R u116 Z2698 116) 120),Z3861⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5508,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1976 u118 118),Z6976,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4295 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,Z5625,Z1108,Z1108⟩,⟨Z2052,(R Z7295 u80 80),Z2052,Z2052⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z288 78),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u75 Z1379 75),Z5852,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2299,(R Z7608 u108 108),Z2299,Z2299⟩,Z3501⟩,⟨⟨(R Z490 u90 90),Z5260,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1689 65),Z6498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2479 u64 64),Z3712⟩,⟨⟨(R u65 Z843 65),(R (R Z5395 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1850 116),Z6864,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u120 (R u116 Z2921 116) 120),(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4587,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5665,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,(R Z7458 u80 80),Z2078,Z2078⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 Z322 71),(R Z5121 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6046,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2346 u125 125),(R Z7708 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3546⟩,⟨⟨(R u75 Z575 75),Z5301,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1735,Z6634,Z1735,Z1735⟩,(R u121 (R u117 Z2550 117) 121),Z3759⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5437,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),Z6896,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2955 121),Z4207⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4784 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,Z5712,Z1203,Z1203⟩,⟨Z2151,Z7515,Z2151,Z2151⟩,Z3372⟩,⟨⟨(R u7 Z342 7),(R (R Z5195 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1584,(R Z6154 u108 108),Z1584,Z1584⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R (R Z7765 u28 28) u108 108) u119 119),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3616⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5341 u26 26) u90 90),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1762,Z6795,Z1762,Z1762⟩,(R Z2636 u52 52),Z3821⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5471,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1952,(R Z6939 u80 80),Z1952,Z1952⟩,(R u57 Z3029 57),(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4848,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u121 Z1276 121),Z5768,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z7568 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3434⟩,⟨⟨(R u65 Z421 65),Z5235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6378,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z7837 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3661⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5363 u26 26) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1818,Z6831,Z1818,Z1818⟩,(R u120 (R u116 Z2709 116) 120),Z3866⟩,⟨⟨(R u117 Z1056 117),Z5591,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),(R Z6992 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4312 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4444,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u118 118),Z5631,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2057,Z7338,Z2057,Z2057⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨Z292,(R (R (R Z5080 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨Z1426,(R Z5970 u80 80),Z1426,Z1426⟩,⟨(R Z2319 u61 61),Z7634,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3509⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5267,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1698 65),(R Z6534 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2501 u108 108),Z3727⟩,⟨⟨(R u65 Z851 65),(R (R Z5401 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R (R Z6880 u108 108) u119 119),Z1857,Z1857⟩,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z5685,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R (R Z7470 u80 80) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨(R u71 Z330 71),(R Z5142 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),(R Z6062 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2356 62),(R Z7733 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3574⟩,⟨⟨Z599,Z5312,Z599,Z599⟩,⟨Z1746,(R Z6674 u108 108),Z1746,Z1746⟩,(R Z2582 u52 52),Z3764⟩,⟨⟨(R Z915 u90 90),Z5443,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1919,(R Z6917 u80 80),Z1919,Z1919⟩,(R u121 Z2962 121),Z4224⟩⟩,⟨⟨⟨Z158,(R (R Z4789 u26 26) u90 90),Z158,Z158⟩,⟨Z1210,Z5727,Z1210,Z1210⟩,⟨Z2161,(R Z7524 u28 28),Z2161,Z2161⟩,Z3378⟩,⟨⟨(R u71 Z363 71),(R (R Z5200 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1589,(R (R Z6310 u28 28) u80 80),Z1589,Z1589⟩,⟨Z2409,Z7777,Z2409,Z2409⟩,Z3633⟩,⟨⟨(R u78 Z703 78),(R (R Z5346 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1771,Z6801,Z1771,Z1771⟩,(R u116 Z2643 116),Z3830⟩,⟨⟨(R Z969 u67 67),Z5487,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1961,Z6950,Z1961,Z1961⟩,(R u121 Z3045 121),(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5778,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2253,(R Z7588 u28 28),Z2253,Z2253⟩,Z3445⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5240,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1650,(R Z6398 u119 119),Z1650,Z1650⟩,(R u107 Z2444 107),Z3672⟩,⟨⟨Z775,(R (R Z5368 u26 26) u90 90),Z775,Z775⟩,⟨Z1823,(R Z6839 u28 28),Z1823,Z1823⟩,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z3875⟩,⟨⟨Z1077,Z5598,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z7016,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3120 u108 108),Z4327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4347,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u30 30),Z5606,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2010 71),(R (R Z7033 u108 108) u119 119),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1369,Z5830,Z1369,Z1369⟩,⟨Z2258,(R (R Z7593 u28 28) u108 108),Z2258,Z2258⟩,Z3470⟩,⟨⟨(R Z462 u14 14),Z5248,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1657 u80 80),Z6430,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2458,Z3691⟩,⟨⟨(R Z782 u14 14),(R (R Z5376 u26 26) u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1833,Z6848,Z1833,Z1833⟩,(R u62 Z2792 62),Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4485,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5646,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z7364,Z2069,Z2069⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5994,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,(R Z7663 u108 108),Z2332,Z2332⟩,Z3519⟩,⟨⟨Z546,Z5276,Z546,Z546⟩,⟨Z1712,(R (R Z6566 u28 28) u119 119),Z1712,Z1712⟩,(R (R Z2506 u80 80) u108 108),Z3739⟩,⟨⟨Z864,(R (R Z5410 u26 26) u90 90),Z864,Z864⟩,⟨Z1893,Z6889,Z1893,Z1893⟩,(R u57 Z2946 57),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4772,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1177 u119 119),Z5696,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7494,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3341⟩,⟨⟨(R u7 Z335 7),(R Z5166 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1557 29),Z6090,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 Z2380 126),(R Z7738 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨(R Z651 u93 93),(R (R Z5319 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,Z6713,Z1755,Z1755⟩,(R u116 Z2590 116),Z3780⟩,⟨⟨Z924,Z5453,Z924,Z924⟩,⟨Z1934,Z6925,Z1934,Z1934⟩,(R u62 (R u57 Z2971 57) 62),Z4248⟩⟩,⟨⟨⟨Z163,(R (R Z4797 u26 26) u90 90),Z163,Z163⟩,⟨(R u120 Z1224 120),Z5741,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2185 u108 108),(R Z7535 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3386⟩,⟨⟨(R Z386 u80 80),(R (R Z5207 u26 26) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1602 u93 93),Z6350,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2428 107),(R Z7790 u119 119),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3644⟩,⟨⟨(R u7 Z714 7),(R (R Z5353 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1791 u43 43),Z6811,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u120 (R u116 Z2693 116) 120),Z3858⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5494,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1973 u118 118),Z6968,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3057 121),(R (R Z4289 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4421,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1104,Z5612,Z1104,Z1104⟩,⟨(R u71 Z2021 71),(R Z7097 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z270,(R Z5071 u84 84),Z270,Z270⟩,⟨Z1374,Z5842,Z1374,Z1374⟩,⟨Z2262,Z7600,Z2262,Z2262⟩,Z3489⟩,⟨⟨(R u78 Z477 78),Z5256,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1666 1),(R Z6454 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2472,Z3707⟩,⟨⟨(R u1 Z823 1),(R (R Z5390 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,Z6856,Z1845,Z1845⟩,(R (R Z2849 u53 53) u56 56),Z3884⟩⟩,⟨⟨⟨Z35,Z4523,Z35,Z35⟩,⟨(R u7 Z1141 7),Z5661,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R (R Z7444 u28 28) u80 80),Z2074,Z2074⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z318 71),(R Z5117 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6026 u119 119),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z7700,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3531⟩,⟨⟨Z564,Z5293,Z564,Z564⟩,⟨Z1726,(R Z6614 u108 108),Z1726,Z1726⟩,(R u121 (R u117 Z2538 117) 121),Z3754⟩,⟨⟨(R Z888 u26 26),Z5432,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1899,Z6893,Z1899,Z1899⟩,(R u121 Z2951 121),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5709,Z1193,Z1193⟩,⟨Z2140,(R Z7512 u28 28),Z2140,Z2140⟩,Z3355⟩,⟨⟨(R u7 Z339 7),(R Z5176 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u29 Z1566 29),Z6134,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 Z2388 126),(R (R Z7747 u28 28) u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩,⟨⟨(R u78 Z687 78),(R (R Z5325 u26 26) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1759,(R Z6788 u80 80),Z1759,Z1759⟩,Z2632,Z3787⟩,⟨⟨Z940,Z5459,Z940,Z940⟩,⟨Z1945,Z6929,Z1945,Z1945⟩,(R u57 Z3019 57),(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4842,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5761,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u107 Z2226 107),Z7547,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3413⟩,⟨⟨(R u1 Z396 1),Z5216,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1606,Z6366,Z1606,Z1606⟩,⟨(R u107 Z2433 107),(R Z7808 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3651⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5358 u26 26) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u107 Z1805 107),Z6822,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u116 Z2700 116),Z3862⟩,⟨⟨Z1023,Z5587,Z1023,Z1023⟩,⟨Z1977,Z6979,Z1977,Z1977⟩,Z3071,(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z5626,Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R Z7322 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z289,(R (R (R Z5076 u26 26) u84 84) u90 90),Z289,Z289⟩,⟨(R u75 Z1381 75),Z5856,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2310,(R Z7614 u108 108),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u75 Z522 75),Z5261,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u65 Z1692 65),Z6502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2480 u64 64),Z3713⟩,⟨⟨(R u65 Z845 65),(R (R Z5396 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,(R Z6865 u108 108),Z1851,Z1851⟩,(R u120 (R u116 Z2922 116) 120),Z3983⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4623,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),Z5666,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z7464 u80 80) u108 108),Z2083,Z2083⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z324 71),(R Z5131 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6050,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2348,(R Z7714 u108 108),Z2348,Z2348⟩,Z3547⟩,⟨⟨(R u75 Z580 75),Z5302,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1740,(R Z6638 u108 108),Z1740,Z1740⟩,(R u121 (R u117 Z2551 117) 121),Z3760⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5438,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1909 117),(R Z6897 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2956 121),Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4786 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),Z5715,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2154,Z7517,Z2154,Z2154⟩,Z3373⟩,⟨⟨(R u7 Z343 7),(R (R Z5196 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1585,Z6238,Z1585,Z1585⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7769,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3619⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5342 u26 26) u90 90),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1763,(R Z6796 u28 28),Z1763,Z1763⟩,(R Z2637 u52 52),Z3823⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5472,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1954,(R (R Z6945 u80 80) u119 119),Z1954,Z1954⟩,(R u57 Z3031 57),(R (R Z4273 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4853,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z7578 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3439⟩,⟨⟨(R u65 Z422 65),Z5236,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6382,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R (R Z7845 u108 108) u119 119),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3663⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5365 u26 26) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1819,Z6832,Z1819,Z1819⟩,(R u116 (R Z2716 u84 84) 116),Z3868⟩,⟨⟨(R u117 Z1062 117),Z5592,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),(R Z6995 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u118 118),Z5633,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2059 120),(R Z7339 u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1427,Z5974,Z1427,Z1427⟩,⟨(R Z2320 u61 61),(R Z7643 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3510⟩,⟨⟨(R u75 Z531 75),Z5269,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u65 Z1700 65),(R Z6538 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2502 u80 80) u108 108),Z3729⟩,⟨⟨(R u65 Z853 65),(R (R Z5402 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z6885,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2939 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),Z5686,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R (R Z7475 u80 80) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328⟩,⟨⟨(R u71 Z331 71),(R Z5150 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6070,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2360 62),(R Z7734 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3575⟩,⟨⟨(R u29 Z615 29),(R (R Z5314 u26 26) u90 90),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1749,Z6678,Z1749,Z1749⟩,(R Z2584 u52 52),Z3765⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5446,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,Z6919,Z1924,Z1924⟩,(R u121 Z2963 121),Z4227⟩⟩,⟨⟨⟨Z159,(R (R Z4791 u26 26) u90 90),Z159,Z159⟩,⟨(R u120 Z1212 120),Z5730,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2162,(R Z7526 u28 28),Z2162,Z2162⟩,Z3380⟩,⟨⟨(R u71 Z364 71),(R (R Z5201 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1597,(R Z6318 u80 80),Z1597,Z1597⟩,⟨Z2411,(R Z7778 u108 108),Z2411,Z2411⟩,Z3635⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5347 u26 26) u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1787 u43 43),(R Z6802 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u116 Z2647 116),Z3833⟩,⟨⟨Z971,Z5488,Z971,Z971⟩,⟨Z1963,Z6960,Z1963,Z1963⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4867,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),Z5782,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z7589 u28 28),Z2254,Z2254⟩,Z3446⟩,⟨⟨(R u65 Z430 65),Z5242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1653 u80 80),Z6406,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u107 Z2446 107),Z3675⟩,⟨⟨Z777,(R (R Z5371 u26 26) u90 90),Z777,Z777⟩,⟨Z1825,(R Z6840 u28 28),Z1825,Z1825⟩,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z3876⟩,⟨⟨Z1079,Z5600,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z7018 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3191 62),Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27713 ok27713)
