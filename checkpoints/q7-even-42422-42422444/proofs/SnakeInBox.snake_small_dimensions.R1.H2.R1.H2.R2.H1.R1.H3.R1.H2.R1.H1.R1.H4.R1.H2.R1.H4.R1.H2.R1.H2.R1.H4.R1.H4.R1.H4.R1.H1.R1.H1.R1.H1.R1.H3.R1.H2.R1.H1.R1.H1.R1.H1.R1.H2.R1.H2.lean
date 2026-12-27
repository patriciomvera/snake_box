import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922871206674456) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 8855464070661142249516) (lf 57727112241189) (lf 57727112241189)) (node (lf 117112149942421) (lf 1130485978969063432) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 6272568601973985820684) (lf 3277079) (lf 3277079))) (node (node (lf 42334217805837) (lf 1116978477548339228) (lf 42334217805837) (lf 42334217805837)) (node (lf 131954281685164) (lf 15033172020) (lf 131954281685164) (lf 131954281685164)) (node (lf 105784551419033653416149022) (lf 1130507970141470742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490135) (lf 6493992586751244533782) (lf 3490135) (lf 3490135))) (node (node (lf 116558702747794) (lf 1080958476085461032) (lf 116558702747794) (lf 116558702747794)) (node (lf 105565935550622) (lf 13690830906) (lf 105565935550622) (lf 105565935550622)) (node (lf 66527500738601) (lf 134702523875376) (lf 66527500738601) (lf 66527500738601)) (node (lf 9329000488) (lf 972868785957175334) (lf 9329000488) (lf 9329000488))) (node (node (lf 12819095707) (lf 7114276904) (lf 12819095707) (lf 12819095707)) (node (lf 58829979607107) (lf 9150666036628746534988) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 6051198663690790535176) (lf 2007269) (lf 2007269)) (lf 1116978477548142616))) (node (node (node (lf 1335435) (lf 123152416636952) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 12214255668) (lf 94569476931722) (lf 94569476931722)) (node (lf 14967038163) (lf 1130514566271811592) (lf 14967038163) (lf 14967038163)) (node (lf 3227943) (lf 7969786150348663422988) (lf 3227943) (lf 3227943))) (node (node (lf 647199) (lf 85769020981276) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1035927976698921014) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769360) (lf 137999044706330) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375461) (lf 7969849206241004863510) (lf 3375461) (lf 3375461))) (node (node (lf 117658348609682) (lf 100059450884136) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161584323) (lf 16107044922) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929895) (lf 138002266783818) (lf 62129856929895) (lf 62129856929895)) (node (lf 123154631229492) (lf 7969903263730184568880) (lf 123154631229492) (lf 123154631229492))) (node (node (lf 1335331) (lf 1117024657037197352) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 1035944469642133588) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 6493992579054663139336) (lf 2039929) (lf 2039929)) (lf 954857684640038936))) (node (node (node (lf 9463472261) (lf 85765799608348) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 1026926274868150324) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691792317210438565912) (lf 1130500272888872972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3506485) (lf 6125057704176870785044) (lf 3506485) (lf 3506485))) (node (node (lf 5436219409) (lf 8855392004271011168284) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 7896161326730020814902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 1103500666968145956) (lf 1876069) (lf 1876069)) (node (lf 3359091) (lf 8781397866791225835556) (lf 3359091) (lf 3359091))) (node (node (lf 85232590831888008332066826) (lf 131948912001064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 1026926274868363328) (lf 15369543875) (lf 15369543875)) (node (lf 1657386792662138960) (lf 134702925938750) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 117657073008698) (lf 118759604551760) (lf 117657073008698) (lf 117657073008698))) (node (node (lf 29140078370853) (lf 7822239236948668891180) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 8855464093750886432854) (lf 7449731147) (lf 7449731147)) (node (lf 137455329968348) (lf 7969786148149640167432) (lf 137455329968348) (lf 137455329968348)) (lf 126450682724376))) (node (node (node (lf 9739988966106397196292) (lf 7895981168451274506268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 116555346772020) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275530) (lf 1130500273425743892) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162443) (lf 7969786154746709934100) (lf 3162443) (lf 3162443))) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (node (lf 483373) (lf 126456051843126) (lf 483373) (lf 483373)) (node (lf 108203214782563847118798886) (lf 1130525563401519142) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 85771235328024) (lf 828759099599880230) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 10537312397) (lf 1117004865827602472) (lf 10537312397) (lf 10537312397)) (node (lf 1892547) (lf 136352327729216) (lf 1892547) (lf 1892547)) (node (lf 2056437) (lf 1130525566756962392) (lf 2056437) (lf 2056437)) (lf 1080990363735162982)) (node (node (lf 30239724216359) (lf 8412580083304722071596) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 126458870415456) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765)) (lf 963875879145439256)))) (node (node (node (node (lf 286727) (lf 1080980466318344216) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 11543593004) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406084) (lf 1130493675550572552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522841) (lf 7453178237092054122508) (lf 3522841) (lf 3522841))) (node (node (lf 95118293082253) (lf 7822239228152575868956) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 1080990361923141684) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 1130525562327777302) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359067) (lf 828753600967917590) (lf 3359067) (lf 3359067))) (node (node (lf 1237015) (lf 3892740136) (lf 1237015) (lf 1237015)) (node (lf 12819284126) (lf 1117009263874179130) (lf 12819284126) (lf 12819284126)) (node (lf 61030076604459) (lf 1130514568956166192) (lf 61030076604459) (lf 61030076604459)) (node (lf 94567328546860) (lf 792726998274670634) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 12953313437) (lf 1035951066443415592) (lf 12953313437) (lf 12953313437)) (node (lf 927853687049044106) (lf 9150548947436481200212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 7010429355525432049672) (lf 8121147479) (lf 8121147479)) (lf 3892641816))) (node (node (node (lf 1597603) (lf 1035953265466703896) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 117653516009524) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 134699302060040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408169) (lf 909828289194442764) (lf 3408169) (lf 3408169))) (node (node (lf 1302673) (lf 7896071240443822080028) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 7896071254737473241142) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958095064) (lf 1103473179177041956) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359079) (lf 8781650060673777647638) (lf 3359079) (lf 3359079))) (node (node (lf 48929945346069) (lf 1035927976698888232) (lf 48929945346069) (lf 48929945346069)) (node (lf 1859779) (lf 954868680159297600) (lf 1859779) (lf 1859779)) (node (lf 132507192058063) (lf 138003206307928) (lf 132507192058063) (lf 132507192058063)) (node (lf 136348770959412) (lf 8781623053369664536624) (lf 136348770959412) (lf 136348770959412))) (node (node (lf 11208532131) (lf 94561892728876) (lf 11208532131) (lf 11208532131)) (node (lf 130305886822541) (lf 1080980466318524500) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307046488) (lf 738665112659066888) (lf 206716307046488) (lf 206716307046488)) (lf 1035922479140667416))) (node (node (node (lf 10000375941) (lf 1008892084880736284) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907620) (lf 1116998268757737524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709622509781) (lf 1130514566540247052) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162431) (lf 7010501419716539875348) (lf 3162431) (lf 3162431))) (node (node (lf 1187977) (lf 8412679153700431380508) (lf 1187977) (lf 1187977)) (node (lf 12886417590) (lf 8486466144289054965814) (lf 12886417590) (lf 12886417590)) (node (lf 1603338648727339044) (lf 1130534359360454692) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375481) (lf 7010555471708161441828) (lf 3375481) (lf 3375481))) (node (node (lf 711654513434574986) (lf 963875879145439272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295867589) (lf 8412724209487914467392) (lf 14295867589) (lf 14295867589)) (node (lf 16175186156) (lf 134703328591940) (lf 16175186156) (lf 16175186156)) (node (lf 9329000506) (lf 118759604682840) (lf 9329000506) (lf 9329000506))) (node (node (lf 55528894275589) (lf 918828887084318764) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714443) (lf 131955757547606) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 909828288926007304) (lf 3252619) (lf 3252619)) (lf 426008))) (node (node (node (lf 9664798852) (lf 94568469331996) (lf 9664798852) (lf 9664798852)) (node (lf 62125695672361) (lf 117653784674356) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305037) (lf 1130514567077117972) (lf 15101305037) (lf 15101305037)) (node (lf 3457357) (lf 101165002719252) (lf 3457357) (lf 3457357))) (node (node (lf 7748434236364146507923) (lf 1080949679992946716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532509) (lf 954868679756480570) (lf 532509) (lf 532509)) (node (lf 16577847527) (lf 1103478677137915946) (lf 16577847527) (lf 16577847527)) (node (lf 9329000472) (lf 8781442903887011250214) (lf 9329000472) (lf 9329000472))) (node (node (lf 1302559) (lf 1026937269984591912) (lf 1302559) (lf 1302559)) (node (lf 126458200178882) (lf 954875278302806092) (lf 126458200178882) (lf 126458200178882)) (node (lf 2056439) (lf 134706147213416) (lf 2056439) (lf 2056439)) (lf 16107266160)) (node (node (lf 88859811084653856798556166) (lf 7822338316140471222316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 9150621013826612281444) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453)) (lf 105560230330392)))) (node (node (node (node (lf 548883) (lf 1026938369496236056) (lf 548883) (lf 548883)) (node (lf 10920940892388331929636) (lf 864791188308672564) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 9003002018649834291348) (lf 1130496974085505032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277083) (lf 6494001588452941152268) (lf 3277083) (lf 3277083))) (node (node (lf 6346382602072256233604) (lf 8412535038512355262492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691405331) (lf 868404) (lf 3691405331) (lf 3691405331)) (node (lf 123160269340830) (lf 1130493676758532122) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293535) (lf 7969759134248457289750) (lf 3293535) (lf 3293535))) (node (node (lf 84022336846697872777953286) (lf 117653515960360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 131948912263226) (lf 12953575609) (lf 12953575609)) (node (lf 1630361895557480490) (lf 1130525564072607792) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100064886702132) (lf 1071957877793341482) (lf 100064886702132) (lf 100064886702132))) (node (node (lf 15100780689) (lf 1080989262411497512) (lf 15100780689) (lf 15100780689)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 6051207670890045292552) (lf 7986667575) (lf 7986667575)) (lf 6040125464))) (node (node (node (lf 1409359877) (lf 1117019159478976536) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 131948912001076) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603545) (lf 1130484879725854732) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260715) (lf 6051207677487115059220) (lf 3260715) (lf 3260715))) (node (node (lf 1695903) (lf 864776897476165660) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 7822338321638029361206) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851))) (node (node (lf 10330573011789929414664) (lf 105557411708968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 55530505150531) (lf 8855392024062220468288) (lf 55530505150531) (lf 55530505150531)) (node (lf 16108085454) (lf 16845832296) (lf 16108085454) (lf 16108085454)) (node (lf 918834388870463542) (lf 104465953521726) (lf 918834388870463542) (lf 918834388870463542))) (node (node (lf 11476983971) (lf 963864884029063212) (lf 11476983971) (lf 11476983971)) (node (lf 1062970472097464460) (lf 1080981565830021206) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1121531563521802424) (lf 7969741112153366380552) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 3892740120))) (node (node (node (lf 13221666949) (lf 1080949679992406044) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1026932871938015284) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930391) (lf 134699570495500) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309887) (lf 6494001592850987663380) (lf 3309887) (lf 3309887))) (node (node (lf 1543675923) (lf 9150548916650155622428) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 12214550582) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099008066820260036) (lf 1130500274633703462) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473785) (lf 101166076461092) (lf 3473785) (lf 3473785))) (node (node (lf 86871821664394) (lf 1035933474257109032) (lf 86871821664394) (lf 86871821664394)) (node (lf 14295801989) (lf 1026926275271098432) (lf 14295801989) (lf 14295801989)) (node (lf 16175169712) (lf 138002266128458) (lf 16175169712) (lf 16175169712)) (node (lf 1138746) (lf 107759119499332) (lf 1138746) (lf 1138746))) (node (node (lf 125905692565637) (lf 1035922479140782124) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192781) (lf 15435874394) (lf 62128917192781) (lf 62128917192781)) (node (lf 3514795) (lf 7969903241739952013320) (lf 3514795) (lf 3514795)) (lf 963870381587218456))) (node (node (node (lf 352267) (lf 918820090991247388) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 1080981565829988404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832738461) (lf 1130534358286712852) (lf 14832738461) (lf 14832738461)) (node (lf 3342673) (lf 909808493958610964) (lf 3342673) (lf 3342673))) (node (node (lf 29138736029701) (lf 819749693805658152) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564735) (lf 1080969471201902650) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 1130507971483648042) (lf 62129454243941) (lf 62129454243941)) (node (lf 1116978478823964700) (lf 101166210482214) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 4228112407) (lf 1117009263874179112) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 117661435084876) (lf 14564237449) (lf 14564237449)) (node (lf 2056419) (lf 6124949611188743929864) (lf 2056419) (lf 2056419)) (lf 819740897712504856)) (node (node (lf 127005875298467) (lf 7896161321232462676012) (lf 127005875298467) (lf 127005875298467)) (node (lf 1744981) (lf 136354743648356) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303)) (lf 963882476215304216)))) (node (node (node (node (lf 1204357) (lf 1117010363385823256) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 100061598367796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564384979) (lf 138001058430984) (lf 14564384979) (lf 14564384979)) (node (lf 3227941) (lf 7453250294686092181516) (lf 3227941) (lf 3227941))) (node (node (lf 7527046286980775231620) (lf 100066027552796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187621) (lf 864791188308705334) (lf 3557187621) (lf 3557187621)) (node (lf 1843297) (lf 134702523695130) (lf 1843297) (lf 1843297)) (node (lf 3408225) (lf 909828289865531414) (lf 3408225) (lf 3408225))) (node (node (lf 100615985488019) (lf 126450682724392) (lf 100615985488019) (lf 100615985488019)) (node (lf 1597507) (lf 1080990361923141690) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 1130534360165761072) (lf 15906676941) (lf 15906676941)) (node (lf 117653515960327) (lf 101166881570864) (lf 117653515960327) (lf 117653515960327))) (node (node (lf 123155906789520) (lf 1080990361923141672) (lf 123155906789520) (lf 123155906789520)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781975) (lf 7969669054559328321544) (lf 16577781975) (lf 16577781975)) (lf 136347495235608))) (node (node (node (lf 2483134469) (lf 16643981336) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 954868679756480564) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526963769429) (lf 1130493675819008012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7969669061156398088212) (lf 3244337) (lf 3244337))) (node (node (lf 3288473613) (lf 954848888949997596) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 1103489671851704356) (lf 15369789603) (lf 15369789603)) (node (lf 3309935) (lf 828753601907441700) (lf 3309935) (lf 3309935))) (node (node (lf 50029725442067) (lf 6040272936) (lf 50029725442067) (lf 50029725442067)) (node (lf 11953940561512599404548) (lf 8486466149786613104704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856913489) (lf 1130514569895690302) (lf 62129856913489) (lf 62129856913489)) (node (lf 1080963975456096310) (lf 107764488405060) (lf 1080963975456096310) (lf 1080963975456096310))) (node (node (lf 15235113123) (lf 1080958476085526572) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 8855446079352376918102) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 6494019600652427411464) (lf 2056413) (lf 2056413)) (lf 117653515960344))) (node (node (node (lf 319495) (lf 774704901707366428) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 963886874261880884) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 1103472078591655956) (lf 16711950553) (lf 16711950553)) (node (lf 3227973) (lf 747678908983590932) (lf 3227973) (lf 3227973))) (node (node (lf 10403094675) (lf 1008892085552283676) (lf 10403094675) (lf 10403094675)) (node (lf 3959775259) (lf 8486529194683838267446) (lf 3959775259) (lf 3959775259)) (node (lf 1099008066820014244) (lf 1130514568285077542) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3219847) (lf 8191327236412815376420) (lf 3219847) (lf 3219847))) (node (node (lf 10537361557) (lf 12885426216) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 8855473088855513284672) (lf 125907840311429) (lf 125907840311429)) (node (lf 811059) (lf 16442523728) (lf 811059) (lf 811059)) (node (lf 1117004867103031372) (lf 122052770775120) (lf 1117004867103031372) (lf 1117004867103031372))) (node (node (lf 125355399856260) (lf 11543199788) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396716473473078771728) (lf 8855464099248444571744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227913) (lf 972852293282758664) (lf 3227913) (lf 3227913)) (lf 117653516009496))) (node (node (node (lf 1400971) (lf 1026906483658752028) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 737332) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034767) (lf 1130496975025029142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490133) (lf 8781650059574266019860) (lf 3490133) (lf 3490133))) (node (node (lf 117108525670547) (lf 94564040146984) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732417495893935505438) (lf 112156226453562) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 62129454243881) (lf 1130522265135022122) (lf 62129454243881) (lf 62129454243881)) (node (lf 105557411561479) (lf 1071957877524906022) (lf 105557411561479) (lf 105557411561479))) (node (node (lf 1302679) (lf 1026938369496236072) (lf 1302679) (lf 1302679)) (node (lf 50032947060803) (lf 8486511192379956658252) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 630578719991365640) (lf 1859763) (lf 1859763)) (lf 1026906483658555416)) (node (node (lf 15436529831) (lf 8265105209906579554348) (lf 15436529831) (lf 15436529831)) (node (lf 1531270608053633044) (lf 136355548954736) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195157) (lf 8191020978444014092300) (lf 3195157) (lf 3195157)) (lf 1080976068271767576))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591896) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 9150611975841031946284) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237781) (lf 1103466580228128776) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293463) (lf 6493929530858903093260) (lf 3293463) (lf 3293463))) (node (node (lf 80999653353768227677749252) (lf 10469408796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953275011216) (lf 1080989262411497524) (lf 131953275011216) (lf 131953275011216)) (node (lf 12913153249393756454942) (lf 1130514567211335702) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178841) (lf 828752501456273430) (lf 3178841) (lf 3178841))) (node (node (lf 116558232961156) (lf 1116987273641295912) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886466742) (lf 963886874261880890) (lf 12886466742) (lf 12886466742)) (node (lf 66528037642281) (lf 138001058758704) (lf 66528037642281) (lf 66528037642281)) (node (lf 131948911853579) (lf 1071947978162110502) (lf 131948911853579) (lf 131948911853579))) (node (node (lf 14966579355) (lf 131948912263208) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 6124985639985762959368) (lf 2007253) (lf 2007253)) (lf 10469212184))) (node (node (node (lf 1597579) (lf 1080987063388209176) (lf 1597579) (lf 1597579)) (node (lf 11544125578) (lf 105557411708980) (lf 11544125578) (lf 11544125578)) (node (lf 14430134423) (lf 134699301863432) (lf 14430134423) (lf 14430134423)) (node (lf 3260711) (lf 792710507210866700) (lf 3260711) (lf 3260711))) (node (node (lf 647215) (lf 1116978477548388380) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 100062672142390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321437) (lf 1130525562596212762) (lf 15101321437) (lf 15101321437)) (node (lf 3391845) (lf 82470352060438) (lf 3391845) (lf 3391845))) (node (node (lf 117659959222418) (lf 918834384642424872) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235326147) (lf 16643981370) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 16443179088) (lf 61030076833871) (lf 61030076833871)) (node (lf 125353654517812) (lf 972874282441506864) (lf 125353654517812) (lf 125353654517812))) (node (node (lf 2617548835) (lf 16107044904) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 8855473099850629562452) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264484952) (lf 828752500516749320) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 963864884028997656))) (node (node (node (lf 10000343173) (lf 864776894657396764) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 1035933474257109044) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691900403601495457816) (lf 134702523580428) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3522869) (lf 6272631656766815633428) (lf 3522869) (lf 3522869))) (node (node (lf 9731940489) (lf 9150539909450900865052) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 954863183674900534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139264549) (lf 1130525563267301412) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391859) (lf 7010528450110397169700) (lf 3391859) (lf 3391859))) (node (node (lf 85232590957989897477251082) (lf 475176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 1035933474257322048) (lf 117111747289283) (lf 117111747289283)) (node (lf 1657386792662138928) (lf 138001460822078) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 9328869434) (lf 12348883024) (lf 9328869434) (lf 9328869434))) (node (node (lf 55528357437477) (lf 819749696221659180) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 125358687682646) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 8191147077034557440008) (lf 3187075) (lf 3187075)) (lf 7113965592))) (node (node (node (lf 9740061023700435124228) (lf 8264916049926136627228) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 1080980466318344244) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 134702523645972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195211) (lf 792714905257377812) (lf 3195211) (lf 3195211))) (node (node (lf 14161207443) (lf 1035913683316555804) (lf 14161207443) (lf 14161207443)) (node (lf 483357) (lf 12214681654) (lf 483357) (lf 483357)) (node (lf 13208400238713586335782) (lf 134701315325990) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 9328558104) (lf 7969786164642314584102) (lf 9328558104) (lf 9328558104))) (node (node (lf 14832345237) (lf 13690830888) (lf 14832345237) (lf 14832345237)) (node (lf 1761487) (lf 8265096220299510841420) (lf 1761487) (lf 1761487)) (node (lf 2007267) (lf 1130534362850115672) (lf 2007267) (lf 2007267)) (lf 15436177510)) (node (node (lf 56628540153895) (lf 8855301941074556616748) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839151171) (lf 15033253984) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149)) (lf 1008911876090232856)))) (node (node (node (node (lf 155659) (lf 1117009263874179096) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 9150666019036560490540) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406036) (lf 1103473177297993736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162395) (lf 828752500785184780) (lf 3162395) (lf 3162395))) (node (node (lf 95118293049477) (lf 7896026204447548293148) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1117019159478976564) (lf 3691421747) (lf 3691421747)) (node (lf 123710025162911) (lf 134700241584150) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391835) (lf 7969741119849947774998) (lf 3391835) (lf 3391835))) (node (node (lf 30238247673875) (lf 105557411659816) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581121) (lf 14227767354) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098570) (lf 134701986218032) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94561892663303) (lf 7969786166841337839658) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 15100797085) (lf 123152416636968) (lf 15100797085) (lf 15100797085)) (node (lf 927853687049044106) (lf 117661971955796) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 7969660047360073564168) (lf 8121147447) (lf 8121147447)) (lf 105557411561496))) (node (node (node (lf 873787397950750852) (lf 1117018059967332376) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131685) (lf 123151745237044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 137997836943368) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 101164465651724) (lf 3162411) (lf 3162411))) (node (node (lf 1695889) (lf 8265006121918684200988) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 1859683) (lf 1130494776941264932) (lf 1859683) (lf 1859683)) (node (lf 3408231) (lf 6272631660065350516762) (lf 3408231) (lf 3408231))) (node (node (lf 48929945346057) (lf 100062672109608) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 8412670166292385923136) (lf 14161633475) (lf 14161633475)) (node (lf 131957436235982) (lf 134705074077790) (lf 131957436235982) (lf 131957436235982)) (node (lf 425995) (lf 909831590682116158) (lf 425995) (lf 425995))) (node (node (lf 11476967587) (lf 864785690750517292) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472097464516) (lf 14227947604) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905775325369) (lf 8781388844198808289288) (lf 136905775325369) (lf 136905775325369)) (lf 1116987273641295896))) (node (node (node (lf 11074117765) (lf 1026906483658653724) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907596) (lf 12885426228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 134699570298892) (lf 14564384981) (lf 14564384981)) (node (lf 3211583) (lf 7969732111551181389844) (lf 3211583) (lf 3211583))) (node (node (lf 11879456905) (lf 8486466129995403804700) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 8855401025763917086774) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 1103475378334548006) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408249) (lf 7969786163542802956324) (lf 3408249) (lf 3408249))) (node (node (lf 711654513434574986) (lf 105559156588584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15369609413) (lf 8486511185782886891584) (lf 15369609413) (lf 15369609413)) (node (lf 132507124990128) (lf 138002265931850) (lf 132507124990128) (lf 132507124990128)) (node (lf 131950724382778) (lf 1071975470918910040) (lf 131950724382778) (lf 131950724382778))) (node (node (lf 88253503491431971867082756) (lf 954857684640153644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1827023) (lf 1035951066443415642) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 972878683709308936) (lf 3260675) (lf 3260675)) (lf 864791188308672536))) (node (node (node (lf 1138699) (lf 819740897712701468) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 1008923970718318644) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304989) (lf 137998642053140) (lf 15101304989) (lf 15101304989)) (node (lf 3178833) (lf 7969849205141493235732) (lf 3178833) (lf 3178833))) (node (node (lf 1220629) (lf 10469851164) (lf 1220629) (lf 1220629)) (node (lf 434221) (lf 1008911876090232890) (lf 434221) (lf 434221)) (node (lf 16040911015) (lf 1130500274902138922) (lf 16040911015) (lf 16040911015)) (node (lf 85771235524636) (lf 855785095410728998) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 2080595991) (lf 1035944469373550632) (lf 2080595991) (lf 2080595991)) (node (lf 1777861) (lf 8855392030659290234956) (lf 1777861) (lf 1777861)) (node (lf 2023651) (lf 138004682096744) (lf 2023651) (lf 2023651)) (lf 16644137080)) (node (node (lf 88859811120682653817520134) (lf 7896125292435443646508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916691) (lf 126459138850916) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221)) (lf 1080969471201902616)))) (node (node (node (node (lf 548899) (lf 1035945568885194776) (lf 548899) (lf 548899)) (node (lf 10920940888539839889416) (lf 918834384642424884) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1761367) (lf 1103478674856214536) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 7526974222789667537028) (lf 8486322014807327686684) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1117024657037197364) (lf 12282388643) (lf 12282388643)) (node (lf 123160269275294) (lf 1130494776270176282) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 828759098526138390) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 6040223784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575601) (lf 737338) (lf 12953575601) (lf 12953575601)) (node (lf 16175177957) (lf 134701986414640) (lf 16175177957) (lf 16175177957)) (node (lf 9328607284) (lf 999892582744703018) (lf 9328607284) (lf 9328607284))) (node (node (lf 15101075613) (lf 1117018059967332392) (lf 15101075613) (lf 15101075613)) (node (lf 44535388921925) (lf 1008922871877861460) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 6124994647185017716744) (lf 16712130791) (lf 16712130791)) (lf 125351036780568))) (node (node (node (lf 2483101701) (lf 15435874328) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 136347495383092) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 1130485979237498892) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309867) (lf 6124994653782087483412) (lf 3309867) (lf 3309867))) (node (node (lf 113260302041226) (lf 7822338307344378200092) (lf 113260302041226) (lf 113260302041226)) (node (lf 135802102669479) (lf 7896125297933001785398) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181459523) (lf 134702523777060) (lf 7181459523) (lf 7181459523)) (node (lf 3441003) (lf 101165405372442) (lf 3441003) (lf 3441003))) (node (node (lf 1261056275853246472) (lf 112155286781992) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55531042021443) (lf 116561118134336) (lf 55531042021443) (lf 55531042021443)) (node (lf 131957436235982) (lf 134706147819630) (lf 131957436235982) (lf 131957436235982)) (node (lf 100064886997046) (lf 1071961177267748926) (lf 100064886997046) (lf 100064886997046))) (node (node (lf 12013854883) (lf 1008900880973856812) (lf 12013854883) (lf 12013854883)) (node (lf 8707854107422429315212) (lf 14362034262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1121531563521802424) (lf 8191102041038283653128) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105557411659800))) (node (node (node (lf 13221798021) (lf 10469310492) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 1035940071326974004) (lf 3288719399) (lf 3288719399)) (node (lf 16711885015) (lf 137998105378828) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 8486511180285328752694) (lf 16644571321) (lf 16644571321)) (node (lf 1099008066820260004) (lf 134702523793446) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506553) (lf 7969849213937586257956) (lf 3506553) (lf 3506553))) (node (node (lf 1286173) (lf 105560230330408) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 8855464081656258527296) (lf 15369543813) (lf 15369543813)) (node (lf 974947) (lf 1130534361910591562) (lf 974947) (lf 974947)) (node (lf 1026926277485690944) (lf 999910174930747466) (lf 1026926277485690944) (lf 1026926277485690944))) (node (node (lf 94569074278532) (lf 94565114003500) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396644407632502292496) (lf 131948912394330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3547567) (lf 972852292208951304) (lf 3547567) (lf 3547567)) (lf 1008906378532012056))) (node (node (node (lf 614411) (lf 954848888547082268) (lf 614411) (lf 614411)) (node (lf 91882494649641645491191824) (lf 1117010363385823284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008927826794610844) (lf 1130488178931875862) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375445) (lf 81370840432660) (lf 3375445) (lf 3375445))) (node (node (lf 46732801155093) (lf 94561892663336) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244535) (lf 1116998268757737530) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755045) (lf 1130511270018580522) (lf 66527500755045) (lf 66527500755045)) (node (lf 9328558120) (lf 972878685722574886) (lf 9328558120) (lf 9328558120))) (node (node (lf 6375596055) (lf 14227767336) (lf 6375596055) (lf 6375596055)) (node (lf 14497120392) (lf 1035940071327088716) (lf 14497120392) (lf 14497120392)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403)) (lf 864776894657298456)) (node (node (lf 12215181474) (lf 8265096202707324796972) (lf 12215181474) (lf 12215181474)) (node (lf 48933972254741) (lf 9150666050922397696102) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687)) (lf 1008918473160097816)))) (node (node (node (node (lf 1335429) (lf 14362001432) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1026920777309929524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967054551) (lf 1103486371437723656) (lf 14967054551) (lf 14967054551)) (node (lf 3309861) (lf 7969759128750899150860) (lf 3309861) (lf 3309861))) (node (node (lf 253969) (lf 864776894657544220) (lf 253969) (lf 253969)) (node (lf 3557072917) (lf 918834384642457654) (lf 3557072917) (lf 3557072917)) (node (lf 53332690018385) (lf 138001058578458) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440993) (lf 972878684648833046) (lf 3440993) (lf 3440993))) (node (node (lf 118209782145171) (lf 131948911951912) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 15435874362) (lf 5033730115) (lf 5033730115)) (node (lf 15906676909) (lf 134702926594110) (lf 15906676909) (lf 15906676909)) (node (lf 117653515960331) (lf 972878686393663536) (lf 117653515960331) (lf 117653515960331))) (node (node (lf 123158188507292) (lf 1117019159478976552) (lf 123158188507292) (lf 123158188507292)) (node (lf 1495239061920104516) (lf 8486529211176512684116) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781943) (lf 675614717875765256) (lf 16577781943) (lf 16577781943)) (lf 327704))) (node (node (node (lf 4630618117) (lf 774704900767809564) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 963875879145439284) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332377) (lf 1130494775330652172) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309873) (lf 675621314945531924) (lf 3309873) (lf 3309873))) (node (node (lf 5435957261) (lf 8412670146501176623132) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 8855355989767643299894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (node (lf 3342703) (lf 7010510435711887654948) (lf 3342703) (lf 3342703))) (node (node (lf 50031738724379) (lf 123151745237032) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940565911115702276) (lf 963875880487796800) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 62129856913457) (lf 138001460625470) (lf 62129856913457) (lf 62129856913457)) (node (lf 12214255627) (lf 111063023091786) (lf 12214255627) (lf 12214255627))) (node (node (lf 8338730055520019054755) (lf 1116987273641361452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 9150593984532266614870) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 828755799051681800) (lf 2007277) (lf 2007277)) (lf 6040223768))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1008922871206674484) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454570708) (lf 1130494775867523092) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260741) (lf 6494019607249497178132) (lf 3260741) (lf 3260741))) (node (node (lf 12013707411) (lf 8855446047466539712540) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 134701315129382) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 972867686445547556) (lf 3416479) (lf 3416479))) (node (node (lf 10537361549) (lf 112156226453544) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182341) (lf 126456722931776) (lf 125908377182341) (lf 125908377182341)) (node (lf 679987) (lf 16845176912) (lf 679987) (lf 679987)) (node (lf 13691347020) (lf 999917871512141912) (lf 13691347020) (lf 13691347020))) (node (node (lf 125355869642884) (lf 7822284272944942678060) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 999873891047030792) (lf 3260681) (lf 3260681)) (lf 6040272920))) (node (node (node (lf 1663115) (lf 1035913683047710748) (lf 1663115) (lf 1663115)) (node (lf 132503030833297) (lf 1026943867054456884) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690034719) (lf 1130500273559961622) (lf 53332690034719) (lf 53332690034719)) (node (lf 3539285) (lf 1071938082557460500) (lf 3539285) (lf 3539285))) (node (node (lf 117108525670533) (lf 1008900880973791272) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732417495893667069982) (lf 1035940071326974010) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66527500754985) (lf 1130525563669954602) (lf 66527500754985) (lf 66527500754985)) (node (lf 105557411561483) (lf 7969903258232626429990) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 1564831) (lf 1035945568885194792) (lf 1564831) (lf 1564831)) (node (lf 58829040083011) (lf 9150611993433217990732) (lf 58829040083011) (lf 58829040083011)) (node (lf 1728691) (lf 630578721601978376) (lf 1728691) (lf 1728691)) (lf 1035913683047514136)) (node (node (lf 126456052375714) (lf 117659287601196) (lf 126456052375714) (lf 126456052375714)) (node (lf 1531272257522401300) (lf 1103458883646619656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162391) (lf 666609717644263436) (lf 3162391) (lf 3162391)) (lf 1117004865827602456))))) (node (node (node (node (node (lf 286725) (lf 1035944469373550616) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 125355869110316) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307415701) (lf 1130488177992351752) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 7969669056758351577100) (lf 3326231) (lf 3326231))) (node (node (lf 81000833945388945089052676) (lf 819740897981153308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564863632) (lf 1117018059967332404) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12913153249393488019486) (lf 137998776270870) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277145) (lf 7969732112650693017622) (lf 3277145) (lf 3277145))) (node (node (lf 954848892909928580) (lf 11543085096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886466718) (lf 116555346772026) (lf 12886466718) (lf 12886466718)) (node (lf 13282160193960349040680) (lf 1130507971886301232) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 131950724382760) (lf 828759099868315690) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 12819095703) (lf 737320) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 8412679184486756958292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 6493920521460625080328) (lf 2023543) (lf 2023543)) (lf 94560953106456))) (node (node (node (lf 1335443) (lf 1117015860944044056) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 112155286782004) (lf 94569476931722) (lf 94569476931722)) (node (lf 16577716439) (lf 137997836746760) (lf 16577716439) (lf 16577716439)) (node (lf 3309863) (lf 855785093665898508) (lf 3309863) (lf 3309863))) (node (node (lf 81605370723245044590002182) (lf 10469457948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 12214288438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321433) (lf 137999044902938) (lf 15101321433) (lf 15101321433)) (node (lf 3457381) (lf 8191327228716233981974) (lf 3457381) (lf 3457381))) (node (node (lf 117659959279767) (lf 1008906378532012072) (lf 117659959279767) (lf 117659959279767)) (node (lf 1663171) (lf 7822338327135587500096) (lf 1663171) (lf 1663171)) (node (lf 61030076833839) (lf 16845832272) (lf 61030076833839) (lf 61030076833839)) (node (lf 9329000500) (lf 8191327243009885143088) (lf 9329000500) (lf 9329000500))) (node (node (lf 2885984291) (lf 16643981352) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 9150621005030519259220) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307161192) (lf 7010501413119470108680) (lf 206716307161192) (lf 206716307161192)) (lf 1008900880973791256))) (node (node (node (lf 11074084997) (lf 954848888546983964) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 105560230330420) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900407449987498008) (lf 138001058463756) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3359031) (lf 6493992585651732906004) (lf 3359031) (lf 3359031))) (node (node (lf 1187981) (lf 116558702215196) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 8855392018564662329398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 134701181108260) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506547) (lf 7969759141945038684196) (lf 3506547) (lf 3506547))) (node (node (lf 85232590957989897410068490) (lf 918839882200645672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 1080969471202115648) (lf 125907840311491) (lf 125907840311491)) (node (lf 1657386792259289136) (lf 1130534361105285182) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 125353654517818) (lf 130854232637520) (lf 125353654517818) (lf 125353654517818))) (node (node (lf 55528894308389) (lf 8412535047308448284716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695947) (lf 126458199326806) (lf 1695947) (lf 1695947)) (node (lf 3195139) (lf 792708308187611144) (lf 3195139) (lf 3195139)) (lf 131948911951896))) (node (node (node (lf 9740061028098481635332) (lf 8412490002516081475612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 1117009263874179124) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 138001058529300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244363) (lf 882806691967041556) (lf 3244363) (lf 3244363))) (node (node (lf 12013756563) (lf 8855473069064303984668) (lf 12013756563) (lf 12013756563)) (node (lf 532533) (lf 131953610063926) (lf 532533) (lf 532533)) (node (lf 16040911075) (lf 137999850209318) (lf 16040911075) (lf 16040911075)) (node (lf 9328607256) (lf 8191147093527231856678) (lf 9328607256) (lf 9328607256))) (node (node (lf 14832345229) (lf 963886874261880872) (lf 14832345229) (lf 14832345229)) (node (lf 1892559) (lf 8412670172889455689804) (lf 1892559) (lf 1892559)) (node (lf 2007251) (lf 138003608305758) (lf 2007251) (lf 2007251)) (lf 136348770959466)) (node (node (lf 56628540203047) (lf 9150449846254446313516) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839151123) (lf 131956428636256) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301)) (lf 1026926274868150296)))) (node (node (node (node (lf 286731) (lf 14227767320) (lf 286731) (lf 286731)) (node (lf 57727112224777) (lf 131952938975276) (lf 57727112224777) (lf 57727112224777)) (node (lf 9002984002601856041108) (lf 1130494775062216712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 112711552835717) (lf 819740900128636956) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 15435874356) (lf 3959873587) (lf 3959873587)) (node (lf 123160269340878) (lf 137998776467478) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440987) (lf 747680008495218710) (lf 3440987) (lf 3440987))) (node (node (lf 30238650343447) (lf 112155286732840) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592305) (lf 14362001466) (lf 4362592305) (lf 4362592305)) (node (lf 1630363545429098538) (lf 138000521101360) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94567328596012) (lf 855785095679164458) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 15101075615) (lf 1117015860944044072) (lf 15101075615) (lf 15101075615)) (node (lf 113263389532298) (lf 1035944469373599828) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798679) (lf 8191020976244990836744) (lf 7986798679) (lf 7986798679)) (lf 116553870016536))) (node (node (node (lf 1089541) (lf 15301640216) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 126450682773556) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 1130534357481406472) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 101164465848332) (lf 3195179) (lf 3195179))) (node (node (lf 1302667) (lf 8412580074508629049372) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 6493992588950267789338) (lf 3457383) (lf 3457383))) (node (node (lf 48929945329673) (lf 1080963973643681832) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 8486457142587358347328) (lf 15235375299) (lf 15235375299)) (node (lf 16108085478) (lf 138003608961118) (lf 16108085478) (lf 16108085478)) (node (lf 100059450884103) (lf 104465953325118) (lf 100059450884103) (lf 100059450884103))) (node (node (lf 12013838499) (lf 918828887084269612) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 9150666041026793046100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905708437720) (lf 6494001586253917896712) (lf 136905708437720) (lf 136905708437720)) (lf 11543085080))) (node (node (node (lf 13221601413) (lf 1035913683047612444) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 963882476215304244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043093) (lf 137998105182220) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244351) (lf 8191093040436098662420) (lf 3244351) (lf 3244351))) (node (node (lf 1450129) (lf 963856089278496796) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 117659958689846) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603338648727093284) (lf 1130496976098770982) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424633) (lf 792723701350400036) (lf 3424633) (lf 3424633))) (node (node (lf 86871888846986) (lf 1008911876090232872) (lf 86871888846986) (lf 86871888846986)) (node (lf 13758931077) (lf 1008911876761583680) (lf 13758931077) (lf 13758931077)) (node (lf 132507124990128) (lf 1130522267282505802) (lf 132507124990128) (lf 132507124990128)) (node (lf 136348770959418) (lf 122058139566174) (lf 136348770959418) (lf 136348770959418))) (node (node (lf 88255274378863047984037892) (lf 94564040261676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1958095) (lf 123152416637018) (lf 1958095) (lf 1958095)) (node (lf 3318163) (lf 101164197412872) (lf 3318163) (lf 3318163)) (lf 918834384642424856))) (node (node (node (lf 106507) (lf 85765799706652) (lf 106507) (lf 106507)) (node (lf 62126769446953) (lf 1026938369496236084) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804045) (lf 134700107366420) (lf 14832804045) (lf 14832804045)) (node (lf 3211601) (lf 7453367392674450538516) (lf 3211601) (lf 3211601))) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (node (lf 434205) (lf 1035933474257109050) (lf 434205) (lf 434205)) (node (lf 16577781927) (lf 134702523826218) (lf 16577781927) (lf 16577781927)) (node (lf 85771235573788) (lf 882806693175001126) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 4228112411) (lf 116555346772008) (lf 4228112411) (lf 4228112411)) (node (lf 1613961) (lf 116561923440716) (lf 1613961) (lf 1613961)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635)) (lf 774704900767711256)) (node (node (lf 88859811120685952419553286) (lf 918828888023990316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383)) (lf 12885426200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117654858416152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 954863182198259764) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 1130500272620437512) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326235) (lf 747674510937079820) (lf 3326235) (lf 3326235))) (node (node (lf 7527046280383705464964) (lf 819740901202378780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 16107044916) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926440472734) (lf 1130496975293464602) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342687) (lf 7969786155846221561878) (lf 3342687) (lf 3342687))) (node (node (lf 84023517546404981246148614) (lf 123151745187880) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526449) (lf 15033172026) (lf 12953526449) (lf 12953526449)) (node (lf 16175177933) (lf 138000521297968) (lf 16175177933) (lf 16175177933)) (node (lf 112159514787892) (lf 882806693846089776) (lf 112159514787892) (lf 112159514787892))) (node (node (lf 15101075601) (lf 15301640232) (lf 15101075601) (lf 15101075601)) (node (lf 44535388921869) (lf 8855446078252865290324) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 6493929528659879837704) (lf 16712130775) (lf 16712130775)) (lf 126450682626072))) (node (node (node (lf 4630585349) (lf 868376) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 475188) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348761) (lf 1130488178260787212) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178801) (lf 6493929535256949604372) (lf 3178801) (lf 3178801))) (node (node (lf 1187857) (lf 9150503880653881835548) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 918834385582129206) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504023779) (lf 138001058660388) (lf 15504023779) (lf 15504023779)) (node (lf 3457387) (lf 6272640672762163413028) (lf 3457387) (lf 3457387))) (node (node (lf 1269787) (lf 116553870164008) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 8265105220901695832128) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040902862) (lf 138004682702958) (lf 16040902862) (lf 16040902862)) (node (lf 100064887128118) (lf 909834889216999492) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 15235080355) (lf 1026915279751774252) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097415308) (lf 8412724221582542372950) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905573990584) (lf 747672311913824264) (lf 136905573990584) (lf 136905573990584)) (lf 112155286732824))) (node (node (node (lf 73735) (lf 774704901304713244) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 1080976068271767604) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 1130534357749841932) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 7969741118750436147220) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 85769021243420) (lf 1812127763) (lf 1812127763)) (node (lf 4228341803) (lf 1008906379203444790) (lf 4228341803) (lf 4228341803)) (node (lf 1099004218327990436) (lf 138001058676774) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539321) (lf 882795693897973796) (lf 3539321) (lf 3539321))) (node (node (lf 15944730714125) (lf 1080969471201902632) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 125357211287616) (lf 125908377247941) (lf 125908377247941)) (node (lf 974931) (lf 138003205521488) (lf 974931) (lf 974931)) (node (lf 1116998270033264704) (lf 118754235842640) (lf 1116998270033264704) (lf 1116998270033264704))) (node (node (lf 125355869642914) (lf 1080958476085575724) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396716465226540220432) (lf 868442) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3178761) (lf 74773770665992) (lf 3178761) (lf 3178761)) (lf 12214255640))) (node (node (node (lf 1155211) (lf 963856087936040988) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 14362001460) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1826911) (lf 1130493676490096662) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 8191327227616722354196) (lf 3391829) (lf 3391829))) (node (node (lf 46732801187861) (lf 864785690750451752) (lf 46732801187861) (lf 46732801187861)) (node (lf 96111964126363120197550110) (lf 12885426234) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273498665) (lf 1130514568553513002) (lf 57731273498665) (lf 57731273498665)) (node (lf 100059182333963) (lf 999900283486847014) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 6375858207) (lf 117653784674344) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 112157300310092) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 6493884492663606050824) (lf 2056371) (lf 2056371)) (lf 954848888546885656)) (node (node (lf 15436406946) (lf 8412670155297269645356) (lf 15436406946) (lf 15436406946)) (node (lf 1531272257522516036) (lf 136354877866086) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 666609716033650700) (lf 3293455) (lf 3293455)) (lf 1026932871938015256)))) (node (node (node (node (lf 1597573) (lf 737304) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1035927976698888244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16577667287) (lf 1130507969201946632) (lf 16577667287) (lf 16577667287)) (node (lf 3162407) (lf 828759097855049740) (lf 3162407) (lf 3162407))) (node (node (lf 647185) (lf 918820090991296540) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 100061598400566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1585320401457315920) (lf 1130507970409906202) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490145) (lf 101165136936982) (lf 3490145) (lf 3490145))) (node (node (lf 118209782210711) (lf 136347495333928) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 131948912394298) (lf 1614019) (lf 1614019)) (node (lf 15906480301) (lf 138001461477438) (lf 15906480301) (lf 15906480301)) (node (lf 117657073008692) (lf 101166881767472) (lf 117657073008692) (lf 117657073008692))) (node (node (lf 123158188507280) (lf 15435874344) (lf 123158188507280) (lf 123158188507280)) (node (lf 1495237412451287052) (lf 9150611997831264501844) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577650871) (lf 6125057697579801018376) (lf 16577650871) (lf 16577650871)) (lf 94561490010136))) (node (node (node (lf 4630683653) (lf 85765396955164) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 105559156588596) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426865689) (lf 1130496974353940492) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391797) (lf 6125012668180596998164) (lf 3391797) (lf 3391797))) (node (node (lf 3288473609) (lf 8486457122796149047324) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 9150503894947532996662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 134701180911652) (lf 15504007331) (lf 15504007331)) (node (lf 3457393) (lf 7969741127546529169444) (lf 3457393) (lf 3457393))) (node (node (lf 50031738740763) (lf 126450682773544) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 8855401031261475225664) (lf 13758931139) (lf 13758931139)) (node (lf 62129856716849) (lf 1130522266477199422) (lf 62129856716849) (lf 62129856716849)) (node (lf 112159514787898) (lf 972888582535184458) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 1351717) (lf 11543150636) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 123159664394326) (lf 7449747535) (lf 7449747535)) (node (lf 2007261) (lf 7969759126551875895304) (lf 2007261) (lf 2007261)) (lf 123151745187864))) (node (node (node (lf 22541666230281) (lf 7527046286976412385308) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468971) (lf 1026937269984591924) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293509) (lf 7969759133148945661972) (lf 3293509) (lf 3293509))) (node (node (lf 14161191059) (lf 1026906484061798428) (lf 14161191059) (lf 14161191059)) (node (lf 532539) (lf 1035927976967716918) (lf 532539) (lf 532539)) (node (lf 61029942616103) (lf 137999850012710) (lf 61029942616103) (lf 61029942616103)) (node (lf 3383707) (lf 1071946878650482724) (lf 3383707) (lf 3383707))) (node (node (lf 14832345243) (lf 1026932871938015272) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172895966150788) (lf 12885770304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1666396739890462770) (lf 134706147213392) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1138778) (lf 1071975465952804952) (lf 1138778) (lf 1138778))) (node (node (lf 1368103) (lf 7896071249239915102252) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 125359358771296) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 8781650052977196253192) (lf 3293449) (lf 3293449)) (lf 7114014744))) (node (node (node (lf 1155085) (lf 85769020932124) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 1035951066443415604) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690001999) (lf 134702523662358) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359063) (lf 7969687076654419230742) (lf 3359063) (lf 3359063))) (node (node (lf 85771907383428) (lf 1026915279751708712) (lf 85771907383428) (lf 85771907383428)) (node (lf 11732412989545260630046) (lf 112157300195386) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66528037642341) (lf 134701583761450) (lf 66528037642341) (lf 66528037642341)) (node (lf 105562444922920) (lf 972868784883367974) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 1826975) (lf 1117010363385823272) (lf 1826975) (lf 1826975)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 5534689829625983565832) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85769020735512)) (node (node (lf 26940786663461) (lf 8412724198492798189612) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530437) (lf 1130480481410842632) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211543) (lf 8781316788803793485836) (lf 3211543) (lf 3211543)) (lf 13690830872))))) (node (node (node (node (node (lf 548869) (lf 116555346771992) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 126455380754476) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 1103472077786349576) (lf 121510330671253) (lf 121510330671253)) (node (lf 3490073) (lf 6051225687487578062860) (lf 3490073) (lf 3490073))) (node (node (lf 81000834017446539126980612) (lf 7527091322972686172188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281685136) (lf 15301640244) (lf 131954281685136) (lf 131954281685136)) (node (lf 12913148743045081579550) (lf 1130522263792844822) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342681) (lf 738672809240461334) (lf 3342681) (lf 3342681))) (node (node (lf 116558702747780) (lf 100059182432296) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565935550622) (lf 1080980466318344250) (lf 105565935550622) (lf 105565935550622)) (node (lf 13282196226605860028456) (lf 1103489672657010736) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 1138728) (lf 7453277332776530870314) (lf 1138728) (lf 1138728))) (node (node (lf 14966841503) (lf 1026943867054456872) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 8855401042256591503444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 828743704423596040) (lf 8121147495) (lf 8121147495)) (lf 3489988632))) (node (node (node (lf 1597587) (lf 15033171992) (lf 1597587) (lf 1597587)) (node (lf 11476942986) (lf 116553870164020) (lf 11476942986) (lf 11476942986)) (node (lf 14967038103) (lf 1130525561388253192) (lf 14967038103) (lf 14967038103)) (node (lf 3326247) (lf 882806691430170636) (lf 3326247) (lf 3326247))) (node (node (lf 1187979) (lf 7822284264148849655836) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 7822284278442500816950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305049) (lf 1130534358689366042) (lf 15101305049) (lf 15101305049)) (node (lf 3506533) (lf 972859989864153110) (lf 3506533) (lf 3506533))) (node (node (lf 13745439023113) (lf 1026920777309929512) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 112163071557696) (lf 1728707) (lf 1728707)) (node (lf 13503521126143398363182) (lf 134704671424600) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 131950724382772) (lf 972874283515314224) (lf 131950724382772) (lf 131950724382772))) (node (node (lf 2886000675) (lf 819749693805723692) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 126458065109076) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161176) (lf 7969732104954111623176) (lf 206716307161176) (lf 206716307161176)) (lf 1026915279751708696))) (node (node (node (lf 13221568645) (lf 963856087935942684) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 1080969471201902644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691900407449987481624) (lf 1130507969470382092) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3522871) (lf 828752501322055700) (lf 3522871) (lf 3522871))) (node (node (lf 11879456909) (lf 963856088204754972) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603338648727339076) (lf 137999715991588) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 954868679756480552) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182403) (lf 12885639232) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192107185) (lf 1130514570298343492) (lf 132507192107185) (lf 132507192107185)) (node (lf 126453166161978) (lf 999917876880851032) (lf 126453166161978) (lf 126453166161978))) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 14362165334) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 855785093397463048) (lf 3227907) (lf 3227907)) (lf 136347495333912))) (node (node (node (lf 9740061028098951421958) (lf 8855211860285916020764) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 35737416605737) (lf 14227767348) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305045) (lf 1130507970007253012) (lf 15101305045) (lf 15101305045)) (node (lf 3391821) (lf 972878684514615316) (lf 3391821) (lf 3391821))) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 532525) (lf 136351656640566) (lf 532525) (lf 532525)) (node (lf 15504007335) (lf 1130534359494672422) (lf 15504007335) (lf 15504007335)) (node (lf 116557561364504) (lf 792724800862027814) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 990878240020267148) (lf 1008922871206674472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1892567) (lf 8486457149184428113996) (lf 1892567) (lf 1892567)) (node (lf 2007219) (lf 1130534363252768862) (lf 2007219) (lf 2007219)) (lf 16107044871)) (node (node (lf 88858040197222780681601030) (lf 105564659515436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430150867) (lf 8855473108646722584676) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685)) (lf 1035933474257109016)))) (node (node (node (node (lf 286739) (lf 1008923970718318616) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 100059450884148) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002017000365523092) (lf 1103475376321282056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 738667311682322444) (lf 3244315) (lf 3244315))) (node (node (lf 112711552966797) (lf 8264961085922410414108) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405347) (lf 131948912394292) (lf 3691405347) (lf 3691405347)) (node (lf 1008928926440472734) (lf 1130534358420930582) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277151) (lf 6494019608349008805910) (lf 3277151) (lf 3277151))) (node (node (lf 47832447000599) (lf 116553870114856) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691389105) (lf 7114276922) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545428901930) (lf 1103500667773452336) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1116987274916986924) (lf 101166479114282) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12953297041) (lf 1035953265466703912) (lf 12953297041) (lf 12953297041)) (node (lf 113263322349706) (lf 8412724220483030745172) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798647) (lf 666607518621007880) (lf 7986798647) (lf 7986798647)) (lf 117653515862040))) (node (node (node (lf 872488965) (lf 1080990361923141656) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 7114014772) (lf 3020251173) (lf 3020251173)) (node (lf 66526426882133) (lf 1103463281961631756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 1071957875780075532) (lf 3244331) (lf 3244331))) (node (node (lf 1695883) (lf 8486367050803601473564) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 1103478676735262756) (lf 7181475939) (lf 7181475939)) (node (lf 3342697) (lf 7969732114849716273178) (lf 3342697) (lf 3342697))) (node (node (lf 1261056275853262868) (lf 12214255656) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1613893) (lf 954868681233039424) (lf 1613893) (lf 1613893)) (node (lf 131957436235982) (lf 16443179112) (lf 131957436235982) (lf 131957436235982)) (node (lf 100064886734902) (lf 999903583229689918) (lf 100064886734902) (lf 100064886734902))) (node (node (lf 15235063971) (lf 954857684640104492) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 131955623329876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905708437688) (lf 828753600028393480) (lf 136905708437688) (lf 136905708437688)) (lf 100059182432280))) (node (node (node (lf 11074183301) (lf 85769020833820) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 1008918473160097844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272279) (lf 1130525561656688652) (lf 15101272279) (lf 15101272279)) (node (lf 3277119) (lf 738671709728833556) (lf 3277119) (lf 3277119))) (node (node (lf 1204243) (lf 8855401011470265925660) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 1035927976699183158) (lf 16644513974) (lf 16644513974)) (node (lf 130307497435301) (lf 1103478676869480486) (lf 130307497435301) (lf 130307497435301)) (node (lf 3449251) (lf 909828290805055524) (lf 3449251) (lf 3449251))) (node (node (lf 85772310036618) (lf 1026926274868150312) (lf 85772310036618) (lf 85772310036618)) (node (lf 15369674949) (lf 8486529200181396406336) (lf 15369674949) (lf 15369674949)) (node (lf 16175186096) (lf 1130525565817438282) (lf 16175186096) (lf 16175186096)) (node (lf 475147) (lf 130854232637544) (lf 475147) (lf 475147))) (node (node (lf 125905692565667) (lf 1008900880973905964) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 15301640282) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023)) (lf 954863182198259736))) (node (node (node (lf 221195) (lf 864776894657495068) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 1035945568885194804) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832803997) (lf 137998642249748) (lf 14832803997) (lf 14832803997)) (node (lf 3244369) (lf 882786896194338836) (lf 3244369) (lf 3244369))) (node (node (lf 46731190542357) (lf 94561490010152) (lf 46731190542357) (lf 46731190542357)) (node (lf 368669) (lf 105560230330426) (lf 368669) (lf 368669)) (node (lf 1108016365720846502) (lf 138001058709546) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 954848892238331932) (lf 909828290939273254) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 6375596059) (lf 1080980466318344232) (lf 6375596059) (lf 6375596059)) (node (lf 1777801) (lf 8855401037858544992332) (lf 1777801) (lf 1777801)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603)) (lf 85765396856856)) (node (node (lf 88859811120685952352403462) (lf 112161729380396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963886882651390098) (lf 131956697071716) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535)) (lf 954875276826345496)))) (node (node (node (node (lf 1138821) (lf 1080981565829988376) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 963870381587218484) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151126) (lf 134702523547656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178789) (lf 828755799320117260) (lf 3178789) (lf 3178789))) (node (node (lf 7527046286980976582794) (lf 8855256896282189807644) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100067571941522) (lf 16643981364) (lf 100067571941522) (lf 100067571941522)) (node (lf 122609909481630) (lf 1130500273828397082) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375457) (lf 792716004769005590) (lf 3375457) (lf 3375457))) (node (node (lf 84023517546408279781031942) (lf 125351036878888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272048) (lf 15301640250) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175177901) (lf 1103512762401538096) (lf 16175177901) (lf 16175177901)) (node (lf 116557561364532) (lf 909828291610361904) (lf 116557561364532) (lf 116557561364532))) (node (node (lf 105563720745104) (lf 126450951569448) (lf 105563720745104) (lf 105563720745104)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 828744803935240200) (lf 16712130743) (lf 16712130743)) (lf 131948911853592))) (node (node (node (lf 1409392645) (lf 16107044888) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 918839882200645684) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882073) (lf 1103472078054785036) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211569) (lf 828744804740546580) (lf 3211569) (lf 3211569))) (node (node (lf 1140957193) (lf 7896161312436369653788) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 8265060179407863906358) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 1130507971080994852) (lf 15369789635) (lf 15369789635)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 117653516009512) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953868503918561476612) (lf 8412679173491640680512) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1974385) (lf 1130511271360757822) (lf 1974385) (lf 1974385)) (node (lf 1080963973643681803) (lf 107764488208452) (lf 1080963973643681803) (lf 1080963973643681803))) (node (node (lf 12013887651) (lf 1035922479140732972) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1008923971389489238) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8781397851398063046664) (lf 2056429) (lf 2056429)) (lf 116553870114840))) (node (node (node (lf 188423) (lf 6715389547731715719196) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 13690830900) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1130485979774369812) (lf 16711885013) (lf 16711885013)) (node (lf 3195205) (lf 8191102047635353419796) (lf 3195205) (lf 3195205))) (node (node (lf 10134659219) (lf 1080949679992815644) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 123157516910646) (lf 4228341787) (lf 4228341787)) (node (lf 9003074083391570215076) (lf 1130507971215212582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3187075) (lf 90166933454884) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 1116998268757737512) (lf 1946378253) (lf 1946378253)) (node (lf 117111747289221) (lf 1035933474525855808) (lf 117111747289221) (lf 117111747289221)) (node (lf 811091) (lf 138003608223824) (lf 811091) (lf 811091)) (node (lf 112159514902604) (lf 1071975465952673872) (lf 112159514902604) (lf 112159514902604))) (node (node (lf 1026915284114751620) (lf 1116987273641410604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 101553901350691461298487312) (lf 16107044954) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211529) (lf 8191327221019652587528) (lf 3211529) (lf 3211529)) (lf 116553870163992))) (node (node (node (lf 1269899) (lf 1008892084880834588) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 126450683035700) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034775) (lf 1130494776001740822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473749) (lf 972858890352525332) (lf 3473749) (lf 3473749))) (node (node (lf 83418980732527781374738436) (lf 954857684640038952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893935570990) (lf 954875276826345530) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66528037642343) (lf 138000118448170) (lf 66528037642343) (lf 66528037642343)) (node (lf 9328607272) (lf 101166210678822) (lf 9328607272) (lf 9328607272))) (node (node (lf 1302683) (lf 1008923970718318632) (lf 1302683) (lf 1302683)) (node (lf 58829174317131) (lf 13690945612) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 828739306377019400) (lf 1859795) (lf 1859795)) (lf 963856087935844376)) (node (node (lf 126456052375714) (lf 9150539918246993887276) (lf 126456052375714) (lf 126456052375714)) (node (lf 1531272257522515988) (lf 16643981418) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326223) (lf 7969660049559096819724) (lf 3326223) (lf 3326223)) (lf 1035940071326973976)))) (node (node (node (node (lf 1204363) (lf 1035951066443415576) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1080963973643681844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564384919) (lf 1103489669972656136) (lf 14564384919) (lf 14564384919)) (node (lf 3211559) (lf 792710505600253964) (lf 3211559) (lf 3211559))) (node (node (lf 385055) (lf 954848888547131420) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 1026920777309962294) (lf 1499191) (lf 1499191)) (node (lf 193520556818520) (lf 1130514567479771162) (lf 193520556818520) (lf 193520556818520)) (node (lf 3514795) (lf 1071957876451164182) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565266) (lf 426024) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624713411) (lf 868410) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 134703329247300) (lf 1957999) (lf 1957999)) (node (lf 9328869428) (lf 1071957878195994672) (lf 9328869428) (lf 9328869428))) (node (node (lf 123158188490896) (lf 868392) (lf 123158188490896) (lf 123158188490896)) (node (lf 121509793849541) (lf 125358553464916) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117028512710705334) (lf 6272631650169745866760) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 918828887084204056))) (node (node (node (lf 4630814725) (lf 819740897712603164) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1008911876090232884) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 1103478675124649996) (lf 66526963769369) (lf 66526963769369)) (node (lf 3473717) (lf 6493947549655459119124) (lf 3473717) (lf 3473717))) (node (node (lf 5435957257) (lf 954848890023739420) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1035953273856082082) (lf 137999715794980) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3482023) (lf 747687705076613156) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 7114014760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 117660629778496) (lf 14295802051) (lf 14295802051)) (node (lf 62129454063665) (lf 1130525565012131902) (lf 62129454063665) (lf 62129454063665)) (node (lf 116557561364538) (lf 111063023288394) (lf 116557561364538) (lf 116557561364538))) (node (node (lf 55528894275619) (lf 819749694074175532) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 8486529212276024311894) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 828759097586614280) (lf 1941725) (lf 1941725)) (lf 125351036878872))) (node (node (node (lf 79790579942186610048679940) (lf 7822194192156302082076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 1035944469373550644) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 1103478675661520916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342661) (lf 828759098391920660) (lf 3342661) (lf 3342661))) (node (node (lf 10403111059) (lf 8855464061865049227292) (lf 10403111059) (lf 10403111059)) (node (lf 483381) (lf 8855473083357955145782) (lf 483381) (lf 483381)) (node (lf 13208400242012188368994) (lf 1130522264866586662) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 9328607239) (lf 828755801064947750) (lf 9328607239) (lf 9328607239))) (node (node (lf 86322065875085) (lf 1035940071326973992) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695939) (lf 9150666030031676768320) (lf 1695939) (lf 1695939)) (node (lf 2023669) (lf 138004682096720) (lf 2023669) (lf 2023669)) (node (lf 126453166194790) (lf 1071978764487688286) (lf 126453166194790) (lf 126453166194790))) (node (node (lf 30239321546787) (lf 864785692495446060) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107603027) (lf 1035951066711900256) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 1071931485487693832) (lf 3326217) (lf 3326217)) (lf 475160))) (node (node (node (lf 24740152582149) (lf 1080949679992504348) (lf 24740152582149) (lf 24740152582149)) (node (lf 105564995944592) (lf 1117015860944044084) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909938767) (lf 138001058545686) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424599) (lf 6272631657866327261206) (lf 3424599) (lf 3424599))) (node (node (lf 954848892909928580) (lf 1035922479140667432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 1117004865827602490) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129454227497) (lf 1130534359763107882) (lf 62129454227497) (lf 62129454227497)) (node (lf 126453166161960) (lf 8191327237512327004198) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 10671579287) (lf 14362001448) (lf 10671579287) (lf 10671579287)) (node (lf 58829979639883) (lf 13691076684) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 5682263782215928414216) (lf 2040053) (lf 2040053)) (lf 1080949679992307736)) (node (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530389) (lf 1130484879457419272) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 6051207673089068548108) (lf 3227927) (lf 3227927)) (lf 963886874261880856))))))
set_option maxRecDepth 524288 in
private def p26621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc113824ca1670b7c1728aeea163010c7bb50af8ce2194c2f545e98c661a4c2f450ad992242ae063823f04fd228616f88a0a15301d4063823f2091429e7fb8c96900f40f47f847c3900e1f0c53080ef10f9201e40380ed01e622fa403c80701ea1df2852c0a51fa33f440304fb987be10f47dc45d18ba219e2851c69b093d42868508b1e9fdf05ec7fb8fef2012009400c900103a51a2e36d868aa1430b7c548462fa04e18ba366c6cf0d99427e2fa80a4a13b32747eb8c80a13731fc84ccfd7193519d636d8674a12f089c67850918616424458f50958a7a2c7281bc0591fb2079c81b8c94a1270c3c64d509195c60bcc5ae508f9a720f046a2508d80ee088a845c18106113f5e0bf8fd682bf01dc0af508980ee00bc0188c4718ce057e06c815f029d3f360628fcca10f32542848c9e8923124460250858b6e0f3c83d5083877e4182840c209195541fe061903ea0fb03647f7507b8aa214c27edc1851fb541e618880c9032d41de4ec8cad85be26f261cccad187230f2808cf9519e917260d385c92022267a83ac0790446089c11481a10b9141ce1e090719f2a352a837c6c70c4141b663c8c5d182241ae0938110a0d302f405c8bfca0cf07f41018c08995b08cc1168cac8bb31b1c2ec50659f2a308282ac05904064152831d063030a0abc1845063988a414a830cf9519b1417e1de8cdca0bb015c0529025022d416e06080a4a0b302c418450578c5a18dc1384c39845630e282ac03100bd414e2ba856902f63efc1608308a0a31b642f14fd39fa609c2827c29f1fb141360608cdca097410c6ab504980960242823c6d90c59408e8118620a08b016481a5043879640c2820c5ed0dae178281fc0750082024281ec5b90082010c0b3503b8be2029281cc23b044540de0d08226a06b069c0f45033804a089a681c29f1a060c0a818c427092d340e1888d02a0573e54684400980e208b405c8008a0270e543fc4c45a02640047f18fbf188a33ba692c5ff022131168158ff520263efc8008d25188940be02f8003022118ee06083bd0c7509ce13980a4a03f407c1de8c249a4b08b42db854d1a4a14f4506502d810609bc2f186378db218da815cfbf1a0540a60218068a02705ec80950278d8e17fa812c5ff20471b1c2f85013818a404c0d48075016640861b281f4a03f095c80d8c250c77029429e82738bea09cc2e6c5cd0c7518ae2e18ca302e631ca2e1c16b02de3222004c25704de3f5431a800900ae170c63c862b1f2a086c2848c82a03b01bc0388c94a037030405e8c24a02b012c0e9501380ea403c7fa817b060a0c2418582ad057203140599009202640546778c7f1a06326c12e816b00de0edc02b8fd50182349280ccc9702d631ea80acd03202a32d27e6c07502c23f3280ac22b19dd17ee36b85faa0270c2415690150082404a7e8cfd10ba9405e15681f28c231adc308501586120ab40628069202732d468182091831404610b8942a01f06c41134bb5838a2ed2806c30f055a0c0a803c29f0616401a2e4c25300b202947ea85f1061617241818621053e079a7f2cfe50c39402e0b58110a013056c0a6500784de3e3c0f350058dae1872801c6d90c1940062db824b049e3ff603c8ffc9fff093c7fec1ab044d3fee3068ff98db217ba7fbc17b06260c127facfbf1a69053603b814c9fe702a413f4fbf82f63efa7f8c0c300d13fbe0c08fc09fdb035c08f4feb8c021adc3114fe98222017c7f3c5fb1fcb1b5c2ea45f98db217e27f1c07904453e1e03d8f869fc317343124fdf808201a2358c6db0d613f767e78d5e9fb70abc08f41db8c4a02942e685f483ab075400d81da9faf01dc7eb4fd9834e079a7ebc0df02a13f561378fd3814a18d47e8c6d70bd93f3e060826f0c6a170c2f680a507723f227e6c04901213f2e1df8fc99f2a354a7e3c1a903e51af60d481f48b9f173c35e4fc5803a00a40e94fc38b7215cc2b0834f08113f0603b81509f7f0c4418246478b060d2423684088ba7174c3234fbd836606d42be4fbb8afe115c2d64fb987ee3ede33c85a70ba31744369463d8db618f27dac5970afe0b1c2d84fb3835e00aa322c6dd0c8926d617289b49f630f7c1fb4faf821e0a927d6c5950afe114c2d646078ba2181a344c6730dba1a227d5c0cd04fd3ea62bf85ac8cfb1b7433e4fa7804a009c25f44178b2210d408784169f4b15c42b18f6e8d371b34367869a9f47160426885bf08113e861ee83f4844301e40d582209f2f0f2c7cb4f9f884e10840744f9d819601a27cdc0db01f93e6619283889f2f106c7bd4f9580f60f14192838e9f27035c07e4f9181fa00940ec4f8f8c3a1b5c31a46498dae19227c6c0ab016206627c5c6b70c013e26057802a835f06b40d7857c9f0f0f1c1c74f858b5a164c2ca83689f0703240bc81969f030f3c0594f7f81ba0fba7bec46907613dee0be848e8b67164c2d943d787720f5a7bcc17903313dde064806881ff035c07f419f88d20ed20cdc19f0152066a2dac4590b693dd62bf85b49ee70c541434f718dae19aa1c4c07b078a0e22248cc2108ba309a246c491016212327b7c4710b81143e1be850e9edb16942648f6b8d961a8e36d86a29ed30df42324f6789d607ea7b2c589086e169a0a5c0e702953d8e7b18b95085e2ee27b1c43308722e1a7b0c3e907d600aa0fdc1b103f5118623b83e108c1) (q (ReplayFast.packedGroup 6 0x43bc7e590f505f5438e69f8f9508ba34e2870d01108ba33ea856c0d518f1425e678825d1a89025e05880a9015a16e42db8091012e0074026838f075501860938060a0c300248658177209342848438ca6870f14241c3503784b643b2806d00d1a593f762ec866e9efb142410f821d001e0bbc09f4d4384b60b6c0088013028a0e0410f4d258d8e3492677c5ed014932d60028062991b16dc2a8495ba1ee0954678400982f2002239dcd570c9b3e541dc8d4e8beb407464a81a703b511fe1df8d4a88f311e4130826319ad11e6673825f1a890bee7ca8d4e85af0294139c5ed0dae1754031413b85ae2c4a004c17d001205dc0b480ad00aa31cc63b8c8900de04ec871827318f2089c0d58c7503fe0bec647826108f2076c05e80b721ca31ea23cc4dd19190bee004817718e605f464480ad016209cc63c822718ee06ac63a81ff21c604ec037816900aa14d426d847903b6097c8298c8083b7076c0f44273801205f464490e318ee04ec0bb8c7300de05a4058805504b20bec647853509b609cc0f486250d2617d40528479817e321217dc00902fa32240bb8c731f2a320c22e82d98a120b645874273840e323209dc0ad0342069c1138c78801315d42b4810904e604ec00482f1058a256c150873b08f2097c0b4805508fe068c0f386210d8e193417d495b84e604ec00482a1021215d42b482f1058a1cec23c825f00aa02f44ad8cb502fa359c037825f19de33ec16d892099df05a405880ad044e088c0148229071e3f541e08d4e996b015412f82a10e7602f44ad847900de05dc0b480ad154a32d41e190ea996b3f7486e82290445256e05885350a62136c29b895b03d911e612f8177015a11e481b86250d2617d42ee817702d2015465080bf0776029400080628e7705dc103873b1949226616d8aa48e7707fc10182a108ff2a9416d8cb108fe0c54557447f99de432465a400984e61cec87381770e76327413981090aea15a4162817d08fe04ec44c8d1d00123e5469c845d129500260bb8c9d00de425c0b480a9015a01540c4831521c202f41298d431a8a0f0c7ea8229044633c4004822b188e412465b4d4384a602c429a853109b614dc0f4895b9f1e09d209dc10902ee04ec0be895b20a632724adc13b04e604244ad820720a6350a4adc109027611fc13980b1015a16e42ba85690b6e1cec16288991efa094c12c90e119e2089c86c8029188e0e3c69d83b11a720e5422e895a9efb425c06a805520c207a431286931f2a34e422e8f7ca0c302c426d85351a8a13746a14f7d80de05a430982e902811b0e36d86c30ab9226684b806f02d2015444c81e70c4a1a4c2fa8f951a720efc05280bf1a75226605880ad0b7216dc12982591a0a33c411390d90052311c1c78d3b076234e41ca89228e770424829447fa0a634fa09dc273021215d42b482f105420b1409d817d125e081c6b2447982fa328a09dd09105422b4412f830b027605dc0b480ad00aa16dc39d889908ee11fc56b8f9508f2327c052837d0be22afc3638f7d0c4242b481b48998e7605dc0b480550b7216dc7ca8c9f077e0df455f8479014a41742f8800f0d8e18840f390ad076111e60bb80bf194104ee568816900de035422e8aa5027622640c58ad708ee11e482e80bf20e109ce08481770aea15a4649905302fa0b1466b8ce104e64184879cad121070bcc589427382fa3384841810920a6335c0bb8c9300de05a405880ad00aa43cc67385310a6e44046668227044600a4114838f19b211745a3827919a202f412a8272a20304248298cd702ee324c16d8af50212414c66b825b016243cc67385310a6e05f46709083031244046689103862a3352880c177192601bc0b480a9015a015405e8273045208b41158c3b209232aa879c17d19c204248298cd702ee324c8798ccd05b62c4c830c45d20c143ce0be8ce10212414c66b8263210605dc649806f02d202c40568055044e088c01481ab04520e3c6558cd908ba2d1c66a831519a202f4879406780aa019a87fc2031a2b081c68a50fd80aa07fc019805e85eb0b6c17a5097815a06840d39096a1f733fc8648cc8a15b05dc10181ff215a325a87cc05500c143de12d82511a0943d605883c121de359a879c2091fa9057e01780311876057c62d50f180aa00d403050ef89d614d2876c26319fd40be0b480a90a4e0bec29b830b050d3fa602a902f0d2618940f3800f000a3fa2817c0550bba180c8174fcb87863f2a811d02303d943ae05282fb0be643a635b864ea1cf081c6a150e5a1b230ca871c3bf1f2a320a870cd05054231ea813d0270c1d437e8488aee9ff300540528ff90b893ff62fa82190c671a4c3194cb199623ff467550dda1ba329a864c1ab2191437616d8cfe8cb31b1c32c50db8356092a86cc075046e088a86bc1611f25435682080a4a1a7012c11d81ab03a543462f780a49ff70b6c0528ffb027d433e18a82d29ee302941ec8f710bd9433667582db1a09432e03c900ea19301e411a8224a02f06a480b50c580aa02dc86250c7824e3192862c08300c2430e2ec85e4a1830b6c10c446387c211dc23150bf88ee2f7285cc0cd217142f60c08304a17305dc7e080251fae01dc2ba85691fee42e416250bb87be0fd258ec07104312a3e54782df163942e614380b303ea14a629485b70a91315e096812b18ad42de16f89d2a16b) (ReplayFast.packedGroup 6 0x14ac29b83d72097412c64250ff80aa136c87f81da9ab7410c647413982da01bc09c48418796015405285ed0dae19ac17880090aea15a48878841208643ec1628c8f05421cba420c0550a6a136c4208d5aa21f00241e5849309320f4a7bec2db04b605b40378f7ca21b12641ec510b879e357a186c137061a0f1c03d838f0052089c1ba9010861b0c3488583bd0782352a885c30d04c605b409b806f0012015405285f10d8e17fc88590cb20860f2c63c849701aa104c20d8113025633e2885c30d026e4034885910d026d337e004805520860f2c63b849701aa104c20d81130256337a886c079001216dc11182270356093c1e59060a21701e409b800921f70f2c81cc0cd01654036131806f02da00246669043079643ec63c430d826e0c346a990e519fe01e48078ce705e211e40b6806f00aa02942f686d70baa403468c8203207143ee24b80d50542104c82e503980f20154031802f0066315481c8cc8a01b17c4363862119fe01e48078ce705e211e4004805521f607fc0d1822703ce009414f82a1023e323a186c3cf21de0c3230ec2a11fd10de612a825f19a10c360048143210908762db907a82870f3c24b841302da01bc82180cd016601e467a8ccd19ee31e412f83b902730354150905c826f3e540a18137017e355a09bc1370286359c6a781391a7e087467d8509061a33848068c44861b050c1868d110406267a186c00922160c1210ec00900aa01e48078fe319c2089c1848305045209840d081ab053e0c2c66181ff03ce187436b863504de444a09cc1370286359c1e0806f00aa05b413180a50bde1b64306862d0272432c67d850905b6087410f800f027d04e609b81431ace0f04037816d00aa098c05285ef0db218b4670813919f6142416d81a7043d04e60a18ce1026e359c1e0806f02da015413180a502723444101830d0a763592186c263014a17b436b8635061a09d209cc0790bde1b642e285ed0dae17840a1806f00aa43641118227189e08a40d0802f04e6020c1bc81390029418e05e80bf1a763fdc6864fbfa0c633526a2c29f06111d4618f80c70769193e1ec84990339170e7fa8d4485f3152414341439f2a050a139c02f010d050e22e8d4b017e04dc6a98fcb02de01bc004805504e6050c67a825d014a17bc2f885f30db21b1c35b862d0c42193c17c85c31a723fdc62245c39a96354c2db82db0ea202cc066854d1a1214f459042f984ba002466c82f91a720c24182829f1f7d0be666c81a704ba05bc03782db04320b9c17c414380aa01e4807822719b206ac130814284e711746a580bf026e354c7e5816f00de002402a80ab04e633d412e80a50be217cc36386b70c42193c2e190e306120c1414f8fbf19b20ab46904fbf80aa3f641018d21061e34222e1c45d1aa609746a5816f0b6e0b6c17c830b0a922c8429e82871a1109ce057813708ba354c7e5816f00de002402a900f044e336401281a10356098465d80a503fe17c4363862103ce0a7c08f830921ea0a8469c41379f2a09cc6a78d57077202fc0048055079a14c429b813719f63efc04f816d0b8634fc18483051fee0a7c15c830b1a2233847c7c20304ea3e3c7ec4fbf8a6a136c1398d4f077202fc037805521de33846b28259034e210610381da826f14c429b82731aae02fc7df806f001201542db8079201e088c1138ce1045206ac0598cc304f607fc688824f04a63f4c04481371081442e1878d2ca15b02f405b8c40a06b02942f686d70cd60f52139c0090b7216dc1e6853104e601ec1c69035071d09ce1e6853104e6117469c8ff7191940d618f910b016509ce00485b90b6e09cc12d90ad2069442e88683b4a06b11740b7806f00aa352c05f83bb014a17c43638621079a14d426d90ef19b235441039034a213104c090427388ba05bc037827322164042139cd4b077609ca7dfc13d2212444469f8fbf1a5944262db910900f60f241c685b9071e0c7c88783b4a213442422e8d391f7e3482889cff71a21444603782db19f601e4807910b044e33846a781a10356097c66181ff1aae015405f83b903b6136c1e68534a21f002429880b3221b031c2a8510988ba04f403782db21c201e48078227034206ac884910b80f2089c01483c9071d442602a8d4b19b232ec1e680bf0776097c0ff91018a6a136c0ed50ad80f60f241c6838f063e0ed4830c0c5016509ce02a8cf51a9601e480780bf04e50bee1138cf684e7089c66c81ab04be050e65d80a503fe00cc139400982ee050c05f8ca105f62c4c0bd8143017e002416d8d3a801300240a180bf219633da17dc143017e3e546a5845d028602fc0be8d568287002405881431f2a43bc830414382ee0024865901d02d202c402a910102f205ec0be90e705f602942f786d90c1a18b433190ef221205040a190aca2133e5488691092216350a884cc8f22123512886cc79221703541718144a213035416d8144828705040a180d505b632026a1cc811906350c1c3510785b62c4a882c5f7014944060bb8009219640740b480b100aa05e40bd817d21c6439c87082fb05b602942f785f30db21adc306864f1f2a43d488080d5027d440616d82e905f1087616d850905de087287acc8908ba320a876cd6708ba3f22875cc8f0782320a873d0e704b609748778d44a1cf432c67890ef206d43961dc8d5ea12f40dc84b42fb8162))) (q (q (ReplayFast.packedGroup 6 0xe1c8088cf7192a333403983b900ee097c87d81370b911f6e05b80bf10811d760038009193e33d41ebd03302a104de0b8817519123f5c651405d99ea432465d4007800e02f405f8d0d1fee001c05f80b7017a04dc6868d3b10820b6c49c8007026e01743ed413b80aa3e3a09ac22d139900468798b46800f3df4008800720e6357a008c011026e1d7409a8f7d188a04ec4c24135800e34ec1eb81352196001c67b4983844a08a47e9413593061d74003813719ba04d469d49838eba001c66e8cf71a76097c03c8227044605b40d082291a851d7600380111a19001e0088007076e0ef41dc821d1f91198e16d82a1153904d6101875c800f004409b85b71efa15340038c451fea04d429e89830277080c7df413580223df40038c451fea31ac037813500120154668813b014a05bc80c90431a2104ee00480550be21b1c310813b19d601e411383091962068414f81ff03cd04ee7ca8d09026e142468a8980800f00442db8f7d0a9a04dc5ea8cdf1efa001c865909700de015409b80110b6e15345ea8d5502da02942f786d90c5a18342f686d70baa04d4588400782760024003816d02d6408c30b40079efa2f5400885b70a9a04dc7b88f7d17aa00442db854d026e337c5e980791efa11e40378055014a17b436b85d517aa3f24673820300c601bc02a80a50bde1b64331860d026e00b40038003000a00bc1c181411a8631541c88153045202625e9cf7d08f234f45ea413b97aa00442db8f7d0a9a04dc5e990cb027635562e18cf10a7a3e546aa4b1199fe43745884bd38796185c09b8f7d002216dc2a68bd51f2a11e4057806f00aa403c2e18cd71a7214f41018bd31fa61424114822319e1403e09b8f7d002216dc2a680af1a7a089c11181a10452350c66f8ce69a8701bc02a80a50be21b1c310813704063f5484181e69a7b01bc02a80a50bde1b64316860d0bda1b5c2ea80110b6e3df42a681371a792f5600885b71efa153409b8d051a32350c0088079201e334410a826302da04dc0378055044e32c40d081ff03b62f542908bd6a04740c4640500d879a14c27bec011079a08727b8ccdf0b8534f669e82db1621355669c850917a52c4609b806f00aa05145888003001e018c13482189a8743345894d3d99fe337e29e8bd698d711e46aa8ff48ebb0b6c49c4757879a357a16cc3950ead00463ae8ff70022432c1e68137027633c42e18f9505b234e230bc16d02de34fa1ebc137220d00467fb80108397408c052414384b23f62008c0111a76004409b80090aea15a40e583d702863e5482182c521d6357c82f847f85422b421ebcf9508fe355a0e5c75d02da004409b806f00aa02bc1e68479014a17b436b85e10baa185c66e8b1305b633dc42090c9044e088c0178cbf003600940d0822903fe43f40e5808301da054c07e8c6a802300441eb83b7077a0ee487f8fc887af0f5c008806f001201541e5849721fe104c23c8d3c98a71b6433143d7802204dc00483d7077a0ee40a18fc887af05b4008813700de002402a8c53092e104c0a18479014a17bc2f886d90d8e183431686630bfe0f5c66f8f95208604e46a1900d019a356e03c80b29a0701ec1c641439f2a43ec0a18cc785b61d0a629c3cb002119361dd864c802300443aec13700121d7481c45c980aa02942f686d70cd60f5423a820703fe35446988cc7072a314c18a90aa88eb015405285ed0dae1754031800503b50e1e03c8223043f09ec059413d819a0662008c13700de01541db813b1a7e05bc7ca83cd1a7211e42e180a50bde1b643068663027a00440a282e3028104f61c3838319e20e5486c8c46827704ec09bc21f20c604dc23a813d1a064214622413d827a087c7be4475827a04dc23a8d5b1ee2439c037800919ba343482582031f2a05ac6a583c10b9241d467b50e79fee3dc66ad851f043e444c7ca908e9ab704f46ad821f0b863df410e4d03843e34ec09ecd5b043e04f487785c3077a340c6228d0504ae4442681cff7043e356c09e90ef0b860ef48739110827b04dc0048d5b0926126424b8413043e16dc88785c3077a444c7fb854d1aaa410c681853d1ee205ac09e8c77040625027b8c53d077a01bc02a8f709a0701bc09a901918f60354681905ca22711e4888c1370012356c24b8413043e01bc02a8d3da086106c6408d3d01aa05ac09580a5204a044a887c1371ab643fe004849720f70d9c29a4f7d9fee34ea6b1c07b071d356e1e581369aab095c1308cd0843f04dc004821f017a02dc05f8d0d189a01d487d4d4d854214245514841989a436467b452b99fe436462a430d8c1a18b47be42f18b6e0ef483d8fc8843f3e5418682db026e002410f83b70a56410c17890ef1aa60ef46a542f199060bc42ba856919b20b143eec2a1154914ae09b830d043e0b6c1dc837f00120edc24b84750012106c3ee904b0256355210fc30d04b605b409b806f0012015405285ef0be21b64363860d0c5a17fc10f8f7d20860f2c641849701aa104c20d81130256353210fc30d04b601bc0b68055014a17c436385ff026e00241e5849708260f5c8778cdf043e04e48218c8287af00241e58497082601546ad841b01aa044c0958d62843f04dc00483cb0926126424b8413061a096c037816d00aa02942f886c70bfe17bc36c862d0bda1b5c33582db08ea337c0d3821f06fa04e46ad884121fe) (ReplayFast.packedGroup 6 0x48209bc0bb187a027e0208ff080c3018412d825919ad01863ed8cf08013348422e8d2c800f01847fb8009000e04dc030400980c2001c00490cb013e0f5c8049001027641dc7f78c388277001c03083d7188a002404f8077029a0c14184818f01660f3c15c82f118f605cc688409f80c2001c00483090572432c178862b0eae3fdc84240079f2a0bec0af82f10136027c0308007001201546498c97040604ec03c8fe3044e08a418283090342401a09dc00705e2026c04f806100121d5c64a830506120c2c14f813b0a6e403209bc13718890bc67ca8b1100c20bc4004830521960e3c23c8077029a0f5c622818f0b930f34059447980c2001c64a8251214d0e3e03082f100120c1402a838f00ee05340a8907d019e063c05983b708f2029403880730eb911e6030800906120ab414f80550be21b1c2ff8479218e044223cc06100120c24156800721350f5e7fb8060871f0184178800906120ab40038c9a85e301842ba856905e20e3c7eb83d7217a422c18782c0871f02f40308007214d0bc603082f1071e3f5c829438f80c2002418280071926094c8498c9685e30bc417dcfd720a60182178c15f000e325c64f8c9305e20ee465042f18406001c64f807300c2002402a80a520ea17c464a86c70c42413c184415f80c2001c00485750ad20c14184830f21320b02030c06102be3e5469c415f800e018484e8c9d00ee00240a880d918ce049c067802505f60f5c850807302be335c8658cf1071a14242e182f1043a05cc8428d3e843b015410e80a485e30edc877421d80aa32c20afc073000e018484e8c9d00ee00240a880d918ce049c0a6815305f60f5c8448d0520aa175c36c85e31a7640246238395010901867ca8060826f0f2410e4061a1420e3c09b90cb0eae3f5c5e9838f026e432c3ab80770012054406c82fb07ae3f5c81b805500c2320c6348cf50062049c038815f014a0edc1788d4a82bf01547e84061871e04dc865875700ee00240a880d905f60f5c7eb903700aa01cc030875b0149018685090cb0ea201542f686d70baa057c284806118b9057e2f686d70baa01540308c70826f0e3c17d8007001216e42db8479108201dc7eb815101b2057c0b8813718f6323c64183cb092e402420d854d190a0ec46198c870a7a0e5462b87f882bf0bec1c78479108201dc004815101b20f5c7eb815f0b9240aa0afc38f08f20bec4208fd70aea15a4162898302be1d6e1e090e482bf4234114807300ee00240a880d9019e05340a983d71fae015405285ed0be21b5c36385e10baa17fc644875b17aa057c63b8c5b0106049c61d805f047642025eac07300aa02942f886c70c4217b436b86350bc208a4850820304e23f5429090f303b607b41be800503460a840438c75047630ca3adc05518f631843ad8cd0930701dc004815101b2033c7eb8c6b194521060038009194e1d5c64b8c9f192601cc1e0884112b705c409b904318e5210610180bd00f2001c8508055014a17b42f886d70d8e175431a8621108231cc15081cb03ce14840d089829083080c05e8079000e21040128225045209c429e8ca09083002402a811f053e32d40f347519082323a326cd0919d6142468c45c999b2320c63482030542049c7f443d780124024856438f879a0bec10e438da1ee256c67540618062018217dc0072142002402a85c905f6327484e85c300ee0544844802701b2319c093838d00e209742848d39071e0edc1e38b111a7e05cc852438d87ae0bee2e480090b7216dc17d8bd5219619343ab807b071a0e3c3a880b297ab3e542e4847905f600243268bd4994701546478cff19ce05c41508c890c021adc3118fd9040e35aa635c0770012054406c80cf1fae428402a8073078214246668c5d18f2049c15081110c021adc2f980a5016e402461e4bd5800e42840048055194e324c64f875700e60f0403c90c921b20e1c87d8c91186a04dc0d181ff016e076c29089a28eaf001c82442fba1422f5417d90cb0eae33dc284907085f7001c5ea82fb026e02bc2e4800908f232847eb8151004a033c06c82271f2a2c4463542fb815e001c850800922160f1c6508d4b02a2142401282fa97ab02bc2e4800700120f2c09b8ca3219640dc5ea8151004a4082658c1f30be20a7c6924ca3800e0f2c09b85c908f202fc057800917aa3f5c0a88025019e03641138f9518d70edc850805518d601c405285f10d8e17fc644850919b2320c3ad8c68991301546478c710eb6339a635c3b7015e015402d875d199a31e403982a1014a40948364bd5817e0edc0578007214201546538f95210e327c86490d9044601cc6488c350452029401983952082021a5e9c171191e320c420c50918f11d6e150906a8b93001c00483cd0eb60f342e4800710822d1e2dc85b700ee01d403d8c3507620b6464f4841801240e23edc25f1999172600380090b92210464e45c9800e00241e685c90eb73284326c077207117261e690ef000e42842dc85b71f2a172403b8075193e0ec41be875a8b932c441e68f950a6214dc29a84db0fb6096c03880070012015487d81370c9a02942f686d70cd62d1c2e48cd8968f14dc58890a106fa0f52588c007001202dc05f8c4d201232823edc00700121f6c8658c95108301dc1e6903887af001c0048c9d19e201dc1eb47db8fb6001c00483cd0a6a14c47ca84db0a6e)) (q (ReplayFast.packedGroup 6 0x32ec0fe838f013e312209ac05d000e04d42488c0d0bff027c2e4449185f6172404f8007092226148699066871f08cc05c8fd48703332405c823304750bee03c8007182a032404b82fb0036010485a822485f7001c0348c14826b04d402e85750ad216dc054817903120b141c082fb012e092481f41358aea15a409a838f058a027c17d438f80c201742ff85cb071d17fe0038600826b01742ff8007026a18062e58c108bff001c2e58c148477339c664805903fa3f52111c05900f2442c111822904763f3c0fe8cc88b9301e42db8fff044511fe16d806f0c5a0c3410c822d18a911e632690cd163d01862ff85b700ba018403c8223044e06ac12780c50b910e0602e838108fe11e21c0c5b7049615d42b482c5000e30446758ccd19f631e422e82a10702270a2ffc0b10a620174646406180ba001c030852b984233d416d809f19ea34240038c210b7216dc1258c49045a352c1d889c907320db46a3413585b601741bc816d00de16dc12581350a5608b405c89cd0e16274c22e837f19c202940d38ffc826b001c248813517f917ce2f980a480c3017403090850b9517d61dc905a8b97027c23f448781a604fa23fc5b90b6e092c1d8847f05b614ac2438d0d1aae08b422e89cc8a5716dc1258c41189e11741c089cc890f0e544e48af9045a1174688447f8b6e092c6758c3d19f633dc22e839513da0e0661c8097808a3dda030c37902da01bc0038c0d184a304460a805901820ee416d81a7014a17bc36c860d0c5a0864114822d04562ff4604807500963f340628bff0122034c0a9813e80bb0184056816900ba327464f8c9300e6016412f80972092329c86490d904460f046488c35045200e41c0815f017632821c0c3951941025e649825f00b2327c0398169016202b429a8ca51942136c1dc8097219243641138c91186a06841008380812f327c65083b9016214d426d8ca51926001c602816908fe02ec04b8c3488ff097c02c8007180a17d410082d919210e0605d81da80bb018402e81790aea15a41628d1d062a0b2216cc0451f39025e0208f9c80bb15d42b4809719b218041628c830542226402e8d50812f01840be80968273142486f40978aea15a430082c5012e04e410a90d905b10bee0038c0d1802124423f42d98ae215a4277852a82730b6416d838102710b666668c7905420b6209ccaa3153a1424876409780c215d42b4809719b235440bc82c519060a8409c805d80ba080449741398542226204bc061016214c405685750ad218041628097219243641118279002205f422e80b10a6a136c03781691986172c62781390e7633846ab8d650402015c12f80bb0395025e030817d0aea15a430082c500c2001c2dc85b705f6025c008849121c204e416d84870bfd025e0588531031209e404b42fb8b7216dc2e583b10c420b6c2ff813905420bea310ccf7199a30f4870839505422ad2300c17900c117fe5518a9d06fa2a6a1c3c0070922441c60842fba2060042030c061000e17fc602406180c2001c2ff8c1c80c301bc1c3806100f2088c11490d9219205b42ff82fa8a5716dc2a485b90762172c295860102720a845eb8cdd0a723392300c60115c61484572452b99ce0a846af852b21da0e5455a42fb800e0bec61045ff80c201e42ff822685f7001c61683c1181a016417d4601959e2b741be8ab88bff032c1eb438780c20f341c385308be301e41eb82268b9716dc2dc83b121ea3214619839516ed0f5e00d806885f7001c6068c2518122ff412f8039072a02ec0afd0d5010d0186030815f12b632720afc16d02d6185c09bd0431901018680e8007026e057c82482fb00c2307468e80cb062a01fe1eb819680c315d42b482c505b6018466c87dd190501862ba8569058a018416d85f1019601fc31582db05421d4463f90910c410e06883813988ba43d41508ce080ff0b6c396872f153a2a8c1bf845d0ea214241c080d519ce359c1e581a7092e104c09c81170c0217fc35b86c70b9618c43078015043204fc016807f0452054c0488c548c57339c284909119aa188618a8aee8be3001c6068c011a9a30b217dc15f209215d42b48137058a01846788cf5199a31e467f82a107820b641e58497082604e40038c110b7216dc67b80bb187a0bec243c36d07550bee02080750196201c04942d9a1c22b420afc5750ad204dc16280070b7216dc16c90a1193a327c6028c9318e6328406582a1079a02cc03a815f168d0b6609b82fb079a14d416c8367092d0b662ba8569058a16e42db8479019602cc03a83b1090e34e48718d3b05b2311a243c2db0e5e1d0c3a4873d21ea0df41508cd888f315d42b482c5000e30346008c1d0922198a17dc5750ad20b1400385b90b6e30446788cf5199a31e406582a1079a02cc03a87350e66057e1d8837d0e6104de09b815f20920e3c17d82b985723e0a17dc5750ad20bea1ebd03d00d10e3e0038c1d184230b416d8509161e410c248415f826e001c06683cd0a6a02cc821815f071e30120afc36702bd0e3e0038491198e307217dc315057a0bc609d811e857340f47bb415f824204ee00c8f76826f018480e8007182233d46668059027633fc1e081370be61adc347815f208633ea0afc007182233d467f83c1192a11742418487103a10d41b78cf8826f029409b8cf68277001c60880cb079a14d4059801f06ce) (ReplayFast.packedGroup 6 0x15c08b411380ae044a08ac0570229044602b8110870701cc1c1408580da021231dc3d1073518de367867e8c6b1b6c33340158d8e005230cc6c70c3118c636b8cee8c5b1b5c330462b8caa190a304c6550c11189634f869c8c431a7c340461b8d3e19e230ac6bf0d69183635f86ac8c171afc33446018d7e1a922e1c6dd0b8517fe36e86a88bef194c35d45f58ca61aba2f8c6530d0d17be32986708bdb194c32f45e38d261ae22e5c6930c35172635b868e8b8f1adc34245b38db216ca2e2c6d90cad1576362855c8b871b042ae40158b8e00522d9c5c50029050e02c81428b63035402b900a8b5f05ec83c45ad894a3e5a295c57f0b6514a60278f9a813301d404c409580ea0252269c58109a50e2e03d838a844b01e4112440b8b06102a049c0750125024603a809089a3160426844d98b02136226ac58109a9135e2c084d68823160c208440d8b061032204c5830811103e2c1840e892315fc2d744878afe16c20a5c0770295052603b8148829f01dc0a7422780f2089a003c00720c9120e2c98fa888ff001c60a4479800e30421d8c00718190e3e0038bfe871b001c6024387800e30721c0c00718550de60bc811e861b0fcc3e742f182f20bc217dc6370c590be628e83aa85eb05f425281988573100c08342758d26194211dcf1704063722111ceef05423a6210cc5e10dae182a0a8cff70011004601281f2801300440048077000e05dc0a880191eee308460e807302ee05340ac815320123f5c0038c15180241a45fe8bff04aa015c0b880370432020c2f186d90bde17d46124219800e08a4116908d1821004600880091fae01dc2ba856902ee054401281f3057e0c5485c4011801201dc0bb8151003203347eb85750ad20b14003801100d23072008c07702ee054400c80cd201242847eb8011027301a4030c00718310046066831500d2004400385b90b6e30346108c0105420df41d88abe80bb07147b6400980ba432c004807f20910026004805d00c234140038c1d0192432c6788d390b7216dc04b8069196e09240218041207a011c1158c67188e086469b4061800e3074064822280130be403085750ad208ec13a82f505720afc00481391a6900262ba8569057e0044842800885eb03242b0856900d240f40cd82d308b216b213ac23b01920be416d805d219601841c6816d0b6e0c2c18b809700d209240218041207a09d417d829f05ea192c36c830d1a1231a46248c3902aa2162186c30d1a3233240d2847e85f715842b482cf06de16b211dc06100ba432c03f8007182a30842db8c2d0a9a08ea17cc05d219601840038c11019233d467585b90b6e025c03482490086010481e804718ba30f461c8cf304330ecc0aa839710b9018602e90cb0b6e033413a82f9012e018410c41398272348210cc0cd0aea15a4141827f1f3a0c5410c42f9819a16dc09a82f884eb01fc02e42239fbe033486585b704460c5404b824d04fd088e06690cb0aea15a42db8097049a0a0c7ce82198036005c0f981f5057e14a409bc179016504d60038315183102960d481d880ff0f3487740619fbe093202ec06100ba324c64b8007180a16dc04b85c91922325412481fd04562412030c05d00de018469c8cd71a0a02942e1908f00fe05f469d80c10a7a04d40038c1d012e32dc0fe825300b23f4c11585c919e1029666b8d05000e307403f817d1a76029404b8cb6814b0f3c03780a5026b05ac09b40a583fa068c06083b904a60164880407f99ae34fc22e8d05000e307404b8cb703fa17246828cb70b6e33c4124822b11f10186037805d000e05b41bc8061026a05f403f8c2119b234246a98d4b00b20ef4060853d014a17b436b86350cd60864064864e843334240038c21061609d404b81fd197501fe02e8061026a05f4111821907020bec1e085b70a9a0de40b6806f000e01fc606904d19ba032429e819d09320f6433886530bee1d9c2fa407f80ba018409a85b70a9a088c0be821907020bec03f80070aea15a4612853d070e0b1460082a115c90e1e0be904287030174030813504460e0423c413985b604e21c0c5b70a9a05f410c823b00ff032403f421986f205b40378d1919ce357c02c83b9018202942f786d90c1a18b410c80070b9230b210cc007185a03240b6806f19fe43740d38219045208b462a903f1f9a054c2438c7084470de40b6806f0616088c1e0838105f617fc03c8007181a406c6128059014a14f480f85ed04521b5c11286350356419c13a438180de05b41bc82230b6e153423c823b012e09241c08ccd1956337416d822b0a7a27521c0c23b012e0f04185816d00de027c02c8c390c76313465f81fd071d08ee0038c11184a0b6c284909484470c2c0be8007185a34646738d5f0192025c1dc80c119920e0411d8c55045208ac81f8cff0326088c249413580ba001c09a8c210b92001c2954135826a018402e800709220e1c2418c270b9303242f84483878205b42ba856908ba00441628179057201bc00385c9018a065c0ce815302c212645ff848301a61a540a086530c290e1e02e85cb070d12461bc816d00de001c2ba8569185a34646738d67019201647e5845d0022025c14f82c5199205e47c181a303fa06740a981e70932189434986130d22050424080cf221104d6030805d06f205b40378007061604d46108cd91a12353c04b80591f96)))) (q (q (ReplayFast.packedGroup 6 0x1ec03c82111e1e3cfc297875f0a123d3a108c1df0e121c5c10b80af0a5e00840f981e11e9e148439a41e183c63bda0efc7090e2e1da40ef870709f21d8a0efc7090e2e077c2c987690ed6140c38341df83be1c2438b872503be078428182df0de5078610b8491189e077e3848717042e1d2c0ef86f709f2140c3a38c690e99077e0ef81bd0dca1cbc3848229042e1b8c62680a700f601d400f801700f200840f986f70eae01a411182970e260764145851b0e92092c132821103c2078c3a384b51d3a1c4c37286df00ea007c00b810f021a1d042cc857d07ce1cfc081874301e637b41be837f1b0e02dc017815e84233a241088daf024e18a431e829c84473bbc11183130475077e37286df0e5e1c2410b8c4d014e01ec03a806b002e01e4010824d0a3a146c0f986f700d21cf43a4874503be071438941df9d9e3ae47058e831b460dec1bb81e103be043408580b7005e3fe2386c0eb05391afe35f80628e131c24388870c98f303bc6394c6b88a6121a634c59309211c26170870898bb186c1fa4c5780ea007c00b80770206059a624c37d08c1085e10b82ce8e130b7c384472585be1c9a390c45508111c7e300863e8e2f01d403c827918b91c562df824a8e230bac38946ed88ce11244e146eb895e1322371c0ad00f60c2400443878a06169210bcc4d014e01ec03a801700f200842bf806903e61bb418a83110326002437186eb0e261bcc1c381d30e121c440e187230e4a085c38b85c108e21c5438f837d1c3208cc78347178e4201e428c85130e2a1c9c1e882691e111c4603c8710870f0c4418a80790e2e0e1a375c07b0622002418a857f0dd611bc2e082eb0e2e0b7c3864717802e0084634851b03b11c46635871105b63aec6d282031d911c467618e7f05423ad2377c4ff09911bae03a801f002e01e403b810302ce16fc12582df05d61c32373c43b1f611b8e388872e8dc31b8437586e301ea1b9a375c0ef01da1c5a370c6e10dd603cc37746ed9892315c3764c4985c6312263bcc7702560a8472a4c779b1204ac7354c758b223eba639c3dd08620fda638c37d0a2131ae03a807900ee381c755822d1d5931a603a8079062a091a633c02103a531863ab824c98bb145c1254c5b849a1b5600b802103b1174e2c582a50b4e174c36a4c5785be1baa62ac02f21f2430c139471185be1c42627c2df0e51313600f80ad023d121e2ca848698930bb43894c47836207d2622c04d012906de0db81b90af931062528494987b033418a827e9877083c77b44858936121261cc0cd186b05ec05943a187421702619c0cd02fa02ca180c17b06260c0201bce2d006e39a2616c4af1ed930ae7b585a4984f0e541c98df0984b150c610c5cf0da130766fb812b1bc130660628df48ce30c44338421b8a12086a2f4c22d0bd13026069812718112c7602781028bd3020c2f48b1c982b05ac06a813e98233f741ea4c0da186020a068c0d101aa378a604c16b027e409c0894c0580a600aa600c59b0af90bee128826f05f62c725ffc181060111e60b185c0870f0924125809702ca056c342838d08f20b6c1c34a9395262ffc48e84ff15092ffe28184fd122d2a4e549891b0a022a0a5feca3505d627625eac4ad09912f4e1ee842d07ed2dde2ff86a0968f119c20441078b2e1242080c10700320402588c57f1f522c3e2b485c095f315dc2684aef8a26154256ec5710b812b467d4856b09a52b3e33a86a3098e155c1fa4ab58b021702551c08f07692a761a78a9b87ce10324f6c34f0821270e1f3840a93070d5426b495b8d32127247cc34f1f45226619c85c50cd9216636585a6832312e425b802a831706440c580b290831154254454d84f21532403c07300e212bc288446587be11923eec07520c11f6e00c81d28ecf0134049475d817e02dc05e8e1e82970f2c0bb842102960644247475b8bf617823abc58103b11d4601a80bd041e018a39dc04101250de606f8378876714741d9473381b205dc0ac81488e6302ec01d8399010d086e11581a504351cb620a81168e1700cc03146dd804e036c06e836909cb1394274857c8db712fc2be46d9819a3f340b080490486024c08386d788da1b3e2c185c08d8f01d40b346c588de1702194c329064e15f2360c07104b63fea35fcfe503d11aee15080d102863fac088422384463caa35cc3cb06d11ade017839921f2021686180848d6b177c357c5ef07b11ab60278f92855f061418782af06011aa612085c08d4b14542e0469f8a2e093234ec1871f011a5622583e70c8d198e01780b70cc51a4e1cc80848d2314dc283468f8afe1702343c31d06d11a1612285c08d033f940a1467f8bb2018a33cc04500d119c614f82c88cd312b47b6421b84a2415c10d4667869614647d284d08c4318842ae4663810617a410d432382ca1702190c323064215f2330c0b9007208cc32a465f82420b0e2ce82bc85770aec2b782c28caf0f0c817465580da40b20afc06d02bd076e02c81da839701640e5465380e24302328c0bf07a5193e03690c48c9b15fc7c2464b809e3e42139c06d04e5190e02781d28b6b15fc2da406380aa018a02fc05500bd019602a8064827f01bc09f41e780b2079a043c06d010d086e038821a828301bc0a0414580de0512041c06d01050e16039838483d701640f541ef80b207ba0f4c05903d107b602c81ec822f) (q (ReplayFast.packedGroup 6 0xe227f8c6370d193fbe2c58ae29fd701240484fe38a2a1a3a47dc1c7038a23ea7d1cfa314913f7e0e381c512053f6617788829fa7070c48f4fd19ed6168a7e7c51304753b3e2cc857c930f07044c3454d8a261522196c5131a060e241e4854d0659326e28a854898bb145c2a64c2b98560dea353cc5d0d4d216e42d8c9a91eb071c0e288f49937326c767485b85ca0bb442d4fcb81e60fda7e4d0b315213ebe1728fae9f7f0b94593485985161b0c42c4fb9866a2b3a7d7c2eb13c93e8e17389ba9f3b3e744f3c2e505d6279a7cec9bd1f370b9c5254f97803a01a27c8c0ef0f9121ce4d782ef10e51cbe065872e9f1f0714482485d85da21727c2c2ef10d53e0e2ff86c89efb0a2c2c785c29ee3166c1604f65895606f42694f2b8b2a3ea24f0c2eb13c13c260878f078cf61824097485b85d6216a767c85505ce21ba764c4591f513a0e2c38e829d873aec439471386561c4a196c029003a0cb264dc2e919353aee175885e99370bbc4d5432d865a0c7c64d4eb58096024a756c265049133ee67d8a609d570844268454b8a3e152a741c4f30b4939ae0e288429c3f0cd47d04e1987be32121d2c3a50b8104e618a81388d37127c34d85a29c17009c6b14af185be2bc2703c025044d256e345895a96270b745164aeb85be2baa579c2df15e52bd616f8af48d9b0b7c58946b38d661b341c34dc985160a726d2c34b154536260798fb89ad70b4c6594d67804e00740814d659aae229616f82ed1149355e6ab88829abf11a43474d5785c628d26aac4690951321625885871909354e30d86a6837306e40d584d29aa30d2c11d414982fe037c0a44d4f865e08ea6a6c55b07ed352e17688c09a8f0f242984d438d9616a269fc2ed11d9344617688e0916312bc377489b9136344243ec8b110f934f607a80f30f051a261e4854888cb0f7c232868907e934ee02981d8915b0bb44564d39818240d202ec50100b934de0778fb89a6b00740ec4d2d84f21542692cfb707f5348613b824e9a3b0b7451a4d198a422e9a517c8a1145d345622c84a89a23220c1748a4a86b30d64686c1d109ad34260bb81969a0b05dc0594cff84f23322455ccff05da0b944554cff90ee0ba451f4cfb85da22fa67cc6cb0b4533de52082e910f1291652282ed05ca229a522c87305d228e243ec87d05d2291267aca3105c621fa679c4330ffd227e16f82ed113d33c630a822291430bb4450489b85ca0bb416f889a91630b9417688b099df162c510486d85d20b744364ceb85ba2422673c2cb1a4d28be51782e310f9184605f86108007095400146c182da1b0232ac0b90ca933961e48d628dbf13cc36f4c618b7631820f0c4fb03c112161dd84848d7705c435d46dd879a1b72649c039192505160b781448a5f160c297472d82e61cb2349c0bb0d2531060be8c40999314542a846b781761ada329c25b0ca5193e017864e8e43119c39041b3836633221c1c3b907052a8e2388aa299c305e40904cdf830e0c1a139c0b704e5053e0a78027029a02c46b1818100113376055822500520e2a66cc3d10939335e66885d11ec933460798c728ddf07143774bd588961022314c56d1f51084e1098bd50d4618a2666c02500320762664c2a903ed331e0d481f69843151461085a899870c5465141ef834e07ba65fc8d305c62c3265dcf3f1e9e14247874cb788ce102a65ac58d0b122fd2658c1a304be079a39dc0c30e7503fe02180fe995712f4015438386360e4c1c14ca783620892652c0df1fb521966528ca710aa07144324ca78382070c43c4ca59076212c0e3883c994703340cb819d04fe0a1c644c46b1911328672f8d8705b2391a5cbc431086a10dc5cb46df8b0e12b436f85a4990b32142d246198bca18640e64c9f88da103a64ec15b0125326e0e984d6992f0ba4137413f807a04fa352c4690d4932562bb840e992708cc0434c918da216a263dc3a718f5323e2c485a683b7069c0ed4c8d84b24112644c5170b8132162e186c8990712d426947478e8e36d2640c25f0c3931ee1d485c0954714745514c4f8a261342626c03521f222ee19c85c50bad200e0878d96821704340858ff88b2f165c16384908ed307f40ff8dc08ec7080c0968e448ec336540948d848ebf04b4719474d8b8a0cda3a3c1fd1b891a5e34b84168e8b398c6c282071ca11ce610181ff1d8d1cd628d84d88d2f19f434b472f80d219fe00d81f2843315dc2bd81ba827f02ec0b7815508ba1a4c10c813e8ccb068c13081e88c2711bc204461187a619fc33745e98cb219922f3c0ab0a69050618f838a827f034c0aa8140801f3ef40f9400385b608b42f3813f0006003c2f445e78c26184431985e70ca60014041414588ba051217ec17504c60bf22f4c2510bd11c960b580d5022d1c4e196857c8e23006c07e41ef84b207ba383c171022d1c161728a308e03113c25446ff87920cb41c546e58dca1bfc3bc80f311751bfe07680f510051b963df887901de2972371c121003e02ca36fc6cb0d46131a297c3e70b3a15f21bfc55905390dee25784c686ef05ec6ad4297838a0a7431f86410c02186c264855707ed08ee25a84d084471484258850a84230d041a9802a8133013404c41df83be00840f987090e2e085c10887390e0a07843b0421183be1c2438b821704221bfc05787010a5e14847a7421183be1c2438b8217015e) (ReplayFast.packedGroup 6 0x3b36773820303fe3b32773cebf04123b9a774c25d04b2094477445e988de438a1c2c31b070a17a419c40c38082030a18fd09d063e0022763c05108112fce2c5838697db146426c4be988de103a45dc03506360e5c45d8be7816e018a584c2db1611266e4cd8ed11e3a07f477b499b9336082c1008ee093373b1c1028eb8931f11b42084619931e18644c989a109e2266a4ccc993123a071c48149918382070c542498f97ce26644c884f7131d27165f48a1b038227125f4c1c50386269a4ccc4f309fa26625f3c4fb0a02140c5f346198c322fb427c8be88c3313d427f8bf2807300e41198619192538561018e1480bf00cc02f5109841e019a883c03321f1440e0fc81f505663ef2880c02501f9044e06a8112a1ff140442850fd81b603f2367c4670d9d017e104805ea1f7097c31850f7805e43e217dc2df13a906960d2822b05f543d628d84d0a1e703240bc819ca1df06c40f94fff82f23ffa0bfc0df02fd19960218102864b0f1419283688a0b137433286270bea1412876c31f205943ae1e183bd0939439e02b8059054d439628b824893ff035c09146698b0e19a224fc477093d17467d085d1191d27de1dc83d49083119c42047a5a1ca1e9421c87a08f5727dc3d589fea1cb10fc21e89f2a1c73d8420450e18a3e3172827c0c107763f52810c4af0c02185482784c89c43014c710463b885a18ec8108fa0a1bf1a8c33a84cd05360fe216bc05505ad437605e8062a1b30d3c28d823a89c3196419c41e583ca1382151c28d054543561a78c4ea19b15e42b582c0a09f413c0de82150491325628d8c9509ad431e28990c5869e08ea860c1b7044d42f627581f49a2b11a468a43b3811e0eca1acc51d06b1260e28c898290db0b944364c938172324a853c51b214d31de06b8ce08217015c085465784c6195a3b1c12718ed0ebe0ff8762875b0ebc2df83aca173017c00281e8a16b09dc0594e9b8d461332733c5350a91372e7338dcb024e3a6a690c227049902260448d20a167046c16050ad8ada15bc07440c3818602521a3c4b7068e1342001c0b9000542ae2bc856b057d429e25c81cf09a506e60dc822696c305dc7e04ae795ce2d82840c4b91df532d665a908096c710fc5b142b5856a15f2790ced11c5a08c47874f0b85be2c0277dc51309a5179e2f3854e9c4301ec8534e1b9c363c2c71082311d95386e77d822b0466386a77dce0d045a3b120bfc17f02411a4e01d86928fb700943ed4dd19df637441018f20a14f0c7c01549cf85d6273a656c2e11959429613c824ea13b358c0044d1d85820af40c2812095eb2bd41728d1c9f7f3efc52b4147828e05e40744ae796460bcc573478985b61e2232fc65f057542262cd8ee50af91ce68448da30e723ae284dca3905be2ba284bc2c101c615f2772c2931dc9273e16f89cea113425c8444ee5852a00aa6e1c5350a9d36ce6e18ee5041e36ca6e1c205040e370a575caeb147d42660c28304a12f08240fe8daea12b373478e82031ded424e2ce83ed052a15f2848c46f1ec200ac07c840aa11f0b7c4a1508d85ca295a843d08716152cce3f680f31665422e40e84771035422677087391b7d2bce02881029493292417282dd146529265798a48a10f0b7c5334af595ea292a06dc0db01ba15f2842c17b060941f683e8ee1040e36fa1d9c4710765420e16982bca103161c5e2507d840a083c6d7507988d6170283bc501120141d62c48bc8a0e7162c5724f8788d60d24323841107d211ac25481611f0e0eb2288c21506ea1442838c2d305812ec61ef83dd176141b60878e9aa0d7166c2774a6194c22cba834c2e514cd11462ca84511f5129861728a6098a7314c33650658b263b22655c46f081512ee2cc857d097632aa831c437104d417e0e1905e9923324426449f1886610e44f849c38896270a482c91f05d62412830c515076932463008c909ed73dac2d4505f8a02416a42cc58b10b1416e2d18f6b9ed61baa407c43d085e203a2aec5910516157282bc18f016504c60ff8130890317cc2e48480a05f40bc5f2429789fe0a5a7e9ca0505d62a1a7c7cf8f05d63f4a7c7cf8f137927ee17589fa9fc711c47f15055824e3a524f1c9e3148d414e1728a86a09f12bc286504d8a422a32825c1c30f0d278e17589e2a09312c42c7852118d7078c27049e187921c4c6b1439b86fa0e6a31bc637136b2784520463785ce26d2164c2c918d5118e1f084770c6e118a194c32906d1411621483cb0925410e02981d28d67161c35982229843140c1368c209fe3038c09146978d2e1272230cff108c141061e38d02a07f3ebc0268166882f0f8423b8416a06f0cbc85d503586fa088a819c35309a940c60de832f09b140be2908be0a05b0f1c1c5502b8da2183427046e781e61b9a3d5c43b0f55409e25a84d4a04b144c64150238a261362810c60b0ced3ebe0b380c5012930062c084b518013e8e7d78fa2a03f2e6421f880ca03b162c2c38ae0a03326c41738a3aa02329e423b8a74a01f140c48f500da01a1ef421b8a6a9893312453a500d887e10cc3dc500b8a0613ec5445009814e02b40ce50078156123a363c0770d8d400605582829fff059c062819c92b70df44ad4bd587ce11bc5ea495b88ee256c2304ffd87ce2f521fec56d07fa3ea27fdc4ab0a15354628c8d508d1b14647b746378d1a18dc20b4ff5863e))) (q (q (ReplayFast.packedGroup 6 0xb4c08086af17b5230e46180bf0aca00cc2bf827b04f208a41698b0918aa020c2f285d900c608346974c558afe0b4c2c18153032e04045ed812702f231f2357c1551a1232622b2c56504f21abc5844af980a60d72357c8c30aca1abc11a8af90b021b540a3827b04f208a429b8cb118aa0e644fbc57f13ed315605f857f0b06315413985eb05a62c7462d4cb1817e16042bf858300a60d741c88c5504e617ac1698af318b72f6c2f7812707aa31f41db8136988702dc62a4b098afe0b4c62148c384f2230a4fbc2d31a3d230e2bf82d31a45041602481048d5f09e42b0456584f208fc2b0c57f1ad5087e1c989f68303160413d8517043e356c03a8c5a828f15fc13c82d31186051c05f8d22828f007c0c0821f028e230c2c08ccd196600cc13d827904520edc2b085830a6e040436c819d02a6310c24c80831a461abc2f54181918616046668cb30066051c06b8c7d003e00942af85670b0608a4058810102a630e40b082bf1a36310c0f980b70106334c2f281ff054241bc6584147803e00942af85670afe159413d827905a62f6c6b88d6f01d231f467380b3028e060415f8d1b03e62c241508cd29adf037c0bc801f043e0edc13c857f05a632644618d23017e015406785bd04f635ba6b8c8c304f215fc1698bdb1a4602fc02a80cf003e16f413d812718fa037c09b817919320edc6b7c19702a6059c11b8ced060a34363608d1a99cf145c1e6854899bf15fc6734bdb8afe0b4c6314a7f817e0f647ee90f88c93192407848c3803209ec13c8cde8c9315fc2c188c30c9210b42198a648c93230c2bf8a7f0c91230e2c0857f118619242178bdb038a2632461c5810afe160c2168433118525e6217897899bf01a460b4a7f885e29fa60bc57f05a6305a630c57f059634ba57cc029003a31824f6c9ed1da23bdc0ff8dcc93db27b410382011b4527b675c820d1b5d1dae3bd88bd01e621ea3a5c74b0ed635d41028d708ed7081c1078e108e97388c70a8d7a8e9341f484a47479a7a3e4444147458402081c6d546bb824e1aea378c7450de2363c1018e588de31bc41028d828e531d1c3a587290e921d1c3a587291b411d4e48588f5129d1d2e3a3820b041a08046d64749840a36721cfc39f21d91d0e1e884a08e4f0f7421783f68e470d3c57c87208dfb0d3c7fe46f788ce11544f646f38e861cf41be8748842f1bf4379821705be1d2a10bc2170a061bda379c2170e4e140c37946f785be1bda34fc07500f21a7a37ec76b0e121bf410b85010e460b943a9476b8e12144c2c080ad015e008c182909d1946154210bc76b015e008c10b8fad06d11bc6103820f1ca1085e3788597042e31a2378c6f12011306e118822d1c891bc605780230de2114483283688eab14747b746f18eaa064c3784507805e141c5f385f50bbd195601786548e53081c107820d1d6d1bc637882ed0e511d5639482e50ea9300e6018c1b1ade08ac6ba4c1b845a08c46d04c0f9bca13146f846fd8dee0b7437e4c039ae6367c1198db8976b14642684b9b9fa20dea55ac51b15692e4628d835b1a192e3e1268b33818e024a17bc58105ed2c262c187cf8f5e1f3c07a87708e2f0f3409b47098e2e1c224fec02100f2005c03a8c610e11261e1888cde91f702fc05e8d0a83d7068c0ff81ea91a30bb445b48c3973a07144b8482985d221d23dcc91514f6070c4d9478391f6261c4fe46c7976a25da17bc23f03a903c62158783105203c421e843f0d8e0bdc06490f30c922ccc3dc8b91222119262c08583171e259c0e28a5a85ef1e0c0968829185103c609681290afe160c4618b331736299407888d10616160c2bf8a650b022e744b881c521e6305c60382cf06220c5414f8c1b05ee056c8698c031612303a17bcc1304aa16042c1857f14ca2e744b881c5180e0754114815317f602e404182df0bc2192417b50f3812e3312468c57f05a631f48798c16918723444614b338afe064c1698d2e8f07444c3e48583101a10e441380f50f06160c0c982e5166544562de84a8a22715fc41c4669853619a2888c5bd0e031c0405948d18afe10f407980ef11011ee62c187b911a210f445b80ed14b143c60d18ba584a607a2539c0bf21e123462bf8a730afe160c5c480f511a12e6e2bf843b01e629fa5c8c55f0aca05f40bc84288e0312243804b85972210fc40248c38afe160c532880b01da230a545c439087a207a542c8c301e62202363c0eb0b7a160c3634831887210f4411482b879e1522414c829150a20c44154a858afe160c5c28b88906316042bf883114e603cc40c48318a0210f4408482b8afe160c3c78965087a25f2414c581173620a4415843d0f2613cc1b38794905720a45cd857f123a03cc3cc4829973620a427a850106ce15fc41880f3151520a65cd85810afe20a454280f3105520a65cd843d09f616041b388288d8f1b1c3704b9b8b0215fc2c19111174a2e7427d8b9a974b15fc2c184f50a020d9c5d251118b0215fc2c1896912e213cc1b3896a973716042c1836717352e162c08583170a14044b247b98b061ee43bb80f50ffd422e8458826a21f166c1624c6b8b1e31aa885cef71d3a0a8479850e382ee04f2362c5830d890cae1958d62959f2b3c67c4ee78a36134a766c0c9033136a6236835508110f3e1e78c328547078c15143a98b020c8c1d4851b18891d1e76687471b51) (ReplayFast.packedGroup 6 0x136c6fe80df1bc605b40088de700b2038c0708145003200946188c2f0afa12d41138de9034e0b6c2768653045221540ed81d71bca070c58b44ed80de0514823885521a10046528801089cf139c276857c828b149c01281f30a4e16c46fe8263028916c61e68527003e009406880b3044e37a412d8def186e3012293cde704b2381c6f4441982e605bc0ba8de11bc61afc6f743d781a20482194c20321b90ad614a80e305690c1e53f8dfa84570c3c18340d19bea03441dd88c281a337d411a832901a2379c0b4822b02ee05ec6b68de31bde01bc12f82fd08e908d605f82348653136c0688de7016237ec26e85351bf90bf61038dfa84eb16fc2a84261817a08d61788d6c81a305e406841b3877637d2068c2f101a105164fb8dee81a303446fe8de11ada06cc0a240d1a17a02a400d80691ada230c0d48de5006606c46f4807101a205a40bd8def04b637d410ec0bf07760b5a0a2c17b1bde05f46fc81771bc605140fa81f3217a136c14f8dfd0b620f0c1318603043a09d42f180bd065105160bd8def02ee378c06881b10f1237a2068c2f11ada03440d98dfd04c206a485e40d19bf635b46188c2f02fa08341078df91bca37b46f58fc705620ab4154829f056637846f78177187a378c06882350b6237a42fe860305b6400c13a814505fa37cc4f08dfc84c337941068dfa836737ec0bc8c1d1bda21541308de703663784158841f07ad098626e820704c205e46f0426184c205a40bb817d02f6378c6fc8def00de0a840f681cb0c46189c05e90e90bee0ca632b8dea836737b40848c1d00ae06cc05f8df4836705ec6f7826302fa37e41e181771bc601bc0b491050bee37ec0bd8def04c605f46fc83c3015206cc29385370a763dcc6f541b3816230c461784db03ea06cc88181b508320ca2604d0ef00e237a23d2c2350505087606a806f02d208723d0c29f03e51cbe10b80b28e5b02fc16b4717879a0da2317c0cd1bd50f5e0f98025024504de066813685e308ac6fd82f11bda025c6f2836f041637ac397831505663ea416942f187ae08ac52882f087af37ec06483d71bf205f410b83cb01650f5e6f0836f1bee10541eb4485890a37d21ebc22b07ae07d41b3897e8a0b14fc10f422b9bce37ec064822b1bfa18bc6f582d900d237940238201181e1e84282462f9bf614ec102809706da379460785048457379c6fd862f1bd608143968de9012e0db46f28c0f048e37d41158c170a7e136428989008c5f0dbc6f38dfb042e03243d2862f062a0c4c38b82ba8c5f1e9414f8df71bf6085c1e78df901923eac11483cd0e5a30e41cf81371bd237bc0bb8de1034e378c20a862e8f4b37dc6fd8217079e37e41788de1082a30247d58229079a1cb461c839f1bd237bc0bb81a7054218bc6f1472d879a032403c83771bde02cc09b825f02fa05dc6f08df90542034439686031fc21e940d181e7040237ea396c72d06de37da62dc4971bf1315629e8d38986f30dc0648d6c986f37ec05a8033041a018c2ee80cd0b9a37ac128822b04e214fc6fa4c279fca018a24ad10d092930166f690171bc90e7e06580b2813b027405083b907760ef46f98df91bfa01ec19283cf073e37aa190c32118090f5e0d48de5184e0f5a60bcde91bca37ac123822b182d309e0da81b11bd206f40658deb048e08ac1b68dfb09aa303c60bc20b11f9302618a8dec96cb02fc0314b09808e3dda53fc0c10a7e0f62528c2b11bd90ca62bd856d186230bc26d832886570f1c19549f7855a37b20edc07103b525761028dfa918705f46fc485f9f2a37ca42ac3bd1be91afe6528dec874337d426d8253000211d41de83bb1bfa0e7c6fc40018002003435f439f89b605f41e584eb1bce37ec1298205042e02cc6fa80c91ada0e841cf8df2874301cc1dc8474873f0d9c06483cb18820dcc18e902d073e30c461783a08c3b378460e861c8f5708246f247a5812e37923d0c5391be910964f38f9a883b2b6c5aa82f3162d106620e84190af9108621084251f79199665e8cb9073230da317c6530c5e1c92118c665046208ac70146659bfe08b4740464f8f4a1eaa324c7471019159608e84a58b3a10a21c2c385094a217c0798854894b03b407789ae870b1e843b680f50f3909766138e6e833b067473883971be906761cc83931be5065e1c9838483030544651414784f2065c60b85bd0b0215fc13c8517028e0b2c0c08cdf06e21cbc04b809f0ac22c244fb8c6119a6348c1da84c504020e644ae418184f215fc0a382cb05e231f40ce8c6301e21054695817d0301051e2bf827905a606742de85810b0609e428b8c6305b232cc0a38d2706e2027c58489f71a5e348c1da84c507322d943fa80f314a1051e0ce8c63028e03c42098ce10abe159c63e82bf082a05ec6958181879606020cec147033902962c080a4833b160c33241978afe09e4169864f046e01d42b281470afe160c13d82790d5e2f6c676819718fa09740cd819d0c92054c0ad817b1a4e326468d845b05b6104c604425d894a049c2de8d23017e097461984a8894b126409380330a6e0edc53f8d22832f33b403a8055026e05e41db819702a6056c6918c99060a02fc0698d0c84bb01542528d2b077609742ea910684bb34ac0b980710c62096c12e8d1b1a660f3461c46af82c20412327c2791612230c13d82790452193c0a9857f0b06)) (q (ReplayFast.packedGroup 6 0x9546f782511bd2095c6fe82531bce27dc7b34001819e026c05a82f11ada000402f800b183202741dd800d1bf2379c20d80111bda261c6f7400b839637ac1788d6d0406379c0e58deb00020bc46b6800b0f55017e04d80cd00020a7c02f8de71bea0eec6fc80a1019e378404d80b505e235b46f58203013a3fa420d8c1c80bf37d4006c3bb077a37e46fe84eb01c9002e0d481f510aa13ac6fe40018002002c1888dec8017000406883048003026c317809b016a0bc46b68055019e37846f78171000240ec83786310baa002c6f382a10009002e00582f11ada00340198fc71bc9003600580cf1bc237bc0b882f11ada015404d80b5000218c42ea8fc702223792000c00b1bde033c6f0800100e201cc0068de91be6017c6f281ab1c4237c408a80df0baa40140a28fc71bcd051615081e6822b0bc46b682030295037e04d82f11ada06cc60c405f8016033c6f08def05e235b4104805f1bce0a8437a405f9812002e6f780df1bce04540a28df1000201c46f481b100e637cc04d8e211bca002c14f80cf1bc205c405a82f11ada072c6f5805f06d63072088c2f11ada082404d80b500c5017e0888fe700bd051604d862f022a01cc6f980711bd2026c60c809b016a0bc46b681450bba177c2e685ef1bf6083c29f83d504e20e441148cdc828b0bc40eb4115819e37840b8809b016a0bc46b680550c6217540e58145022a37aa0a2c0cf1bc205c41788d6d013602d40538001186230bc0e58deb1bda0aa415981171bca00cc10482d6822f06a419040df819e37846f78171013602d41788d6d01be0bf464040df853e033c6f08def02e2026c05a82f11ada307460c80cd1bd6080c06f836b1be1037e01a81b305ae1754006900503cd033e04d80cd028a109c6fc841f1bee0bc46b68deb01be379c067866f1bea0eec24d830681bf00040688a51023d026e04d80df079610646fc40df81a2037a04dc2ad1bd201e404d822b022e379c12982f11ada098402a80d1046a40ec0398df3078a02ca156c09b0456045c6f3825305e235b4130805500e240ec11ac2f11ada08ac08b8de7040637d42ec81b31be20dac06741b3806a2d9204dcdf5036637e411581171bce094c13082f11ada080c156809b002237bc1de83b91bfa37cc03d869c813708d420d8df505e235b4050822b022e379c1dc8df301360c92156c00101a204842138235836637e208bcdf5045609940688dfb042e02cc1b281168457072c6f5421b89361ad45b241cd83fe068c0198b65039a172c2ee41eb83d607b60198c2683b73ef40fa41cb81a230c46178cc31bd9069e0238068828b00041eb41179bd614fc13083cd078a37f46f981f5035206c46f28de90416086a072c3cb186230bc0728369084207d2072c02903e9033e101825304c2000406885d920de019c0028c1d053e047a04dc20304c20e82008cde102e21872000c09b053e00446f081a71bce0a846f78ded000205ac6f1831117fd00060088de10136069c6f38ded054237bc14f80d1000208ac6f54001822e35b407280cf09b605141308203000211d20d3c1db0135052e0f98de6822f033c00f80d106ca032405940e59bea0ee442f40cf81360a7c0088de11bda033c6f382a10ce237ba067c02503ed026e0088de100ae0514067809b076e0f2c1e283cd1bf237cc6fa8dfd02e601cc11a910520ba17bc20a8df706d637c46fd8539043d026e008809b1f16176c1788d6d055e37ac0728c1d06d604560d38df081cb09848848dfa800b080c194800503cd026e0088de101a2045c04d80a102e605ac1578df91bc637ac17880e501ce35b40a58de7040604540e58c1901bd04560088de1019e104c20d8c1d0229072e1578deb028a009c0688c31185e0da426d84e503da37f4313853d0bde125208bc3091bde00446f08145019e009c00f81170222104c17883691ada136c60e836b1bda37c46fa8dfb187200d411a809d1bd6072c29f820f1bce0b5c27582ad0a9e1cda184c0111bc20514067802702e21c1c088841306d2136c1788d6d183a0dac6f88df51bf6027401a8235055e072c6f58de70a7e083c27582d70a9e1c0a0e5c2070002072a157c01f01a240e20a5c01f01a202cc0088de1004a30c4617817302d637e46f1814b01ca139c0fa41db804a1e820ebcd6d034f1d446fd40df8e5e37ea008c0111be6075c705401181a2069c6f7801102360c22008c39f1bfa0f040ed801f01a2075c05980b5034e37bc0088de701be378c0a2802706d2136c1578c5a873f075c07180e1186230bc2728534855f01bc0b78d450395076e00f81d70022379c0ed8dfa83af069c6f780111bce075c4ae8deb055e37b20ebce071bd2037c6f183cb078a0f346fc8df31bfa11742848980834f075c07180e1186230bc27281a683b7034410282071bd60e7c6b641a7804e075c0ed80df1bc601bc0a2816d0022379c02c8485213e18cc0678025044e37a40d386c105de194a242c4851bf20efc6728df2890b109c38b41d783ae076e11a8df483af37f406f8de302da00446f3805900de05140eb81db0be61724276841301be378c0b68427083e37e42428df689db037c6f1806f028a05b40088de700b2076c84f8fe109da13746fd44ed8022379c01280d1044e37a40f7829f0249076e07080df07860f046fc8df31f3e0c920ebc0d103ae16642cd812483af) (ReplayFast.packedGroup 6 0xb7c48f4a8395062bd41b282b31a1a062467c4d0d8566085c059818f19f1342605490068dc7166c15f81190dc533e667c8d058a023f4a67cc85305da247a67ac5830afa16e42054cf386a20dcc021841099db0cbc7d0496792ca10cc4b34ce7813e0932672c5bb0aa10fbe2dc836109ca038c1f74cdd85ca256265cc249118a092a65ac1471fe532c6172891e994b107c1604ca39d8e102a13ac2750951327e319840e8a8f151c21784371019327664e8bbd087e206a64ec43320c52a0e54184fd0a02268a64cc1950165323e42882e3128132066408bb9086e208a640c43f0866205a5f7ca87162f0b7c58b4a8395062fba4c7c0f9131d2a0e281899491bf237c1768a8298fb166c630c4ef06ca14c262dc69d1a39315646f8503109530f62df8408930326047a04c3b85da2a4261bc0eb17d130be2338c2e98630cbc3e3c4490f8d30be22484a88c0710cc30144bb87ce12ea613c17902492d865b08c27072a0e4c7134c279e6a0e647144b619c563cec1cb8f3682cf2d840b34c25849209340638286983b06bc69d437986f23ffa60dc09107591aae35886aa8c0711dc30146a78aae0aba2aac51d0d1d0a6636582990d85131e19a86230aa6155435384c698333ee467c4343887a0d0a60bc51d011e09321a1cfb91a8508c603a810500563d841a18230981f0c240b080fd020203743234c09819a0a1a602c1f120d5048606b812098073b646eb81ff1dfd174e1018e8c82eb07f4605410d821a05d42e94bff9dd6371c1038f3097f30c541274bf79ca236140ff8e4497cf043c74e4bbb832603f25cbc4311f412e2682a8e60970b364c0fe8d90970704b40958e349703300c70d812b00f92dee80285d506512d8e27b8b6296cb146c3624b638b0e14842f14235811e08d22e8c42f0ba12d1e2028af2961f12b48154aef88ce12a2567c5210a812a762178fa0951708246d8486790ce0bb44dc4a8586962ed2073c0e71f5d29fe7d4856b09a9299623784108a171484285854091f315ac2b6845711f127e6077872693e712e40d484d293e327c44fc842f13e51ee621c89ae8f071e0c3dc4a518a7214fc7944a2b80ee3412505d01115010fbe23383ee93ef0b7c4e549f580da01cc70449e192c22e0427f8b7a84cf099c1368a0a8e8b16243a249d787720e541e990af010d267e22a84670821263e7b0840e822b06c408a49878a42267a210c589084126067a5853d1e35067e28e819e92af2cc41728a62920710bc21c897684d72684481826b12ad0a160668313050925760be84a884c319d413048c580960762440c2e305be2202461c0630dea00c4000450581821412453c0791f01218620a81128a170e4c285485f94ea10bc533477f83ae1dfc07a87c490ab0bb4430482b877a3152412cc1b000120667ab853b1e451d1e28d8747214e0842407c3c90281202e1f580fc830736a42bb8982829b060c0a6480587a21512400c44b0201159624585648e8f200426846498e8e192446280ed14cd03a608d80e8900306440e884d88903429c75541a5817a06921dfc06f08ba0efc24047ef82da05ac75043c1878241723e3c3e7168d1e063c08a8501de03b4532478190161e0407a87c68f570a1c12347a18af2076a3c4c43d16c51dae1238c470e51096e12f825b1dbd1d9e5a982e515051d462b785670ea11d8e69f8cf48ea315d42bd90c08e8b162c566473785ca2a4238ac4551f0d000e0b680028e23080c61d442584521092383c0b721ed1c0e13c90e48deb00bc5f346c188962a7235fc5a119691ad628b90a486130584184469d852a425a338c05b0ec50c9e18e8327081d197e0ea81d903561c5232bc0c50ecd194e0628c9c8c67013c7d9411382d6044a006c23f001918be019820d16c9188e19a8439159d17ce28b86c485e70bcc2f942a38b1e0a8a30ec27d15dd180e8518c8e8833145c13c8419214917f634383728bef104c24645f3851a31d22f1cc250b49172e2568c6a8b9310dc83645b197ea2fe42908bf6823f197c08f45998696313a2a3cb8b087a206a293c82b0aa108c6236840880fb01f41188e0089db12d476744e7821e0a9a24ac4f92091076e0ed82c0890b0b7c4eb447581e627d2210c43320b510660ea81d90a2e436a1ebc5470b810f162bc82950526084462743a181da03cc453422b845612fc7d38710873f0d2c5f6407d80fa08c473f82331d1d0dfe3b5837f01de03d43e0437f900a03b452f43579ac60eb20d2c2db03490c86027804b02cd0c2606280938092024a183c3d10a810bf6351863d06fe1322178c2f11e063b740ff8dde85e31d146db820d1d810ace28b8d2c855f0cd426342ad86ae327a154c4b5206509c67988f0f05b63aca130c55507ed08d628e824e8457009c00e80fc83af075c07780f310fd075e46080ed14c506c65cb81b1087a10fc5c141cb95162e120d8cb9717762e5c21d8b8882ef11dc5e4414b82ee3b3208ac115104a202c2168818828b372c0a28e37025a365a0a2c12b0252361a08ac115101e200208ac43919e504463f787f308721fea072c56d0af60afa06fcea91bba049c73c40d18692263a067c51b09ad02862b5856d11f102762178e1e8137157c587407185c228aa02fc18902ba049485640118af215ac15e400d818e012c04a8f6f2151002e0d486bd050607548218fce8003026c0668deb0002))))) (q (q (q (ReplayFast.packedGroup 6 0x1afe4888a91122a2434489863b86fa18ea2d3c18b120a140c17d42e79506062c40c82e70a3623cc391823b096a0d9c19785a712ae1afc54a45a780161d14281878d0b4e1b2c33a879112e520660058a8303160b9c28d88f321b20d9c11d881912ae30bc640832f105f3edc5d848199506002c2d082d105ce140c6a28d5121b20d9c13d845b10320f447a04819921a0b944a242e783160b9a3e2ca511031039e2df85b70afa036c07347978f2a26bc1708a268f2b0bac4fb478f8fd60b943e2470588aa055c2e4461f8b662bc452345b385ba1c12259c7e505ca1efa153c645021e31d415381a304be07a430f85b309660f8c2e1478d8a0613dc0c5878d06ce1e544b744658fd6172459e439d948e335c59e4157824627fc1f58cb68143062c3cb89190f2e2a443c7818b0b422a4c6a884b516b2028417788970a06243c48688ef06ce146c488823b085e0cbc54e89130cee0df4305846502ae0e72050c58108aa119c37b8fc3014233cc87e479783160bb43cb885109ee140c426479785da1e3c0c588c108aa119c679882f0f2e3152460c2ed031620bc62a88970a062b7a44bc18b12ce0d9c28d8cac905f13f487f479788aa160c37b84b51f86028487e44fb905e13ec3cb478f8316225c281878f1182233c48c90d91745233e64788c1912e140c27b8d2b0f1e230486c89b88f1f1e3c80788968f1f062c3c7818b119e0d9c34448cf8016225c28182ed05d620fc2c585a70d9619d446088690a3608ec4228367065e3e8442348c1912e13f468848978316237c44b88c112ce436448c48c191be225c0c5896705da436442848978316225c53188df12ce1e3c28d823b06ce0cbc69f489791be062c005896705da230446d88970872162c2d386cb0cea1e3c28d823b06ce0cbc7d088ce9a7f17445384d0585da3aea4dcc2ed05d621a242bc2ed1372215a56fc2ed10a5214642884fb11c924b60058adf125932b60c58cad14e2298c48c8d4f0ba132b60c58d3e92070bb444b478f92321e3c27b85031a551e3e0c58919120613ec3c74c8f8316168454948df8316237c2808c8e97632ec41fa4bfd97fa2cf261ec2e9112130be2c4858b15952b7e27d8ade97fb0b945384bb588962a6a5d9c34f20452e9e1a8804f0821062e0c582b315e92bb616f82e515d92b662c5858715b110a61b58428958f2e9c21e88328f2b10f43ca483b958e20ec175883c958f0bb45634ba3907a2b1e17788ee8bcf012c2f3418b8316241427d8d1a93e332b45fe49bf937e0b8416f89a6937f26fc1758a0e8317062c8638d048317279c4f8821706ca062a518cad708722b1a4f8c00b1a0a3f3c1978367146227c45cbc2e105d628d2518c7450b4e1b2c33a908721763e845d949e793ce26f4176886893cf0bac7ec49b985d63e1236bc51d0dad0bee17d89b905c228c2245c48b185d12ee2c184ba93ab2f3c23b8bc292cf219c5cb82ef10fd210e48582ed1085212e48b82ed10950d161a28bb4818f031c04948f392ce2462212c96f09f62e8a173c9e7084a26ac17382dd11e6140c4ea4919a01624625acc83d0a0621fa4b3c2e512ce140c27d8b58972f0bac4334b9581e610f46a649b7936e0b84516497585d60b7c4e8483190622e5421f880885f70bac17d4791a1761e445cb89748017250c281800b152a140c00582df16412c1e16f8b068d7f41d435f883701e630f26a6c5a70d9619d431e8d4d053930f62d386cb0cea134419783fa92df25ac27b896e92cb30f40e9478d8d7e259421b878c8d7f10bc21e86be9a6f243c16f8934987b12d461e4c9f81ba2bca61ec1f118f9246648c84f7123523de01488f689ab135426c85771879259e4b389548903146c2404a8981520a0a4c2c79509ee1e5a4b3c4f712a1240e47282ed151123de013801d1f8a146c6b1478f85da214235fc8170a061e3a344cf630a0609ee48189668187025c1b9400b81862a0c28987230016160410b87470032154413d80690b420acc16980611912261447b86bf0d11261654185130aa2002c13d82b3042e1d1c1e285a106ca0d9c1698c350dc523de289844f07da046c25284891ccd1a2634488f709f62f445d38d37106523de4b9879b1a6e2612344c85309f6239a1f7c93505c223da005ca830a2615447d58a830186002c4a184fb16360b7c546400b8c3a144c2a48551042e0f142c0823b204a0d94397834105fe4274005910f06ce0fbc2e0435b80320d6c34483470b02085c26885770ae215ac64f4d3b889634ec2144d6b815617f26b1c217042206442684d45929a0b9448a40c381862a0c2898d4506c60d7c6994d459506030c6a1c5131ccd34ee0c3904493e728ec16e8a2881872a0c289823b0b36409404b84b5218e085c1e285810b4227cc69d82d300c230040618c5b08b6045408b80db01c612340a2908b1e8d34ee1b2861d03121cba4f9c19b15060d9410b83c50c3a1cbc17f82b30a2608ec30e8353204a074c4f98f79221d179e04890a90bcd34e62898549079a399a699c7170a9134b648c8d2b85da2132693c59d07ce33d2344c21709b2134c1ad819086af0d5c34483ac818712d42cd8581042e30048498117084641c204cc09901860dca68fcfa721252fae19f909095072a0c5f54d1b940e0b8458d4beb9a36265427d8bea9a3713cc280899c9a0b34144824d0da1620dca4a1c94319f3) (q (ReplayFast.packedGroup 6 0x3e743c784b30f7a20ac61083d10f690f8e172878683cb079402e85a1006e02842c582d105ca3e741f184fb18422a1c2d186cb0d6220ac22783d114ad13ee050858b0b461b2c35889570ece30644158a5487c70b942c585a30da6189423788970b4e142c31d8e9c83cb017401b80a10b16168c36986250d961ac405082e51f3a351448d891710561d0c486405d806e02842c585a30d961a8c0f2805d054f1f943f588b10f650176050803709f602842c585a30d961a8c08686b1054e0e74415805c873b22b459542a7814200dc0f2858b0b461b2c351839d054e22c41f144fb8b16168c36586a303ca168416884fa8a170d2455144fb88de3d2422585a71d3a043c5fe8b37116228ea0f2c58b0b461b2c351810d0da2173c35886c90f16255437d894f121612bc375837b1056072402e89450a1607920f0c2e505d220f204ec77305da1eca01bc1e1013a144c2d082d1014213ec3918551020239a43708fab1e86144c2a884991a6216041148523047e1d1c35280371c5a009c05d89d707123cfa27dc19b03c302742d082d1014207847ce85811a6232221bcc0fb01f206420f0cf9d014202742d082d12012152c1bc852305ca33ac2d08f4908b60d9c66381e116250de62d0809d2012152c05082d10a460de423880a1013a168416887471e92009c22d838906ce3cfc663877f0b1613ec0f08a430fce36245a143798a960b443a383031e92116c1b38cc72216035c1bc454b88de2ecc3a3834f214e07444c745238452409484081f709823d248118ed11dee0dc46e681cd1e8513ee3c5890b1b12252a20ec2e519ed0b76176886482670bac3d3409d82662a1c172809c826702744368f9d013a04cc17280a10b16168c36586b110560b7420e444f94b63064527441d944e30645124133826602842c585a30d961a8c1bd832f17a904ce04e813310d90f96174876e82670274050858b0b461b24322813305ca27cc1f183e50b461b442d082d10a2e34c464481470a9640821f1c58b0142168c36589f30d62168422d83e30f6e30647ce882b0f690f8e2d082d10b9104ce050858b0b461b2c351837b065e0f8c0998f9c87cb13ec17989a920be2422099c51702650f8e04e82e508de16841688f9d0b4e29d43e4810f18fe17ca04ec0a10b16168c36586a30b420b4404e882f0dd60f8c20e810107ca21bc3d98a39089303bc734441d8142162c2d186cb0d46043428b844903350f8e050858b0b461b2c04e878d0cea1a8c375841d07c6108643787b313f228e220ec0a10b16168c36586a306f60cbc08685170266162c04e878d0142168c36586a30dd60f9451f860314790f961768e6a813b02842c585a30d961a8c086809d0b420b445aa858b0b461b2c351810d0d6212bc375837b037a0cbc1d9805d089e337c6948c8880bb0dec19784af0b162f54152805d147e28dc3118a38854b251c60c8944821b26d437588f50ea6070c4d5409d8142162c2d186c90c8a043404e8b3714821f94087828b083a0a9204ec5170142168c36586b10cea1a8c375837b10560cbc09983e3147628dc04e8a3887c7071414d89470e4e2522099c6cf0ae61c82086c0a1021a1f843d987e50fc604cc3c5410d81421684168810d03150a9e3ec8b36821b168416880a108de169c08684db17ce2cdc2c585a30d921b2c35886a3100e1bac1bd803f1496079625786450b160a2c42c805d21ce0a9c4a4410d814204344a88b39169e290c5a58133838a1082086c0a10b16168c36986250962292c14583e30d3612840868b550b16168c369860703ca19a405f813287c7253402e8b4883cb1b2c35186eb06f600fc35888070da218340f284b10d9207147be81bf0df225241f283e30a463fe2224c6cf089234a2404c2e911c51dfe592837d1651075e3bf81d7101123063f58d89168922be1468a22915b02842c585a30d9619d43f28a4101e63ec45a048a98a420c1a44bc58b0b461b2c351846f1ffa214619782e506f62a1a417c8ad148120ae82d84af173620660de832f07651f665958cd714810e761ce8b308b93309c2e447d794860bb445747c185ca1f0453e841714ed1eee2588f7c8f63115439083e907120b9479e87b506fa1eea3c8c4550e420fa41c482e51e7a29341be8a688f1b28ec17688a88e8b29b4292c2ed1191148e258852309bd0796258852503c9131e21c84c68803100464f44bd897a30121a2c4b706891afe03789f48083010481e440382c6100c080414f8b6e3482020c019029e16e4020804302cd017e0b1805e843702fc10d468984ae20aa002c253000907ae0ff81ea875303141d4463b821e144453845a793fe0de2288ca4d0e8629aa27dc2dd0f610ece60b8511076513de6168a90885f14642694425884a10bc21e87d8884b1f5c21b8b0286b701441ae42e7824e3a9a153c3e5054d062e22d8f488143062c54185a7214e146c17380a112320d6c27b892d0b16109431d84fa89ef246400584f70a0624a42c5896b130a18ee079843d1a9a40c431d435b842e0d3c237834706b6263c015463b8d1224b4212863b09f51a2600584f70a0624a44c2896b0c77162c21e8d2485cf062c00585a715060d9c86c82e70a3602840c9868904760cbc31d8c2f105e2c1c531463b95060b9c2d383670a3602840c98d5104760cbc86c85031a6e1afc16f893f127624cc49b863b1271) (ReplayFast.packedGroup 6 0x188e1ef83dd118d1886310841684f709ec4c6897d085a25c230fc2690bc5183e7878e691d3a3bdc6e686bb1e61181e5db8437104117261e585fc8b6719dc1be8cf08b4f02ac1b4454b904a390a291c167012a02a47e044c9895a137c5bb84c88a2302ac299450b975e34645d5444f889e2f8227dcb8f049112ce85f8bce884310840bb4465887a209a210c421089e13c44ea444f97a211dc5e2442197c213c45ee441da03a16921f4c42305810a9e2dc85b700120c7c15342e79cee0b9c6ec425d83c61dea0cec19d04ba39b21f2c2031c650f8e6c081fd1b050f6e75281271ce90e8683383b0873b12d460085b709a10d56779812b1d110cc639682d7016e38aa179cf431e720e6471642e985d21da46d382031d950ba67718a8b1d790b4676c8f250412375a166c2cd04062e22166ce55024e3a2a153c3b51a050a9605e825304de18e42ec906f21710a467af8f130a123d4a147c7c51eba3c9c29e8f5482ef2f940bb8bd6851b07d4160426d978610dc416421b8b0e072a0f0c3bb0435055e2ab83f8821b1a9c86f405d80f201d41264037895e30ac40c86ea802b00540f08015006e10f40ab805d165e0ba445f405d82ae017401b843f002a043413687c7065e119c1b386fd10121b7c17488dc84db30ec46c410d802a2d341b384670f8e2d5c37e832f0219055e00a8037087a298402e801515220b9401b842b08de0f9c204832f002a0d9c37e8b57021b1b7c5a8405d806e10dc00a803f8e6e2cea00ac03f002a017201fc015006e10f401f810d154e0ba4444410d807e00dc21f8437002a09b4147810d051a055a147caa915560a3623386fc84db00fc01b843f002a0284557810d02ae1f1c1978367203a30ac61e415785d2223a086c43705d2222a01fc0370142005421b843d021a00fa04ec32f01d6299201fcaa9154e0d9c5ea901d065e0d3c6158aac802b3e7401f8015013900fe00a8037087a291401f8037086e00540ab826d0a361c8a136c58b0142169436586a304da1f1c197837b083909b6172882882af00fc01b8437002a055c23386fd0f19055e01f8037086e0054050858b0f1a0b44417403f806e10fc4558015802a1f24172826c802b00dc1368015087a41a200ac037086e09b4215846f002a00fc23786fd02ae0b9438e4157869e1bdc39080fb0aee17a40e780ce807f1bf4153401588de00dc21b858b014209b42d286cb0d461684166815308560bcc38a803f0b160284172801514da0a34152403f90a21f1a00ac58b01421694365868b02ae0b945368a4d0e321c6c25782a518563db42ad8291051e0cbc01f83310e4200541f48a690c1e0e241be8f69182a3a62179c43f0b16169436586a308560a9c1f38409065e0b941bd8a7a854f0b94806426d8fda00dc21e909b006e10fc21b85a1059a162c050846f054e0bcc1ce85a50da2183437e826d12910a9e1d0858b01420a9c1aa43a1851622ba1cec7150b0632244208303208200221aac037087e2baa136c6fd21b209b424a8b3885e71bf459a42d1986230aa153cb55054b169436584af18561b0c19783da83c31cdc3f44037806e2a4417281e083cb0bac54841e1806e2d7202ec7cb05ca1eba01bc03700ba04361728a2080bb00dc50882df153100de02e8037013b079404e405d806e216c152810d006e0174050851b0b16168c368860d0b420b440f0849505d20a9c11d836b1e910a9e172887a854b00dc42d810d006e0174050858b0b461b4430682a50b16168c368860d0d9619d442184950fae04042d082d106ce39a43c683a108410a96421849521b21f5a136c46708aa1bf40ab8464806f00dc13682e50f9109b63f68037806e09b4050858b0b461b443068cb1092a0b94050858b0b461b243228a8d06ce29d41798a3484db0e7401bc26d006e02842d082d1054a0a044f182a706aa26ac1348f1c86ab09b4152890b054f162c17589db1b12277a152ca4b006e017413680a10b16168c368860d054a256424a82a706ce2d6a153c58b0b461b443068495054e146c64181bd05be2e5457442a7965a335c59c42a58b162304598426d806e168416882a5054e0d541f1826d07ca0a0422a8f1a87cb02842c585a300ba0a941aa83e305ca1b44306849521b22a321f1c2a5073b00dc2d9435599620a92153c2a500ba02842c585a30da61894364867d0da218340868f9d1962125415382e508de1bf486c87c10a210a9e1aa8aa2854b043402e80a10b16168c368860d054a12547ce851b054e431452142a79f3a146c050858b0b461b4430682a5092a431457642a592160b7c498410d806e187a02ec89b021a414c050858b0b461b2c08686b105ca01747ce882b0142162c5338c1914ad017608680a10b16168c36586a306f60cbc02e85a105a20a9c15287b0854f02842c585a30d961ac44158f9c854b02842c585a30b420b4402e810d0d961a8c1bd832f0f8e1c143c8410d80ba00dc050858b0b461b44306810d16a6253c24a8b4f073a1f942d082d106ce1c1459b410d806e02842c585a30d961a8c08682a70f150436050805d0b16168c36586a306f60cbc37581bd095e11ac35885a105a204341d982a5038a28dc7dc8a391ffa1c1451d42a58b16168c36586a306f60cbc257890b054a21641edc3db0e41079617283e480bb066c01b805d03ca02842c585a30d961ac41f180a105ca))) (q (q (ReplayFast.packedGroup 6 0x10fc2d486cb0da61a8c3128215152a3364548837b065e2f54505421584f21c0c35a85f32196027c10a42278326355a10ac3a108fd076e3038433087e20520e5c1cb09fa41da0e5c8fd0a062802086c335021906e62d282eb19dd062e19a84cc82331e0c0e181c50f71039e1678316819f23841768a868023004439686aa8023148c07380110d56033c1a7900907f5033e0c580e7019e004405085a10a5a20c40e582d30d49033e0c586ab0a3600440508119019e12e42f18265044d046635580e70b4200440c580a1042a16041a986df1dce04640c8418b8d56004407382150b02168477d869f0e8e15ac0c584010229062e00886ab0d3e1d1c77d80e7042a02842c085a1023315ac1bc82d30236062a072c11b03b50046291846b01ce08542d08011069e1bdc37e872105a631dc84280e48023174407382150b021684355851b0d86033c2bc856b09721c1416983790372004408c8d1c844f089c12446c38a461aac07385a10ba211ac10a835318ae3b9c0c88ee70ad6146c2c082d306f21c14008811982320c12359c0bb13ad17462e885228d57039c7ce460f96da3e845b845a380921bea291c0e71135100608d837985a61aaa0dcc1f50b3a1aac84c801081cf08542d181b9096a409c1548c831dce16fc2db8341069e166c25a858118ae4224772840101ce148c81f41b98b4606e41a789f10a3601741fd421b8aee0de45f441b98b4602844f882b30372099439b821b0b4627c415981b90e6e099405085e38b521b442e785e2837306e44f845e38bc6183c16f8b01100a2c52307ca9116c62a322f1cb2105be2a5210dc21b039620c430785e28d5715dc2b887a08d4b3d3c307c50b0a42183a2d1c9e70a36168c641827904ca28bc3b18b630c77239c1718b1a8b47279c0dcc51b03720922196c32d02a1143e237801901f6059a286c753152113567278e630412363a269c58115ba134a1c3c6d10b9e135417d4215842a288416f8aa4842b00542868387042a146c2d180a10b16169436885cf0a6e320c28745a38566268a287ccf90c75135626a82df05d6273c4ba89d31152272226aca9100e21c7445489b6870f13542c0846b070e143610a8904870f146c39385c0842b135410a86b3070e1c9c5b243fb88de033c1bc8c94870f0bac16f89d8842b0fec3b384d513e2146c2c0850d0e4e41e40508c830b160e1c36885cf0d961ac428585e30a82099435582490cd208545b3850f17190fee4f8851b190613544f8851b0b021c9c83c83fb087210f43b386a48a1b0fec4f8851b09aa1d9c2c0850d019e15c483c88308a1b1d9c1fd89f10a3613540508581106241e4584838087f727c41fd80cf096a12ac3b480a10b16168c368860d0d961ac428d87670d86143428582151d5a178a361c0a10b16168c36586b3051627c41fd80cf09561b0c25a85810a361354393876920f20f7c3b6876f16ea19a45b9476f8b1602842d186d30c4a1d0a3b6cbcd0cd22f2a1fdc32f0ed213544f8851b0b021acc050858b0e4e41e43b38c83214e14b40fb83fb0a16178c76e81fd1e050fee2c585a30da21834365867507f642ec3b68b73092a2dd23b6c58b0b461b4c312829b1d7e078c3a18bca8ed327c435987670142162c2d186cb05161da419780cf09561b0c5eb83df175d1da6050858b0b461b2c33a8bd721762eba3b3cbb30ece0acc00a4767a04a1acc050876705160bac16f8975139a38644e547678d661d4e17590b68d671acc4f8851b1522320c54a866915191cde28d858120f21c9e2b88ee68e3b26b41708a248d670054353c2b313e11746289858120f215c477d407180e226ca26ac4d5204a34e226ac5d10e4e13542e886a71a96298a353c5d1152a174417688e910fe0a2c05089670a36235c1ef8c85190623922e8c5d10d4e0bb44838a1315220bb438e8a1906fa1cb43598a1c8d4f22544358887107e215c446837d0e5a1acc44945d18ba20bb426a87370142162c35347378ba20bb442985d10b160bb439b88d51b121df239bc5d10142162c2d282ed0da2183424a88e70ba20bac17684b51dce21a2353c5a50da2183445f8ec30e5a1a9a2e8ca910ba2247c3348737204e21ea39bc2e3204e28b2396c51b190517463968a91123e19a4441832f0ba20bbc5468c830a360d9c4d8472d89aa2a44487871b0cd2146c6418a5e8e4f240c50f472385da222238ec2ef134d1c5617682df110913561a787150856135238ac34f0e6a028438e834f17661c8c41d90270b421c5416781f913351c8e42b8f85134d1c56132858b0b461b442e787150e460bac433854507a22172391ca9112ce19a44db471d869e115426a471b9a0a21ca38cc71905da0bac3b647198f3a0bbc3b747158e2a218c17588768e2b0bbc17689b288cb10e42324705988e309237dc22709f51436285850d15862e84635896c8df319a44e3460f887a20d2190c9ed0c1d09ae19081670096148a133c26704d51b861348eca8dbf01e403a80a70f55008e0108023097d1b6e04f82d904951a96410881f104619a43e9426784ce2d7c13386a48d9f06bc36d432186423eba35dc971173a13fc5d646218b221882355cb9307a22da2353c845117a1254444422386fa088a352c26913c91a6e49283d11245188e31188b707c222e2111c2230d561252334cbf31f06125231dc941127624fc49e88a91265) (ReplayFast.packedGroup 6 0x3bac05d806d0c6205c40b68e891fae3ac20a4c41b073202ec053814902a61a4c2f585ef046505267fb8eeb083636bc02a83990176029c119866d0cd617bc828869302aa0a0c20d80bb00da334c66a82731df2098c318817102da3a240a48eb084e70f3c1eb84a700fd05566698ff71dd636bc02a806d19aa04f4871816902f22a24758910506aa05541318e531df2100c1eb423387aa14dc141414b9dd601dc03c807b1d623b7c1d682db0e7900e600b8daf1dc2384c01c83990bca1a3413940399dc20cc46d740179c260e6401d8233002e01140218eb91ca63bdc262814b1dc2266c64980390bca004c270414b873200ec20d814b0cb20dbc19d83f31de5052e1cc80bb0bca19bc34983d302a6055424c814b1d61106e1de83bb1df20f3c77a4233814e01a2116c3991de104868618730816b038420f8ce08153106c2138354814f1e140648daf045a3bcc05a80a9014e0d540968e53084e0482053c739014e02ac05a8c331dc203246d7823318851dce1dc8eee8e7302d47788391072a3bbc1cc90ed1dd91c461de8772845b02d4055841b188102d677880ab01523bd41dd80c90fba03346d78e131dc208b477880b51dee1c4429f8c10845b08b405480ab1de23bd43ee8e1309363bcc1cc850186d63bb2198c5d90e2108b677a80c51c260324066822d0a023bba116c0c91b5e00bc0668ee11de20eec05a878b07a61844336873920a209cc114822d06611e2e77880ab07220e640a08eec8f1314fc77b478786da36ba388c7110de91e160628e128d670dac77945019b5e00bc7708ef107760e543598611045208b41988738846708a411985008e770e441ca870f9f323bba35fcc430d1b324c1148501845a3ae4198c2211dbd0b0e6378c6d0b8109fe2c0868c84f314b47a742759dca0b0a132c5710a360d2c26841578996186c0ab42018c323d3a0c6c6e506f21e020c0cefd1e46080c6e9407f895216fc2a8818d09523554577846b00fe06047cc83cd0202174413280cd04f20dcc02d873b00d2006c00e90bd0c9a1e04169819d194239a473282011ca506362548181079a16fc2a88373019a09fc0c6850100d106061e684a90b7e15446aa84a9101e11ac32b8aef020201fc2e885b9222a033418e836d0c9a1e0413a81810166356c66182b3042e3c843874275831a05e416981451c8e39a46c3820d0f3101fe254846b1aaa445413a90a9019a1e14029880f079a0c7432683cd14561afc16c8ff721921e1c0b4818d02f201fc16982bb066200545734787830202cc1598c668f0b09d416c83728eff1ff441b83d1104d1df622884590b92345234fc587161e3a0a2a5c69f0a951de600d91008ee714e41ea476f872a38b23b6c1d5198a1da64cc876913223f7c4dd476993262644501476786d608ea30fc5030c3d15e62ac86ee885f10bc00841cf83a2073c01543fb8ad615e41fd90aa86632ffc6e38f2f1e1a3bac7128f2d04b200bc1dd83308dff144c2a486ff079205046274765818a3ad23adc393043e0c6c44c4201840213144c98bed12c11d4e029804d1a411d1e17281c512a512ce2598bc289c713d425684e28e6f0ee41c986508033048c0928019015201a21d7c12d075e04ac71941fd9db23c940fe8efe8e4f02a4143428184820a02392ce5d1b7a049c748425d84ba1dc238ec6f10e3a1c94094812d1b2a08146c94725859a36c41028dc08e3b0b9c094812d1b351c4e492810f12ed1036314840c8b1715b42c54705842e01ec381c07919761d9237dc619070115de37d8210896f0d3c10d84d081cb16042bb8571096e167477280e500551bee0fa864e89af146c25c81cf09ad1b8e2bb8b911ec1193e2ce864e81d30a54074432d8b020cb42e0469f800220941198e5a89ef13dc3c281c50f39193e14a90b28c0f1c4c1c445e988960fbc2f1c0fb06a22fa22c5c5770af6316a286c88114660bb44514485890a26ec1708a32890b0bac2424219843210220dbc1b709f513de0e3904a81d30fb4074446580f201d4125419f811a0d340cf43ef97d617a21d0c647101603421bcc09d0029072e54982eb03950446232901e813b028404e81110692359404e8aa313e104466b2809d08e2063c088851d011e168416783b5069a01a40308d2f0ea906e63618632823314547d241118d5614342d0811102321b2c0dc864e8233130435186eb0f06046421c83ee822312bc7c78c90813b08540de8d65074210ac27b811103260de42a985a50d960bf404e8e9a86f33db42c5869f15ad04461d086ab022208540de8607095e0de227bc4f704290e8635583a10bc51b0e0148d348bc708540de85e28d57064c6b241118b421e2408846a583aa0852195c34910821c844cf832b1f9a0eb234fcf6d1922162c21f87d48c0f3db4648858b146113de0de8cef09ed178e7b58a908b47168c69045d1842a226a1fcc33507f1021e043875b0e49172e3df82ed0ef1148e4d882ef10e902060e380811c1d140600b80b280e3273c03844c789ea172a219c8f91f75100614a86e2877f0f9c69d4231809208c20b7c16f077d0bde0248c0e801b0bdc00643fba2060b12113d10b137d085605082150022089c58b83a1a11e071416f90a1162a12bc648843f0fbd0de65f184c71755089e0c988a504290436351810c842b27c40088a87123e295c2808d57044e2a042638a670f92)) (q (ReplayFast.packedGroup 6 0x38b479c802f0dea432445d85d50bae3c7479f90050b8a094c0f3801306720e447cc406b80d60474028803b0e92019c327806d078a3fdc08f406d80d600ec030859d007a16040368423035d01b603380510c9e0d9c01e806d03a20394240406d80a20d9c03385771e7201ac01d8749007a074c800804f0a661b047348f4f0a160fcc20f8f4880d7014401d874900ce193c2ce90cd05820aec24083c50509019e0288017053e00ec209807700f201ac03a807b042e38b46e68f0f1e7e3acc05b825900da019c74e8f4f02d603541e040738d021bd2036c03b00a2005c03c82171e1e09646e680751c5a02dc03b8eb300f63cfc02c8fad0826019c3828cbb083e109c3748f491e9a10fc0b74067815e41ea028c3670d7a00f61b1803d204a350a007d089001d00f61cf80111f5a12147d6839f0076429c77384b503ea00444d285b10a5a0bc201dc03b06a63dda01dc097073e1cd47d68011090900e62c380a1070e1692014c87105be227200bc039072201447768ef11f2a3bbc1ca8e130cae335418e804d002e00f46d780291ca600c405f90f90bae17e40a986531d62034c07b83f107520d7201cc017007a36bc0148e5300623bc405f90f90bbe17bc7ca8eef07723bdc01c8ef307a60f5424d8ef502fa00ea028c0391de600a4729803d1b5e00c47ca8eef002e0fcc05d8ef0807300a4729803d1b5e00c47ca8eef00e6005c053836b1de23bdc77680bf14e600e41c98217063631342ea85df098a18b42f78eb90706087c282871109fe3b8477c90c90b5a0f3461a8ef51dd611ec036403d86da0dbc7798ef11f2a3bbc0148e53002e3bb401e831b07260fcc19b865b0b8e3bdc05084470886126420981068077085c05385391f023be201cca731fba1cda014c0390076014477680291d12035c7788155012603fc6d780670209024e3e38c7680533bc409e8daf0052036475880511dda005c6698cd5016a29cc1de85d51df217ec36e8413022500a60288eed005200ec01c80a719a6335409f8ef502fa128c7788155216236bc03380b51c260ef47f580931df21a1445386af043208c209fc7331d6200a477980390932005c053841510c218147c585f10bb611041f881490076005c3838105820a384a028c7871de20144709873b00cf005c38385df0bde175c82880b7007212641e983b91dde01ec35f841b1dc1014601d80171de20db46d780bf00a219bc2ec910700ce3ae4854874880a300ec77880a7012600e424c80bf00a100a601c803b005102d601d80390932005c0aa8a731fba194201dc03b02c2384a028c39107461dcc1e9403ba16200ec7768153007236bc24c8ef100a23bda042c5d50e0d014601780b7002e01443838391072a177c77785ef0282203c1db8ef90a720f6201dc153045a00ec00b80a70292014638380b7010900e601c8ef502fa029c1e5872f1ded00e605a80391d12035c0a5805080733bc409f8ef3007236bc0b4815c8073052c01c415d882a005c0ae8ef682d3005c2fd88610e663ac20aec0bf0776126c2ea866b0d06019c1ec85030889052e0a5813f065e016c1b94155814e0e441cc80931c2504fe7788501027e052e8588dae827f02d4080801702a6058435b8e12820f126c2468ef481bb0eb417c907e816b02d406e8487027e052c1a78ef71de2005c1b381551f323bbc1ca810682ab1fd43fd84f30fed052e7798ef1002e3bb41b98f991dde0e4c3f9849b1dea05f41e5848f17aa3b3209fc6950169037677883f1014e10141ff8eed089603741c8813f029340a46d7413f802e334c66a80bf006a29cc2eb85df0b8a17bc19b833b06320c6c7778ef700f60c9438884c51df23ae436e84e90c65037606e8ef0827b029c81441078612384a06ec457080a3bb477b80dd07261c3a06ec01701421fea05dca7307260c6c3a685d6816b005c246908b1de901465798eec808f040407e80dd0811005e00b8ef0805311540804017802e027c00b8cd319aa36bc01480471ca60c247e6851d00a2012486b405186aa0e94028406d84b60872028cfcd0092058418482b905f1011e6d780291dda02fc093812d1d123bcc20f8ce102fe009c7588ef7008e1ae419287171dea3bbc77c845d07260e0c6298710808f36bc0938e8902f204b4779841f024a02d46708ef70016334c66a858b002e01d405383650802139461c8ef90a9e1d2429c8107134100a600b8cd319aa00a4729812d0d6500a663d8308802f005c7768029008e36bc1b58354808f005c01cceed014e069a014c02918ee394c00b8eed06d600e2014c179002e3bb40148fed1ca6107c01ccef3025a1e1a014c0391fee3bdc10b80171dda00a4729864f02f2047c18e80b504ea3bcc023812d1b5d00a600b8eed00a2193c01c8ef7042e02ec014806d1f260fbc57940bb80a23fdc13a40a98daa06e201ccee10f1200e2036c0d7168d00e677b80a7002e3bb40d380171dda384c6d7907d005e0dac6d78ef306aa04b40f08e531dea02a463b40179c260e641978017007201b47fb814a80db106c6d78055073202ec0368cd319aa3fdc775814904521cc42f590510bde19441ea84990a6e302409f813d02d205e48688e8906aa096c09382391ca6100c2e0413f84521cc42f08eeb0836334c66a8189216a055412d826304723be42e08479079e0f240ae8e531dea3bbc09f8eb082ab) (ReplayFast.packedGroup 6 0x48c663864b0256012414c83150259012609580990002075402f864b00923eb47da8777050a03d420c87ff06a21032095c0e51f6a017c7d68099000206f40fa81e301da333409181d5198e192c6e48d831caa38cc31f812b0c1a204414290e1098d03b60de805b03ea078c06c874481cb3eb40ed4001800242c47ba8fb500be00043bc808183ee0ae2000cfb51eea017c7d68049000202640408c27062203940768a1714da078c27a8fb503f2087a076cfb51eea017c7d680490002026461380810622039429281c509ea0bb444581e301b209d476d40e5919629bc5648bbf01da07147188e49054207e472040d989ea084a040c7c90eee204c3f88811050a13d435a80810f4502667d4856b01b23eb4773809881b33eb402f80e51eea3ed4663805f086604047d68315184e025c38e40018002021e0b78fa880033dd47d68fb501b2333409181d50a3a08a402f864b01a21b0c02481f907220c5404b824b035607640cf85a71f1a19247bd8a2b0002072c0f08087089e3632021c10100860e8206ccf750092036428e8bf881b33eb404cc05f01b101267d6805f1f6a027c04c81f9009102667d4856b150a02647738d6b1d69012604f805f0092192c66690a90eca3eb47da812319921c741424049813e3eb402f82bb05b60bc4068804907410bc67d6805f1eea3ed408081b90f921f443bb881310221ffc0f181c501ea39020dcc31503710b6e7da8123024a009c05883688577027c02f82bb009a2ccc39442bb813e0dca15cc3150e510a163e487d11026204414288168173016487d4087800208a41c783910aaa197c01681e11b0636146be81e30172021a0f0cc4303c20b3409583e4825b04b416640938f9e024c44480f310d50a9611887c8853336c40948c271b2507d60fa8a1683b729bc02f81da851b15a47d44157838a0cd414e863f0c8218040ab4275825604b471841b983720ba202fcf2b00bd08b617587a880bf017c7d485931789017e02f822d1f5a27ea12dd0010bf9017e12d84db1f6a017c0fc8fad1f5215b48588193195609d2142c1e30b1e12b437786a10bfe138a02fc25b045a3ed47d6805f0a362f245668bc3178e12b43778b770929017e7ba831500bd09d65e48acd10362e2c5de84f903c610ec780405f9f5215a42bf868f0d8a1d542b58fad09b63ed423281650ed609cc02f848084e71b0c57c837284db027c33c824e84c702ac13e8dc284b7136c119cf751f5a063c119801d06be096603485fc84671c5c18a854e84630b7c3ef422d9e5629d210fcf011d1a04a40958e59216236d210ecccd1639086617588f083eb0bb444541db85da232a0bcc09f008a106206cc52305d6215201fcc9d0a8e00fc06c842b08ce3f0c55a40d9885605e406c81db086e07d40c9901883eb0bac172821883b71f2417587ac807f09b40fa81db007e10dc41a403f807e2a441768193119907d664e84af0142087453a82ed05ca234c0c981f4843b10dc2c487c9103a16947b683e1053108660c989dc83eb1fb421b8b3e83cf129c55a410588c6041422f862083c307843b08dc083c32e0c16641b983c20ebc0dc8129170907865fb83e30412080c72041cb9c7a35fc1018e3e838f27ac3cf843113d106e61d78760835f10d434b41ad952202843754191a05e2f7a0c1c75d018202e46bc417f80161692023c047082105f6176877482f3060c0084169873e025c0b4416f8ad62a120b6c61b0ab905ae1be810482d341943be40e1812e320a06bc0e101ad05763e383be82ab080c152415195020b7c58a414b824e3a8a0a4c3410475050e1f385e882833a5c6e281271cc504fe4c389a2827b13fc0e284cd0e3e0a7208fc48306d63f3a089c2d30519041e05b8c0d11850416230841681ff260c00840e581ca1dda07bc513096d039617687c881b30d3c23386f708aa013c02340d78556048a03fc5130b0201fc25380d701ca170484280d881cb035c289807f0aa2129c19640d98dfe002206bc51300fe15242a884a701ae16040728fab0326170485480d920c103961328ab480ff144c2c0807f0946149c2a8854900f605441eb407f8a2601fc2a440d99fee00241e4831e81af144c2a484d3094e128c03f40d58b0213b2069c9c5120e23c40e3892681773e3c4ca8a0503822a1a05ac769196500f627b803c814f2afc1e88ae4812703bc0768a1480db2a440508c2a80d7078c00b40679c9a395c0ff8d8c80cb2b94570852115c500ee01d806503aa0b4c76840659f1e18da028c911038626c201ec7a70f7e07043c9403b83963e8a009c051007a00ec7d68581053e193c030801700ce024c009800b11ee029c05a891d00da385c6bb814300d6401401585d5005a013c03286c1000203cc4b840b58026014400b8fad06ce002c5fa84dd00ce00ec030859d007a16041038dcf06c601ac2bb8533078a32941b940a780a2193c01e8067002623dc0e7822080db014401d83670026002c7d6801717ea137414f84c100da36ec6e783630286189c2fa86910a6501b60098051002e3eb41b3800b17ea137414f84c10a0e01cc29b852d1e2101ae2ce81ad00d9004e0498051002e0a7c01d8dcd00d6004c71680731e1d024e01d806100a200f4033864f0b3a1604025819109023f140e98ee500db0fa40d7401380d600ec6e6805106ce00f40338017053e13040d590d30aee)))) (q (q (ReplayFast.packedGroup 6 0x3a8c20a8f5900e234247cb407d906613e441b405f9f6a3dd4001804700be024c03782730571017e7da80930002104c001805f00fa096c047804700de1ca404384130e523f141b985fd064a1c5c40680ab085a31140c0828f1ba2404c3a5408f8086054203ec51b1f5215a43478fb50ad63b9c663808f00fa0a92047c00108263ed409280b10bf901f6023807d02c60402043c0470002104c7da8cc70fb6048c58e807c80bf017c040cfa90ad6313c289800108260d04699405f86e60c747ba8003008e0dcc1398fb500de0d7400d8080808f017c04a804680bf011c1fe8cab2162011c1fe8cab01f211bc651833f008e11bc7d4809b0b2615ac2b7805f00de00042098fb50bfa02ac7c4809303761ca411c82330505017e023846f00be18a420484cf1621017e02380950d86000c029848303b206a40d581a1008e11bc2bf81d5045206f47da80010826054c021806f1f520ff42b48585013632ac2f986850482025c3a585c90a5a03ac19784130712017c04382911e26376c7748662810f104c0bb844f141612cc09e84c90516019202fc4211b65011e02f8087013e011416c84330cbe192c02383fd0815021e1b980430002104c7d485931f1a1a1a03ec06f1eea0c5438e405f80be3434206405f9eea0c5402f8fb50125017e584808e8087010c2df809115a23ed400084131eea021c00c809f08ce11ac0808003062a06547bb824f034e006c7cc8225054a017c2a58e1b025201f202fc10108260e140ce81c700bd024604b8087810e41947da81f91eea0c54047c72900dd021e7ba804308ce11ac080906500de3ed466383150c921bc2033c67914fd010e832806f1eea3ed418a80671f5215a455a8087008607e47e28728810f2c2404b8a7e80cf3dd418a906500de3ed40fc8043003a1b0c7bb8728808701c425440038002104c02184690326000c5849065064a0372001c08f1eea000c3e48fb50002104c0218c27032a0c54037808700ce06e4877819320ca07dc4de801b01222e02047c0870086023c1958100811f064c021c001082612340218471011e027c858813b02cd023e04380030086199c0ea808e8127120c0fc408f80023dd43e48a81086a01bc209831514160b42021c0011eea000c3e48a81086a021c0378fb5011e1de43218043062a07cc174408f8006023c0008f750f922a0421a806f08263ed418a80971eee282c33f81fc811f000400187c9150210d4043806f08263ed404780d10195023e09180250fb6282c0f98c02810f000c00084131f6a021c047847108da024c0728c270197040400087c9150210d42098fb514160f6c06540e59eea147404f809717f1024e04385f70001023e00080030f92021c540843508261554505848d1ac1021e28e8469011e357a001c00308d2021c2aa808f8002104c7ba84a912ba125c18883c70011021e00084130006021c8328d15032a0c9435c801d067a306a043c1930005019e0b481d48007019c001808703a9000e2418067011e000c0728001082603d407680930a2a326c13e8d33079a007412c40939f6a3dd40fc830f00020b742098a89024a04b47258ed31d7a3a14150809281db019c047800301ca332400080ed025b04ac38c40f58a322b42076c06f01da07041c28e61041639da076ce4b1d960e1413481d681af3fc406b857c8197104c2468dd71b163664845810f0125019e0768067012e3dd47d4856b150a0dcc1d3834d062a197a033c51d0002019c04f824f0196069c2098fa90b260c9404f83ac80cf1474047800301ca0004209848d15a201bc0008fb51f52164c03386e501ea13d41bf40678b2601bc00084131f6a04b40e281f90966019a096c00108263934725908b025710c421a8b9881eb104c37280930f8607142c8828b095e1bac17686a10c46170a076c51d1621034e1888f8d2139023e0018f7508e2199c069808f062a059c666823481a708c47ba806f01ca199c7da80010006104c61380d301da07540798b99086a0a347428fe3021e0c544e086e1158903b60e081c508ea00f2069c1d50826034c7258e31082a1234726407187961932001c0e51eea04042bf80ed01ea00040018071086a08c207ac3150469000e072810108e242c4333806f051a000c2aa80d2800715fc0768003020103b60808b1d0fb63334132875481cb18a432340d3838a3f4a001cf751f6a054c0378311062a05840ac8ed305d23b2c7068eaf21de000c762406f923e2b7c000879b00de10d40c9815080df01bc219891f12e600043cd8fb505be02640878920813303cc7838cd0812b18a4309406f9eea02640008fb506160c4418a8189031e064c037800108263ed47ba879b061615fc1888315184e0254087892e812b08a40a98c871d423a5412a80951d0a025c6cc80bd0caa381205ec2450645025612a8c8702a61e6c3308e05013e05840ad8323047a366473e81a50e4901be2098c2702a61e6c0ea80d31d0a3a8474a878304aa1984702809f02b602546cc8e7d005a02f403787ef05ae0edc23e848f1d49034e0878219120d02662bf828d0eaa241202fc1d51c72392c08780d280030004795897e80930abc2ab83f88003120c02f8f751f6a3eb404c8001037a192c6638ccd024603940fa81e300921f245368311062a0364338875f059901260728fb51eea017c7d68099000207d40f180ed199a) (q (ReplayFast.packedGroup 6 0x373c74f8f111e6638bc10382a100e5017663484910b2a016c0178597184e07e400b899d15c22f1441982071005015e634859703f212442b582b313da3b9c4d1899509e22672023c0471e3e14fc7a240478a7214ec78c401f813e165c63481f9003e27b411f8748803f0acc63484910ad200bc4d180250ad616542cb857f184e1e6c00f818902f60c5c11f8ee7132a13c4696401f818a06640b2832302c22ad4121801f0a5a1234210853b01bd00be01184910b2a165c0008c6904520c2c6138e9d00ae016c0fc8017005e031402382f51e9a01740b983130e923c74129904f1e8501760178c690b2e016c0fc84910b2a309c2b483170db208fc11b8320808f00bc02d804718d2165c0fc84910ad215fc15980bd13da04fc13c402f804631a42cb805b03f2005c6e684910b2a309c74e805700020acc114830b1c5a00bc05b805d04ee0c4c79881df04be05c42da805f02a6062404190570bc20edc05c405f9c5a0bd47c68f4d0a663d3c1b583c305e6057a02ecdcd016e00bc00b87491e3a094c13786390bb20ca202dc36f0001011e02382771b9a31a42cb81f9092216541598c271d3a20cc0938e690626442c49489ed0f4a1ccc1388aa0808f3734634859703f2005c248859504520c2c3a48f1d125225ec0aa810f184e3a7201ec03f0b51009e0798b988047008c3a7402588b20002011c2df0e55007e72f8e93024e36fa00ac367004600f40108015003e02742864023804617cc01e8021002a007c04e8025069e16c429682cf0401007e00a82b3004a0d3c22583e7003e32ac067401f8a5a005401e8025069e008c34a80210b06101c00f82cf0c323d3c2d886a90429007e01e8025069e2fc40238025069e007c050803d00422b642d286cb0c7a03ac29680150896063c17b80e720b20c441bb8247004e06f416f8dc9153d011e012803d069e1a540238bf0803f009400a835108961bb423384a90916122402d80fd003e326202dc1930029011e32585d0802b00f45248021002900f62258021008e0b22012c44b01860092013c7c915022a5421f8980804b008401e82c900420d9c7fe85bf0d2a2ed45ea8027018e09340fd803d1f32031c2e88024807b009c5da844b04ee40a41b940279ffa16fc34a8bb50612093a012c2cb17ea2d844b0806b1579008e22580210d2a16e47fe8ff500120c0c79590591f860d9c29a836d18ba1bea010c3e70b3a00f402f806f00421a542258023067e00942b88cf5071200241b3859d0d7a009c21482c10796061c32584930057064c169402780a6046c7bb8070804b00842c1803d00de008c2ce83e71839008e7fe8bb517aa16e4297836704550086037803d0b3a0f9c2c18367004a008403a8023029e15f2012c367004a2f5419f83e70bc6009c07c807700be16742c1802b00b6311c7de82d30b6e339c030405b80ee017c01e859d20e201dc02f803d023a16741829082804b009c22583e700b61024651802480b7009c34a859d07ce160c2df85b900cd009e225869500de00f42ce83e70b06270c02d8bb51a4e32ac2df85b906a2009c02e84bb00d101de225869500de00f42ce83e70b060d9c03c852f00ee270c02d8cab0b7e01a203bc3e70b3a01e41b3806f007a14bc011822b028606d4225807b058a129417f836300ed01ee03c803d06ce01bc2978023045604740c78363016501e62258695007a16741f385b70ae216e402e8cf50812328c7fa8025001203e404482ff0e024114814807080ef064c24940719f2a01c2033c0670b4501c60308fdb001101be01e806f0a5e0f9c06a859d0b061b041a78bd500e21ab40ae83fa80e30d3c5ea86c10d2a00f4037852f0972146c2d1406f8b721bf2012c02501f901a625f86cf00cf006c0db405f889a16747d4403d852600f4033844b00bd019e1f3851d011a0ab40278d2080bf0f9c65185bf08de1d4c54d85290b4500f62ba86d70526017c01e86c50ea2076427d403d807a0a4c14a802b0b7e019c07e832680cf00f4149814280bf146c01e829505260d1c015403d8aea1b5c02f844b015e02b41f38493094a0adc155803c80bf15d414a85830dda119c2e08ab50a2e2eec14a85750b3a0f9c2c180a90dbd016e19f8bb480872bfc17188b4804f0094074859d07da046c0a68428804b0fb400f880106c6009c2b28c99004e11441b3811b052a00942ce8112804f0db41b381010b060d3c0cd80271a3e034c030403d842e01ec03c807704e21bcc79f401d85be0a743cb80f30fbd00666318c650b8100062418000800706a446240019eea0c5402f803d00d2000400e807080033ed402f803d00d2006c0fb801d000201bc0218003008e04ac33c8019082607f438b828f02ed00f67da800100de010c0018047025600642098d090a2207e414781771eb63bfc1028f248033020400c8f7500be027c02d86b50002010c0238003025601bc1318069003600f427a8315044a386c503403d80be020404f805b0d6a3f4a00cc0010086011c001812b1f6a104c02f8019007a043c753403d80be00f402dc17903a900f60008043008e000c095805f013e01bc7da86b5138a3b6a001c05f013e016c023806f1f6a1f2400182632052069c33c80670d6a00f4099822d09ea036476d8ed51c9e078c18640038086000c3bf807c80cf069c033407d9f6a0004209805f0032010c037807d1eaa) (ReplayFast.packedGroup 6 0x160c031803102062f6a01dc03300ea268a019c00300760134019403b8032000c027402380060064011803b009f333c03d8d128077008c001803b009b083c1018ce28077008c0018033981601ec61440238046434c0d5875700a6013c016858103aa08a40018019134600cc0c180750076336c625825300c6041c2ee85cd192d00ee29f8d490366175c828873118a100ce00c8d0b182630fc68381210365008e02a84db000600642c0857f0b0616ec01d89a300d6342c6098caf199e00cc0d180231a2608a412783670c5e07341b085d509fa131480286bb12fa341c0f4804d06d6028c1ae8d0f072210b4308406b800600ec4d1806b00eb308c29f8c2880d7000c01d89a300d6336c29f8ce280d70154001803b134601ac01984db16f643c2035ccbd0a7e331201dc03b00d6301c1018ca880d708240ba403b8032304c65781ff199d008e02a84db000600642b1855f09de1ca44d18023007614fc6118cdb197a23ec0f690f0807715fc2c089a3007600642de85bb195e1da435284fd1a8e0eac03e836b1a1d008e2c0802280ab000c2c0857f0c3230a4671857f0b0218646ac80191a26080c4d1853d0a5a35a2001c0190b0215fc2dd81dd000618646238c291a26356402a806b198a09241048769120223fc47e853d0d3d01ae00c85810b7606a403a40558b0208a40ea806a804702ec6624003810201fc2c084eb185235646b480550a7a268c1048d2f198a020c001901700ee35246288d4119160e640b88022810301fc00c8d1280ff00642de85810b76020468580850352020c00181d51a0e0ed461f807f1971021604280190102304c657820d1345021600c80811a1614e42758d168103020429d853f09d63572041c05301490206040820f13450206611853f003216f42c085bb1346082c60381a9014a000c0ea8053076a2fec65c8c1f00ff43bc1cc800b00f101f62c0857f0b0618644c9896906ce25e203dc019040e08146094077803216042dd81a9056243bc03accb903a901ae67e822f198900664fe857f219e00640508d2e8033157c2b38019016201d418a8313026e062415f806a803315fc066858100321da40a380b3050e051c2bf8581062a34bc1b28618803315fc41c80cd0b7a16042c185bb00ee051c14383151a5e32cc54986bb199a006203bc58103aa01dc18a856080f316042bf89e080ef16042bf81d5016901ae2de85810afe160c2dd810100d5006658e80f3003101d665a872680e716042bf876c80e31da462c406b831a0062034c1e31cb1019e0be87c880bf1bc409385d3028101760a58dd480b70b7c17589c88097012c08f8d4280970f342a64043807a1072014c7151441007623b81ae802715ec144870d081d001625a842f000a004c4f3801d0af60a4c2f181d2803b43142df84b521aa0d3c6a8839d07d609ac07d89648027001425a842f00520b7c212803d0d9618f40de82df0cea00743ef855b1f961e5a002c029007a1b2c25a82df0cea436487a832f007e00143a08fa10e7d001601f800b0a3603841c084b50292016c86c802905be00142c0908909023dfc15a800b070216843ef801305cd00a602190d91aa200a44d684b521aa2a5486285bf007e03fc01e86d30c4a25945d3805d08aa2a02014c4b50086435454a90d901fe354486285bf007e00f4369862512ca2e9c025845515020174177850f005101768088cd88087010c28d89f0808700f4365867514ea217c5338d4f1f4100f601e8043004227c202dc1d106b20042021c00b0b5205fc2c38367158d00f6005803c806b2c2c21e87de8047008c344400f8046042a006c0231fa9001600684b5001e43d411084d118d2313c002800b042e354401a81f106ca3e64275901500b6017417f80b3031e2d84021405d862e2a2481c405b84ce0a0478a8f051e2e3c7c70e83970a122df201ac4b5001e313c63e401383ce116a007c365000a085c2cd8581096a002c1b5852b001a025c030834106a63b946008013042212f408b82bd1ee2061405981cf0a6218747d1400d800a002c10b84b50b02166c77d8c69204e320c15483410b6e42241b5836d002608440f88c60800b003c1b284b5000a0dac6278530800b00140078d511f323cfc7a18d310b3612d42c084eb0d3a14ac006848100ea1dbc3ac400d806a136c1b68dcd001e13ac00b829f1e8602fc0f58ed1099e0d3c7a4852b06ce0d94698853100fe06c413d82210e923c3c00681ef1c5a401404240358a5600140078d511f323cfc7a184eb06ce0d8469884b50b02166c8138f3906e60e4c02287591dca316a007c0050b3612f47a18361096a13bc6a88f99006a0dac1b6800e806b3cfc6a884b521ea3ce46538393197631a45be400f896a13bc69885810a560dcc1a98703001e0844009c0e301b6051441c40058026016c28f8d5106ca0d8427580171e8600fc260829f1e920dac1b78f391b9a0e2c01a80bf1e7e1d6c18d83930b520ce4368865d0bda173c7f085df000a150a02dc4b5085e3544260859b1e9e13bc04b836506c237347a183bd007e3d241b590f51e72329c1c580351976065c79f4057866a07140ab85590ab6132c6a983f8808f03cc6a6402f8d9a29e200fc02f0b2e31a4159805b03f2007c3a489a30a5a011a00fc491005e016c02b8c69056609dc3d2852d0626165c0fc8017003e1654613805d09ba))) (q (q (ReplayFast.packedGroup 6 0x140068101058e13fc6c7801505da1f240298315184e3f1c02f4015862a1352003c00d000e040400a8649071d005600280070ad212440008459013e16bc7c682a6800f001c0208f76801b00340024013800a043c000842b0131002e2bc8296800b002c16f800480230f8400e400d88ae0002002c0051645002e54b8005801a002c0098011000a01bc4f84013801600346b28af500261c2407b4013805e0044005800d1aca00840a889f11b4a180c0a8803505be0bac586806f00722742008c00d15ea008400580a1128616841a78033002206f400d89f105660054024859f00861b2c31e801305da23ac473802911d9004e004846f0026077c26b821b0dc6011200dc0a100160034019801106ce43642d089430fb60b3c0918fc7012e1d241808226801b00840068b990016006c4f8851b014200ac01f85a90d9619d401e8d4f07e900ae1b3801a801b00ac005802115ea00c400d89f1001a146c64181bd056600dc8398831175e011c41b40378a3602841b38d51047600fc19785a90d9618d433a860f07a20e6c017402b8016008400d89f101422a0453384390b521b2c33a851b06ce08ec6768a74801b02847f785a50d9619d45d5800d005d006e00d8d1b003600dc0058da50c75006e01b803115ea002c4a1801b056636943b18029145d006e80e802b009e282400d8a0c809f079480e801b05c22c82015c02b0232166201bc03100422bd44a180370566346c5cb80a1141227644f784b100861b2432286cb0d6200bc63882d50546271a01bc04905be2c5484384390142010c36986250da2173c0278037151e1d0c57e4037806e2c82027cb190e862bea024c0a100861b442e78a81152a2a44027803714a500f61ef802e806f19a40538ace805319a4014401b80361be2018cd65004200dc005804913e2369400881bd054a00c41b38004806300f43658151210e00c401ac03d0da2173c0508a95152200d4027d04d060d01260108110806f1a9c57a40359e16295a010cd6503262bd200dc5210c3d003628d8367047600fc81b400b97de0de4005803d0d961a8c00d800d0ba206f437588a1035900361bc803d0d961a8c005803500420fac006846f00c200dc0d682fd01d601241228166806f00842bd81bd0ae615b400d804f06f2002c01780370b4201647e4837d05a63cfa030c0210ae61b1401a4049804200d41f3803f06f200f436986250d961a8c005802f0dd613340d6832f05fa0b94075899f00b22cfc24f8b4c80430de4024803d0d961a8c00580350036018c2e880210c260cbc1bd8fc8804301240308021038a3372010c035001a008400d80630ba201ac07c8b47007a1b2c345803715221c845408c49005d01ae03080350036018c2e88049007a1b2c351800b17d20cbc1bd87471521018e0de8061801600f436586a3099a0cbc01a86eb009206b417e8c3710f9012601e86cb0d46002c01a801b042a06f4266832f00922fa40d680eb05f90126005803d0d961a8c00d8215037a1bac5174037806e018404e403780363efa01ac3790036421c0248035211a00da01ac03d0d961a8c00582af0aa600d2024d087007a1b2c33a86a3001601840248335055e062c2a9829b00d9018600d82150036002c01e86cb0d4606f43758b7e80b3006c10a4037a10e002c00d8b2706861fb201ac03d0d96002c19a810d00d9006e00d8379007a1b2c006805905be1f7c01986b10d46002c585803501e6098401b8b1e80b3006c1bc803d0d96002c02c82fd038a2b7a02cc0330c91006e1bc803d0d961a8c0d681bd0d622a4400684af00160dec19783b31aad00367ce809d007a1b2c351800b001a3e3c375400d801a42dc548400d9f3a027401e86cb05d61a8c7c781ac8013018c2db801b049e027c03185b700360924865824f011608d4114847f00c20ec402c825320ce0c2c188865300120e3468190412036185c1db800c803716dc031808900d6348400d813880d7027c09a4063812e001e030831100120dd4003405581de31e42188f0880a7114c00040038006035a027c0030c0d01360018754808b000c2be403b8b22139a019c9f1069211b47ca82f8806303cc1308d4c805b0f740b68cd08057144c1cf8d5106960d142f383568047146c00cc7670001005e06084a08007000c2c085bb002e01140ea875703561b6a00bc02d000600642de85810afe16ec00b83710aa2027c12783b500e61da43328078802f008c01880f1082600b400b857f0b061e0408a857f005500c60168003003216042bf85bb19821da404f824e8047000c85885bb0032008c127802d0b0215fc038402d802e000c06480190b7a16042bf85bb04da027c0d382d3076a1a92011c09f0005005e00c8d011a5e3394691853f1a5e006468080031346082c04b8cb28007000c00c8ce48007000c00c805509b6008c0198017182633a466788fb191a40142ea80190b02160c3858063195e00b40188ccd0206317a00bc0330046015426d8003003216042dd806b03aa33341148cb90036068401d88fb002e336c1298ba520de401431c85d504de0c2c0264017803223ec2dd858103aa32e40d0801b045233344d184db0b7a160c29f80170616013c031803102060b0a027c5d50bba40142e68ba504de094466540178afe16ec00c858103aa32e40d0801b199a136c02685d5200a2e941698016809b) (ReplayFast.packedGroup 6 0x2b2a00bc005002200bc029800d0006005c5cc8bb9003a31ca00bc003002a00343738ba902d62e1a008c005001a000c00a801116d61fe4079801918e6005a00cc005002a000c00982c715760a2c3fc800d16d603cc0078035002f014c5b740118566016c00a400f8006268c15989048007001400f80070036003c13f8019000600343558b99002a009c49a8af7160a0bac1e889cb0a3600bc00b80530022088c5e2401f800a000c00686ab1732000400980070036003c13f82c715620f44215802f00a62b0c4ad8ac080370014001800d00260b1c00a8723000a0054145801b001a006400780030d562e6400f88b3005e014c54288b70956041200dc003001a1c6c1c886ab001a001c00784731569003e001800d001e006c014806680370014010800f000600343558b9900260b1c00a80230052006c1768889051600bc08284af19f500a6001800d00121e5a011c003001a2e7a007c003001a2db4002800f00a6000c0068b8a8037000c00688d10029003e001800d173e000c00686ab17320f44007801980060034406400f801e13fc00a81c50826006476b800d02120874739809700b90066002800f09fe00540e28013058e3b5c66681231d45003e001800d12e5000e00a800301e6002e11880148007001400a800108560bb44f880290006146c005800f001200bc1ef81931f6219dc339867b0cea18542e7862b0d32006400b801b19b211dc01180531789008e002851b0a6e004c16384f900620194183401b8a3614dc00d800500260b1c00a8ad317be37241be81bd1dce06447fd401b800a004c1638031206a2b5200cc005000210ac7d8867b0c5619cc1ef851b00260b1c00c8ab7004600c45bc4019800a0f7c00a86e70ce619ec33a862b0d32014c002867d0a3614dc00982c7000210ac00b801900622acc23b80a7093900665e284171571005e00c8004801f001428d8001001e014c3b3800500260b1c00a8893178a0a2c01a8cd0801f0014009800d0202429c29b82c709b613e40fb8069112a14842968e7a8017001400a800b002e003c00d802f0046213c37383df109a1eec339401b800a146c00a8009005e1b9c1ef80230ce619ec00d895e802f001428d80010856005c0c9802f07be3ec401186730cf6262400dc62b0061005e00d8012801f002c1e8802f0a36005437383df0cee19cc33d860b0c56372401881bd09b21cb4197839b132d002e0028013058e005441f8193001200bc0118925124624ac37385b31251000e002802913e2005400982c7000210ac01e8fcb0006064c004800b001e1a6c0028009002a00042158fcb132a014c33d862b1b92005c1e88962802f064c00a86c7005a12bc4c5400f800a27c40018193001200540148001085600f47e5800b0cea1a644ca86770b9e003c0028053005200f400982c7125e001400a800108563f2c33d862b1b92130c016897e801f00140298013058e000400a842b001a39cc2a0854513fe359c10e82571d460d6c76b87131ea207240df874321d6005c199800f1245002e00286770c02000400a842b001600cc01b8053178600d6002867b0c56005414e86090ce61914000842b006900de0028013058e2b6a019c00500260b1c00a828b15b5000e0028015000210ac014803d1f9619dc30082ed00260b1c001828b107e002c4484003800a0054000842b005200f47e5867b0c5618243398645053a014c0028013001a040400a82ed0002001c16385ab006600dc41f884b005a043c26184ab000638ea01bc00500260b1c00a800108560a5c4488035821e04c401d4033800a005417680010856211c14b88c88053001400a800108561e6c014803307ee156c1ee829700a62042019c005002a1e6c000842b0cee1804005882c805300144f8802900121aac000842b0a3600bc1ef8fb10ce619ec33a862b0d3200cc3b388328067001400982c7000210ac01887d30e861f32018c0151b923d947be4029800a004c00a879b05da0b1c000842b001a04043b8828b052e172c01181f904ba1dec27c8e58803f0bb400a4013800a165c00284910b2a005400f89fb000a007c0068797000a007c00a82df002a1f7c00989be804f0b7c00ac027002a295a013c0050052009c0258a86804f00145488027004a2a04000842b152a0f444ad802e805300345338005004e1f240128a81000210ac70f86730cfa00a4015c417005d00a600285971441009e0108a74802b0054004802705f6005400489bd002a199c0048fd3000a00a43e480150cce002401082e103aa24242cb81c309fe309c507810f1d0d00a600a8009004228a417089b0804f00140038fe2801300240264015800a008400680150f9204040138a870096165c542839f0956331c548802914b221d45388bc51222285c07784f900d100a63e48021001a00a452f890f14c6285427c810f03c6309c746402991061f2448f8c7900aa19dc50e8a1f0c1a163427c852109bd009e00287c9002a00840068d510b2e29b452e887900aa286a00ac005002a003467f8cc90b2e1f24080871b110613040ea802101de009c02883151c8d009e02a8a20802b2a543e4800d0202009c00a891f09fe11244414015800a1f2401082c7002a244441e8055120d00563e48883000a0004077836f0029009e0068a668043014c002401d804e2a0200dc005000216ac7648848802b)) (q (ReplayFast.packedGroup 3 0x19ec3ef8609025e043c38a4007800a014c65f8003800a0094002800b0012001c7f1800305f5002e0028019002a002c0798011001e015c00b82b300963f4a00cc00d002e0acc3ca8014802f002c002800300260b1c57280170cf618ac3398011001e000c00a800d051600645cc801d02ae007c5ec4019800a005c33d862b0ce619f4001800d0036006400fc003002a03cc6e482df037a0bec28d872d005e0f7c0188b18803700140078015002e0a2c0088003003e03cc0ab80350035007e00280170ce619f4001800d0033014c0158b86802f005c00c401b80a62f0200cc0050006004c1638015001a2b140798c7300a6) (ReplayFast.packedGroup 1 0x15ea00340018015113e001401281510006005469e8005000e004c00182c7000200542158bd305be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26621 : (runProg 6 (evenMask 217) (s26621,get4 s26621 0) p26621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h99 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s26621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4861 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,Z5300,Z974,Z974⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨Z3427,Z6905,Z3427,Z3427⟩⟩,⟨⟨Z267,(R Z4950 u90 90),Z267,Z267⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2423,Z6200,Z2423,Z2423⟩,⟨Z3722,Z7204,Z3722,Z3722⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5070 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2681,(R Z6494 u28 28),Z2681,Z2681⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7628 u116 116),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1888,Z5750,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6734,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4885 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u99 Z2226 99),Z6008,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3501,Z6988,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4975 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5426 u93 93),Z1358,Z1358⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6276 u104 104),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3775,Z7261,Z3775,Z3775⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5088 u84 84) u93 93),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1694 65),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2826,(R Z6548 u28 28),Z2826,Z2826⟩,⟨(R Z4288 u90 90),Z7719,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩,⟨⟨Z811,(R Z5190 u84 84),Z811,Z811⟩,⟨Z1956,(R Z5779 u117 117),Z1956,Z1956⟩,⟨Z3071,Z6795,Z3071,Z3071⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4907 u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R Z5346 u90 90),Z1115,Z1115⟩,⟨(R Z2264 u36 36),Z6060,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3569,Z7082,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z344 7),Z5018,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z5464,Z1391,Z1391⟩,⟨Z2560,Z6386,Z2560,Z2560⟩,⟨Z3833,Z7500,Z3833,Z3833⟩⟩,⟨⟨Z621,(R (R Z5112 u84 84) u93 93),Z621,Z621⟩,⟨(R u100 Z1741 100),(R Z5626 u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6594 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4388 u93 93),(R (R Z7759 u28 28) u104 104),(R Z4388 u93 93),(R Z4388 u93 93)⟩⟩,⟨⟨Z875,Z5212,Z875,Z875⟩,⟨(R u7 Z1993 7),Z5804,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6835,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4928,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1148 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6128,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3661,Z7124,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5046 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5502 u63 63) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2635,Z6440,Z2635,Z2635⟩,⟨(R Z3976 u76 76),(R Z7578 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u80 Z689 80),(R Z5146 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 (R u99 Z1794 99) 100),(R (R Z5652 u63 63) u127 127),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R u121 Z2950 121),Z6692,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4700⟩,⟨⟨Z922,Z5241,Z922,Z922⟩,⟨(R u57 Z2095 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z6884,Z3372,Z3372⟩,(R Z4829 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4865 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z982,(R (R (R Z5309 u63 63) u117 117) u127 127),Z982,Z982⟩,⟨Z2183,Z5976,Z2183,Z2183⟩,⟨Z3439,Z6926,Z3439,Z3439⟩⟩,⟨⟨Z287,Z4956,Z287,Z287⟩,⟨Z1235,(R Z5409 u90 90),Z1235,Z1235⟩,⟨Z2432,Z6224,Z2432,Z2432⟩,⟨Z3733,(R Z7217 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z493,(R (R (R Z5074 u84 84) u90 90) u93 93),Z493,Z493⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5549 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2735,Z6512,Z2735,Z2735⟩,⟨(R Z4192 u90 90),(R Z7638 u104 104),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R u80 Z787 80),(R Z5173 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1919 u109 109),Z5759,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3021 57),Z6739,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4889 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5331 u90 90) u93 93),Z1076,Z1076⟩,⟨Z2238,(R Z6022 u116 116),Z2238,Z2238⟩,⟨Z3509,(R Z6995 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z320 71),Z4982,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨(R (R Z2501 u104 104) u128 128),Z6350,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3784,Z7291,Z3784,Z3784⟩⟩,⟨⟨Z550,(R Z5097 u84 84),Z550,Z550⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5609 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2857,(R Z6556 u28 28),Z2857,Z2857⟩,⟨(R Z4308 u90 90),Z7729,(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5194 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1969,(R Z5783 u117 117),Z1969,Z1969⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6804 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4914 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),(R Z5350 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2269,Z6080,Z2269,Z2269⟩,⟨Z3606,Z7086,Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5023,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5476,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6400,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3858,Z7513,Z3858,Z3858⟩⟩,⟨⟨(R Z646 u93 93),(R Z5118 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u100 Z1749 100),Z5632,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6622 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4408 u93 93) u117 117),(R (R Z7764 u28 28) u116 116),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨Z884,(R Z5224 u93 93),Z884,Z884⟩,⟨(R u71 Z2019 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z6842 u28 28),Z3322,Z3322⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4936 u63 63) u127 127),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1195,(R (R Z5382 u90 90) u109 109),Z1195,Z1195⟩,⟨(R u126 Z2388 126),Z6148,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3675,(R (R Z7135 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z436,(R Z5051 u117 117),Z436,Z436⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u99 Z2656 99),Z6450,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7587,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨Z705,(R Z5151 u84 84),Z705,Z705⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5713 u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2954 121),(R Z6710 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z940,Z5258,Z940,Z940⟩,⟨(R u121 Z2117 121),Z5855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z6889,Z3378,Z3378⟩,(R (R Z4834 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4870 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z992 u28 28),(R Z5314 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2188,Z5984,Z2188,Z2188⟩,⟨Z3446,Z6960,Z3446,Z3446⟩⟩,⟨⟨Z294,Z4960,Z294,Z294⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6240,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3755,Z7234,Z3755,Z3755⟩⟩,⟨⟨Z514,(R (R Z5079 u84 84) u90 90),Z514,Z514⟩,⟨(R u80 Z1638 80),(R (R Z5563 u93 93) u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6524,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4256 u90 90),(R Z7651 u28 28),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩,⟨⟨(R u80 Z799 80),(R Z5180 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z6750,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4896 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5337 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2246,Z6032,Z2246,Z2246⟩,⟨Z3522,Z7039,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z331 71),(R Z4987 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5102 u84 84) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1718,Z5614,Z1718,Z1718⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z6564 u28 28) u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4328,(R (R Z7739 u28 28) u116 116),Z4328,Z4328⟩⟩,⟨⟨(R u65 Z849 65),(R Z5199 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u104 104),(R Z5793 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3120 u128 128),Z6814,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4918 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5367 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2274,(R Z6094 u116 116),Z2274,Z2274⟩,⟨Z3611,Z7096,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z389 1),Z5027,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2607 u116 116),Z6408,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3862,(R (R Z7529 u28 28) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5122 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u100 Z1753 100),(R Z5639 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6668 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z7810 u104 104) u116 116),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨Z909,(R Z5230 u93 93),Z909,Z909⟩,⟨Z2044,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2044,Z2044⟩,⟨Z3337,Z6870,Z3337,Z3337⟩,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4941 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,(R Z5387 u90 90),Z1205,Z1205⟩,⟨(R u126 Z2394 126),Z6168,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3696,(R Z7158 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z454,(R Z5058 u84 84),Z454,Z454⟩,⟨Z1553,(R Z5518 u93 93),Z1553,Z1553⟩,⟨Z2667,Z6460,Z2667,Z2667⟩,⟨Z4116,(R (R Z7592 u28 28) u104 104),Z4116,Z4116⟩⟩,⟨⟨(R u7 Z722 7),(R Z5155 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2958 121),Z6718,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4736 u76 76)⟩,⟨⟨Z958,Z5268,Z958,Z958⟩,⟨Z2136,(R (R Z5862 u63 63) u127 127),Z2136,Z2136⟩,⟨Z3385,Z6893,Z3385,Z3385⟩,(R Z4850 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4874 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5319 u90 90) u109 109),Z1044,Z1044⟩,⟨(R u99 Z2217 99),(R Z5992 u28 28),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩,⟨⟨Z298,(R (R Z4965 u63 63) u127 127),Z298,Z298⟩,⟨(R u30 Z1293 30),(R Z5418 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2454,(R Z6254 u28 28),Z2454,Z2454⟩,⟨Z3759,(R Z7251 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z531,(R (R Z5083 u84 84) u90 90),Z531,Z531⟩,⟨Z1659,(R Z5578 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2815 126),Z6532,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4277 u90 90),(R (R Z7692 u28 28) u104 104),(R Z4277 u90 90),(R Z4277 u90 90)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5184 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1937,(R (R Z5773 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u121 Z3058 121),Z6760,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R Z5342 u90 90),Z1106,Z1106⟩,⟨Z2254,Z6048,Z2254,Z2254⟩,⟨Z3547,Z7049,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z337 7),(R Z5013 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨(R u121 Z2542 121),Z6370,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3824,(R Z7491 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z606,(R (R (R Z5107 u84 84) u93 93) u109 109),Z606,Z606⟩,⟨(R Z1735 u36 36),Z5620,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2884,Z6580,Z2884,Z2884⟩,⟨Z4360,(R (R Z7746 u28 28) u116 116),Z4360,Z4360⟩⟩,⟨⟨(R u65 Z856 65),(R Z5205 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z5799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z6818,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4790 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4923 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5373 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2285 100),Z6114,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3635,(R Z7105 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z418 65),(R Z5038 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1455 30),Z5494,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2612 u116 116),Z6428,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3868,Z7561,Z3868,Z3868⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1757,Z5644,Z1757,Z1757⟩,⟨(R u57 Z2946 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4548,(R (R Z7846 u104 104) u116 116),Z4548,Z4548⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),Z5840,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3353,(R Z6879 u116 116),Z3353,Z3353⟩,(R (R Z4817 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1223,Z1223⟩,⟨Z2403,Z6188,Z2403,Z2403⟩,⟨Z3713,Z7171,Z3713,Z3713⟩⟩,⟨⟨Z473,(R (R Z5065 u84 84) u109 109),Z473,Z473⟩,⟨(R Z1577 u63 63),(R (R Z5534 u93 93) u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2673,Z6480,Z2673,Z2673⟩,⟨(R Z4137 u84 84),(R Z7596 u28 28),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5159 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1876,Z5733,Z1876,Z1876⟩,⟨(R u121 Z2962 121),(R Z6726 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4745 u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5278,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5872 u63 63) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3413,Z6898,Z3413,Z3413⟩,(R Z4856 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4862 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z5301,Z976,Z976⟩,⟨Z2175,Z5966,Z2175,Z2175⟩,⟨Z3428,Z6906,Z3428,Z3428⟩⟩,⟨⟨Z268,(R (R (R Z4951 u63 63) u90 90) u127 127),Z268,Z268⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5405 u90 90),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2425 u63 63),Z6212,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3725,(R Z7205 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5071 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5542 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2684,(R Z6496 u28 28),Z2684,Z2684⟩,⟨(R Z4179 u84 84),(R Z7632 u116 116),(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5169 u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6735,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4886 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5327 u90 90) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u99 Z2230 99),(R Z6010 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3503,(R Z6990 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z316 7),(R Z4977 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u80 Z2484 80),Z6284,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3776,(R (R Z7285 u104 104) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5091 u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1695 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,(R (R Z6550 u28 28) u104 104),Z2837,Z2837⟩,⟨(R Z4292 u90 90),(R Z7723 u104 104),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z5780,Z1957,Z1957⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6796 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4908 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5347 u90 90),Z1118,Z1118⟩,⟨(R Z2266 u36 36),(R Z6062 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3570,Z7083,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z361 71),Z5019,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,(R Z5469 u117 117),Z1392,Z1392⟩,⟨Z2564,Z6392,Z2564,Z2564⟩,⟨Z3835,Z7503,Z3835,Z3835⟩⟩,⟨⟨Z623,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z623,Z623⟩,⟨Z1743,(R Z5627 u109 109),Z1743,Z1743⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6596 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4392 u93 93) u109 109),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨Z877,(R Z5214 u109 109),Z877,Z877⟩,⟨(R u7 Z1997 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6836,Z3318,Z3318⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4930,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1149 7),(R Z5379 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3663,(R Z7126 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z428 65),(R Z5047 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2637 u35 35),(R Z6442 u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7584,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z5710,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R u121 Z2951 121),Z6700,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z926,Z5244,Z926,Z926⟩,⟨(R u57 Z2097 57),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,Z6885,Z3373,Z3373⟩,(R Z4831 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4866 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z5310,Z983,Z983⟩,⟨Z2185,Z5978,Z2185,Z2185⟩,⟨Z3441,(R Z6949 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z290,Z4957,Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z5410 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2434,(R Z6226 u116 116),Z2434,Z2434⟩,⟨Z3735,Z7223,Z3735,Z3735⟩⟩,⟨⟨Z496,(R (R Z5075 u84 84) u90 90),Z496,Z496⟩,⟨Z1606,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6514 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4197 u93 93),Z7639,(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5174 u84 84) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1920 u117 117),(R (R Z5760 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),Z6744,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4892 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,(R (R Z5333 u90 90) u93 93),Z1077,Z1077⟩,⟨Z2242,(R Z6024 u116 116),Z2242,Z2242⟩,⟨Z3517,(R (R Z6996 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z322 71),Z4984,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨Z2507,Z6352,Z2507,Z2507⟩,⟨Z3786,Z7308,Z3786,Z3786⟩⟩,⟨⟨Z555,(R (R Z5098 u84 84) u117 117),Z555,Z555⟩,⟨(R u65 Z1703 65),Z5611,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6558 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7735 u28 28),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5195 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1971 u104 104),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3107,Z6805,Z3107,Z3107⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4915 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2270 100),(R Z6082 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3608,Z7091,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z366 71),Z5024,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5478,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6402,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3859,Z7518,Z3859,Z3859⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5119 u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1750 100),Z5633,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6656 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4412 u93 93),(R Z7765 u28 28),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩,⟨⟨Z885,(R Z5225 u93 93),Z885,Z885⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5818 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3323,(R Z6844 u28 28),Z3323,Z3323⟩,(R Z4800 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4937 u90 90),Z194,Z194⟩,⟨Z1197,(R Z5383 u90 90),Z1197,Z1197⟩,⟨(R u126 Z2390 126),(R Z6152 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3689,Z7141,Z3689,Z3689⟩⟩,⟨⟨Z440,(R (R (R Z5053 u63 63) u117 117) u127 127),Z440,Z440⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5514 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u99 Z2658 99),Z6452,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨(R Z4060 u90 90),(R Z7588 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5152 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 (R u99 Z1846 99) 100),Z5714,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R u121 Z2955 121),(R Z6712 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨(R u121 Z2119 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z6890,Z3380,Z3380⟩,(R Z4835 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4871 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z994 u28 28),(R Z5316 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z295,Z4961,Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5415 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6244,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3756,(R Z7238 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z515,(R (R (R Z5080 u84 84) u90 90) u109 109),Z515,Z515⟩,⟨(R u80 Z1640 80),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2809 126),(R Z6526 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7685 u116 116),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨(R u80 Z800 80),(R Z5181 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1925,(R Z5770 u117 117),Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z6751,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5338 u90 90) u93 93),Z1088,Z1088⟩,⟨Z2248,Z6036,Z2248,Z2248⟩,⟨Z3524,Z7040,Z3524,Z3524⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5002,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1376,Z5455,Z1376,Z1376⟩,⟨(R u57 Z2524 57),(R Z6362 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3805,(R (R Z7360 u28 28) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5104 u84 84) u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1720,(R (R Z5616 u63 63) u127 127),Z1720,Z1720⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6566 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4340 u109 109),(R Z7740 u28 28),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5201 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1975,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1975,Z1975⟩,⟨(R Z3121 u116 116),Z6815,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5368 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2276 100),(R Z6096 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3613,(R Z7097 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5028 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2608 u116 116),(R Z6410 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3863,Z7535,Z3863,Z3863⟩⟩,⟨⟨Z652,(R (R Z5123 u84 84) u117 117),Z652,Z652⟩,⟨(R u100 Z1754 100),Z5640,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2939 57),Z6672,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4448,(R Z7840 u116 116),Z4448,Z4448⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5231 u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2052 u36 36),(R (R Z5832 u109 109) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3339,(R Z6874 u104 104),Z3339,Z3339⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4942 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1206,(R Z5388 u90 90),Z1206,Z1206⟩,⟨(R Z2396 u109 109),Z6172,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3707,(R (R Z7165 u104 104) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z456,(R (R Z5059 u84 84) u93 93),Z456,Z456⟩,⟨Z1554,(R Z5519 u93 93),Z1554,Z1554⟩,⟨Z2668,Z6464,Z2668,Z2668⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7593 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5727 u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2959 121),Z6719,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4738 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5270,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2151,Z5866,Z2151,Z2151⟩,⟨Z3386,Z6895,Z3386,Z3386⟩,(R Z4852 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5321 u90 90),Z1046,Z1046⟩,⟨(R u99 Z2220 99),Z5994,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3495,Z6978,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z304 7),(R Z4966 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1305 30),(R Z5420 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2459,(R Z6256 u28 28),Z2459,Z2459⟩,⟨Z3760,(R Z7253 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z535,(R (R Z5085 u84 84) u90 90),Z535,Z535⟩,⟨(R u1 Z1666 1),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2816 126),(R Z6534 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4279 u90 90),(R Z7693 u28 28),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5185 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5774,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R Z6762 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4904 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5343 u90 90),Z1108,Z1108⟩,⟨Z2255,Z6052,Z2255,Z2255⟩,⟨Z3550,(R Z7051 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z338 7),Z5015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,Z5461,Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3825,Z7492,Z3825,Z3825⟩⟩,⟨⟨Z609,(R (R Z5108 u84 84) u93 93),Z609,Z609⟩,⟨(R Z1738 u36 36),(R Z5621 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2885,(R Z6584 u104 104),Z2885,Z2885⟩,⟨(R (R Z4367 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨Z859,(R Z5206 u90 90),Z859,Z859⟩,⟨(R u7 Z1986 7),Z5800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),(R Z6819 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4791 u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5375 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2291 u76 76),Z6120,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3637,Z7107,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z421 65),Z5039,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5498 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2613,(R Z6430 u104 104),Z2613,Z2613⟩,⟨Z3875,(R Z7562 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5140 u84 84) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1758,(R (R Z5646 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u57 Z2947 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4552 u63 63) u127 127),(R Z7849 u116 116),(R (R Z4552 u63 63) u127 127),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5237,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨Z3355,(R Z6881 u116 116),Z3355,Z3355⟩,(R (R (R Z4818 u76 76) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4947 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1224,(R Z5397 u90 90),Z1224,Z1224⟩,⟨Z2405,Z6192,Z2405,Z2405⟩,⟨Z3715,(R Z7172 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z484,(R Z5066 u84 84),Z484,Z484⟩,⟨(R Z1578 u63 63),(R Z5537 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2675,Z6484,Z2675,Z2675⟩,⟨(R Z4139 u84 84),Z7619,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5160 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1877,Z5741,Z1877,Z1877⟩,⟨(R u121 Z2963 121),(R Z6729 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4746 u76 76)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5284 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5954,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3422,(R Z6899 u116 116),Z3422,Z3422⟩,(R Z4857 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4863 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,(R (R Z5302 u63 63) u127 127),Z977,Z977⟩,⟨Z2177,Z5968,Z2177,Z2177⟩,⟨Z3430,Z6913,Z3430,Z3430⟩⟩,⟨⟨Z269,(R Z4952 u93 93),Z269,Z269⟩,⟨(R Z1232 u87 87),(R Z5406 u90 90),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2426 u63 63),(R Z6216 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3729,Z7211,Z3729,Z3729⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5547 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2689 u36 36),Z6500,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨(R Z4180 u84 84),(R Z7633 u28 28),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5755,Z1894,Z1894⟩,⟨Z3018,Z6737,Z3018,Z3018⟩,(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4887 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5329 u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 Z2232 99),(R Z6012 u104 104),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3505,(R Z6992 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2487 80),(R Z6288 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3780,Z7287,Z3780,Z3780⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5095 u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5598,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2838,(R (R Z6552 u28 28) u104 104),Z2838,Z2838⟩,⟨(R (R Z4300 u90 90) u117 117),Z7727,(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,Z5781,Z1959,Z1959⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6797,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4911 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,(R (R Z5348 u90 90) u117 117),Z1121,Z1121⟩,⟨(R Z2267 u36 36),(R Z6064 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3572,Z7084,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5020 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1393,Z5470,Z1393,Z1393⟩,⟨Z2576,(R Z6394 u116 116),Z2576,Z2576⟩,⟨Z3840,Z7508,Z3840,Z3840⟩⟩,⟨⟨Z625,(R Z5116 u84 84),Z625,Z625⟩,⟨Z1744,(R Z5629 u109 109),Z1744,Z1744⟩,⟨(R (R Z2904 u54 54) u64 64),Z6600,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4400 u93 93),(R (R Z7762 u28 28) u104 104),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩,⟨⟨Z879,Z5216,Z879,Z879⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5810 u63 63) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3319,(R Z6837 u116 116),Z3319,Z3319⟩,(R (R Z4796 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4931,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1182,(R Z5380 u90 90),Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6132 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3665,(R Z7129 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z430 65),Z5048,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5507 u63 63) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u99 Z2651 99),(R Z6444 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨(R (R Z3996 u76 76) u93 93),Z7585,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨(R u80 Z693 80),(R Z5148 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 (R u99 Z1797 99) 100),Z5711,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R u121 Z2952 121),(R Z6704 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4716 u117 117)⟩,⟨⟨Z935,Z5245,Z935,Z935⟩,⟨(R u57 Z2099 57),(R (R Z5851 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z986,(R (R Z5311 u63 63) u127 127),Z986,Z986⟩,⟨Z2186,Z5980,Z2186,Z2186⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨Z292,(R Z4958 u109 109),Z292,Z292⟩,⟨(R u57 Z1248 57),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6228 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3737,(R Z7225 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z499,(R (R Z5077 u84 84) u90 90),Z499,Z499⟩,⟨(R u30 Z1608 30),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6516 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4200 u93 93),(R Z7643 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u80 Z794 80),(R Z5176 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5763 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6745,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4893 u63 63) u76 76) u127 127),Z35,Z35⟩,⟨Z1079,(R (R Z5335 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2243,Z6028,Z2243,Z2243⟩,⟨Z3519,(R (R Z6999 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z324 71),Z4985,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,Z7309,Z3789,Z3789⟩⟩,⟨⟨Z561,(R Z5099 u84 84),Z561,Z561⟩,⟨(R u65 Z1704 65),Z5612,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6560 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4313 u93 93),(R (R Z7736 u28 28) u104 104),(R Z4313 u93 93),(R Z4313 u93 93)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5197 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1972 u104 104),Z5786,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6807,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4916 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R Z5364 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2271,(R Z6084 u104 104),Z2271,Z2271⟩,⟨Z3609,Z7092,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5025 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5480 u63 63) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6404,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3860,(R Z7520 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5120 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1751 100),(R Z5634 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6660,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4416 u93 93),(R (R Z7766 u28 28) u116 116),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩,⟨⟨Z887,(R (R Z5227 u93 93) u109 109),Z887,Z887⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5819 u109 109) u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3326,(R (R Z6846 u28 28) u116 116),Z3326,Z3326⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4938 u90 90) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,(R Z5384 u90 90),Z1200,Z1200⟩,⟨(R u126 Z2391 126),(R Z6162 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3690,Z7146,Z3690,Z3690⟩⟩,⟨⟨Z452,(R (R Z5055 u63 63) u127 127),Z452,Z452⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5516 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u99 Z2659 99),(R Z6454 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨(R Z4068 u93 93),(R Z7589 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5153 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 (R u99 Z1848 99) 100),(R (R Z5716 u63 63) u127 127),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4734 u76 76)⟩,⟨⟨Z942,(R Z5260 u109 109),Z942,Z942⟩,⟨(R u121 Z2125 121),Z5860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4872 u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5317 u90 90),Z1023,Z1023⟩,⟨Z2196,Z5988,Z2196,Z2196⟩,⟨Z3449,(R Z6969 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z296,(R Z4962 u117 117),Z296,Z296⟩,⟨(R u121 Z1277 121),(R (R (R Z5416 u63 63) u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2452 u127 127),Z6248,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3757,Z7244,Z3757,Z3757⟩⟩,⟨⟨Z517,(R (R Z5081 u84 84) u90 90),Z517,Z517⟩,⟨(R u80 Z1649 80),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2812 126),(R Z6528 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4272 u90 90),(R Z7689 u28 28),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1928,Z5771,Z1928,Z1928⟩,⟨(R u121 Z3047 121),Z6753,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4763 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z1103,Z1103⟩,⟨Z2249,Z6040,Z2249,Z2249⟩,⟨Z3545,Z7042,Z3545,Z3545⟩⟩,⟨⟨Z334,Z5010,Z334,Z334⟩,⟨Z1377,(R Z5456 u109 109),Z1377,Z1377⟩,⟨(R u121 Z2535 121),(R Z6364 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3806,Z7489,Z3806,Z3806⟩⟩,⟨⟨Z599,(R (R Z5105 u84 84) u93 93),Z599,Z599⟩,⟨Z1729,Z5618,Z1729,Z1729⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6568 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4356 u117 117),(R Z7742 u28 28),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5202 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u104 104),Z5796,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6816 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5370 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2279 100),Z6100,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3620,Z7103,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5032 u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1449 30),(R Z5490 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2610 u116 116),(R Z6412 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3864,(R Z7544 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z657,(R Z5124 u84 84),Z657,Z657⟩,⟨Z1755,(R (R Z5642 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2940 57),(R Z6676 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4464,(R (R Z7844 u104 104) u116 116),Z4464,Z4464⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5232 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2053 u36 36),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3351,(R (R Z6876 u104 104) u116 116),Z3351,Z3351⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4943 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R (R (R Z5389 u63 63) u90 90) u127 127),Z1207,Z1207⟩,⟨Z2401,Z6180,Z2401,Z2401⟩,⟨Z3708,Z7167,Z3708,Z3708⟩⟩,⟨⟨Z459,(R Z5060 u84 84),Z459,Z459⟩,⟨Z1574,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1574,Z1574⟩,⟨Z2670,Z6472,Z2670,Z2670⟩,⟨(R Z4131 u84 84),(R Z7594 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5157 u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R (R Z5728 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6720,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4741 u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5271,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5868 u63 63) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,(R Z6896 u104 104),Z3388,Z3388⟩,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R Z5322 u90 90),Z1047,Z1047⟩,⟨(R u99 Z2223 99),Z5996,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3498,(R Z6982 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z306 7),(R Z4968 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5423 u93 93) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6260,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3762,(R (R Z7255 u28 28) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z538,(R (R Z5086 u84 84) u90 90),Z538,Z538⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5581 u93 93) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2818 126),(R Z6536 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4280 u90 90),(R (R Z7695 u28 28) u116 116),(R Z4280 u90 90),(R Z4280 u90 90)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5777,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z6793,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4905 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5344 u90 90) u109 109),Z1112,Z1112⟩,⟨Z2258,Z6056,Z2258,Z2258⟩,⟨Z3564,Z7055,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z340 7),Z5016,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R u121 Z2548 121),(R Z6382 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3829,Z7497,Z3829,Z3829⟩⟩,⟨⟨Z615,(R (R Z5110 u84 84) u93 93),Z615,Z615⟩,⟨(R u100 Z1739 100),Z5622,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2888,Z6588,Z2888,Z2888⟩,⟨(R Z4380 u93 93),(R Z7755 u28 28),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨Z864,(R (R (R Z5207 u63 63) u90 90) u127 127),Z864,Z864⟩,⟨(R u7 Z1987 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3205 126),Z6825,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨Z158,Z4926,Z158,Z158⟩,⟨(R u7 Z1145 7),(R Z5376 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3639,Z7114,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z422 65),(R Z5043 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5499 u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2620,(R Z6432 u104 104),Z2620,Z2620⟩,⟨Z3881,(R Z7566 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u80 Z682 80),(R Z5142 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1763,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6686 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7851 u116 116),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨Z917,Z5238,Z917,Z917⟩,⟨(R u57 Z2086 57),(R (R Z5842 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z6882,Z3357,Z3357⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4948 u90 90) u117 117),Z247,Z247⟩,⟨Z1228,(R Z5398 u90 90),Z1228,Z1228⟩,⟨Z2406,(R Z6194 u28 28),Z2406,Z2406⟩,⟨Z3716,Z7184,Z3716,Z3716⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5067 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1579 u63 63),(R (R Z5538 u93 93) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2677,(R Z6486 u116 116),Z2677,Z2677⟩,⟨(R Z4140 u84 84),(R Z7623 u104 104),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5163 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2964 121),Z6731,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z971,Z5292,Z971,Z971⟩,⟨Z2164,Z5956,Z2164,Z2164⟩,⟨Z3424,Z6900,Z3424,Z3424⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4864 u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z980,(R (R Z5306 u63 63) u127 127),Z980,Z980⟩,⟨Z2180,Z5974,Z2180,Z2180⟩,⟨Z3437,Z6918,Z3437,Z3437⟩⟩,⟨⟨Z270,Z4955,Z270,Z270⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2427 u63 63),Z6220,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3732,(R Z7213 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5548 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2692 u36 36),Z6502,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),Z7637,(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5172 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5758,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z6738 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5330 u90 90) u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u99 Z2233 99),Z6020,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3506,(R Z6993 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z318 71),Z4981,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),Z5433,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2493 80),Z6292,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3782,(R Z7288 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z548,(R Z5096 u84 84),Z548,Z548⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5607 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2850 u63 63),(R Z6554 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4304 u90 90),(R Z7728 u116 116),(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5193 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R (R Z5782 u63 63) u127 127),Z1968,Z1968⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6802,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4912 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),(R Z5349 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2268 u36 36),Z6068,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3579,(R Z7085 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z363 71),(R Z5021 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R (R Z5472 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6396 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3854,(R Z7512 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z626,(R Z5117 u84 84),Z626,Z626⟩,⟨Z1746,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1746,Z1746⟩,⟨Z2908,Z6608,Z2908,Z2908⟩,⟨(R Z4404 u93 93),(R Z7763 u28 28),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩,⟨⟨Z882,(R (R Z5221 u63 63) u127 127),Z882,Z882⟩,⟨(R u71 Z2018 71),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z6839 u28 28),Z3321,Z3321⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4934,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1193,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1193,Z1193⟩,⟨(R u126 Z2386 126),Z6136,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3672,(R Z7133 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5050 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5508 u63 63) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u99 Z2655 99),Z6448,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨(R Z4012 u76 76),(R Z7586 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z703 u94 94),(R Z5150 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z5712,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R u121 Z2953 121),Z6708,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4725 u63 63) u127 127)⟩,⟨⟨Z938,(R (R Z5246 u63 63) u127 127),Z938,Z938⟩,⟨(R u121 Z2112 121),Z5854,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4869 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R (R Z5313 u90 90) u93 93),Z989,Z989⟩,⟨Z2187,Z5982,Z2187,Z2187⟩,⟨Z3445,(R Z6957 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z293,Z4959,Z293,Z293⟩,⟨(R u57 Z1250 57),(R (R Z5412 u90 90) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2449 u109 109),Z6232,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3754,Z7227,Z3754,Z3754⟩⟩,⟨⟨Z503,(R (R Z5078 u84 84) u90 90),Z503,Z503⟩,⟨Z1637,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1637,Z1637⟩,⟨(R (R Z2743 u54 54) u61 61),Z6518,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4248,(R (R Z7650 u28 28) u116 116),Z4248,Z4248⟩⟩,⟨⟨(R u80 Z798 80),(R Z5178 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5768,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R Z6746 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4759 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4895 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1081 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,⟨Z3521,(R Z7000 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z326 71),Z4986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R (R Z5442 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u57 Z2512 57),Z6358,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3800,Z7316,Z3800,Z3800⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1712,(R Z5613 u117 117),Z1712,Z1712⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z6562 u28 28) u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4316 u93 93),(R Z7738 u28 28),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5198 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u104 104),(R (R Z5787 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6808 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4917 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),(R Z5366 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2273 100),Z6092,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3610,(R Z7093 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z387,Z5026,Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5483 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2605,Z6406,Z2605,Z2605⟩,⟨Z3861,(R Z7525 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5121 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u100 Z1752 100),Z5638,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6664,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7768 u28 28) u116 116),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨Z897,(R Z5228 u93 93),Z897,Z897⟩,⟨(R u71 Z2023 71),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R Z5385 u90 90),Z1203,Z1203⟩,⟨(R u126 Z2393 126),(R Z6164 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3691,(R Z7147 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z453,(R (R Z5057 u84 84) u90 90),Z453,Z453⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5517 u93 93) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2661 u116 116),(R Z6456 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4084,(R Z7591 u28 28),Z4084,Z4084⟩⟩,⟨⟨(R u7 Z720 7),(R Z5154 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 (R u99 Z1853 99) 100),Z5722,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z943,(R (R Z5267 u63 63) u127 127),Z943,Z943⟩,⟨(R Z2131 u109 109),(R (R Z5861 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3384,Z6892,Z3384,Z3384⟩,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4873 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z5318 u90 90),Z1032,Z1032⟩,⟨Z2212,(R Z5990 u28 28),Z2212,Z2212⟩,⟨Z3488,(R Z6972 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z297,Z4963,Z297,Z297⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6252,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3758,(R Z7246 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z519,(R (R Z5082 u84 84) u90 90),Z519,Z519⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2813 126),Z6530,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4276 u90 90),(R Z7691 u28 28),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5183 u84 84) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z6754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5341 u90 90),Z1105,Z1105⟩,⟨Z2252,Z6046,Z2252,Z2252⟩,⟨Z3546,(R Z7043 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z335 7),Z5012,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,Z5457,Z1379,Z1379⟩,⟨(R u121 Z2541 121),Z6368,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3823,Z7490,Z3823,Z3823⟩⟩,⟨⟨Z603,(R (R Z5106 u84 84) u93 93),Z603,Z603⟩,⟨(R Z1734 u36 36),Z5619,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2878,Z6572,Z2878,Z2878⟩,⟨Z4359,(R (R Z7743 u28 28) u104 104),Z4359,Z4359⟩⟩,⟨⟨(R u65 Z854 65),(R Z5203 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R Z5798 u117 117),Z1977,Z1977⟩,⟨(R u126 Z3197 126),Z6817,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2282 100),Z6104,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3633,Z7104,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z415 65),(R Z5033 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),(R (R Z5493 u63 63) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2611,Z6416,Z2611,Z2611⟩,⟨Z3866,(R (R Z7559 u104 104) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u30 Z660 30),(R Z5125 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1756,(R Z5643 u117 117),Z1756,Z1756⟩,⟨(R u57 Z2945 57),(R Z6680 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4524 u109 109),(R Z7845 u104 104),(R Z4524 u109 109),(R Z4524 u109 109)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5233 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2054,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2054,Z2054⟩,⟨Z3352,Z6878,Z3352,Z3352⟩,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4945 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R Z5392 u90 90) u109 109),Z1222,Z1222⟩,⟨Z2402,Z6184,Z2402,Z2402⟩,⟨Z3712,(R Z7168 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z462,(R Z5063 u84 84),Z462,Z462⟩,⟨(R Z1575 u63 63),(R Z5532 u93 93),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2671,(R Z6476 u104 104),Z2671,Z2671⟩,⟨(R (R Z4136 u84 84) u93 93),(R (R Z7595 u28 28) u116 116),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5158 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1874,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1874,Z1874⟩,⟨(R u121 Z2961 121),(R Z6721 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4742 u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5275,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3390,Z6897,Z3390,Z3390⟩,(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4884 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5324 u90 90),Z1049,Z1049⟩,⟨(R u99 Z2224 99),Z5998,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3500,(R Z6987 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z314 7),(R Z4969 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,(R Z5425 u93 93),Z1341,Z1341⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6272,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3763,(R Z7256 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z6538 u28 28),Z2825,Z2825⟩,⟨(R (R Z4284 u90 90) u109 109),(R Z7696 u28 28),(R (R Z4284 u90 90) u109 109),(R (R Z4284 u90 90) u109 109)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1955,(R (R Z5778 u63 63) u127 127),Z1955,Z1955⟩,⟨(R Z3069 u127 127),Z6794,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4906 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5345 u90 90),Z1114,Z1114⟩,⟨Z2261,Z6058,Z2261,Z2261⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z341 7),(R Z5017 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R (R Z5463 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2556 u117 117),(R Z6384 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3830,(R Z7499 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z620,(R (R (R Z5111 u84 84) u93 93) u117 117),Z620,Z620⟩,⟨(R u100 Z1740 100),(R (R Z5624 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2897,Z6592,Z2897,Z2897⟩,⟨(R Z4384 u93 93),(R (R Z7757 u28 28) u116 116),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩,⟨⟨Z873,(R Z5208 u93 93),Z873,Z873⟩,⟨(R u7 Z1992 7),Z5802,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),(R Z6829 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,Z4927,Z162,Z162⟩,⟨(R u7 Z1146 7),(R Z5377 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,Z6126,Z2313,Z2313⟩,⟨Z3641,(R Z7118 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z424 65),Z5044,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5500,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2634 u35 35),Z6436,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨(R Z3918 u93 93),(R Z7568 u28 28),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨Z683,(R Z5143 u84 84),Z683,Z683⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5650,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R u121 Z2949 121),(R Z6688 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4696 u117 117),(R Z7852 u116 116),(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩,⟨⟨Z919,(R Z5239 u109 109),Z919,Z919⟩,⟨(R u57 Z2089 57),(R Z5843 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z6883 u116 116),Z3359,Z3359⟩,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨Z259,(R Z4949 u90 90),Z259,Z259⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5401 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2412,(R Z6196 u28 28),Z2412,Z2412⟩,⟨Z3719,Z7203,Z3719,Z3719⟩⟩,⟨⟨(R Z488 u76 76),(R Z5068 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1585,(R Z5540 u93 93),Z1585,Z1585⟩,⟨Z2679,Z6492,Z2679,Z2679⟩,⟨(R Z4172 u84 84),Z7627,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1885,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6732,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4748 u76 76)⟩,⟨⟨Z973,Z5296,Z973,Z973⟩,⟨Z2166,Z5960,Z2166,Z2166⟩,⟨Z3425,Z6903,Z3425,Z3425⟩,(R Z4859 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26621 ok26621)
