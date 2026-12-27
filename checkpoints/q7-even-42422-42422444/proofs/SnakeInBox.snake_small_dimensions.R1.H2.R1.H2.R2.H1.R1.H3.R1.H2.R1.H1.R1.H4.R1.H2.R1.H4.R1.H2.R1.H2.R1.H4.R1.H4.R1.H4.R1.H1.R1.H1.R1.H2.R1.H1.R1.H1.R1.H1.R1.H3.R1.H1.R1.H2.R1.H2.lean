import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s18214 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265105209906579554348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 12348882952) (lf 11745452199) (lf 11745452199)) (lf 1818778) (lf 3490145)) (node (node (lf 1302663) (lf 15033172026) (lf 1302663) (lf 1302663)) (node (lf 4094124061) (lf 720657309608706068) (lf 4094124061) (lf 4094124061)) (lf 1071983720075411622) (lf 13422878792)) (node (node (lf 1269787) (lf 8855464088253328293964) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 855785095008075808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419363505) (lf 963880277192015896)) (node (node (lf 12013854883) (lf 891794094777597960) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 855780693203468336) (lf 7449731147) (lf 7449731147)) (lf 3482023) (lf 10469457948))) (node (node (node (lf 1409392645) (lf 12214288438) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 111056043720712) (lf 106114751766673) (lf 106114751766673)) (lf 53332690018385) (lf 3391859)) (node (node (lf 11879587985) (lf 8265105220901695832128) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047702576) (lf 828750302432985110) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 66527500738633) (lf 1117024658043895920)) (node (node (lf 88521223397517) (lf 136353804124246) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874311) (lf 91266444738596) (lf 57729796874311) (lf 57729796874311)) (lf 958565) (lf 1117010363385823256)) (node (node (lf 1035927981061849222) (lf 720660604922314760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553310987325458780586000) (lf 999917876880851032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927) (lf 109961632350236))) (node (node (node (lf 40133852274697) (lf 8412679167994082541622) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282388627) (lf 7969669056758351577100) (lf 12282388627) (lf 12282388627)) (lf 6913040483) (lf 3506557)) (node (node (lf 10537312403) (lf 918844282260521032) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 891813891356016662) (lf 5033746499) (lf 5033746499)) (lf 7584194661) (lf 1116978477548142616)) (node (node (lf 10805829783) (lf 9150666050922397696102) (lf 10805829783) (lf 10805829783)) (node (lf 119310502125765) (lf 6979977252) (lf 119310502125765) (lf 119310502125765)) (lf 13872496543863466164312) (lf 868376)) (node (node (lf 783720904639398026) (lf 93461307228168) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110881943) (lf 8191327255104513048646) (lf 122610110881943) (lf 122610110881943)) (lf 3457325) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 1008911876090232890) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 882782498147827724) (lf 135802102669479) (lf 135802102669479)) (lf 130307497681093) (lf 864785695783780396)) (node (node (lf 819742003734659206) (lf 9150611991234194735176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13758931139) (lf 720660608143589402) (lf 13758931139) (lf 13758931139)) (lf 62129856929839) (lf 105557411708952)) (node (node (lf 87046200935750735069642768) (lf 666609712007053320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 100344827939107644646129676) (lf 8191246172719034187814) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 761917) (lf 7527091322972686172188)) (node (node (lf 96768634470540) (lf 792726996127137800) (lf 96768634470540) (lf 96768634470540)) (lf 53332287234073) (lf 3260743) (lf 8412580083304722071596)))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 104460584468488) (lf 16040452263) (lf 16040452263)) (lf 6241755165) (lf 3424613)) (node (node (lf 1695903) (lf 16107044922) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 828759098391920660) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 13691347020)) (node (node (lf 18143888236565) (lf 1117004865827848268) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 7305793446681575456800) (lf 127008023044291) (lf 127008023044291)) (lf 140753663541424) (lf 1080973869248479256)) (node (node (lf 1017911383730471075) (lf 720658405899026440) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 16040714443) (lf 1071953475720249392) (lf 16040714443) (lf 16040714443)) (lf 3195149) (lf 8265006121918684200988))) (node (node (node (lf 10000375941) (lf 7896107283534492270646) (lf 10000375941) (lf 10000375941)) (node (lf 864788446912544912) (lf 6979977224) (lf 864788446912544912) (lf 864788446912544912)) (lf 12986944728738600517712) (lf 3424633)) (node (node (lf 1812111379) (lf 8412724209487914467392) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389089) (lf 747680004066017302) (lf 106115691389089) (lf 106115691389089)) (lf 8121098345) (lf 774704900767711256)) (node (node (lf 86321998758028) (lf 15033253984) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259986953) (lf 855780690384781348) (lf 57729259986953) (lf 57729259986953)) (lf 8121147447) (lf 123152416636952)) (node (node (lf 7046750245) (lf 891797393312530440) (lf 7046750245) (lf 7046750245)) (node (lf 14564237461) (lf 7305793463174249873470) (lf 14564237461) (lf 14564237461)) (lf 3162395) (lf 8412679153700431380508))) (node (node (node (lf 221195) (lf 8486511180285328752694) (lf 221195) (lf 221195)) (node (lf 1458324) (lf 7305604284502109274124) (lf 1458324) (lf 1458324)) (lf 7181492323) (lf 100064618266648)) (node (node (lf 1286293) (lf 8265105225299742343240) (lf 1286293) (lf 1286293)) (node (lf 13624729795) (lf 882787997316579350) (lf 13624729795) (lf 13624729795)) (lf 7315693613) (lf 900814488306286616)) (node (node (lf 12819095707) (lf 16643981418) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 828759099599880230) (lf 1663051) (lf 1663051)) (lf 141303956299961) (lf 6715389547731715719196)) (node (node (lf 1417261) (lf 5369004040) (lf 1417261) (lf 1417261)) (node (lf 999917878962077846) (lf 999917870841004112) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522871) (lf 100067101294636))) (node (node (node (lf 7527046280383705464964) (lf 1116998268757737530) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653868811560468630) (lf 7305586274501646270484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129757741859012) (lf 963870384875814966)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 84669375315994) (lf 125907840344261) (lf 125907840344261)) (lf 132507192058031) (lf 7114014744)) (node (node (lf 123708011454623) (lf 747674506507681800) (lf 123708011454623) (lf 123708011454623)) (node (lf 130305886822541) (lf 8191327237512327004198) (lf 130305886822541) (lf 130305886822541)) (lf 17249018097) (lf 8855256896282189807644)) (node (node (lf 3288719399) (lf 1071950177184858120) (lf 3288719399) (lf 3288719399)) (lf 14564384969) (lf 3342667) (lf 105564659515436)))) (node (node (node (node (lf 1335435) (lf 125355869110316) (lf 1335435) (lf 1335435)) (node (lf 7583703085) (lf 972885277557686280) (lf 7583703085) (lf 7583703085)) (lf 1576312652513787934) (lf 3457383)) (node (node (lf 5435957261) (lf 8265042170506912530496) (lf 5435957261) (lf 5435957261)) (node (lf 34638576148527) (lf 891794097059708948) (lf 34638576148527) (lf 34638576148527)) (lf 62129454243913) (lf 1080981567373705302)) (node (node (lf 18143888187405) (lf 136353133035596) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 8191327234213792120864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1007715) (lf 1008918473160097816)) (node (node (lf 1368103) (lf 101165136265224) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 107764488208452) (lf 53331750412365) (lf 53331750412365)) (lf 3244303) (lf 9150449837458353291292))) (node (node (node (lf 1105927) (lf 9150485880549023481910) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880016) (lf 130849266532360) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 123710025179297) (lf 3539321)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695649) (lf 82470351699990) (lf 141300197695649) (lf 141300197695649)) (lf 109412288176133265261609034) (lf 900805692213133336)) (node (node (lf 4228128799) (lf 126459138850916) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745221) (lf 108863999754276) (lf 57730333745221) (lf 57730333745221)) (lf 16712130791) (lf 1035953265466703896)) (node (node (lf 3288637449) (lf 747685501624123400) (lf 3288637449) (lf 3288637449)) (node (lf 1605780) (lf 891820485338775620) (lf 1605780) (lf 1605780)) (lf 3178785) (lf 1008892085552283676))) (node (node (node (lf 1269899) (lf 125356540198966) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 7305631306099873546252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007363) (lf 117656804573208)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 999881586957221910) (lf 1613893) (lf 1613893)) (lf 16175177901) (lf 1035922479140667416)) (node (node (lf 14966841503) (lf 8255242248) (lf 14966841503) (lf 14966841503)) (node (lf 13758980291) (lf 101166210482214) (lf 13758980291) (lf 13758980291)) (lf 140754200477880) (lf 8264916049926136627228)) (node (node (lf 26941055082509) (lf 130849265975304) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 999917871512141912) (lf 1777753) (lf 1777753)) (lf 3375425) (lf 1026915279751823404))) (node (node (node (lf 1187979) (lf 1026930672914726970) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 6125012668180596998164) (lf 16711688377) (lf 16711688377)) (lf 108203214782563847118798918) (lf 963875882433953856)) (node (node (lf 48930482233367) (lf 9150666034429723279432) (lf 48930482233367) (lf 48930482233367)) (node (lf 15369609413) (lf 972865486348124192) (lf 15369609413) (lf 15369609413)) (lf 1080995317645164718) (lf 918839882200645656)) (node (node (lf 864779649745649808) (lf 891789696731021320) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1062962225558880396) (lf 792726999885283370) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952513) (lf 918820090991296540)) (node (node (lf 7449468971) (lf 96764002959368) (lf 7449468971) (lf 7449468971)) (lf 136903762043081) (lf 3178833) (lf 8855337969871575646252)))) (node (node (node (node (lf 1597603) (lf 9150666019036560490540) (lf 1597603) (lf 1597603)) (node (lf 7583703057) (lf 972886377069330440) (lf 7583703057) (lf 7583703057)) (lf 123710025162911) (lf 3285391)) (node (node (lf 5436088337) (lf 7896125303430559924288) (lf 5436088337) (lf 5436088337)) (node (lf 864796144030826654) (lf 7010456384819777716246) (lf 864796144030826654) (lf 864796144030826654)) (lf 7047274569) (lf 1080989263955099748)) (node (node (lf 51129505521677) (lf 123159664394326) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535120453701) (lf 792724797103849508) (lf 44535120453701) (lf 44535120453701)) (lf 2023603) (lf 13690830872)) (node (node (lf 100617059360931) (lf 82468740972552) (lf 100617059360931) (lf 100617059360931)) (node (lf 62127843418185) (lf 999907981276201030) (lf 62127843418185) (lf 62127843418185)) (lf 3195157) (lf 8412616103305648078876))) (node (node (node (lf 581639) (lf 8412634131997808754742) (lf 581639) (lf 581639)) (node (lf 1499315) (lf 666609717644263436) (lf 1499315) (lf 1499315)) (lf 1153045214564909216) (lf 3391869)) (node (node (lf 10182728842672787832836) (lf 9150666030031676768320) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1153027620231053472) (lf 6494019608349008805910) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7584194667) (lf 1026906483658555416)) (node (node (lf 4228112407) (lf 9150666049822886068324) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 107757508788260) (lf 48933703852041) (lf 48933703852041)) (lf 16577781943) (lf 15301640216)) (node (node (lf 1333122667527831560) (lf 87966299193352) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 103367511405016791359471638) (lf 999906876395864132) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260711) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 136351656640566) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 765688909446594572) (lf 101717107957911) (lf 101717107957911)) (lf 107598678076773038304280644) (lf 131950455947288)) (node (node (lf 84023517546408279848181766) (lf 123158724870216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953832472922519257092) (lf 720660605190799386) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1080994217999302828) (lf 11543085080)) (node (node (lf 53330676293661) (lf 891794098334777364) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388921869) (lf 7305793449980110340134) (lf 44535388921869) (lf 44535388921869)) (lf 1007723) (lf 9150359765465805717532)) (node (node (lf 90673421238059478307602444) (lf 91264834125832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 66526426882121) (lf 3547567) (lf 7379562415175108132908))) (node (node (node (lf 1695889) (lf 1026938369496236090) (lf 1695889) (lf 1695889)) (node (lf 94905178124558541550665754) (lf 720657306655916052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 135805726941383) (lf 12886007872)) (node (node (lf 10330573015638421454868) (lf 8412724216084984234060) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8412634141899923931268) (lf 8191102054232423186464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13577312605488510992464) (lf 1080969471201902616)) (node (node (lf 1008911880453062800) (lf 76972793364488) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436465223) (lf 855785096081817648) (lf 5436465223) (lf 5436465223)) (lf 3195139) (lf 1035913683047759900)) (node (node (lf 11879702699) (lf 108863999754248) (lf 11879702699) (lf 11879702699)) (lf 136904298930377) (lf 3162463) (lf 918828889097732140))))) (node (node (node (node (node (lf 1106053) (lf 8412679162496524402732) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 891817184522125320) (lf 12819226795) (lf 12819226795)) (lf 1654938) (lf 3514795)) (node (node (lf 1433735) (lf 15301640250) (lf 1433735) (lf 1433735)) (node (lf 4362575917) (lf 720657311219318804) (lf 4362575917) (lf 4362575917)) (lf 1108012517094375590) (lf 13422911560)) (node (node (lf 10404098780955983101962) (lf 9150611993433217990732) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 127007083520195) (lf 972878685319921696) (lf 127007083520195) (lf 127007083520195)) (lf 140753663541484) (lf 1008916274136809496)) (node (node (lf 15235080355) (lf 81369229328392) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 8781505959779352690736) (lf 7449862223) (lf 7449862223)) (lf 3514795) (lf 7379562406379015110684))) (node (node (node (lf 2483134469) (lf 7379562420672666271798) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 111057654333448) (lf 132504104607917) (lf 132504104607917)) (lf 53332690018337) (lf 3252619)) (node (node (lf 96767761850508) (lf 8412679173491640680512) (lf 96767761850508) (lf 96767761850508)) (node (lf 1441187619047702560) (lf 7010483406417541988374) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 8121032805) (lf 16107233392)) (node (node (lf 86322065875085) (lf 9150612004428334268512) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 1071947978161569828) (lf 44535120453641) (lf 44535120453641)) (lf 2023543) (lf 14362001432)) (node (node (lf 1035927981531652230) (lf 747682203089190920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901283135817486237712) (lf 118759604682840) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277079) (lf 8412634117704157593628))) (node (node (node (lf 4899086345) (lf 8486466144289054965814) (lf 4899086345) (lf 4899086345)) (node (lf 12416606357) (lf 675616916899020812) (lf 12416606357) (lf 12416606357)) (lf 7181475939) (lf 3539325)) (node (node (lf 10537312403) (lf 8855355999663247949896) (lf 10537312403) (lf 10537312403)) (node (lf 13356277955) (lf 972878684648833046) (lf 13356277955) (lf 13356277955)) (lf 7584194637) (lf 10469212184)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (node (lf 13490503876) (lf 118754235842596) (lf 13490503876) (lf 13490503876)) (lf 1693419988264583272) (lf 1117024657037197336)) (node (node (lf 95669055742090) (lf 96760244764680) (lf 95669055742090) (lf 95669055742090)) (node (lf 135804250415303) (lf 972886378143219782) (lf 135804250415303) (lf 135804250415303)) (lf 3522861) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 1026926274868150330) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 882782499758440460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 129757741859012) (lf 864791193073483830)) (node (node (lf 963857191810515078) (lf 125357748158536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125907840311491) (lf 720660609754202138) (lf 125907840311491) (lf 125907840311491)) (lf 61030076833871) (lf 112155286781976)) (node (node (lf 87046201075363972919820304) (lf 693631310173929480) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 100344827939109294114897932) (lf 891803992664358950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 14020074998952721350716) (lf 7896026204447548293148)) (node (node (lf 129754184655018) (lf 891806189405683720) (lf 129754184655018) (lf 129754184655018)) (lf 66526963769369) (lf 3457353) (lf 8486367059599694495788)))) (node (node (node (node (lf 1204359) (lf 1026915280154820652) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 891820483057057800) (lf 16040583343) (lf 16040583343)) (lf 1567305453124812828) (lf 3457381)) (node (node (lf 1695919) (lf 16643981370) (lf 1695919) (lf 1695919)) (node (lf 35738356244535) (lf 855785094202769428) (lf 35738356244535) (lf 35738356244535)) (lf 57731273498697) (lf 1008923973335646294)) (node (node (lf 18143888236557) (lf 13691076684) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 882793494874718240) (lf 127008023109831) (lf 127008023109831)) (lf 140753663525040) (lf 1117002666804314136)) (node (node (lf 6778298403) (lf 82465788182536) (lf 6778298403) (lf 6778298403)) (node (lf 14966972615) (lf 891817192172601406) (lf 14966972615) (lf 14966972615)) (lf 3326221) (lf 8412580074508629049372))) (node (node (node (lf 13221601413) (lf 8265042165009354391606) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880044) (lf 999917870841004040) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12986944728738600517664) (lf 3449251)) (node (node (lf 1812127763) (lf 8855446067257749012544) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744825) (lf 765694402843934742) (lf 141300197744825) (lf 141300197744825)) (lf 7584161865) (lf 819740897712504856)) (node (node (lf 87971467526284) (lf 136354475212896) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933703852101) (lf 96764002959396) (lf 48933703852101) (lf 48933703852101)) (lf 7986798679) (lf 1080987063388209176)) (node (node (lf 3288653833) (lf 84667764260872) (lf 3288653833) (lf 3288653833)) (node (lf 1769668) (lf 891817186803892286) (lf 1769668) (lf 1769668)) (lf 3195163) (lf 117658213859356))) (node (node (node (lf 352267) (lf 8855446061760190873654) (lf 352267) (lf 352267)) (node (lf 1507476) (lf 693631313797922828) (lf 1507476) (lf 1507476)) (lf 15504023779) (lf 105562176487448)) (node (node (lf 1220741) (lf 8412679177889687191624) (lf 1220741) (lf 1220741)) (node (lf 15235342531) (lf 7969885235038023893014) (lf 15235342531) (lf 15235342531)) (lf 7315497005) (lf 918828887084204056)) (node (node (lf 14966579355) (lf 136355548954736) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 792724800862027814) (lf 58829174317131) (lf 58829174317131)) (lf 136905775325369) (lf 774704901707366428)) (node (node (lf 26941055131685) (lf 118753161674760) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568621101206) (lf 118754235842640) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3359035) (lf 864785690750566444))) (node (node (node (lf 7527046286980976582794) (lf 12885426234) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953526455) (lf 675621313334919188) (lf 12953526455) (lf 12953526455)) (lf 15839568068) (lf 1008906381149601846)) (node (node (lf 18143619768341) (lf 1080973869248757832) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369576645) (lf 972862188887408666) (lf 15369576645) (lf 15369576645)) (lf 131957436235982) (lf 131948912001048)) (node (node (lf 106113677893777) (lf 765688905285599240) (lf 106113677893777) (lf 106113677893777)) (node (lf 129756131049668) (lf 972868785957175334) (lf 129756131049668) (lf 129756131049668)) (lf 17249018081) (lf 100066027552796)) (node (node (lf 7449485359) (lf 101166881308680) (lf 7449485359) (lf 7449485359)) (lf 16711885015) (lf 3391821) (lf 7896107278036934131756)))) (node (node (node (node (lf 1597579) (lf 126455380754476) (lf 1597579) (lf 1597579)) (node (lf 35737416605713) (lf 107759119400968) (lf 35737416605713) (lf 35737416605713)) (lf 15101321431) (lf 3391851)) (node (node (lf 2214731785) (lf 8412616123096857378880) (lf 2214731785) (lf 2214731785)) (node (lf 105565935550638) (lf 81370840432660) (lf 105565935550638) (lf 105565935550638)) (lf 7584161895) (lf 1117010364392734806)) (node (node (lf 33537319477269) (lf 8412724221582542372950) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489772093574) (lf 972865487422292000) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 679987) (lf 1026932871938015256)) (node (node (lf 3691372583) (lf 855766396733407240) (lf 3691372583) (lf 3691372583)) (node (lf 53331750412361) (lf 107764488405060) (lf 53331750412361) (lf 53331750412361)) (lf 3293455) (lf 105563585773596))) (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (node (lf 1080969475564863632) (lf 666609713080860684) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 141302345441441) (lf 3187075)) (node (node (lf 12013723795) (lf 1035933474525855808) (lf 12013723795) (lf 12013723795)) (node (lf 141300197630113) (lf 828753600967917590) (lf 141300197630113) (lf 141300197630113)) (lf 109412288176133265261609002) (lf 918820090991050776)) (node (node (lf 6375612447) (lf 1080989262411546724) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 12348686372) (lf 48933166948361) (lf 48933166948361)) (lf 16712130775) (lf 125351439925272)) (node (node (lf 7046832165) (lf 792721498568917000) (lf 7046832165) (lf 7046832165)) (node (lf 1761367) (lf 972885277557784644) (lf 1761367) (lf 1761367)) (lf 3211553) (lf 8855446047466539712540))) (node (node (node (lf 1400971) (lf 126456051843126) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 720652911562194956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007331) (lf 123154362794008)) (node (node (lf 47832447000599) (lf 8412724213885960978504) (lf 47832447000599) (lf 47832447000599)) (node (lf 55530236715075) (lf 82470352060438) (lf 55530236715075) (lf 55530236715075)) (lf 15906676941) (lf 94565113888792)) (node (node (lf 1318945) (lf 720652914447876108) (lf 1318945) (lf 1318945)) (node (lf 927853687049044106) (lf 999900283486847014) (lf 927853687049044106) (lf 927853687049044106)) (lf 1153058410315055288) (lf 8412490002516081475612)) (node (node (lf 33538393350157) (lf 792724797103849480) (lf 33538393350157) (lf 33538393350157)) (lf 53332287348809) (lf 3408193) (lf 1035922479140782124))) (node (node (node (lf 1187975) (lf 13422362682) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 828747003763834900) (lf 136352328261814) (lf 136352328261814)) (lf 108203214782563847118798886) (lf 1026926274868150279)) (node (node (lf 48929945346057) (lf 131954818023496) (lf 48929945346057) (lf 48929945346057)) (node (lf 13758931077) (lf 87967909838880) (lf 13758931077) (lf 13758931077)) (lf 131407076245678) (lf 1008911876090232856)) (node (node (lf 1008894837821505680) (lf 909804095508938760) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129756131000460) (lf 93465468338218) (lf 129756131000460) (lf 129756131000460)) (lf 17248821441) (lf 963856087936090140)) (node (node (lf 4228243495) (lf 1071953475719790600) (lf 4228243495) (lf 4228243495)) (lf 15101272265) (lf 3342673) (lf 9150485875051465343020)))) (node (node (node (node (lf 7158066364012550996100) (lf 131952938975276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783085) (lf 999907975236206600) (lf 106114751783085) (lf 106114751783085)) (lf 14967038159) (lf 3309935)) (node (node (lf 5436219409) (lf 8265060184905422045248) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 693636812966674454) (lf 105015575691422) (lf 105015575691422)) (lf 66528037642341) (lf 1080990363466727526)) (node (node (lf 85837127663781805736280084) (lf 125358687682646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 101166210138148) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 1008923970718318616)) (node (node (lf 127005875298467) (lf 999881586956746760) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 108864000032838) (lf 62128917192781) (lf 62128917192781)) (lf 3227925) (lf 900805694495195164))) (node (node (node (lf 1237127) (lf 918834386655871030) (lf 1237127) (lf 1237127)) (node (lf 1466531) (lf 675616912335618060) (lf 1466531) (lf 1466531)) (lf 140752589668512) (lf 3416479)) (node (node (lf 1243006692703223812) (lf 131954281152576) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1153027619828400288) (lf 7969786155846221561878) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7315742821) (lf 1035913683047514136)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 107759119400996) (lf 57729796874249) (lf 57729796874249)) (lf 16577650871) (lf 15435874328)) (node (node (lf 1400875) (lf 999887084514967560) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215052822) (lf 972886377069412422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522857) (lf 126454307012636))) (node (node (node (lf 80999653353768227677749252) (lf 900825483422728250) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 828759097855049740) (lf 105015777091751) (lf 105015777091751)) (lf 107598678076773038304280612) (lf 136348502523928)) (node (node (lf 84023517546408279781031942) (lf 8486529204579442917448) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 112713432342723) (lf 6125039693076896153626) (lf 112713432342723) (lf 112713432342723)) (lf 1957999) (lf 963870381587218456)) (node (node (lf 53328528744465) (lf 81372115501076) (lf 53328528744465) (lf 53328528744465)) (node (lf 42336231399437) (lf 882796791798988838) (lf 42336231399437) (lf 42336231399437)) (lf 1007675) (lf 94568469331996)) (node (node (lf 97318390292621) (lf 999890383049900040) (lf 97318390292621) (lf 97318390292621)) (lf 48934106505241) (lf 3178821) (lf 7527136367765052981292))) (node (node (node (lf 1302667) (lf 14362001466) (lf 1302667) (lf 1302667)) (node (lf 94905178115550791936065562) (lf 6125039689778361270292) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 135805189808295) (lf 963880280480464968)) (node (node (lf 10330573011789929414664) (lf 1008918473831350348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 47834058006599) (lf 747685506053357600) (lf 47834058006599) (lf 47834058006599)) (lf 13577312605488510992432) (lf 1116998268757737496)) (node (node (lf 2617548835) (lf 693635708220506120) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 101166881767472) (lf 6376005711) (lf 6376005711)) (lf 3260675) (lf 85769020981276)) (node (node (lf 11879702695) (lf 12348686344) (lf 11879702695) (lf 11879702695)) (lf 1117015867454570696) (lf 3318163) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 104458973855752) (lf 16040452267) (lf 16040452267)) (lf 6510321741) (lf 3375461)) (node (node (lf 1695879) (lf 15435874362) (lf 1695879) (lf 1695879)) (node (lf 4362575901) (lf 891794094777729044) (lf 4362575901) (lf 4362575901)) (lf 1108016365720617126) (lf 963882479503720524)) (node (node (lf 711654513434574986) (lf 125358016593996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127007486189767) (lf 101165808025632) (lf 127007486189767) (lf 127007486189767)) (lf 132507124990128) (lf 1026930672914726936)) (node (node (lf 12013887651) (lf 81370839941128) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 882802290967740464) (lf 13893198023) (lf 13893198023)) (lf 3547567) (lf 7527136358968959959068))) (node (node (node (lf 2483200005) (lf 7527136373262611120182) (lf 2483200005) (lf 2483200005)) (node (lf 132503030833297) (lf 118753162035208) (lf 132503030833297) (lf 132503030833297)) (lf 53332689952801) (lf 3375481)) (node (node (lf 1204243) (lf 8855401031261475225664) (lf 1204243) (lf 1204243)) (node (lf 1441187618913386528) (lf 8191075027137100775446) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7047258185) (lf 16643981319)) (node (node (lf 88521223348365) (lf 125359358771296) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745223) (lf 93465468026916) (lf 57730333745223) (lf 57730333745223)) (lf 8121147495) (lf 1026943867054456856)) (node (node (lf 3288653861) (lf 101165404733448) (lf 3288653861) (lf 3288653861)) (node (lf 101553901350691461298487312) (lf 122058139566174) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326231) (lf 918820093004709916))) (node (node (node (lf 4899151881) (lf 117659958689846) (lf 4899151881) (lf 4899151881)) (node (lf 1507506) (lf 693631310845132812) (lf 1507506) (lf 1507506)) (lf 6778806339) (lf 3383707)) (node (node (lf 1220755) (lf 9150503904843137646664) (lf 1220755) (lf 1220755)) (node (lf 13624713411) (lf 999900282413105174) (lf 13624713411) (lf 13624713411)) (lf 7584194605) (lf 94561892663320)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 14497161414) (lf 122052770775076) (lf 14497161414) (lf 14497161414)) (lf 1693419988264583256) (lf 16107044888)) (node (node (lf 94569476931722) (lf 12348325896) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441649815) (lf 999907975907491910) (lf 119311441649815) (lf 119311441649815)) (lf 3359031) (lf 819749694074175532))) (node (node (node (lf 6346382602072256233604) (lf 1035933474257109050) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076626847213796245654) (lf 76972793921548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15839568098) (lf 864791193341919286)) (node (node (lf 963870385950048390) (lf 8855473093253559795784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369543875) (lf 7305793443383040573466) (lf 15369543875) (lf 15369543875)) (lf 13503521126143398363182) (lf 123151745237016)) (node (node (lf 87046201075363972919787536) (lf 720652908340805640) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 130305886871749) (lf 999890383050244134) (lf 130305886871749) (lf 130305886871749)) (lf 2105581) (lf 8264961085922410414108)) (node (node (lf 129753983303820) (lf 93463857414152) (lf 129753983303820) (lf 129753983303820)) (lf 66526426767385) (lf 3195211) (lf 8855301941074556616748)))) (node (node (node (node (lf 1335431) (lf 8855464070661142249516) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 909834881834975240) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3539301)) (node (node (lf 7600842271574581133446) (lf 7527172407557188288576) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356211759) (lf 891813891221798932) (lf 35738356211759) (lf 35738356211759)) (lf 7047274597) (lf 1026938371845161046)) (node (node (lf 51129505521691) (lf 9150666036628746534988) (lf 51129505521691) (lf 51129505521691)) (node (lf 7896134315035445444742) (lf 7969885240535582031904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1007735) (lf 13422362648)) (node (node (lf 6778363941) (lf 747680004065902600) (lf 6778363941) (lf 6778363941)) (node (lf 16040714439) (lf 104465953325118) (lf 16040714439) (lf 16040714439)) (lf 3162383) (lf 8486367050803601473564))) (node (node (node (lf 13221666949) (lf 8412616117599299239990) (lf 13221666949) (lf 13221666949)) (node (lf 1080961229026328720) (lf 118754235842568) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12986944727638820388896) (lf 3473785)) (node (node (lf 10134659219) (lf 9150593972437638709312) (lf 10134659219) (lf 10134659219)) (node (lf 106115288670369) (lf 792716001010810902) (lf 106115288670369) (lf 106115288670369)) (lf 8121032777) (lf 85765799510040)) (node (node (lf 2214846491) (lf 8855473108646722584676) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 1071953475719790628) (lf 57729796874309) (lf 57729796874309)) (lf 7986798647) (lf 1117015860944044056)) (node (node (lf 7046832167) (lf 84669374873608) (lf 7046832167) (lf 7046832167)) (node (lf 1769620) (lf 972881980096708670) (lf 1769620) (lf 1769620)) (lf 3244315) (lf 8412724189696705167388))) (node (node (node (lf 614411) (lf 123157516910646) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 720652908609404940) (lf 1499191) (lf 1499191)) (lf 15369789635) (lf 109960223064088)) (node (node (lf 30238247673875) (lf 963880278534307912) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235375299) (lf 8191246163922941165590) (lf 15235375299) (lf 15235375299)) (lf 16175177957) (lf 1008900880973791256)) (node (node (lf 12819095703) (lf 81372115009544) (lf 12819095703) (lf 12819095703)) (node (lf 12175202411205714526218) (lf 855785095410728998) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 141303956054201) (lf 7084324429206577840156)) (node (node (lf 26941055131661) (lf 122052099211272) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108004270018969750) (lf 122052770775120) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3391803) (lf 900814488306401324))) (node (node (node (lf 7527046286980775231620) (lf 963880277192015930) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 675621314945531924) (lf 16711622839) (lf 16711622839)) (lf 1892455) (lf 1035927978913873974)) (node (node (lf 13745439023113) (lf 1117002666804592712) (lf 13745439023113) (lf 13745439023113)) (node (lf 13490495621) (lf 747685501624156192) (lf 13490495621) (lf 13490495621)) (lf 131957436235950) (lf 136347495383064)) (node (node (lf 123708011454621) (lf 792710503452475400) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713499443340) (lf 999890383721447462) (lf 112713499443340) (lf 112713499443340)) (lf 17249018049) (lf 864776894657544220)) (node (node (lf 3154468903) (lf 891809487940616200) (lf 3154468903) (lf 3154468903)) (lf 123709622509769) (lf 3457357) (lf 8412616112101741101100)))) (node (node (node (node (lf 1335443) (lf 1080958476085968940) (lf 1335443) (lf 1335443)) (node (lf 62126769446957) (lf 909835981346619400) (lf 62126769446957) (lf 62126769446957)) (lf 15101321423) (lf 3441003)) (node (node (lf 5435957257) (lf 8855337980866691924032) (lf 5435957257) (lf 5435957257)) (node (lf 105565935550622) (lf 972858890352525332) (lf 105565935550622) (lf 105565935550622)) (lf 66527500755017) (lf 1080987064931844192)) (node (node (lf 51129505521685) (lf 8855446079352376918102) (lf 51129505521685) (lf 51129505521685)) (node (lf 8486466157489704943750) (lf 999887085186564128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 111830139851395718072385586) (lf 1080976068271767576)) (node (node (lf 6912663591) (lf 891795194289242120) (lf 6912663591) (lf 6912663591)) (node (lf 62127843434569) (lf 108863999836230) (lf 62127843434569) (lf 62127843434569)) (lf 3326223) (lf 7527172387765978988572))) (node (node (node (lf 188423) (lf 7896125297933001785398) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 6124985642184786214924) (lf 1466419) (lf 1466419)) (lf 140752589668568) (lf 3219847)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231119024) (lf 8191102048734865047574) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 109412288167125515646877738) (lf 963856087935844376)) (node (node (lf 2080595991) (lf 1117018059967381604) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 12348882980) (lf 57729259970569) (lf 57729259970569)) (lf 16712130743) (lf 1080989262411497496)) (node (node (lf 7046733833) (lf 101165807435784) (lf 7046733833) (lf 7046733833)) (node (lf 48934106488855) (lf 107759119499332) (lf 48934106488855) (lf 48934106488855)) (lf 3244321) (lf 9150593952646429409308))) (node (node (node (lf 1663115) (lf 12214681654) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 7969714092754625363980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1035953273856082082) (lf 125353386082328)) (node (node (lf 84022336846697872777953286) (lf 8486511190180933402696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55530505150531) (lf 972859989864153110) (lf 55530505150531) (lf 55530505150531)) (lf 15906676909) (lf 1080958476085461016)) (node (node (lf 35736342732825) (lf 675621316220600340) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679437) (lf 101166210678822) (lf 1679437) (lf 1679437)) (lf 136905708208312) (lf 8486276978811053899804)) (node (node (lf 90673421238059478307651620) (lf 101166210138120) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526963769431) (lf 3440961) (lf 1116987273641410604))) (node (node (node (lf 1302673) (lf 13690830906) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 7305604288900155785236) (lf 34638576050203) (lf 34638576050203)) (lf 131407143526599) (lf 1026926274868150283)) (node (node (lf 18143619751945) (lf 136352864600136) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840311429) (lf 6494001599448057430048) (lf 125907840311429) (lf 125907840311429)) (lf 1974385) (lf 1026926274868150296)) (node (node (lf 1008911880453079196) (lf 76971182751752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1695823) (lf 972870984980430890) (lf 1695823) (lf 1695823)) (lf 1157561459784024256) (lf 1008892084880883740)) (node (node (lf 7449468967) (lf 104465953177608) (lf 7449468967) (lf 7449468967)) (lf 16711950553) (lf 3359063) (lf 109962706092076)))) (node (node (node (node (lf 872488965) (lf 136350985551916) (lf 872488965) (lf 872488965)) (node (lf 132503030849709) (lf 108858631045128) (lf 132503030849709) (lf 132503030849709)) (lf 1008928926440472734) (lf 3457393)) (node (node (lf 10805715085) (lf 8412634137495366893632) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 720658406167543830) (lf 1581121) (lf 1581121)) (lf 62129454227529) (lf 1117019160485757030)) (node (node (lf 85837127663781805736280076) (lf 126458199326806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 91264834125860) (lf 40136939708425) (lf 40136939708425)) (lf 16510632114) (lf 1026938369496236056)) (node (node (lf 819750800901554310) (lf 82470351585288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192777) (lf 122058139484240) (lf 62128917192777) (lf 62128917192777)) (lf 3162391) (lf 8855337961075482624028))) (node (node (node (lf 1368199) (lf 112162400469046) (lf 1368199) (lf 1368199)) (node (lf 1466515) (lf 6272568601973985820684) (lf 1466515) (lf 1466515)) (lf 140752589619360) (lf 3441021)) (node (node (lf 1243008891726479364) (lf 136352327729216) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5033730115) (lf 792716004769005590) (lf 5033730115) (lf 5033730115)) (lf 7315742797) (lf 85769020735512)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745161) (lf 108857020432420) (lf 57730333745161) (lf 57730333745161)) (lf 1117028512710705334) (lf 131948912394264)) (node (node (lf 58827831877675) (lf 87967909806088) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610110881991) (lf 999907975236288582) (lf 122610110881991) (lf 122610110881991)) (lf 3195179) (lf 1080949679992946716))) (node (node (node (lf 81000833945388945089052676) (lf 918839882200645690) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 792710507210866700) (lf 105015777091735) (lf 105015777091735)) (lf 107598678076771388835266596) (lf 196615)) (node (node (lf 118209782145171) (lf 1026930673317609544) (lf 118209782145171) (lf 118209782145171)) (node (lf 13490495683) (lf 7010483408616565243930) (lf 13490495683) (lf 13490495683)) (lf 62129856929895) (lf 1026920777309929496)) (node (node (lf 53330676293657) (lf 792721503199559712) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388872717) (lf 882796793409601574) (lf 44535388872717) (lf 44535388872717)) (lf 1007725) (lf 819740897981153308)) (node (node (lf 130304007577771) (lf 91266444738568) (lf 130304007577771) (lf 130304007577771)) (lf 66526426882073) (lf 3227973) (lf 7896071249239915102252))) (node (node (node (lf 1433739) (lf 123152416636986) (lf 1433739) (lf 1433739)) (node (lf 4362575931) (lf 828750302298767380) (lf 4362575931) (lf 4362575931)) (lf 1108016365720846534) (lf 1008916276754251848)) (node (node (lf 10330573015638421454856) (lf 123158993305676) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 56630687899719) (lf 7969786161343779700768) (lf 56630687899719) (lf 56630687899719)) (lf 13577312604388730732592) (lf 12885426200)) (node (node (lf 2886000675) (lf 720657306387382280) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 7305766433879904206896) (lf 7449747535) (lf 7449747535)) (lf 3326211) (lf 1080949679992553500)) (node (node (lf 12819243183) (lf 118759604551688) (lf 12819243183) (lf 12819243183)) (lf 14966939803) (lf 3342687) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 1335429) (lf 8486511174787770613804) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 999903577189629960) (lf 12819226791) (lf 12819226791)) (lf 6510321693) (lf 3391845)) (node (node (lf 1433759) (lf 868410) (lf 1433759) (lf 1433759)) (node (lf 4094009373) (lf 7305658332095684329492) (lf 4094009373) (lf 4094009373)) (lf 62129454243941) (lf 1080976069815566412)) (node (node (lf 1286173) (lf 126457528238156) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 855771897110446112) (lf 127008023060679) (lf 127008023060679)) (lf 1153054011731837104) (lf 109958276907032)) (node (node (lf 15235113123) (lf 693636807732150280) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 972874283515314224) (lf 14966972619) (lf 14966972619)) (lf 3178765) (lf 7896071240443822080028))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607889) (lf 122052099571720) (lf 132504104607889) (lf 132504104607889)) (lf 53332287299617) (lf 3408249)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389105) (lf 720658410730946582) (lf 106115691389105) (lf 106115691389105)) (lf 66528037642313) (lf 16644137080)) (node (node (lf 87971467575444) (lf 126458870415456) (lf 87971467575444) (lf 87971467575444)) (node (lf 48933166964745) (lf 101166881308708) (lf 48933166964745) (lf 48933166964745)) (lf 8121147479) (lf 1035951066443415576)) (node (node (lf 2617548809) (lf 855768595756695560) (lf 2617548809) (lf 2617548809)) (node (lf 5839151123) (lf 130854232637544) (lf 5839151123) (lf 5839151123)) (lf 3490073) (lf 112160655638556))) (node (node (node (lf 106507) (lf 8412724203990356328502) (lf 106507) (lf 106507)) (node (lf 12349489300) (lf 6125012663782550487052) (lf 12349489300) (lf 12349489300)) (lf 6778806307) (lf 9059893259)) (node (node (lf 10537312389) (lf 112163608428616) (lf 10537312389) (lf 10537312389)) (node (lf 15235326147) (lf 7305793441184017317910) (lf 15235326147) (lf 15235326147)) (lf 7315693645) (lf 864785690750451736)) (node (node (lf 10671579287) (lf 16107044970) (lf 10671579287) (lf 10671579287)) (node (lf 14497161412) (lf 130849266532388) (lf 14497161412) (lf 14497161412)) (lf 1693419988130267224) (lf 16643981336)) (node (node (lf 95668988559498) (lf 108856349065224) (lf 95668988559498) (lf 95668988559498)) (node (lf 1108007568621101254) (lf 1071965570348154950) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3408183) (lf 8412535047308448284716))) (node (node (node (lf 7526974222789667537028) (lf 1080969471201902650) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651826838) (lf 828744804740546580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369781444) (lf 900819990092513334)) (node (node (lf 963870386419851398) (lf 9150620998433449492552) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13758963909) (lf 882790196339834906) (lf 13758963909) (lf 13758963909)) (lf 132507192058063) (lf 125351036928024)) (node (node (lf 87046201075363972785569808) (lf 76968229961736) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 112713566560397) (lf 91266445082662) (lf 112713566560397) (lf 112713566560397)) (lf 2097388) (lf 8412535038512355262492)) (node (node (lf 129754184654988) (lf 93465468026888) (lf 129754184654988) (lf 129754184654988)) (lf 15101272279) (lf 3244363) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597575) (lf 9150611975841031946284) (lf 1597575) (lf 1597575)) (node (lf 4362477613) (lf 107757508788232) (lf 4362477613) (lf 4362477613)) (lf 12913153249393488019486) (lf 3359079)) (node (node (lf 2214731789) (lf 7896107289032050409536) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211743) (lf 882786897804951572) (lf 35738356211743) (lf 35738356211743)) (lf 66528037642343) (lf 1035945571099918422)) (node (node (lf 15944730714125) (lf 131955086458956) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 87967910199328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974947) (lf 963882476215304216)) (node (node (lf 6778298373) (lf 792716001010696200) (lf 6778298373) (lf 6778298373)) (node (lf 16040845519) (lf 891820490707484740) (lf 16040845519) (lf 16040845519)) (lf 3211535) (lf 8855301932278463594524))) (node (node (node (lf 107762072780933) (lf 900819988146356278) (lf 107762072780933) (lf 107762072780933)) (node (lf 8855301943827497320592) (lf 122052770775048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 141302345490649) (lf 3506553)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (node (lf 141300197695665) (lf 972859988789985302) (lf 141300197695665) (lf 141300197695665)) (lf 61030076604459) (lf 864776894657298456)) (node (node (lf 2214846487) (lf 9150621013826612281444) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 104465953177636) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 15033171992)) (node (node (lf 7046750217) (lf 87963346403336) (lf 7046750217) (lf 7046750217)) (node (lf 14497120404) (lf 891820483728162884) (lf 14497120404) (lf 14497120404)) (lf 3490077) (lf 8486511165991677591580))) (node (node (node (lf 1155211) (lf 8855464076158700388406) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 6125039685380314759180) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 112159246352408)) (node (node (lf 30238650343447) (lf 9150548940839411433544) (lf 30238650343447) (lf 30238650343447)) (node (lf 1017924579749298371) (lf 891795196571336726) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 16175177933) (lf 1026915279751708696)) (node (node (lf 14966579351) (lf 7852589064) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 891813892429758502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140754200477912) (lf 7895981168451274506268)) (node (node (lf 24741897609229) (lf 6979616776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553853078) (lf 130849266532432) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935) (lf 918828887084318764))) (node (node (node (lf 81605370723245044590002182) (lf 1008916274136809530) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136902151184567) (lf 693635708891643924) (lf 136902151184567) (lf 136902151184567)) (lf 57731273252903) (lf 900825487650652224)) (node (node (lf 18143619768329) (lf 13422641224) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571875973) (lf 101165807468576) (lf 125907571875973) (lf 125907571875973)) (lf 131957436039342) (lf 475160)) (node (node (lf 123708011454609) (lf 882782497342062600) (lf 123708011454609) (lf 123708011454609)) (node (lf 129756131049612) (lf 1071947978162110502) (lf 129756131049612) (lf 129756131049612)) (lf 17248952545) (lf 900805692213379100)) (node (node (lf 4228243499) (lf 972874282441244680) (lf 4228243499) (lf 4228243499)) (lf 136904298930391) (lf 3490125) (lf 900814490588217388)))) (node (node (node (node (lf 1597587) (lf 11543593004) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 108857020432392) (lf 7583834161) (lf 7583834161)) (lf 15101321375) (lf 3457387)) (node (node (lf 3288604689) (lf 109964048269376) (lf 3288604689) (lf 3288604689)) (node (lf 105565935485086) (lf 5903651740395191353366) (lf 105565935485086) (lf 105565935485086)) (lf 8121032807) (lf 15033491552)) (node (node (lf 33537319477261) (lf 9150593984532266614870) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 1071944679627227168) (lf 1646665) (lf 1646665)) (lf 2023651) (lf 1117004865827602456)) (node (node (lf 88859811120685952352403462) (lf 909809593067159560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 972886383511928902) (lf 53331750395977) (lf 53331750395977)) (lf 3178773) (lf 8265042150715703230492))) (node (node (node (lf 319495) (lf 8265060179407863906358) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 7305577262904345001996) (lf 3959873587) (lf 3959873587)) (lf 123709958062240) (lf 3375485)) (node (node (lf 1220629) (lf 12885770304) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119008) (lf 747680008495218710) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1941613) (lf 1008892084880637976)) (node (node (lf 4228112411) (lf 15301689444) (lf 4228112411) (lf 4228112411)) (node (lf 57730333810761) (lf 104460584468516) (lf 57730333810761) (lf 57730333810761)) (lf 16577781975) (lf 1117018059967332376)) (node (node (lf 7046832137) (lf 891800691847462920) (lf 7046832137) (lf 7046832137)) (node (lf 52232641372183) (lf 972885278631592004) (lf 52232641372183) (lf 52232641372183)) (lf 3227943) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 76972793561100) (lf 101717107957927) (lf 101717107957927)) (lf 1876069) (lf 126452897726488)) (node (node (lf 84023517438318590189256710) (lf 9150593976835685220424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55530505183301) (lf 999881587628425238) (lf 55530505183301) (lf 55530505183301)) (lf 15906480301) (lf 1116987273641295896)) (node (node (lf 53328528777241) (lf 693635714730115092) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921925) (lf 855775195645329446) (lf 44535388921925) (lf 44535388921925)) (lf 140754200232120) (lf 8855211860285916020764)) (node (node (lf 90673421238057828838834188) (lf 891803990382395400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332287348761) (lf 3522881) (lf 11543199788))) (node (node (node (lf 1433745) (lf 1008923970718318650) (lf 1433745) (lf 1433745)) (node (lf 94905178124558541550665770) (lf 693635711844433940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 127008828350631) (lf 1026926277485690944)) (node (node (lf 48930482233353) (lf 117661435084876) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369543813) (lf 828753601639006240) (lf 15369543813) (lf 15369543813)) (lf 62129856716849) (lf 1035933474257109016)) (node (node (lf 1008911880453079184) (lf 972854491231649800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465227) (lf 1071950177185366058) (lf 5436465227) (lf 5436465227)) (lf 3162371) (lf 1026906483658801180)) (node (node (lf 7449600047) (lf 107764488110088) (lf 7449600047) (lf 7449600047)) (lf 16711885001) (lf 3178845) (lf 8412634126500250615852)))) (node (node (node (node (lf 1409359877) (lf 864791188308705334) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607919) (lf 1071965570347876360) (lf 132504104607919) (lf 132504104607919)) (lf 1843297) (lf 3482023)) (node (node (lf 11879456909) (lf 112163071557696) (lf 11879456909) (lf 11879456909)) (node (lf 35738221944865) (lf 6493974572352735019030) (lf 35738221944865) (lf 35738221944865)) (lf 7584161893) (lf 131950455947370)) (node (node (lf 88521223397525) (lf 14362165334) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852103) (lf 999890383049900068) (lf 48933703852103) (lf 48933703852103)) (lf 991349) (lf 1080981565829988376)) (node (node (lf 1035923583015338118) (lf 1071939182068416520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750363153) (lf 12348883024) (lf 53331750363153) (lf 53331750363153)) (lf 3211543) (lf 9150485866255372320796))) (node (node (node (lf 1630343) (lf 8265105215404137693238) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 6493929530858903093260) (lf 12282388643) (lf 12282388643)) (lf 1859683) (lf 3473789)) (node (node (lf 1243008891927830532) (lf 8265060189303468556360) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 5570601027) (lf 855785094336987158) (lf 5570601027) (lf 5570601027)) (lf 7315742765) (lf 1080949679992307736)) (node (node (lf 10805829787) (lf 15435907174) (lf 10805829787) (lf 10805829787)) (node (lf 99135754527523827993837576) (lf 108858631045156) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2039929) (lf 136347495776280)) (node (node (lf 90068884532267569981440010) (lf 91262015537160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804653084887) (lf 108858631127110) (lf 135804653084887) (lf 135804653084887)) (lf 3391789) (lf 10469851164))) (node (node (node (lf 81000834017446539126980612) (lf 963875879145439290) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 855760901994168332) (lf 101717107859607) (lf 101717107859607)) (lf 107598678076773038304034852) (lf 1105944)) (node (node (lf 118209782210711) (lf 8855464086054305038408) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907571876035) (lf 7305631313796454940698) (lf 125907571876035) (lf 125907571876035)) (lf 62129856929871) (lf 12214255640)) (node (node (lf 87045020344130017658339344) (lf 855780694075883568) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 100344827939109294114947084) (lf 891803991053746214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 893021) (lf 7084369465202851627036)) (node (node (lf 130304007577741) (lf 1071947978161569800) (lf 130304007577741) (lf 130304007577741)) (lf 66526963769417) (lf 3162439) (lf 8265006130714777223212))) (node (node (node (lf 1695883) (lf 1080987063388209210) (lf 1695883) (lf 1695883)) (node (lf 4094124077) (lf 7305631310497920057364) (lf 4094124077) (lf 4094124077)) (lf 1108016365720846502) (lf 1035937874518523976)) (node (node (lf 10330573015638421438472) (lf 1026932872340865100) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 98530627489893313900199942) (lf 792721502327144480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192107185) (lf 918844280247222296)) (node (node (lf 11476983971) (lf 101165002031112) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 855780691592855600) (lf 5302214727) (lf 5302214727)) (lf 3350935) (lf 1116978477548388380)) (node (node (lf 16040468655) (lf 122058139484168) (lf 16040468655) (lf 16040468655)) (lf 1818826) (lf 3440993) (lf 112161729380396))))))
set_option maxRecDepth 524288 in
private def p18214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x322e2b5856698df12ec63743af85d60eba644c5730869321e2b7843c896b17dc30884b4990b0bc42344c838ade159a640c57302da0ada63fc5af0c7931f62b8856686bf0e6c261835e98f70b4422c4c79889e113400d4c77987e0a8a63ac0c9049131ce60e854098e30fdc6064c6b809a011c6354c6f809a012c2c34c6d8c521852635c39b06bd31a6142859d82b204722c7c6290a89161e22184b486830b0c1a0830c80b7008401a808f00b6163c2ce858680b7044402d441b88360ffa633c1470162041205ac0b5020931960a380e081ab04e412780d498bf104c1ff4c57815e04fc08f810488eb11d423c851c988f13fc1174c05809e04a20f7c2cb0a3906fe02581ef04ea06fa05cc0a90172311a159c2b30acd2fce157856697d708e41224be5845a15c415b4bd5829e03825e9cc0505411916043817083e307c42c84643899e159a320c4d103c9082e0a8820a8c7f0fa42e4459782c201742c485b28417082c5f240b98b2e02e231dc07700ea0a5a31cc01905f1165e2ce8596874716341d145ad81ae16b4081463585860c3a319cbed08b918ae2b185d70545188e163851c84cf00a40928c5e84c7098c28c826680bf011c02f461f97d60f2a30dc1f318ad163e097858e8c2f0ce45f944b58ab212d2259c559096512c62ac84b088bb148422e41038092040a02dc04700b50d3e026834e85ff00e417f430180720c020cbc037032d036e01a80da81af00d406b40d9806a036206ac03501a90d36026834c80bb011c02e45438a3e150a13dc55b04f509e62ad82788a8f147c2a3460997aa2f4a22fc52108bd1166290845888b7148422d46038c5618222f5c63b0c71176631d85ea8b7f18ec2df459b8c46166a2c6c6330b1915de31985768baf17642eb45c38bb2170a2ddc5d90b75180630186008bdf180c2f745af8c0616ba308c61f0c2d183e30f86108bdb187c2f645e38c3e178a305c61f0c1517f6322860e8b9f173c2fe45f38b9e17ca2fdc5fb0c3515e631a85788ac7190c2b1463d8c82158a31cc6390ac518de31b85628bef18fc2b1457d8c7a158a205c5f7081500062be80008af715ec00045798af200022bbc577000130ee01e8c3a982b14cc60a4bf980a62fe2036c04f00d901a60278068833b00f40ce435380aa0d4a0d0c03d0341067e01e819e834700f40d141c780a6071a0e0c0530381070e02981c2838b014c0e2430f807e0c3a070c03b01c1039e01d80e681d300ec0744067809e019a032c04f00c901ae027806a81cb00ec07240e38076038a082c05102090c4601f8310862700fc189430d807e0c32631c53118192fa61648be88c3300ec30c4c618ade142a62fc09d009e019c032817318b205c262ec5730acd316e26b81e298b315cc5ee4c47826e00dc1278c468bd310cc2b345bd828a10c40b94315807e0c522d4c5cf0bd1165631985a88b1f029c07580d4837f16f40df405f8b2a017a037c06f0b1e179631a85e4985301bc61480d698af04dc02480ab049e30ba62ac07904610e8e2f883a29177083c45d458d8b1a01ba310c0c90761145631d86210a29314e14586ee986b07f461a45ad8b4216b20afc00100de057c2bc4c518076053c1e080e28bbb188c2ee45958b2a01ba627c58f00dd31360ff8502987b014c61e4c4b987e0a92624c09f0451311e05580d4988b0524621c1fd052d3106141820f0549173631d85cc987f18a42ea457f8afe17ca61ec17f0402071a61dc1fb033930e62a18c1d8ac6189c31d86388ba330740b145cb8b9619142e846298c5618a22c9c59300dd30de0b682b8986b052414d4c3389122f82618c2bb184f02746134c1b80ea01ec60d4c1f8076053460f45bd80de057c2de45b78c4616da617c03500de30a406d4c2d8c8a172a2c4c6350b1130ae0b682ba8b2b163431985868aff01bc2bf85948b23164403745a18c461682614c5a10c461642613c04f024a306a2cec6330b3916ae31a85aa82bf18d42c74097812e057c60ec06f183a16c2612c0750451186605680e08b47168c30c85b89847057c610c0b90b66166631a85988c2718ec3094c1f84ba038260ec6330b19306e0148064983301d430ec077053516061368550852b160430e4293852a021c1494c1781120a5a2e4c2e7075516162c285c8982b0fac2a94c138302060c28e4c11880e055c21545d18ba20a8a601cc030b95303e11c8246981b15a42a74c0b87d6302606483ac980f0a8c1298c058ba2171632285c48a8b147c2a245a781a6094a2c1c5830b4d300e3228624980302841144bff82da10f22fac6450be92fee5fd851c97fb089c10f808c97f7005400b845497f308040e04bf787ea15ac2a745ff8c5218ac2ff4325864a28941908a18864b2fcc5148325142d2fd603c808902e52fce19b831f14392fc630c85a297df01fc042801a97db158c304862b0c792fae29b83c9007e0e141874be9807e0e141864be78a06142c0ff8be5871e02322fcc517079505e631985f882eb05e403a81748aaf0fe42ab45df8742177c31985f089e307fc2784be38ac60a8431c863b0ba52f8628f854308b62f7e31386078c76181a2e0c5630b82187c31f4bdd89ae159a5edc51f0a4e0f742a24bd98a3e14a42a24bd797ae09f4142877c97af1e3c140886697ab0a1414387e497a71e3c141875684ef156c11b828b04fa09da2a0c51f0a81) (ReplayFast.packedGroup 6 0xfc24c82fd1439195e267869e84df09c4137856d0aa214c44cd86570cd600f43348b5293131334231445f8992117a333ca9f0ccd192604280810839057e3298649072e133c32740cd819e03340af466386460cbc5c7426f876a09bc1fb86628cd311bc5d2426f8a6a09bc66d46638cd2198a33fc03f0ce22f1419d8a1a8ce30c8c1908a2e8cd315b4131803f04e215444cd89ff06462e62331c56d007e00f401d86670cc609c42a88531133619fc55a8acd08de2b5a331c0d30cf614cc1388cda876b264433183b5007a2da40d78bd08cc70ed44c88a2a8ca300fc51583231781193601f803b06462b2c0778b0c8c93194c1ce8658876b00fc01e8a9f0c9a15b413885531976198c4c885310ca219243348671076a2d82326ca7d131206ac1318339007e26ec50380f3068a193254fc53504da345a503c08100e605dc041803b154a2a7c4cd8c0d046126ee21380f70ca52626131808100e600fc01d8177137626544c4831f068a19ba4ddc263010201cc0bb8a070ca6109c4c889ba940f02040398177007e03c450389ba94fb098c0408073007e05dc53e8a0793360d145034a7d807a00ec4ed8ab515f203cc21386528793085c15242638792266c1318a7c940f281c33e4a7d810a020401f803b079a1072345caaf139603bc578467d94fa19f434583e10cf519f61eb83db0cf929f6329864d07a61942503c03f00760f324cdc085010214cc20e43c984c62f2401d83c915a119c601e803b16ca2ad2324cd1d0c910f2601f83c9076a2ef2334c03f007628ac4cd83b514350f2601d8263007e0f2453e868b158a2c4451586690ce21944040807302ba05dc4dd46698076266c13786510cd203c450382a913752c461318a7d158a00ec01f83c9010a020c01e8b1104de19a40ca868f18c614c42778484962300ec131803f07921a2c3388b110ca20204039803b02ba05dc5524b118076098c01f83c90ce21a2c040807302ee19440ae80f316212b1601d803f079200f45b489db156a03cc3284a7d84c62e744c8c085010200fc01d841d0a660f32331c085010201cc01d866314fa03cc07b8ac513222a8253ec663010a0204039803b17422b0c0778b03132305dc2b68cbb0839198e042808100e6198c0bb856d197610744ff4663936a00ec4fe80f11321098e331826294cf03ac4c8466d8cda03bc07a8a668cdb29f40768aa08cc7021404083eb0839098e5ce82630cbe198c51382710cda03bc68d466d807e00ec56b8acd154a0ca43374663810201cc69142638cbe0214040807307e2107413186631a4619b2331c27104da0204042841d1a4a020c14c866319be281e01d899b049e281a66fcd250076349c5b2c1af15ad19b601d89bb1a4e2a92131c65f010202141f8841d04c634845b28081010a107401d866d19be1a3a693c08100e603bc13881771a3534960408073007a00ec4ed8ab501de2d4c57c8d2384e205da5b2c03f007a2f345de846f16c934860428083007e00f42988551090a15a4277466b807e2e62131c083010200f401d82630a6a336c14b46638cd60574331466f8cfa19340ae866e94d703bc07a8a6a9a3f0ca45694d1d832a195a4d9c9b1035a26ca57ac1af036e2bd268dc03d15f226ec0d78b14963b06c44de49c9963a06bc4e44d198192092a593c1ab034e2c9a646c4d5191a091268bc03d007608e41324d1589aa11aa689c1a71451301e01f803d0896120a598c03f13f2069c59845e7826a04dc60345dd869a0b642ee85e69a230e341874d0f95fe06ac57d4d0d811201e40bb4d0b80f201dc2794d098152043c0814d0798260672682c1350156036a166c2cd0a3914260f681968a0b14142b285088247048c64a45ad826a02ac08480eb0b59340e63b85469a03038c1344cff807a067c008808c99fb189c303845899f714ec28e4cf7898e33da67cc44308b133de16b84a108b133ce1438cf299eb112c2314cf3899601642f6c5f70bda0d8a678c53b078d33be11e80c5049133b626e8449096133ae16f82ef003533a62648283031a083c0ec4ce7805601b2672c53319b5338e2988cda99af335c232445f831a117a670c5310aa1337e0698ac499bb015402784d306dd336e2b68550885732842154cd987de32ea66bc51b04893356266856699a71334668c44b08c9333e027805303c93336027805309aa07922fdc3f30755164e1f383ac89cb0e0427285fb0b25332e53c810b1465163e2c7857c983b147c60e4cc98886116a60ecc1d198f12a42a14cc5809e014406481289987015402884028b4f14bc2d34cc18bee182c22c4cbf8a36092265ec52904a615142c2c5850c6132ee2998552949704440848a4a9973147c2a08627196f181c2f5851108b532d6100817f033d061e0158068830b06140c3851c996710c420e4cb1806e05ec2bb4caf815630a2656c3650acd32ae0508145011932a61c6831296fb0ab41548b7c91cb128424d88e4891f123c24a848911bd329e5ef8542994b0f9c604445d88861172651c2950c5907f60fe82289943180431e4c9f840e0672614c035185132762288c9b8a72147264cc07900ee13ba074c147016203a264bc38b0625324e1c28c928467077c04f8068845708cc03b822a8c0b110422d45fd8bfa181264ac0af0209324e164830e8c2b180c30a4c918ad2159a647c5f7052a13f2646c51b08d1)) (q (ReplayFast.packedGroup 6 0x246006800b06420c8c18f857f012225e41c9836902da057a048c31f062e002c1908323001e000c17c897900e6000c1c9806902da13540af400d80160c8c18f8485014e09bc05b8021081e16842c9866b086200341908323144619c41ac83b70d090036218809100ae011c19083790646020c01e8031001a0dbc26b81c113ba288c4f38671058207b42bc813b189d16862bf8649055a0c84191803d0b1b27744f881a5139d15fe191866a881f002c137840f06ca0c8c2b3866b085f0ac43244365810a003c1b28352881f002c18f8323010a003c3358353086632b217dc099025e0de4053803105f615fc10b8164872b328421642fb8b6a16c42d0858d05f6035a1c9c08100e6000c0b8817300ce0da462e422f842a0a0c15241db92fa0cbc19a8bbe82bf17a432440d1883e057a005c00b007e00f4068896316bd0346005833b007e00f45b1800b067600fc0d38b3e801700fc24289f901a208bc50c8395136e002c50b841f007e00ec4ca812f014e03ac06b85a10b6a16942e78073000602640b08107022225c4033806509ae159c2178a1b06f6103a005c03f0076265424289f901a20e544db812f014e03ac06b85a10b6a285c04c815f02c2041c088800b12e1057e212815e801700fc00581db13c5002e04c803f0076265409780a701d6035c2d085b5007a275c040800b009607b4614839302c2041408489a883b701cc0018065007a00fc4eb81db0d42271a2c8c1110b2115e6025817d0af11646047805c872b00fc1178a190076265405385bd142e192401f803b132a0aa45018139007a275c15689ed03d2093c2c8809b072a30bc30d8047135204844b84395807e0e4c1bb8395142a1a54333899a8b7b00fc1178a1907ea16f434984ad143916f601f822f07ce28622c8c03d007e275c01d8995010201cc00585bd02e2286c15682a913da280c50b809b06f6186c08289a8845f00fc30b8a1681a300fc50b80d10c2e2862068c03f142e19f4242803b132a27e418b800f0006197c06980eb01a226dc21984311436159c11784d709aa0be44dd422f86f600f401f89d7010601cc117859103d207cc0fa89ed16fa311c50f4591940e00f401f89d7010600c400685910b6e19a44ff4a07810600fc006804b13ff07044f1422f810601cc01f80030122026c4b889ed00d2133c156822e8cd305f40f68669032d165e08885968d0f03ac32f467d807e12144fc83b3007e00ec4ca8317010201cc33e8a1907f6098c50b86871a4626da343c0eb084a194a242c4850d0e26ee01f89a11416285c1968a1c93430c6c5098319145126461968a1686370c8418d4687807e00f43438991065e2d7c4c8832f0d0e00fc4b1499b990619324c8c687090a00fc4becbaf06762ec24bac62d0a8d1a1e191831d090a1a1a32dc3a90491121618f83a90cb625d4242898292eb196c191867f864226122bfc57f0749196e33f865a8d3306f413b467f87520c7a137c03d04de27ec33f8b5084df1a64191826e8d3300fc5ca803f0d3227e24b2c519079d0c7e01f831f0cc60c9450e431f807e0c9c192831f12e91a461db8691094e1a4a193c32712c925d601f83251459259619183291795258e0d38b3c863f0c7c51446a389a2159a1adca2106b625d2350c1a513d91a6601f803d06462cc45a74687807a2d6c0d38b388cff069c59946638cc60ce419d8bc28cc72eec19e8bbe8cb700fc4c0803d150e069c542431b8636283a32bc4430976116a32ac5170799194618e8bb48c9b31f4324448586522a4a240c4850a2e1202324c081073f01cc0bb415f807e057c1cf89f90672198c5cb864907522a32324c15f007e0e7c4fc803b158203b432f45e58bca2b7c0878a508bcb04440848a48873f0e7c2f28339062e098c042808107f61074328439f8bca0cbc19d833902be0e4c1cb839f073a0c5c01f803b0766197c32a86490c9a0ea456380ef16111926131808100e600fc01e803b001e000c0b98177023e0ac415486570ace192417c8ac716b22ea430d8ae48caf159c26984cd0d0d195632f85e50676057c01f803b0caa03b4567465582be179419d803f1521192625b84cf0cae1a8434c844319fa151a2f2c2630bca0f7c1f0865a8bcb00fc0af8a19007a275c01d899507260e7c18b8263010201cc1fd83b30bca26dc0b981770552280c09c824f03e6186c4d48121023e25c44c08047014e30ba2f2c263007e057c50c803b132a0e5c50e832d14160ea44c080eb0cb6193c25082f10ca9057e1ce86a306460c841c9839714020c84191831f145a0c6450983a9130a19fc32483b30d3e020403985e50ae205dc33580eb02bd179619083230632284c18b8567069b003c00184cf099a0be20afc32106460c7c516831914260ea44c2869f0cfe0204039834d0cd605dc0af82b10acd0d3609780a70b5a035c4d6859f07fa17944b18a2280df01bc1a64667810a003c333496385820d3233dc135195d19be337897d12c2042c4bd466f8cde259408789a08cdf044408489628ccf133c1a943b58cc627e2131c3b507d6098a137c03f13f20c8450042638cbe0ed4131826f0cde034c1fb86668cdf098c33d83b484df098c040826f00e605dc1da899107ee19ba4c8c085010200ec20e8aa48cf70fdc33d42638102098c042841d0cfd1a7e01f803b133a0c844ca466b807e26f419089b68cd3) (ReplayFast.packedGroup 6 0x26741db8a1c96bf08240cf4aeb96ea2eb413a8aea96b303245a84b5398120ea40064b3f967e26ea5a8ccef049208ec00d4b4f836206944ea400d801a092a5a4cb49164e27aa59fc145024d02ce05983cc923b149c292891c967b018c0f24b3987a215cc5ff4b3387ba1b22598c3cd17aa0f1a588c44319ed2c3616183108963110c2584b0989162502561c0d31585002e168800a95f309cc12243f98a6215ac1fc854e88bf0b5c252845e92271c941ee891295eb0f541f1871c95cb14dc28e80d788a2035a56fc96300352b5e1ee872e95a30b841d8467d888612ec33e497592ea116a550c0d315412b2e25d8aca959f0fa41d6467d894619f2566c4510d3925d63058974958f0634563854695971504563cbdf19912b1613682448b030fac1d645558ad214d42c043f187e21552405c80b097212fc25d880c9583133c64844b3888612ca55ac55917da33e2552c19516cd1936224852d09ba0654239464b8c96193254fc2091a0d2a3603c841c950f085c3ec4a5187c62942174c4d305d211aa542c26d0aa929f6266846489f7084427d4a5187362926254821106c928ae1a4836a944f09b4607442b82ba10aa510c0c7049101a6034802b025119661cb8658943f15644a44a1b870e0d4a50cc3070689285e2258466942b13342354069824e04a404e8068940f112c64d4a05841e0a82501c387083927fe5e58b13084a2f424f6c5290a4a214a464c51f0b1d1c061f183d507be1c0238dc71b07ba0f94464471b8e060f6438d49e380a230124e3c08b00f208b24ddc127025202740bb49b983f207024dbc5270a5220fa4d0c9a1097a12fc3ff49a1902e132c485465987c219624cdc16b057125f62668c9092e30fac1d54933890611fc1c6c38d061916a626985a8902b17ac2e982a48f4b101c20287a49017205426284c11015205649984c9102925a601480648237101c08d49638a72114c28e49518052253e04f8064920f011407f48ff8a3e31ca47cc3ab11cb0b4434647f997be15023d1c3ab075a0b14350c02d05f1167602c859c8d3f1494483469d8a6e147234dc4bb097e1d4a335c4bb0cd51a4e3498405080e1e8a34ac695113610243c44695880a101c3c2469391f210243d646918d2223f420487b68d23101420387a68d1f2494202890481ab134406a468d8976329c67c4687899217aa342c44f08d11a0630185d48cfb06345f046718f92201406986d88cd712fc3f0466985fa12541ec85450c5a183c2384667888214946194663989a142a32cc15d0729194e05086450451193e04f85048c9712ec325464d8c9a132426387f88c9b202c26588fe8c9712fc25e87f683af17040eb464982b218aa323c20d03c5186e25e84bb11f1185e25e84bb1205181602b81e68bff131c00545f185920e141a945e997da116a2f0c15902aa1c922bdc57b0f15173e1ef83e30e0910e662b84388b7b0a2c2c845b180021a022c3cc4b0a89123e25d858686d314941b4848e8b530ba467a4389871213ba131c5eb0c4e151a12cc25904c5169661f85428b4315bc21d459f810e05da2ccc42d0b2f17fc2a3459198ee2f6206ac22301a912d62ac84b48aff13042b1457b82ae1bd208dc159023512262048cf2837f04dc0df400b8912002a2bccaf51a1d0c6e194831a8a13122447244ed828a32ca275c4c318d5129e267850a84af060412b44918042164222ec4bb08b9123e25c8cec890f02c463244858ad63362237c353058a0ec2219c38b077a0d02218c39b085110be1f483aa881f12340c684c90c090e4e0fd81a284af095c0d0436998da15121b2c4fd1946151a1a7c2ad01210d360be8508864f09f41408786864b14ac2938944863f14ec29c83108603127424884a7125d0bee19181da84df23a426e88ee84b30964192426384b228a430b8a2c84b30c9c33141e9895612a4470417b890e127424d88e682c3238424788da82bf01143a340db8a3a188c06bc453003503562b8850681a305fc5fc40bb845213441184091814205dc1148231007715bc3514031815a0964070402589d6022c276400f898e1162005c525088233f42a1400180760004005869f1331003613982390491002e005800100760c8c68f40018016003418e8323065200045da400d801600044d0400381ae167c2cc80ba8003000418f826f0016121405b80030cbe03b4514800d001e26e418b803d13b211bc34e84a70d360d34326859308621a3c1db8a26801f03b418b800d1452029c05b846d001e159c1a68365137228841bf82c1004a164c2188691144d009601e89d907f619241d982a9060228142f08139049e2fc406d400f801e10bc4dc400f886626e2006c54b07ea0fac13183b7001a1a342528a28801b00f4603868f145211bc4ec40038d0e1212000c317090a000c07580d10ca6000432783990cb20d346414001890a000c07580d10c8e0264097800b06420c8c01e8355001a25e44ee836706d2288c0078001004a273a007c0eb03d20bea000c00b05820c8c1908951129e00f44ee848501d604bc04c80d10c8e0de4053826f006227c45f9864b139e05ec65880010af616c42f885a917e205841d2834f01aa044c08a84b917c5003601085968007002c1908323062e09bc00680910cd601cc00780030c9210bc0af82f90ace1354034897882bf0ab401e856706d225a44b681a512cd))) (q (q (ReplayFast.packedGroup 6 0x72c4b64957839a073c4e1494d92d627040e889e09283146412248f789a23242459c2f1076121962ac84bd081217aa3fcc0170f5f100c39fc7af07fd1b5e3fc8bac8cff101420487748c8f079431cc09f00cd177e2ac84b911910de614384070bd50b061bc85df058117ce2948bc28ba314e413445b5837a09ea2d9c27d051609dc15081bb0c8d16ae2ad827d17c502ce0598b308b37081c0c0c19d030209122c6c18d0cad162e1038d0683ab09fc0ea4589800e18e2296c02900d9144e61d84f784760912248c22b07fb135466843b985e20eaa1d2c7e3116606f443243a18b1a082e10581ab034e2caa105cb2103622d2a102c59307ce07ce01683aa838314a4663416789a611aa0b1c1110212291a098c351059d045e10281c681d714b40ca8bde801f0b5c00740bf8a260ee205ec0bd146d02960528a34817b29fc0858a74814b29c40858a7a811f029404740b18222043c57140a5892e128c254892c811f023c49c8493125d023e246849f12810176252893880a3014407b80ef15750146028898e808f011c07b8c0480a303c44f74047939603c44c540398346067c1308c128003054c0008573075210f2010c185038100060a98573087a19fc05f808f022e008420f829d01d6059c2c980470dae10cc00080b10f1a31440528039025a058c2da859b017900e64d489a5135600e41bc825d04be269c4d1813103e61742000c08f00ae054c14e841f13322654336837900ba04c40968993130e0a9c02880a317620ff44cb83590922162c2f983a1074a000427b820b133d0176010808f02c616cc2d5858900ba0d644cb83fd1a12261a36bc1530ae610ea05fc08f022e19fc010841f053a02fa0b3c41f053a023c33f8021022e03d405fc1670b6a166c05f467f82a6164c08b8573087a0fcc1fa86d70cfe015c5d7804511ee054c2b9843d07a210ec20686b50d8212b4293873f0c4a17d41dd8323152523de2b98153087610f421980ef0d8212b43a1ca9306462a4239fc4ad0a8119fe08b81530ae610f41f986d7087610cc33f46d780ae2ebc3d046bb82622a6208bc1530ae610f41f983f50d7623d40a98573087a0fcc1d48c5d087610cc088810b020e25640a5811709aa135c4aa411782a615cc21e843b08660ea41f383f50d76317425b811702320b4447b86d705e2133c39b87430e7e148424e8ab491ef042c0888959016223dc33fc9810cfe260a36bc71700b21b5a47bc0ef14d60c8c53446bb8ae6159c0a98573087a0ea41f383f307a210ec2198111022e046408588f70d7625342b9843d07ce255c294852704d621124abc4b70ae610f41e888c892ab04140b2c00502c925364a6895701de02c44aa48f7896e044408b811911ee1c8c29388c892b329d453b832312f523de4ad8959129a0c8c3864279846e09e235dc6bb016229ca3d7c14b02091e360a780e68d77054c33643858ce2016441e871901a623da075c0a701d5059600b82f881d704bc0758111004230840b242018f5e1aec0ae878c82ff05fc100819c862b26ec0a3c141024d02c6058814685930e141648314989b313445786fd02ae1e4a626cc4d0f6e05543974c4d82ba056436144f183fe31542784429858a286a1bec38306fa10a2625c035006e0952623c56503c530fe26881e2986702b40724c2f882a10d21f7c56b07dd0fc629983f0985311441848482984b126c26085211972143c28685e8981f03246074c0d8a320f2a603c2810bd52f561358bea8c2318445ea4935844624262b882b884c7147c204828504c50e56140839486ff24d4263890885ff304c0d042c186fe0b0417f4c0581de2aba5ffc2eb09aa33d25fcc4050bd510c6202843093130bac4c44bed81da03ac4de42658a36145c1324bdf846e0a2c1284bd5896606ec0f14bd1899a0bac67a4bc9830a071a08dc28502350fbe29983ee896312ec25844b3897612ca5d6c4bb19f119ee2698c8489d7101427544e589aa2eb2066c0350199013602684e48bcf04b42f34049809219ea343c5210d0d2f162908cb687df0fbc2a74bc398ee150a1b8c087011213ba02ac04f00aa0dc25e0c0dd177b0f345b183ca977713a42824463889a0b942314bb181ea03ac4c74baf82da04aa20dc3ff0806106c0a5808c975b113c232459f80ee167a510ca2111792dae5a18a2d034e2daa10ec1e503ce08740e34a67847232724dac3d1181107560de81d492ff104c200466d8cda26d4533897e873f2da41cf433f808a0cfa5b4c4cd1905278e17e892088d3156c2ac8886873f2da423480c913c604a4095813f073e0ec45acc2f716b12ea617283b0974b0c3c12c4b7d80aa2df2120c24119f52e86038807d045102860508176838707e40e14b9d81162e720a3c14701c518ee0438c2483fb18ec0fe4b9d80f208a25bec2c5003511a62348b69899a31f2502c2831409280e501840296c70e2c1874b5396d22072510c88b05162162234c4cd16a611a4227851b16fa013c2d88a2116c52e6628f8262972f08e467d4b8f86a20daa5becb53099a11342344b758a72090428e4b49892e23a2593c2c316c1196620286588e372d244e28b2716351c06380871a96d325240de888a96cb0c8419d89f896c70924060c0c100352d8611d823d00352d661728b588b1f147c4f6858e848308fc1204b4f81120c3a5a4cb4f16910906120801a876f) (ReplayFast.packedGroup 6 0x24432f803d0cf3269c57989bd034e2bea32fc6790cbe057434b803b12b105de4ac84d118c205da4acc08300e600f4497c231035905de32f8679010201cc01e869702ee05742bc48df89aa159a2c8c1550b2100fe01f8344908b101c47f481984fe0a043ac46518ca224bc25288e68ca3126424688e085f70bec5148651177d11f628d851909062a7c23e47f99432017217dc2fb0ff228723e2c7c5050e1d722a7c54f0a2e119a30acbad0c2a12c20f4cc3d03c1043e0f4895a82172064087810b150120662d1810914a5170e5858ae702122a3a0f4c9590222042452241d58b86075202ec05d094607a425688de80bb206402e88f09033127c0f446bb962a109c5e645f99176206a1dbc20f042e20620a2c527108904de21e8145086904d617e80bc825f0edc517412d825a04d4097813915b904b62fc812d026e2a8a2fcc6bb152d03b607689f48847147c61c435986b21e021bbc3770bf110862118421161d00d601a8037156d108621089fe8847108c4ff4adf80b2290a0a6c08700ea05340a08be50c752b6616d8b8e8237046c2038c7e901f146428d847e8ffb1ff448184cb101d1ff626484c70ff9003e2458441001d2b1629084c1146903ae1458bd301d5172e14585cb1569241e1f0890695870e6c27e49b389461ee220cc41913652aae26184c1120919560cf8cb503f607821bbcb630ca90d66555879280bf0d641bb805e88730f9c21c85928c93101c3244abb9296085c45e4ab98462078255ac28b04f12aae145876a95072a0c5f68aa6820b02d45fd810495331c9425d8728952312ec485473582ba05543ba45538aa60ffa399c7330e6a12ec39e4733898212e43994a8b8e561be40ac86be94ff27d459781b1034e2de41c98b4c8f071e0c0ae87968aa7154c20049938782319c200443992fe104c21c49578a322f22422c529108902ee13880ba8ff30c844c9435186a21fe20eac4bf03a9082e4ab820a94f70fcc2e44a79880e31a253ac4cf06d529ce1118c3e824b14dc614409d824a027210ec4d104391676141859c8cd3149c3344a49898a2922528c4c514a10d7e202835e92c708fc4b14a7185860ec21b3c02b058a0d9c17c43b5876a2e522ccc5170a361282070c56d01c1165e1f1859718210a7e14f8598930f10144c3403187d600c460a4a6f8516297207cc0d301f129a620389ba94cf0fdc2e449d3828a274a340c40f0d02310227cc4c309f1297611b85a694b30fd41d64a57850e13142be4a3987ba2b0a4ddc2850af916162a085850b4d17064a2894b09ba25220ecc28700b210242e081d8838f114c0e3464d947226ec51e461f87ce104c4bf8c5f058a154e633861e8927112c34e43c7879a02b4598425581a60952163c4930c99053e1498b7881c309c412285190aa500c61d683ab005a0be400b82c705860f1c1e6814f01c200c467d4033806a00cc07e4a4f91ea23641ea88d092132ff44844a4d834e06d45ae449d893a126c47a497781de03c44bb476d8336062227fc50109fe159a3a5c76d0e9a09f43a5476d850609fc3b64a47850e0a143ef47d5850e0a043ea4a3f807e2c9a506ca0f06b2283251cc05713762aac0e88ab8946f07bc186464580ee191251ac55b180d277e14588968a2315f4288845893b708e45338ade939b131c25e8936813b02744e4c02900cd12860f78310892b128c471445796c214720b0c1610602115c25084951259115e180893908ae0c0458449a998f2119a27cc39b09f1268e2678c82884b10945b78b47034e28c2212c9a913be06d459143a1946a0e844d189cd084a27224e6cb1f035e27321d0c3a1036a06a44ed842513b128d651a8af3168a10945a04a35946a28dc0d38afb084a2db251bc9bd084a28ba51acd1316cd28ce14581550be528662b884d10446142a4f7ccbf08cd0bce17983b092eb14445f045bb82aa340a07cc54701f2160c31741b989460634264820f08b625d430685d70b76310407b81b893c30fb450c49d5808a28020bdc17b14ba295c0e58a5893a72fd420e41d7850e132c02c840903ad14262518924839b032c124417b82f62dc40e78b2a82f707440e68b2482c30584284817b11e1272e161830c92c3304c0cf447b88ee11ec28e45a3947225840da8a32832f065c2d18d04871f0e3c2774885836e06c45a14853916a22141458852938b2144458828b1105270e1e1851c8fd31fa43e4828b0fad26fe36f8c530df9204e24b8812937726ec0e781cb147d26ee51d81cd155926ce06f83cb8a760f2a4d8c9b1166a2d540d38a00936326c40d781a9138926c658d81b513a915e62bc89b3137926a60d481af13a1269e1d089a395da06bc4d743a1836a06a44d841ad8742268c4ab81ad0742268c4ab89c2934b067c13448a790f6211414588a693470e840d981b50352274a0d6c1ad137d1dbe44b828504fa1dba4cfc55b10e5265e08c8ce8932b2d9c0d38b4093270c8c18c8a12930f0e6c216427797b2300c13b498387e6321a4c0c2eb0bf525ee175842e8c83013c029864092db0fcc1d6496b84e2338a05dc07d00e208c405d8c9088fb146428d847c86c701641b140ed81da2a2a0edc32903b5259e11c8ac492b7332c5374959949a2b640878a7892af06bc0db81b516310a5e03e807b052d205620382810ab6056440a45e5821e293a05ec5e5017925364a6895712ce)) (q (ReplayFast.packedGroup 6 0x1a4a0b4c169082d0d1e669834688f30a1c13f8780882b0a0c3ad43479366125458a80db082a142206dccc307e60eb428288c1018a0d141a38479147e036a284c51f0ede142442d893513be083c40a4b15882a125458a865313052c5620a820d0a3e1dbc284885b126a20544efc4c9097e24da49ac4a3110510564d98b19092a24d41f98414926b094432589df162a14a449a88c8963711f418185ca96330a1c42d4add8ae2321c09b8adc962b246458a47618ec210143b247b18f4a1ec258ac4a310a1277e25185b0892b12544ef48438a4e14a44214b0992660c3457ec08b03392bee225853707ce08141d582e508ad282e17b82e500351fc63f882870f39264605783ac92df1e8420488c691bb101c3d047ed933e23643d083790fe91f864b787ed097e237218dc2e50476172a0edc1db06362644505432996ca27ec1948b94895b0a1c3f04495892a12b425488f295e32bc447584bf0fe12bc625c84c50fdd2bb61618258892b334c24a44a78ade129a13bc1bd04ed0d761ae843695cb32d457245d598be17c42ea473d8e7a12fc36a4ae78ab224fa4d7ccc308ce27bc4a1c44d1519246648c89af12852b960cf81fb03c5250e25484971285246648c844b1986285c17b82e515452a7624b87ba8877172c5294417882e10ea002c005153910661f384188187030c1d849af923213344d78989089e0bac6618ae388c6172c1d84ad7892e249a393c53b17810806100815502b21c9a54eccc308d6119417b8a9e935f26bc4ef4a8d889e172a1bbc44d06ed277e2568b48935f334c48c497385060a143a947cb8d721c4c02c86ce8e97131c5fc46878e961a1c14082870f95246648c8931894624c21c3c401070e02ba498c497126124d628483e3126921c625184ad10e125561d88955080124665ea8918815f1ebc05784028bcf1ee44088059120910562b88cc3191204dc21e841502de02342f38bba929b01d4546493589461ce248cc8db0a7208e4661879981961e6248ac2850ee5236e29f800c91830bb41a34203850a21920e3c203038d21b6016824890b7128c408476f894622c238fc4510b960eb2382c3dd07ca21b22e5c0cb0b95052e20e814b08051a1e142874a892b12b424a41f383e60eb232fc20507ce0be41d5464987ca23421eac3d512320f8c39143d587aa2b5a30ec61d122a0f74395461d87c60f5438f45d5882633c20ecc4cb03b1172e062801a8b63156449b4591918210243cd458d80c20be224ec1d511e9050e0a1861d02e50aae168828987ce0eaa13cc2870d0d0756419852904f20a240ea899f11c61e8446d82ab11b2101c24e859085570aac2b8865f08722342155c8e30a5228643fa82ab0c0e23bc251858c8557189c25185408513075413c882310661dbc28f899f10e6238c3d088970512236424e86488513225c14483d10556054c64345918946108a155c2a30b961754155862911a22f6c3864585881228d224ec4bb11dd0aae080897e85131e8444b85910e1907560ea85b111c620cc477852901920ec416884a30dad07561558279106621cc47188ef03aa0a2459c849c83ab05b44a68935041a1fd40c684a303a9127611b870d0a52329446884a30b090aae411883310e6225c24e88d9055609f42de815d0e191276439870d0e0a0f7424e4705846e32f4069849d994a234213cc8f500ba20cc294849d10e625cc4cf827911c623cc3d084c10846216c20384090c4e236446386130ae62f743fa88ef037a123c67783490f5d09e6419849d10e625cc411870504f2189c42d42798b9a09e447987a1112e2b1408685f292e7127446d494d8ae630da24ec0c9106614a4471849d07620b4434688ee91b721cc14087a0893b238c24e88f290b7150c29488329047224c411889313be216a449c873051620ca438c49711b520b606988308c9b1934079894c8f33031406b851c8e0b1dbc43888e111261e643828a3310591e563ca8409080e22fa3cac797080a1e521aec079011205c21adc12b005608ca023c04706b62bc40798a9c86b7011c4d7409181220d6c1ab835d12e51fae59987ea9197238438283dd119501460288afc92b32d3c30c409f83c6079404f82308f9b256442d82830f990c56243831495bb05bc04649a98a4e108a035c09f00d51a060aa8680807b00f44d440d7807a035a55bc03d15c9115e01e845693b700f44ed4909807a2422551c03d16e92a7e01e8c78883700f420d4a97807a2df2120c03d04812a3e01e8b60950300f45ac4a53807a2d4206dc03d01b5291601e8cea941b00f465545e7807a2ff22cac03d17cd023601e808c803700f400d4103850a055415240ab846e2ad41458cbd0bce0a8c055810d02061654205496f899212ec3f741d583aa195a4adc4d7167918362948422881f103c0c6820f03ab0754306495984fe09f43ec469780da339c01483b08cbf0f7438645b191b20aae1f1870c827b133c1b940c1807a031c06040f98ade140a056c0ad01c50246506896e810b101c612408387ba03e2040c4d519ad01ce2b98c2a807b00f42d8403f89860d9201ec083012200f401f83e9035a01cc1568697010a020401e841d0741033e067813d19790a46155856684a3133c63e4193846e064c148825084531024211409187e600fa041c03d136101ce0418073007a02440bbc2290359024604181770102) (q (ReplayFast.packedGroup 6 0x171431385cd0ab212ec30686d705a20a3c14485bd0c62175c31785830c26181c27a81d5001e2c4423687710dc601343e7428f8ab212ec019816b051a019c29f852915961a1c3068cc305420a3c1a882f315f10a865ec86310bae18942e2852905162f7c0d282a0851f19fc0c687ce8067019c146816b0065089653a8be9076a0c6418e89fa806714a42a086270c0e2eb416886570ab212ec343828f04260894144856f0c26173428f8b9910ca0ec405780b701960d2425884db0066133c09e894f0a0d00ce378803310b90a3e0c6874c844b06343ef4067851a14fc139800d048a08ec11e821d009e00a400d822506a2019a112c4d100ee08944ab81e2851b14fc1398d188427101c5cc41cb897e12e43f24147908a1bca074c0e701d230cc0a3414195aa039c6198141152a28b407a8b12837b0a1413e875c82f30a141418748821b156428486af0c0e12ec5d682d10dc215f420385fb0de5020e401869910f101be33585590fba1e1c4da837910ca228453d889880cb19ec66e8943116500ce11b87db113206f40868082801f07540b580650a82189c00785cd006601bc05fc6cf0d321b9a037c16b0aba220a019c16b00ca150431386250b8a18bc2c186310bae003c28f828510ca156430985cd0c0e195c25d82d30bd616f401989a30dc500ce637828502aa16ec1528033051e0a3403787e8809b0a140aa85bb054a00cc147828d0426072c247804d0965003e3c9806502d61504313875503aa05ac2a086270b9a003c35486990d59003e34d816b0a8218942fa85c50c4e181c05f800f0ec902fe20a84490ab2107c2e6851f0bd616f43b982fd01a619a405f83bb09c60a3c208817908151d562e687550d321de2037c2130396123c259838100dd1aae355875e8ecb1ae43d4878b14de1dda2f0c78f02ba1eca231cccd09aa118c272846b05ee10ea2bdc7650bc215ec454444b89ae24d21bbc44b06ed0dbe267836e83ab14fc0ea465190e2194222cc50d08b116764b986208a13331428445118a421442018c53300610a7e2b0829e8abb09f451944598aba25d2222c4070b390b4e169844508b11d963c586b902ba1eb2355c76502ba1aaa48ac2810e910c9e1938915136528e637083e50ac20a1413e87350eea1d742a385290c5e1b5c2c1860105a210b419783b1016e03fa370c6e1050a09f4356474f8e9e26d41ee89df8d5e0a1c36349b7948e1e224dac7dd050e1e1a40fc81f05021d7a370c6af05021b82430c789050221824d9c32710bd1dbe142827d0eba1dcc35687350ede020a4c4c157010525ce6628a808e9f0a0c14286a907ba1d3a3c2c97310ba0a043c2477b850a09f43bd4973850a09f43b8488782d61d043df8855116e28cc443438784861ec21a9c0af06a6022464a8386926b0f9c1b58be905f524c6044895490fb21f42fd491392de0f941ec8722840b164c10280c5156d1a3e152868f054121fe3c98409113d1a3e43f89be84f7101c204868e821b043413d4909998a23ee310834718e923061e883ac90ff05541ac4841947e2ada3d8cad105e51ca630688468b4f08ec17985cb07620b4439442f38476172c1798a8e817f034c05f85a68f4b101c38846db9732108c2938529136e0f8c36d40db82d60b44173884101b61a4c294868d0f4a1ec420488fa90fb0b742e5896c90b7051421148418a3e15f421186030a1e149c2948459108116f613b8ab5051616f4086874f14ba1aa2394c16b0a8e189c303885b01b61a4c34a8bad0f4a1ec43948a3310f9216e0b585470c4e181c314851f173214442d8484b89aa0bac235484387e61ef451c4837906e1ddc14387d0906f09fc14087529027204c3bb828510c5204e13e82810f151c9657a891289531c9420386b8823f047c21b42db920a10243dc413188a20c0c16d813082d712a40b545b5846e16d237cc6f91472229224ac3f3181105ae0b58495100f0bac4d7416b82d6128c49d47d38826317c1ae83528f7b30cc1d6430787d214dc18380b3078e091a3b4c3f307561724617899105ba0d4a3abc7690f7a1d5c3c786990ef91dbe05b83b08dbb21041ee86dc8ec3055c216468f909622ac055887e82d70014347816a8da30bac50a468f892a001450c89190a7e330c57c823b08fa0c0c2f2c5cb001905ae50c89311232058e29f80c384e60202052c0a502c6179456d40658a4a210a002c49500ca05ac2668cc313120bac00280c3153d193e36883e3100d0ebe0648ace80cb1254032898102d5019624a816b075e0f44032458f924a0f8c39c44ad92e612b43c543af998613344c48463151a0eba24bc4970eaa0a043e94497850e09fc3bc406580ca12544988a9d15ae101c1748a9d092e0a1c4094497934224642c7849715cd0d1614387d682d724c4032c49500ca05ac1f98983075a29ec08f83f3068a17c4201416b80ca26d40b5450981921884123834785da0b74547416b9232019424a80c9159e05145e883470c9611a40b588c909461a3a20bc537060e0fa41e38ace868f019424a830585ce1882063c2450496031c547416b90b609fc49a407580ee01d403c816b0536242206dc761080e102441b4065860a0d1c24a8bd100ca105c4c1865301b5019666184cf05ce0dcc1a183030762032c547806508ea193a182c495068e330c5e88251082e036c1f9821f15ba0c141a244178946) (ReplayFast.packedGroup 6 0x5ac03785430c4e02fc1ee80ab0106013438240838b9a020a026c04d0187003c1e88c090a5205ac2a1862707c60f941ee80ab0a3e030c06387e10fd9031e2ac816b0c7e192c06384ad0d261ca2063c5290225030e2ac800f07a22004380874f097e036c1d5406f801e0f8c1f283dd015614a41e8816b0a3e150c313860701863024037828905a22eb4458406f80de223a061c891114218fc604889b136e21943c440ab801e0f4429f8103018602ac294816b0a86189c30380c7051204561688bad0e71031e0558529001e05ac29f80c7022a1c741ec88ca822b0f4447c40c781561ce4061804d8a5205ac02640c38a7e030c055828d0a52156400783d102d61bf408a80c702320a140ad860d0976173c54c415b91f212a208cc6b707be1ac2063c5290a86189c2ac851f0c7e031c3618285084621943d2411587a223e439240ab801e0f4429f80ab020733341d68d1506362be2055c00f07ca0754294816b0156150c31386070206147c08a828510ca0464144863f05a22eb44824119801e0f7448d816b020614a4026411582d602ac00780bf02060f7414683d10ee60436144863f05ba1f4a055c00f07ca02ac42588968157003c1f281d502d614a4146800f07ba040c05585430c4e181c28f810d10ca0454144863f05a22eb444e41158206003c1ee852902d60134451410d82d602ac2a186270c0e0a0442f828905a22eb440940ab8f0e02ac3c54103801e0f8c1f283dd051a14a40b5851f020602fc2a18627021a019442588bf04061e5a086c8d90a52156408688770c7e186c306869302272394217410d850a1dd2081c00f07c60f941ee828d0a5205ac45088910c7e1a5444d84bd0ab2218421140ff8e1e0f6437f40fd8d6a0f6435840c7897612f438940bf8a52150c31285c504fa08dc145825301e217ca055c2ab0d190136346803385a217ea007c28d0066003c3bd8886806722dc007c00f0dbe05ac01985470c62175c146804d041e28140818358809b05ac007804d051a00cc0bc87490fd216ea033c4bf158d01360b58033051a003c02685470c62175c3b58103042e215a026c4d102d600cc2a386310bae0a34007853f04e6320c0ba8067037a0134152406782aa1aaa019c28d001e14fc139816b0a3e19943af85470c4e091440f8865104a0d44179400f8ab214fc139816b0a3e14a42a086310c52175c00780bf018e00cc0ad822b0dfa019c25c86c3050a26ec10b82a50232045452d8a8900520194036406782d614a42a086270a3e1afc36a873d06f202aa019c0c702d614a42a086310bae019c019815b042e1a1c34740cf951e0912019c067018e02fc007816b02b608ac29485410c5e160c316860f0a7e09cc0678033058e03fc3c9810d0a5219843ec8afb008a1f7406980fb01fa044c08a85de819f08ac0ba80cf16f62c14108810982ae1f7a067c0cf0e99019e03380c7001e056c0b585290a8218c42eb86270b9a1d5c2fc810280cf031c007815b0c1202fc0b585290a8218bc2c186270b9a15643c781cb0fca084c455853f04e6058c44a804500ce229406980fb01fa04242da886682c70fcc4bd87bd0df1056e0b180be828f05542f0410d8422225c02289ea81ff08ac3f180cf84222dea063c0bf0a7e09cc3108cc505ca031a05fc0ff051a02fc007816b0e72033c29485410c62175c49d821702061ee207fc16b0a52150425d828d017e107c00786310bae156407f810d01561b840a340ab8a52150431885d70c4e173435f828504c61bac055860c821b14a42a086270c0e2eb416886570c5214fc139851f0d5e063436386e1021a21940ea86f108962e8a07fc0bf02d603fa0a3c2170d1d03fe29485410c4e181c5d682d10a7e09cc2fd815a819f1bd429f8273019e228c421815a819f0f9c5d140bf801e05ac29485410c4e181c31485590a3e0a3405f8733019e03fc32b86b9095226ea07fc6e10c1a0a8435684070dc9033e2ac86af0dc2051a05fc53f02d609cc007828d02ea02fc067853f04e614a42a086270c0e195c5d682d1097618c42eb862d0c1e156407f8217058e040c0c982a10e6a0a920c9c27d0ede1de451c830703a903fe29485410c62175c31385cd17ae1834150827b0ef902fe29f816b04e60a340ba80bf019f15ec58240bf8a7e05ac139800f051a14a42a085590976189c3038657017e063c0c5861318de2eb422180ff019e056e4ea81d481ff14fc25d85590a3e17ac34a8cc306a2169c57c40cf862e14a42a0862f0c02160c31285c50c5a0a5431385590a7e147c430800d048a02dc11a8c4b0a2a0afc067878505b218fc2ed8327074e15da067c4f90736261c27084df09fa056c066c0cd036203ea05fc8ab17ae084c3c7409585ca2a3a033c3e713f90136577820d034a078c0bf8af6801f003c266853f04e6335a007c52902d6003c2a086270c6217342eb828d009a22c405f80670eee09dc3a940678aba055462087d0809b00ec0b5800f051a013429485410c62175c2bd8813138a0a8a026c03b0ce619d433b86f50f1614a429f85410c5e18042c186250b8a189c27a82730a3e15ec4548597080e10b41bd881310c6219411b8193113a033c02680b70f62091a026c0ff120e02541d1400f82d614fc13985290dae0b44147828900660754112800e80670fcc5d1400f851a019c0b5852900662b2c3438bd90c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac087801501ca08ec00c800704e208941d480c300ba0c740ea8831119e034c5588179028206c407b838081870ea400a80e5000e1394178844f08ca01b42b2851d0a46030c0de816b11e906f61468833037a1c2c3cf88cf118a1fcc0698ade837b267c28f85430c4e18a416387eb12260af2061c0c302d61c2c3cf88cf118a1fcc02c882d1481030e5168ad5037a0ab4589843d01de1e5406142d382be043c070826b002a001c6618271007a1272163c8c30f3a1fc443242bd94ae1e82146c59105a506f65c388851459057e070810f0032001c112815f075208ec138828d04b208a4586847b037a01745b541bd821e08ec0af8019000e08941d48259161a11ec18680790116139411681ac82bf043c00c8015000e03846618271007a01740af82c7045215cc0de825882bf094c087823b057a043c11d845300320c840c481ad03ba07e41168079061a076a087c15f021e0cea1c0caa7055a2af21bec7090dfe0e6c381433b81c2330c138826b19de282c24e410f82be043c19480e104d60cec00480cb0492146428d8b0908f90cee0878cc319de057c576801a821f0384135815f04e20cec02e8cc307a20fec1d483210ae609241c3810f001200ac1a081a1035a08341568001008a00fc052816901690d0628d851908fa24cc57e8340821f330c124838704d633bc1388a97147e1cfc23e81a1035a083415682330002011401f80a5821e069c052433b82be330c17b82e50875057e0708cc304e209ac67782ab093a057c129c0e10762090c138825303b50aae4f780cb0079057e0708cc304d609c450b849d02be0e1c155837c857b11ec0ed42ab81c209ac1388a17093a057c1d880cb07560c8426b833a82bf03841388cc304d633bc07283ab07a20e0461d82a717e60ec406582430b96035c11982ab0a46057c10d82bd05432fa43d7427b84f6293459d415f942e017410682a110b20e340af824e871306340ec431b92061cdc022809085431504313838907320e3412782a1008a0c6c1cfcad3065e2b221ccc6070f92117c41e438d966e2d5c0d38a0887130e241c6824f054201143e5424f933a093c4ee438d9072213c3e3839914910e262f38a5e870b0b8c0d6438181c20ec4121837d83b611ec0d6432181c209c462e83fa86370e1401f40fb8db219c407d42bb86421cac1cc871081c32f5412280e10a3208d62b9823513610ad666a8162846b144c2c582b4837b08d421e415b83b60e34282414382860aea070c2450476092c0658bd5198606f40ad83a905860c6c070831882b7056c1d5433b864e09da114c229149d0ca6586825882b7056c1fd432797d2076a0deca8f03790c861cb839d0e29058e0b1849c84531c04114431d83aa1c2a01fc6bf0d821acc1cc803e8633096424e430783b6127208bca73022e035217dcb13145a03bc56a42ef976e2ecc19d8a1085c730ec64f82b8846b0c3411a8bf48187267c38386b10d921c2c14380c285bf275c19089d885b307b40fa89e885a7267c3cd88eb119a1fbc578882f11da0a1c2978c1c858f28b45db832f179505ce03b808702e50afe14086c4857b11442408389059d0aae241801f83de2fbc51b401d803e00742d141db83b60bea151c02d04950a86150832f0676298a150ca65066a29820a1c14305690a3e51189e7095e28c2146cc8904b20e2c4e5427b865e265213bc4d9129e0db2129c26b0b3214f428e424186462f3a000c9bd000225e211ac38b1911058e0b1823506760cb44fb423594020cbc5c9400f87520b84007422984520f841e9872084531cb41ed8916844b330c529420384de23ca0f5c32914022e7c1918b9a8397146c2288453037b172c12341939256055c3e1417998662672099c56d0265058e5cf89fb066a2e420adc56d04e204ce4a08550823f0fb42ea4119953e090208ac5d50b92164c144897f0826047c30f4113993a035c551410d891e12cc15e83810bb9040e164836a81ff150c31386290c0e144207ec4590845036e2ad860c812f0e6c26184f9130e10c427e837d03d604cc04b40c78c7e187c14440c3897e2e6205fc39f0ae902ae5d483b105ee294a041cccd191a091416f82ef151d01be1248ba905ee2a3a026c2e3151d003e17982468017002c3a0804d001e0f8c1f2800b125223bc14482d10c7e105c4bd890b127e17fc49b404d801e0f7448f800b809a1b7c00783e5009a002c037897b106501be1f283dd07a201bc414400b851a003c1f183e507ba01340b588270106002c419828905a2147c31f841713da150c34686270ece080c41c408387ca0f741e887631052020c20485c91069020e14286dd0976156442d400b908e20fc41584bb082e10bc0058848809b02ac2ac800f07a205ac02680bf051a030c04180c70772036c306897b0756187c34840db897e12f436540c78a5205ac2a1862701060f4428f80c701fa21941dc80fe81870a3405f804d015614a42ac800f02d61b1c35789df097e0f441dc82290de102fe0268529001e0f440b585430c4e181c08a83aa81070a1414186a8809b003c1e8816b07ba0f941f1804d010602fc06180db051225ec604861e81b7003c041816b017e1c14007804d018f0f4403740c390ee25ec4374083809a003c1f283dd07a2020c4bd88968107223c037c2eb0755013600783e507a23024061804d021a0752026c00f0a52) (ReplayFast.packedGroup 6 0x15c401e82b7141a00fc6068244807b007410f8227198600f4046403f87520ad201ec14902a21002017c1f503da2dda00ecbd50ae2050c001c02f1986007401e8c09000500be01782ad000600745f980c906b500be001859d0006330c135801d005e032412481ad04ae07a423e8061147d00be135802f000600740b280010192330c26c82490ace0ac40d6812b04ae00ac420847c805f000c00e800118120324661826b0ae21a8c0348249090e1464017899b007e0f3c2148125083500fe1de85f107fd00be154812b00ea061a00ec621000700bc001801d198600f61d48140805f00f400182af17ba00f41578003003a330c1358001075a090c0168cef0c860b8455b89c707260c3c12c802384060094212401d8006059c001803d055e2f741d88001007a05cc0018cc304e209ac4a8830706da0f0c649815b005d000e00e80c30752000c66180aa803b26bc001c03d0002030c02183e7055e159c13582ad0b120b8c1d483d1054e0834138849d0006088c3fc81df03ba008c4c98048800709ac13880c300860ea424e803d00020f9c15782ad0b120b8c1e882a7041a339c4dc8003078a007402e80490045007601e82af0186010c1d482490a320a9c0008003078a16244dc8ce70a3609ac15682e302ca0f4413884ff0be211fc39f865100920072001c0c300860ea42c4803d137209ac138849d0492000415782ad05c6059423e86510005008e01f82bb14ca2c3c0888a928007339c1d482490a320a9c156829d1326000a00ec16d0d721aa435e80670d81000e1d983cf08521cfc096804900b6008c00e80030e85008e4e7898513ba28244bc89ad0cde008c05c405b95622a9c4ce8a6d1536290c0118093016202a2024c10f01ea273c02d81cf13cd010e000803d054e030c1e882ad041a09c413583b300d6088c10d82210ff212740ed83c3078a341c09b80e100be18e44e480090492029c1878d11007e02241ba8425071a02d40fb81690b86010c197804915d1017e1358271007a0ab4153806b04461fe424e81db01c2324c0618001078a04dc10d83c31a0e07241e8820d00be0924053805b047a00fc39f80a480bf076c64983c5006a04dc1e181c9048607bc688838d084a04e40fb827b139e26f451489791426288c013809900bd0386135803d00d6086c00080c304e2088c110849d03b60f0c683830b01c2272412484ef101d038600081db198609ac10d83c31a0e00ba035c26b04e200f41068001018603840ed806b19260ef41ff406b84d609c401e820d0002030c07081db19860f0c0ad806b005d056e0fd8d0681c3267c0ea88e10f3e23143f98521071100be67780e1019600ba061c179018600f4661826b0002056c23084cd09aa02ac121849305ca0e4c01285cb031207e41168079061e09640d1c2030849056e2328cd102b505e6061826b0002119c50b815a815302a461140c3875a330c138826b02e61624061417384e209ac00a849c82df0e8446c416d814a19ba07ac0f51505016e504899d130a25e44de824f00b503d607a80ef14d905a64c2816d137900560b48015067a0cc419b8a0e826f0e7c4ce410f8b462fb452140a7826e043c5f6832f1309000e0538002800b19440ed81d51062001455288e682db26b42d6899c82d300540b48333065628a20b4ca1306722ed2092c505041206b201ec03d0ae610e4000403d807a0194092415b8a36145c2268377049225641e34125807a330c0928141870e0922092c271048600f4661826b000233bc0658ab7024a0ea417081ad0346022c5d2849c824b000467780cb0486330c55b826b075606b40d182ff010e0efc64a8400807b09ac01e8cc3024a02ac124823b000206b412b819d08fa021c1de8954826f28a45358b0e824b00f41d640e18a6e049406b8456807b00f40708173019633bc0008243198609ac55b8117834606b201ec243198609c413580010aca045c1d48cef01962adc01e81ad0342060c4e18306822f33bc06583ab156e045c54f8464822f16240ad410f9616284c0778ac881c3032c67780010572090c6618ab7035a081c01c407397aa0a6a000c00100e609c468c407381c2000408783fb02da01cc64080c9181e30d4093410f8002330c087838718e9043e00080c9198602ac00080e101920fec0b68baf0ae609ac62e862100561624119838481c33024000406d948225dc52a401585de0054196832f1459005651283351795001647888c50736235a000c005002a15c40708cc304e209ac677810f00da0ea412480ab04760e1c08b849d026e06843288001058a286c0b489548003339c39f81ad055a000402280a50d8504de23e82c3068101b600a8571021e00140708cc304d60eb450c843d026e0ab4613806d0282056e0d081ac821f03841358005002a15c4661827107f605041d68cd50187172c161831881470b8c0b9819c81232fb44ce400581c2330c00a80c304e209ac002849c80db141427384e9011a05bc0514005802a286400a80e104e20eac1fd800503b6056c18682ad07161682002c0e1002a09c41d583fb064e268c1298cef076200640e280cb00da090c13580e51986030c13880d7059e11d423d8505054e024400284a5063502461c6827b049e0244147883a8187043c061415f98320ae20a0c5710c8633542c4410f899a1a12061c4cd15c50056169815f01c2)) (q (ReplayFast.packedGroup 6 0x26a20e2c919022a1efc34685270f550706142827d0f0102e602180b88317010c00540ff8a3e03fc287850d198104561f3811481db114c076411b850a046a0bcc29d0401057e229871e819b1034210409d827e1002021c16b000224240e0800117aa012428f8691038a062c2a186270086243c3d38875155628d2021c049038207145ea80010316150c317860102f218b414a86270bb2181c34880430a3e131c0af81f503ee0f8c05b80cb040e13ac5618987041a055c04e87bf03761a3432b80cd0ed5081e3e08a35111107de000824919860d1c1d841f58f6e28d444041798d2224143dc893b124a05e439c41c59432010a0e0c001092a063e2b987690001062e4f684170289057e36185850ddd033616a818b031e070431785830c4e184c24784b306960d5c27083650432033206ac0d509b6184204ec0750aca07844e4809d02bd044622c81110845010e5ea853f0085066640487c90eb61b644c488048087000466188fb0085065654b83fe813f027c572416382c60f741ec870c82c7192439141258116305a08cc3b118ae016a07ec3df07ca1cba07dc991075a0eac162835281db08fc3b640db880a323a069c8a710460bf442940b197162e3419189f4815f10241b0409f996a066404f404988c61674024407f97aa236a03dc22b0359012603f8a1700922f5403f8065134211a4343816b0a3e01ec1448c4d0d222e6421185eb03ea14942e98c41116901ee024823917aa01fc12480cb018a119c11c8517153e07dc03d82971a0101fe0248239140e012417582e500ca2f540b580af01620f4439382f705ca046403d807e8163012417582f705ca01944d0846917aa1a1c0b580b107ce1064393811900ff2e8403f40b18d220492057c35308d20b4448e89a11182150431686310bc6175c0578687173102be43f896f015e10243ff8061188102be3d586c30f760bf419f4061913e055438c4049998614fc021800b05d20002021c0430092002c0b580a30c9602bc05880608147028c1a2878081631a442b9843880c302c42ad84230a1e14a4030818d0f9102c641087d70a52063407e40af8c9620dc16d888301b62142051c27f05021d6a024c043001625ec0004043815e010c11e80a301ca1a5c02440a3815e010c11d8095038a0ec42968c33014502be05780430016000411d834716360ec2057c043015e002c0008469047621f41a3823d01ca06841d882430c9602c40b98837092e199c0ca818d0ce22aca058c1450d22108c46484a30e4902be021800b0a3608f411d8001148a119a051c7c3122220740368b5300b228f2021ccef049214b40728207043a010c024c7c31222207403682090435010e0218207049202bc07685230a5a02dc57c80010ae20d4c0b585f10ed200641ea85410146071431784810b0613fc0bd820b01f5010e1038249015e087429180e515f20004069855b02c6012434883d50162010c2a241638ae6058a069c6ef111221d43eb8a5101a5087650b82e506a5086e02c8a3a81a7220c377882110f61f5c44080d307ba06341f98aae8087189c2b084790085082649e818d1039081e29e80af049107e603d807f80e201f403f8cff035907de0c18a9f00fa067a027c04f043a014a0fac4230a4a193a0f6c49f0cad074603b89c880a7014c027807100fa2ae20b6c3b711720edc0b641cf85da0b745294187830e18820e5c495000106f630b837e82f30e6c1f1876082e71f1413f891482db08443f34169831a01820b3c4f70341058e26c856681df2bcc55880ef139d057610b858682b7032c55b414182821e441408868826b1ae439881350e3905364f188f4811b0bf404641498a4218ca057c353059a02ba0a1c09d08790506142827d0efd04e615d837c825b10fc63d41258a3e23fc292869f0e7622d44748659124d03860ae80e08223143c030410f94560da207ac44108e503b606480ae81c305543a840b181622322061c15d02aa1ed205cc86b05021e4a049c7a3132101a603487e700d2024a05ac4cf01670b9c1b940b18c3a1c9424d86da815711bc1ff406d92421d1c069885880a301b434581d100a1024607a80911309025617b8094809b0bd402640a9885224c423740a78df609f4376408d888211c42fe845a80cf019c0468938814b2204457828b1099024e1428758811b1304263890c80eb191c0f140738826154a035c60d10a101a614382830f21019e26184c11205018629085e880bf080437b405b94061002024c049098a130c26087f68093012440684cb1201012626384c90ff5010e3ad881b10222b143eb403f850e09fc356400381da2afa000c0031a322f5400182450a3208d40218bd50001003e40c87d50efd00165e38241146100060028003000209440078cc30092324c661824b048a0194065803f06d60db42b284d704ee30c2024c30903960bcc34e400f800a0004001824500ca330c24e85190166003c0ed400597aa001201ec02500790016002804380063394000403d84062e9a00ec1a10e350016001824b198600f411d8519018a007400180010b96010c0d0800505860aac0b14005818a2cc41d482ab0009010e184847c807b000c122401d803a000c0008571182900765ea801d043e15c4001803d01122fd403982b6807b000c01e824a807f0a8c51f403d803a000c111821f044e330c046814d0002) (ReplayFast.packedGroup 6 0x45a01fc1150a8e189c01f810f0976045e10986c2821f1af4369840704f1042e1f9872e812f0fcc04b872e81572424030409787d21c8c0b583d10a4e15043168295012e045c085816b07a21c643a0873b01560b9c08784d70db1042e04b810a822f05ac29385410c5a0a5427c810b8e82137439d409787a205ac29385410c5e180431682950c4e176408584c3080a2b0c218840d0e82025c2ac83ff17fe23fc1a486d903a60d7a04bc39b06aa05ac27a83d10e821ce42ac814501720a7c04b86fc82170f440b585270a8218a427a851f02161ccc3a087390ab202e45ea823918ea1bf453486c2821716a438c410592c6172a04bc3f30e5e1c643a283d1053a130c48c85470c4e147c202865d0dde28d4202809681eb14ac49040f3809223d2078c8bd125605643e140cf87e60eb4065887d0032033a073c535150903960b389b0819b03340728a3103622d1a072c1b703662742066cb8913e606d459640c3819a1aec4ff40bd94422c02014c029019d02ee2b48ce080df01bc545404b809607c2055c4c509f5021e0558d0b010e009465484db11a20c94328823911d21a0c47188ef11ea110425d854317c219f431687f50c1e134407a82490c22069c05685010b2a04ba055c8d1064a194447488e311de23d42a1867d0c5a1fd430781630156080c26880bb16d6320c1fd40bb847209141308c1315c902ae07a8191084902a61368010814314c42aa856900221542048c56519a101fe2a1852511d101f6000827280e305cc3cb406f8bc2055c0a388aa80bf032403f80b880a303c407989bc80070a4c00140218772248c31f88d7094a1cb40228001181205d445680c313790046008802118ea1884604847d08662fa41ff401180220084124823d054211f2015c78d0869004600082730056004403e819d017606b2015c243000209cc01085310f31008e0458c548043000401081f900fa01c45d08641046100860008273004615a40378021158218843518c0919de16241fa80c900a204ac0c3802b129a0652028cd0d09da02aa010c00104e602842a5809102ea0144011856900de039408b81db05a21a8c17f80a9099e142c28186630c76136c0108c4901ce0dbc1a48105017a042c09a86bd00be1852054c11703b6059405487ae822f29c418840e584860ea40d440a180a20ca400a4091800209cc1fa807b04b2014203dcc9706ba0c4a028c00104e6008c2b486a3000209cc011805100f62b041248c0904ae0fd40d6863b173a1074055407b800201bc028827314b20eb42a582ff035a18ec096405181920144037800104e6008c2b483a9158216240d08001035a18ec5ce8653087a10740b74051800209cc1d5854b00de18843fa800117ee05d417f81ad0c762e7420e83a11122234c3cb88d50d021c0a011c023000209cc064824904ae01446048a590a9a159c0d681df00ef04ac050812880a30324124825700f5008e0378023031e01440dd800104e629640ba824919de0e1c12b80e5012204e44ca8a2880a32c341d48258807306b427881a280470004139802314b2208c14981750492095c626819880470004037818f04e60ea401c80230a922f742c4818a807330cc000822b0e1a1fd408b81ad02fe00e403b89690c9a014208bc645022d008e17f8022837712ac24c84a5125906a625081da80f7000403d4199934e2c1a0c7c3b1000209cc1d5854b0486128417f81db0045062e0d0802280df16740c5806f03160b94178835283170004139818b0a9611ac50a84d504560bfc0d6418b83161594235418b8002153c13941798f0605ce0ab81551121017e0ba89a70932017a085c175008a024416f89a7093206a40bc83a5138102f6337810b064602f2085c10b15c2042c5258a76814304fc050416987ce0ee20aecc9705920ffa09ec13d12a2129a0adc0c502b5053601285c117110516290874a825b041402d409d93a6027208ac55b0ab21ba2046c48b011901d60c28074821b05344a2403f807e0afc3544087810e022427940b98016009c051c9090001025e31786010c5a0a5431385d909d6025a042c4c902d1009e00584a300c20004013863f0289009e03080850a86189c303861301461a3432b80270171028e051806100020b9c31f83b1016e24a43df88550e82262448f40a380c23164042c18f0146021400080610d1a0b4431f83b1016e19f40cc40a38a1e143429487c9109a1dac0b984c9080e05a2042c18f0002018431f83d5021a028c40b87bf1252251c0c68084821b094403040d589ae088c06a40b989ae0b4402a8001062e0d541a8810d05e606ec1228bf303c501860248061120a02e4021804900c2204a05cc04900c20b6c03080490b62010c0058919017226a408a80610092246a08ac0b900920184021800b025a16c40b581151026163c5cc411580860454005412d822a1a4a05cc0491399018603081c10172018207fc289025a33ea030c18b123203fc0e280610f4e242c47e87190ab20f8c1094061831608e407f89190086227c3d386890e3201840fa87ff039a33bc07d803b02260f44487869f02b907d60dc8c410a1e16920e2ca9101ff0714348818b098e246407f82d1123211a45cc83d1075507160c5804303ea10240e282d105ae17ec4b741f5898e246407f82d105ae0a240fa83ab0bf60f444cf8263112d07d63c087ab0ab6))) (q (q (ReplayFast.packedGroup 6 0x114c499401b802a00ec00a84d1199e002411c82490e1a000400c817502f219e464e819b0b95006611c8c74802b007c4b38009002a145c29d853914fa021a00ac01b0002002411c8249035a18ec0fe8269015a006400f8967038600bc66980ed159a238c00a80c111ea018409e802c805f002411c896711ea2464024807f11c61f84313802d0c0e03fa00dc967001223d45f5825f00121c3400089190092238c01781fb1802006c077402f801201244718239049224645f5825f0e1a03443fa817b031a309c077402d80421fd200fc96700120004115812d11ea24640248b2b11c6006e0c687f4801b002438682390492259c1228001000a03241fd822902ea2dac12f80508013003400481da802f063449e40158c46172a009c0f101c200842bd400d8472196c12c8009802600241618239000233bc006829710da006a006c0090586000411c831f002600540068017061e09a423b869c801b33bc161831f04720004006801e802f022c092830b13490056004801719de005200bc3c50012004c06e801705860c3c11c847b0002039c00285e500332e840d64017858600040068bee8027002416180010026114c0c18311061e022c03c800502ed00564e5808901c5004e161831f04721472006c02d001900260178019002e08e4009800902260b2c67d83130116067c0448079192e07bc29a8001002a0fec1d880c902e21684497402f802a2fac031825d04b609b411c8001049a0494187830d08da0ecc1de802f172e11d42498043038e00d401b8ad3066a266201bc041066a00dc09d80f68083000451482d913ca01740be8505032e31144d54037806e0cd407b8bcf16e60e0c1a685b90b6e2fc4025804101b100d65da81af141d00be00a800100c6049418683bd07660c3c2368beb04ba096c1368239049a270c5038475038e00bc01a800503f900d6282805d170a284c0d58b5c805f0cbc196813713ba28bc01a813b06f628c401789e7069a05f42db8197009626b404d8c4513e1018e031830d011201c405683b080e3018c188831f047211ec1344063863e08e400a83c504d2018c187808b12c1018e11c83c5138611dc2e8405f8122338202bc4c502b20de42e9822e809f0a0c042403d850e0212013c5210afd008602f80b90042132411c818d0cce1eec29c8bd50f26147421f81b90d8500860c68107004e246414384c90222101c5ea803d0c4e18c42eb8021115d00f62a1850f115e06e43974021822a310200ec007000a013c0648593076204a4031801d0a6e00f418a8b3f079e01c41618020807b001c000401d800e302c002807d00ae013c0648127000a00f426a84e50566007201ec0c9000e013c0948063004229c402b8c0b143207ac01e40578192013c0948063000e164c605800504e60c5459f8071004229c44b28246809f03240038001000a001c027859300e2015c26b806300ee079a038c5810b26001c05f88de80af00142c082730b26001c010807703d21c6a027c5810016287c139859307620b442438ad105ca0b0c0de804f0256167c09f829901621272027c057024219b438687170e6e1cb42028521072e029c2f6404396ce2d6c19a89d880470a4c05e4007875e0fa407d4005800a0ebc0028acf17aa0fa431f823900c20eac0f982dd19f6001c0388453009d001e4b3863f00ea08e429d8cfb000e134401285c1011e047c0ba80f1162d00862c683b0800b08e41248075047214ec0108cfb00460014609804308aa002431184d109ae19545af81db0466080c066404380020084268823900a6056a002c0230042134426b807512ce08e40028c9d0cbe12041b88c99136206b40ff8231071e0d3c02183a11255001603a802112ce135c268802302c2032401280610b82001447a40238472008467d84d109ae01d44b3853b03de1a841d583c5039a02641348621018a000414b89db0ca201841878023012d02660f78c1308f61152010c239039a333c29d80c30042304c2e540218186333c2e580df004214ec11c8cfb0132114c0c28c9303ca078c1b586210c7103de5dc8bcd065e28ba06fc0210a7608e41348cfb04ca030c66783cf02a2159c14885cb030a310c62340c3847233ec0108099051214ec061826504d20a443108c4d02ea19e2061c23919f6114400c8ae48133333c11c853b07520f341e582c316c601c606281128043333c03a8967047214ec1d980dd01be01c41d4802d19f6188c08982f9003606140c1895b03ca099c1b3800117d6194460f8c6701322d8c21b80c31102008457580fd0e1a1e5c0b9867881330d5412c870d0cf22dac07b8a29144628742138099058101c6310828907560f141e0800117d605d412f81db0e1a19e41d0807080eb08e4124823919f613546678942800f11540038074807b058401e400d944e0032028c2fb00a204ba042c441091a021209ac42507260332097c99d01ee2a9a058ca21016104b64798211150d04264b5849081c30384084411784da31c41f5801082131aa436381590d99038607081090e99045614184c90b7e265c5e240fb8b9203ea087c3f51811042e204810a81eb149407a410b89960d8a06dcc0b0022346206ac22b16f102ae1cd80da812f00942e0814d168e06945b7403f807e0fdc3a3403f812e1d140b586d10e722424055810b07a2045401f87410a8e18b425d80d50dc2) (ReplayFast.packedGroup 6 0x4c00d852100ea2864484804f0022001401a8039005e01dc0188037008a0f5c1ca4013800a15cc00083f30056201c00d800b00ea012c030802910fa057c11d8057143225b406780410286127c62e8047005a001401a8037046e019401985c7002606440d3818903ba263a019c60700662eb2032c20d034a06c40f08c3d1319011e023898b055a2ab40f081ab187a2aa202bc1cb005e00040058039100e1a5c01180170435015608083490805014e080840d080100f60ba80711605001e01e801a800b001c02a80050002014c149807504e6000c4fa403d8022008c01e802e80ab001c02b83eb000a14cc2c083c712e20b0c02a863480af25c41f580050a6616041e380c50196330c4204055811218645de4005803a259c5ea801b000a00241d7896700ca00144b3801700120ebc00289670022002c02b8b97085e10fc168804f02910116020839b0061009603e8055004a01140404017802e008a03ec08f00aa00945d3804584d604d2001c045000501ce252800280d70e7400140158012014a008c085002a002c000800d80120044006401580fa031c035801500fa0f9c4f0809280d701f414483e713020b940394015810a01f4063800b00060054036807d0abe03d403f801b00d6133c011803501f2136c00b808c80d7002c03f815d00d60154012808680ff01f45b4807f0081021e0b08bc6802b0054042c02f081200e200ac07d007601f426b8c5d002a0a4c029800b00fa031c0ae800300d6010403f8301175501fe005800900fa05a4178800b09ea000468a80110526017402980d480fb00c4203802e80f30e5c001403f87a210ac01f401b803624f203bc01b0325003600d800c802f006c00b407580361d1a038c01b01e101b600d894480d7006c0864069803606f2033c01b0281019600d806880c7006c0334061803601b2007c01b001d017600d816c80b7006c55d405780361ff202ac01b0b81014e00d8a2080a3006c5a9404f8036287a025c01b0d4d012600d86a48087006c45e40418036252a01cc01b122100de00d888a806b006c4904031803624aa017c01b0f8500b600d89488053006c42c4023903a006e00d80231212006a011c00b00c1006e004802c802b0024005ca670015004e2978254801717241f982e70762004c31f8305001602d401480311836286400d400b802a17241f9802f0b520c1449e800b143e202c007881d1256008c20387c2804714842be8603031a252c0f68948802b00bc2d4800b101617241f9830507a2004c0b580b90b6200542b080230f7100560b585b11016005410987b8804701ac14388108017004c2e483f3060a002c5ee802f026216a401f82e70762330c31f8029004602e40658a8f048a0abc62d8c3d0af224940ab87b8804718fc17385c907e60c14014803f0326008a018cc9500b500a604e81188047004c2e483f3060a002c5ee8023055e004c62d817f0af1008e17383b1005e04c4661802909ae02ca005c00b04e603c40ba80228037002c139801a805f0b9c31f85c907e600c41a140138026135c173802f0026135c173805507622b64082403185920ffc1c5814a802700c41738a7b14ce0ec4661823900ca24245ea80cb018a08ac0ba80130226023c5798b1d15fd00c605a82e714f60ec431f89091836048c02d402f86860b9c31f8102805b0004005401987f20062013c2d105ae17ec00140218012004200ec807001100363a3800300120114510829313e9000e001802d19160082001c0090002225c006829d1126000a006c8d9053a0074010899f0f42056400688e312fa0ff408488f30fea04b402b817512b900360ac800d080e267c013802f11e5009e1e485d7004d00be010853118c6045c05d40038042302c064870d015203a4001401d91d200c4004802f08da0084072801d015100be3d0802f001b0a14006402f91de00c4017802d133e0024419803511c6148425d85eb0c6e174c6168001112e16cc4394035800200844be887311e6225c10b827d006900c6010803112fa23cc00687f5042a0a0c439803581d600244194031805e238c006899f009e1fd2017c46d001200b401080e50ace322c2a688d918122372016c02f004223dc4798001005a085c44b402d805e135400080091046008447b88f311c6127c29084d7096e0034439827d0b5600b4087896e805f1fd4017803111c60004096822b031a00244118293165100c600088970fea23bc01788e3006221cc010840f11d20fbc0504031806a008401780010aaa208c14980210aaa2b0400085650062036c38680a902f205d45804035805e000447188f3045604b424f800910460a4c5c0402f80021f34010897d09a608ac096802f0012000447984b70042267c411829316f2257c5bf80a9006a2f8c446839b112100d60108c0b0f2900be010897d11e60004115812d0012208c1498019004a09bc5c1402d933e231c05588d8804303cc47a800903a9007e0ba8952803703c401140198ad60fbc0548ce0802b24940108808801b000444b4009847231d400a801909a2006c4b38009000200ec00f8ae509ca1944006401f8e1a05d40bc86788033006c11c8015049200240008019003e00e404f8655033e135c0e8401f803600544b3800909ca0014043401b802a259c1fe801b00ba003400080150472092400d8c9d00a614e410285cb0336)) (q (ReplayFast.packedGroup 4 0x8a4007400d8016201c00e800700ba08ac1398013029d002e005802b005200b4018802b005e001c03380110036002c01c84c7001a009c290804f002a0ec41d580b7007e014c08d4015800e00540118037005600bc01680310022006c2908067001600e4263804f004e2054106863d0bde16bc26882d10c0a29e402a80ae802b00ac003802d00e200bc00580390392016400a81c9002e00ac003802d00e200c401780670022006c0058039098e012401385210c7a18ac2d785ef003e11140858391004900b6015802f000e019c008801b001600e4263800d004e1484016898302a6013c01b863d0c5616bc0198023002e01640eb8275023900ce01d802d805600a4005c00b001b001c002800c805734640028909004100a6013802f000e019c031801b0a42004402785630bae01d4003815500b60a92013c0070085009629085f70c1612240eb81d90292117404d8447037d007e01780230072016400b80070086006c290802700e2005410781d8802b001c34b801e8027001c00a400f800e00141fd803c800f2f54007800714320092003c001100e003c484804f000e01b2007c0011986003c0e783b0801f0004005802d0026201c051801100361484034800f198633bc22180cb06a6035c16e8303059e0d2402884b480270004005880700d2) (q (ReplayFast.packedGroup 3 0x2004c007001a25f411587e9001227aa000c007001a25f400080a513f601e4035890e801b271400680731402000c4df400d8496032400383f1000202941ac8015001a0044009400d800e229c4e28001001a127c42980bb137e30cc0ba806f154100560038359138a000405280110026003424f88530176215a009c00102ea2c12008c157137d0006003856b0aae0002004c211117500060038019000e00240008293090a0fd4604807b14fe002400080d3137e000c4fc400f93ea2cbc0d88b78801b12344e2400b92ce001e002800b000e33344038d15012a00841224007801600345b4802b100e0074003800504e6) (ReplayFast.packedGroup 2 0x56000400180fa800300140004003800e00141fb800180422fac000818113610006000859b1361000600089b103f6003a000c0070266002c00389bf001a25f40008003010608ac38d805f02cd00060068009191a020c1228ccd009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18214 : (runProg 6 (evenMask 217) (s18214,get4 s18214 0) p18214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h104 h106 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u110 := (R u126 (R u109 (R u106 Z2380 106) 109) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s18214 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5278,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3762⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1510 62),(R Z7077 u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2662 u116 116),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z599,Z5740,Z599,Z599⟩,⟨Z1791,(R Z7444 u28 28),Z1791,Z1791⟩,Z2913,(R Z4840 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z6741 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z7703 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3335,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,(R (R Z6869 u68 68) u104 104),Z1222,Z1222⟩,Z2459,Z3835⟩,⟨⟨(R u71 Z368 71),Z5618,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7192 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2680,Z4722⟩,⟨⟨Z680,(R (R Z5816 u63 63) u127 127),Z680,Z680⟩,⟨Z1824,(R (R Z7499 u82 82) u116 116),Z1824,Z1824⟩,(R u62 (R u57 Z2970 57) 62),(R Z4874 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z6764 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2052,(R Z7763 u28 28),Z2052,Z2052⟩,Z3425,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,Z5475,Z159,Z159⟩,⟨(R u121 Z1277 121),Z6913,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2509 57),Z3878⟩,⟨⟨(R u90 Z472 90),(R Z5659 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1672 1),(R Z7250 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2783 62),(R Z4749 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5866,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1846,(R (R (R Z7559 u82 82) u104 104) u116 116),Z1846,Z1846⟩,(R Z3092 u64 64),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6794 u68 68) u82 82),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2222,Z7827,Z2222,Z2222⟩,Z3531,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5514 u93 93),Z290,Z290⟩,⟨Z1376,(R Z7011 u104 104),Z1376,Z1376⟩,Z2592,Z4204⟩,⟨⟨(R Z540 u76 76),Z5696,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u106 Z1743 106),(R Z7302 u104 104),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2829,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z780,(R Z6713 u68 68),Z780,Z780⟩,⟨Z1949,Z7615,Z1949,Z1949⟩,(R u62 Z3193 62),Z4955⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R Z6818 u68 68),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2260,Z3647,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5297 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R (R Z6854 u68 68) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2368 62),Z3778⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R Z7118 u28 28),Z1553,Z1553⟩,Z2668,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z653,(R Z5748 u117 117),Z653,Z653⟩,⟨Z1805,Z7461,Z1805,Z1805⟩,(R (R Z2929 u104 104) u116 116),(R Z4846 u76 76)⟩,⟨⟨(R Z859 u82 82),(R Z6749 u68 68),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u71 Z2019 71),(R Z7732 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373,Z4984⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5445,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z6876 u68 68) u104 104) u116 116),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2475 u64 64),Z3860⟩,⟨⟨(R u1 Z392 1),Z5632,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1638,(R Z7202 u82 82),Z1638,Z1638⟩,(R u20 Z2684 20),(R Z4734 u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1828,(R Z7513 u82 82),Z1828,Z1828⟩,(R u57 Z3022 57),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u20 Z974 20),(R Z6772 u68 68),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u106 Z2177 106),Z7769,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3441,Z5023⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5489,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z6925,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,(R u57 Z2518 57),(R Z3990 u76 76)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z5673,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u65 Z1698 65),(R Z7270 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2790 62),(R Z4772 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z7578 u28 28),Z1871,Z1871⟩,Z3104,Z4922⟩,⟨⟨Z1076,(R (R (R Z6801 u68 68) u82 82) u104 104),Z1076,Z1076⟩,⟨(R Z2237 u105 105),(R Z7843 u104 104),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3579,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z296,(R Z5519 u93 93),Z296,Z296⟩,⟨Z1393,Z7046,Z1393,Z1393⟩,(R (R Z2611 u82 82) u122 122),Z4334⟩,⟨⟨Z545,(R (R Z5701 u63 63) u127 127),Z545,Z545⟩,⟨Z1750,(R (R Z7390 u104 104) u116 116),Z1750,Z1750⟩,Z2858,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z794,(R Z6718 u68 68),Z794,Z794⟩,⟨Z1969,Z7627,Z1969,Z1969⟩,(R u126 Z3301 126),Z4963⟩,⟨⟨(R u7 Z1135 7),(R Z6828 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u106 Z2270 106),Z3670,(R (R Z5246 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5302 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1195 20),(R Z6859 u68 68),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R (R Z2425 u45 45) u63 63),Z3789⟩,⟨⟨(R u7 Z338 7),Z5591,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1564,(R Z7156 u116 116),Z1564,Z1564⟩,Z2672,Z4610⟩,⟨⟨Z663,(R (R Z5752 u63 63) u127 127),Z663,Z663⟩,⟨Z1815,Z7483,Z1815,Z1815⟩,(R u57 Z2942 57),(R Z4852 u76 76)⟩,⟨⟨Z917,(R (R Z6754 u28 28) u68 68),Z917,Z917⟩,⟨Z2032,(R (R Z7743 u28 28) u104 104),Z2032,Z2032⟩,Z3385,Z4989⟩⟩,⟨⟨⟨Z88,Z5452,Z88,Z88⟩,⟨(R Z1233 u84 84),(R (R Z6883 u68 68) u116 116),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2487,Z3864⟩,⟨⟨(R u65 Z424 65),(R (R Z5642 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1651,(R (R Z7213 u82 82) u116 116),Z1651,Z1651⟩,Z2740,(R Z4739 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5856 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1832,(R (R Z7524 u28 28) u82 82),Z1832,Z1832⟩,(R u121 Z3046 121),(R Z4889 u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z6780 u68 68),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z7801 u116 116),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3469,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5498 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),Z6939,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2547 121),(R Z4014 u76 76)⟩,⟨⟨Z500,(R (R Z5679 u63 63) u127 127),Z500,Z500⟩,⟨Z1712,(R Z7284 u104 104),Z1712,Z1712⟩,(R u126 Z2813 126),(R Z4779 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z6023 u68 68) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u109 Z1902 109),(R (R Z7592 u28 28) u104 104),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R (R Z3119 u116 116) u122 122),Z4930⟩,⟨⟨Z1088,(R (R Z6805 u68 68) u82 82),Z1088,Z1088⟩,⟨Z2242,(R Z7849 u116 116),Z2242,Z2242⟩,Z3614,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5526 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1433 90),Z7055,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2634,Z4434⟩,⟨⟨Z553,Z5705,Z553,Z553⟩,⟨(R u106 Z1755 106),(R Z7407 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2876 u127 127),(R Z4827 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z6724 u68 68),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1975 u110 110),(R Z7641 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3305 126),(R Z4968 u93 93)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6837 u68 68) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2276,Z3689,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5310,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1201 20),(R Z6865 u68 68),(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z2434,Z3823⟩,⟨⟨(R u7 Z343 7),Z5599,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1604 u127 127),Z7179,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u20 Z2676 20),Z4682⟩,⟨⟨Z667,(R (R Z5801 u63 63) u127 127),Z667,Z667⟩,⟨Z1819,(R Z7490 u82 82),Z1819,Z1819⟩,(R u121 Z2957 121),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z954,(R (R Z6759 u68 68) u104 104),Z954,Z954⟩,⟨Z2042,(R Z7751 u28 28),Z2042,Z2042⟩,Z3413,Z4996⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5458,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6899 u116 116),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2503 u110 110),Z3874⟩,⟨⟨(R Z461 u26 26),Z5650,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1656 u94 94),Z7227,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u62 Z2774 62),(R Z4745 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5860,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R (R Z7541 u82 82) u104 104),Z1836,Z1836⟩,(R u121 Z3059 121),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z6788 u68 68) u104 104),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2213,(R Z7815 u116 116),Z2213,Z2213⟩,Z3503,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5508 u63 63) u127 127),Z267,Z267⟩,⟨Z1370,(R Z6980 u116 116),Z1370,Z1370⟩,Z2581,(R Z4038 u76 76)⟩,⟨⟨Z518,(R (R Z5692 u63 63) u127 127),Z518,Z518⟩,⟨(R Z1734 u42 42),(R Z7293 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2821 u117 117),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨Z774,Z6143,Z774,Z774⟩,⟨Z1928,Z7605,Z1928,Z1928⟩,(R u62 (R u57 Z3129 57) 62),Z4935⟩,⟨⟨Z1102,(R (R Z6813 u68 68) u104 104),Z1102,Z1102⟩,Z2250,Z3620,Z5235⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5553 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1470,(R Z7068 u82 82),Z1470,Z1470⟩,Z2656,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z569 u28 28),Z5732,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1761,Z7420,Z1761,Z1761⟩,(R Z2899 u64 64),(R Z4835 u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z6729 u68 68) u116 116),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1984 7),(R Z7688 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319,(R Z4974 u93 93)⟩,⟨⟨(R u71 Z1158 71),(R (R Z6841 u28 28) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2285,Z3750,(R Z5264 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5279,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),(R Z6849 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3763⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1515 62),(R Z7080 u116 116),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2663 u116 116),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R Z621 u45 45),Z5741,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1794,(R Z7449 u28 28),Z1794,Z1794⟩,(R (R Z2925 u104 104) u116 116),(R Z4842 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z6743 u68 68) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z7704,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337,Z4979⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5431,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1223,(R (R Z6872 u68 68) u116 116),Z1223,Z1223⟩,Z2461,Z3854⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z5619,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1629 u28 28) u64 64),Z7193,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u20 Z2681 20),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z683,Z5841,Z683,Z683⟩,⟨Z1825,(R Z7500 u82 82),Z1825,Z1825⟩,Z3018,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z6766 u68 68),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2053,(R (R Z7764 u28 28) u116 116),Z2053,Z2053⟩,Z3427,Z5006⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5476,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u90 Z1317 90),(R Z6915 u116 116),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u57 Z2512 57),Z3879⟩,⟨⟨(R u106 Z473 106),Z5660,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u65 Z1689 65),(R Z7253 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2786 62),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z5867 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z7562 u82 82) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R (R Z3093 u28 28) u64 64),(R Z4901 u76 76)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z6795 u68 68) u82 82),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2223,(R Z7828 u116 116),Z2223,Z2223⟩,Z3534,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5515 u93 93),Z293,Z293⟩,⟨Z1388,(R Z7014 u116 116),Z1388,Z1388⟩,(R (R Z2607 u116 116) u122 122),Z4318⟩,⟨⟨(R Z541 u76 76),(R (R Z5697 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1744,(R Z7305 u116 116),Z1744,Z1744⟩,Z2837,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z782,(R Z6715 u68 68),Z782,Z782⟩,⟨Z1950,(R Z7616 u116 116),Z1950,Z1950⟩,(R (R u62 Z3194 62) u64 64),Z4957⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R Z6822 u68 68),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2261,Z3656,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5299 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1175 71),(R Z6856 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2370 u42 42) u45 45),Z3780⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1554,(R Z7128 u28 28),Z1554,Z1554⟩,Z2669,Z4594⟩,⟨⟨Z654,(R (R (R Z5749 u63 63) u117 117) u127 127),Z654,Z654⟩,⟨Z1808,(R Z7466 u116 116),Z1808,Z1808⟩,(R (R Z2930 u104 104) u116 116),(R Z4847 u76 76)⟩,⟨⟨(R u20 Z868 20),(R (R Z6750 u68 68) u82 82),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2021 71),(R Z7734 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3380,Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5447,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1230 u84 84),(R Z6878 u68 68),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R Z2477 u64 64),Z3861⟩,⟨⟨(R u1 Z398 1),Z5635,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1639,(R Z7203 u82 82),Z1639,Z1639⟩,(R u20 Z2685 20),(R Z4736 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5852 u63 63) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1829,(R (R Z7520 u82 82) u116 116),Z1829,Z1829⟩,(R u57 Z3032 57),(R Z4886 u76 76)⟩,⟨⟨(R u20 Z976 20),(R (R Z6774 u68 68) u104 104),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R Z7780 u116 116),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3443,(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5491,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z6927 u104 104),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,(R u121 Z2535 121),(R Z3998 u76 76)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z5674,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u65 Z1701 65),Z7274,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2792 62),(R Z4773 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5872 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,(R Z7586 u116 116),Z1874,Z1874⟩,Z3107,(R Z4923 u93 93)⟩,⟨⟨Z1077,(R (R Z6802 u68 68) u82 82),Z1077,Z1077⟩,⟨(R Z2238 u105 105),(R (R Z7844 u104 104) u116 116),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3589,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z297,(R (R (R Z5520 u63 63) u93 93) u127 127),Z297,Z297⟩,⟨(R u90 Z1421 90),(R Z7048 u104 104),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R (R Z2612 u82 82) u116 116) u122 122),Z4342⟩,⟨⟨Z547,(R Z5702 u117 117),Z547,Z547⟩,⟨(R u106 Z1752 106),(R Z7393 u116 116),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4823 u76 76) u93 93)⟩,⟨⟨Z798,(R Z6719 u68 68),Z798,Z798⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7628 u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u126 Z3302 126),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6829 u28 28) u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u106 Z2271 106),Z3672,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5306 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1196,(R (R Z6861 u68 68) u116 116),Z1196,Z1196⟩,(R u109 Z2428 109),Z3803⟩,⟨⟨(R u7 Z339 7),Z5592,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7165 u104 104) u116 116),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u20 Z2673 20),Z4614⟩,⟨⟨Z664,Z5796,Z664,Z664⟩,⟨Z1816,(R Z7484 u116 116),Z1816,Z1816⟩,(R u57 Z2947 57),(R Z4853 u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z6755 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2035,(R (R Z7746 u28 28) u116 116),Z2035,Z2035⟩,Z3388,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5453 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1234 u84 84),(R Z6887 u82 82),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2499,Z3866⟩,⟨⟨(R u65 Z427 65),(R Z5643 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1652,(R Z7217 u28 28),Z1652,Z1652⟩,Z2741,(R Z4740 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5857 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R (R (R Z7526 u28 28) u82 82) u104 104),Z1833,Z1833⟩,(R u121 Z3047 121),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R u20 Z983 20),(R Z6782 u68 68),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2189,(R Z7808 u104 104),Z2189,Z2189⟩,Z3470,Z5039⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5502 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R Z6941 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2548 121),(R Z4022 u76 76)⟩,⟨⟨Z503,Z5687,Z503,Z503⟩,⟨Z1715,(R (R Z7285 u104 104) u116 116),Z1715,Z1715⟩,(R u126 Z2815 126),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z758,Z6043,Z758,Z758⟩,⟨(R Z1920 u117 117),(R Z7594 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z3120 u122 122),Z4931⟩,⟨⟨Z1090,(R Z6807 u68 68),Z1090,Z1090⟩,Z2247,Z3615,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7058 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2635,Z4445⟩,⟨⟨Z555,(R (R Z5706 u63 63) u127 127),Z555,Z555⟩,⟨(R u106 Z1756 106),(R (R Z7409 u82 82) u116 116),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R Z2877 u117 117) u127 127),(R Z4831 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z6725 u68 68),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7680 u104 104) u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u126 Z3306 126),(R Z4970 u93 93)⟩,⟨⟨(R u7 Z1146 7),(R Z6838 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u106 Z2279 106),Z3696,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5311 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1210,(R Z6866 u68 68),Z1210,Z1210⟩,(R u109 Z2438 109),Z3824⟩,⟨⟨(R u7 Z344 7),Z5601,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7186 u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2677,Z4698⟩,⟨⟨Z675,(R (R Z5806 u63 63) u127 127),Z675,Z675⟩,⟨Z1821,(R (R Z7491 u28 28) u82 82),Z1821,Z1821⟩,(R u121 Z2962 121),(R Z4869 u76 76)⟩,⟨⟨Z958,(R Z6761 u68 68),Z958,Z958⟩,⟨Z2044,(R (R Z7752 u28 28) u116 116),Z2044,Z2044⟩,Z3415,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5460 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6903 u82 82),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2504 u104 104) u110 110),Z3875⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z5651 u63 63) u127 127),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1658 u94 94),Z7244,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u62 Z2777 62),(R Z4746 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5861 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,(R (R Z7544 u82 82) u116 116),Z1837,Z1837⟩,(R u121 Z3060 121),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨Z1023,(R Z6790 u68 68),Z1023,Z1023⟩,⟨Z2214,(R Z7823 u104 104),Z2214,Z2214⟩,Z3515,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5509 u93 93),Z268,Z268⟩,⟨Z1372,(R Z6982 u28 28),Z1372,Z1372⟩,Z2582,(R Z4042 u76 76)⟩,⟨⟨Z519,Z5693,Z519,Z519⟩,⟨Z1739,Z7294,Z1739,Z1739⟩,Z2825,(R Z4804 u76 76)⟩,⟨⟨Z776,(R Z6151 u104 104),Z776,Z776⟩,⟨Z1931,(R Z7607 u104 104),Z1931,Z1931⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1105,(R Z6815 u68 68),Z1105,Z1105⟩,Z2251,Z3632,Z5236⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1472,Z7069,Z1472,Z1472⟩,Z2659,Z4478⟩,⟨⟨(R Z570 u28 28),(R Z5734 u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1770,(R Z7421 u116 116),Z1770,Z1770⟩,(R Z2900 u64 64),(R Z4836 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6732 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),(R (R Z7695 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2293 u76 76),Z3756,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5284 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R (R Z6851 u68 68) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2362 62),Z3775⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1516 62),(R Z7088 u82 82),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2664 u116 116),Z4518⟩,⟨⟨(R Z646 u93 93),(R (R Z5742 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1797,(R (R Z7451 u28 28) u116 116),Z1797,Z1797⟩,(R (R Z2927 u104 104) u116 116),(R Z4843 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z6746 u68 68) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R Z7710 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3339,Z4980⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1224,(R (R Z6874 u68 68) u104 104),Z1224,Z1224⟩,Z2463,Z3858⟩,⟨⟨Z387,Z5622,Z387,Z387⟩,⟨(R (R Z1632 u28 28) u64 64),Z7199,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u20 Z2682 20),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨Z689,(R (R Z5842 u63 63) u127 127),Z689,Z689⟩,⟨Z1826,(R (R Z7510 u82 82) u116 116),Z1826,Z1826⟩,(R u57 Z3020 57),(R Z4883 u76 76)⟩,⟨⟨(R u20 Z971 20),(R (R Z6769 u28 28) u68 68),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2054,(R (R Z7766 u28 28) u116 116),Z2054,Z2054⟩,Z3430,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5480 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z6918 u82 82),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,(R u57 Z2515 57),Z3881⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z5661,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u65 Z1692 65),(R Z7254 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2787 62),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z5868 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z7564 u82 82) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z6796 u28 28) u68 68) u82 82),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2224,(R Z7830 u116 116),Z2224,Z2224⟩,Z3572,(R Z5208 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5516 u93 93),Z294,Z294⟩,⟨Z1391,(R (R Z7029 u104 104) u116 116),Z1391,Z1391⟩,(R (R (R Z2608 u82 82) u116 116) u122 122),Z4320⟩,⟨⟨(R Z543 u76 76),Z5699,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u106 Z1746 106),Z7370,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2850 u63 63),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z783,(R Z6716 u68 68),Z783,Z783⟩,⟨Z1956,(R Z7624 u104 104),Z1956,Z1956⟩,(R u126 Z3201 126),Z4959⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z6824 u68 68) u104 104),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2262,Z3663,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R Z6857 u68 68),Z1182,Z1182⟩,Z2401,Z3783⟩,⟨⟨(R u71 Z333 71),Z5587,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1558,(R Z7130 u28 28),Z1558,Z1558⟩,(R u20 Z2670 20),Z4598⟩,⟨⟨Z656,Z5750,Z656,Z656⟩,⟨Z1813,Z7470,Z1813,Z1813⟩,(R u57 Z2938 57),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z877 20),(R Z6751 u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u71 Z2022 71),(R (R Z7736 u28 28) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382,Z4986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5448,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1231 u84 84),(R (R Z6879 u68 68) u116 116),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R Z2480 u64 64),Z3862⟩,⟨⟨(R u65 Z415 65),Z5636,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1649,(R Z7204 u82 82),Z1649,Z1649⟩,(R u20 Z2686 20),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u7 Z707 7),Z5854,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,(R Z7521 u82 82),Z1830,Z1830⟩,(R u57 Z3033 57),(R Z4887 u76 76)⟩,⟨⟨(R u20 Z977 20),(R (R Z6777 u68 68) u116 116),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z7792 u116 116),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3445,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5493 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,(R Z6932 u82 82),Z1341,Z1341⟩,(R u121 Z2541 121),(R Z4002 u76 76)⟩,⟨⟨Z496,(R Z5676 u117 117),Z496,Z496⟩,⟨(R u65 Z1704 65),Z7275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2809 126),(R Z4777 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5959 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u45 45),(R Z7588 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3116,Z4924⟩,⟨⟨Z1079,(R (R Z6803 u68 68) u82 82),Z1079,Z1079⟩,⟨(R Z2239 u105 105),(R (R Z7846 u104 104) u116 116),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3591,(R Z5223 u93 93)⟩⟩,⟨⟨⟨Z298,(R Z5523 u93 93),Z298,Z298⟩,⟨(R u90 Z1424 90),(R Z7051 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2613,Z4350⟩,⟨⟨Z548,(R Z5703 u117 117),Z548,Z548⟩,⟨(R u106 Z1753 106),(R Z7398 u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z800,(R Z6720 u68 68),Z800,Z800⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7630 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u126 Z3303 126),(R Z4966 u93 93)⟩,⟨⟨(R u7 Z1141 7),(R Z6832 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2273,Z3675,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5307 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1197,(R Z6863 u68 68),Z1197,Z1197⟩,(R u109 Z2429 109),Z3805⟩,⟨⟨(R u7 Z341 7),Z5595,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7168 u116 116),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2674,Z4662⟩,⟨⟨Z665,Z5799,Z665,Z665⟩,⟨Z1817,(R Z7486 u116 116),Z1817,Z1817⟩,(R u57 Z2948 57),(R Z4856 u76 76)⟩,⟨⟨(R u20 Z926 20),(R Z6757 u68 68),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2036,(R (R Z7749 u28 28) u104 104),Z2036,Z2036⟩,Z3390,Z4991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5455,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,Z6888,Z1235,Z1235⟩,(R (R Z2501 u104 104) u110 110),Z3868⟩,⟨⟨(R u65 Z430 65),(R (R Z5646 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1654 u94 94),Z7224,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2744,(R Z4742 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5858 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R (R (R Z7529 u28 28) u82 82) u116 116),Z1834,Z1834⟩,(R u121 Z3048 121),(R Z4891 u76 76)⟩,⟨⟨(R u20 Z986 20),(R (R Z6783 u28 28) u68 68),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2198,(R (R Z7810 u104 104) u116 116),Z2198,Z2198⟩,Z3471,Z5040⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),Z6942,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2556 u117 117),(R Z4026 u76 76)⟩,⟨⟨Z514,Z5688,Z514,Z514⟩,⟨Z1718,(R Z7288 u116 116),Z1718,Z1718⟩,(R u126 Z2816 126),(R Z4781 u76 76)⟩,⟨⟨Z770,Z6103,Z770,Z770⟩,⟨Z1924,(R (R Z7595 u28 28) u116 116),Z1924,Z1924⟩,(R (R Z3121 u116 116) u122 122),Z4932⟩,⟨⟨Z1098,(R (R Z6808 u28 28) u68 68),Z1098,Z1098⟩,Z2248,Z3616,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,Z7061,Z1461,Z1461⟩,Z2651,Z4447⟩,⟨⟨Z557,(R (R Z5707 u63 63) u127 127),Z557,Z557⟩,⟨Z1757,Z7412,Z1757,Z1757⟩,Z2878,(R Z4832 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z6726 u68 68) u104 104),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1977,(R Z7683 u116 116),Z1977,Z1977⟩,(R Z3315 u127 127),(R Z4972 u93 93)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u106 Z2280 106),Z3716,(R (R Z5257 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5312 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1212,(R (R Z6867 u68 68) u116 116),Z1212,Z1212⟩,(R Z2452 u127 127),Z3829⟩,⟨⟨(R u71 Z362 71),Z5602,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,(R Z7188 u82 82),Z1606,Z1606⟩,Z2678,Z4702⟩,⟨⟨Z676,(R (R Z5810 u63 63) u127 127),Z676,Z676⟩,⟨Z1822,(R (R Z7496 u82 82) u104 104),Z1822,Z1822⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4870 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z6762 u68 68) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2047,(R (R Z7760 u28 28) u104 104),Z2047,Z2047⟩,Z3422,Z4999⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5463 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6905,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2506 u104 104) u110 110),Z3876⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R (R Z5652 u63 63) u127 127),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u1 Z1666 1),(R Z7246 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2780 62),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5862 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1838,(R (R Z7547 u82 82) u104 104),Z1838,Z1838⟩,(R Z3069 u127 127),(R (R Z4898 u76 76) u117 117)⟩,⟨⟨Z1032,(R (R Z6791 u68 68) u116 116),Z1032,Z1032⟩,⟨Z2220,(R Z7824 u104 104),Z2220,Z2220⟩,Z3519,(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z5510 u93 93),Z269,Z269⟩,⟨Z1373,(R Z6990 u116 116),Z1373,Z1373⟩,Z2585,(R (R (R Z4045 u63 63) u76 76) u127 127)⟩,⟨⟨Z535,(R Z5694 u117 117),Z535,Z535⟩,⟨(R u106 Z1740 106),Z7298,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2826,(R Z4807 u76 76)⟩,⟨⟨Z777,Z6305,Z777,Z777⟩,⟨Z1937,(R Z7610 u116 116),Z1937,Z1937⟩,(R u62 Z3181 62),(R Z4952 u93 93)⟩,⟨⟨Z1106,(R (R Z6816 u68 68) u116 116),Z1106,Z1106⟩,Z2252,Z3635,Z5238⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5568 u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1504 62),(R Z7072 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2660 u116 116),Z4486⟩,⟨⟨(R Z571 u28 28),(R (R Z5737 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1773,Z7440,Z1773,Z1773⟩,(R Z2904 u64 64),(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6733 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),Z7698,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3327,(R Z4976 u93 93)⟩,⟨⟨(R u71 Z1163 71),(R (R Z6844 u28 28) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u109 Z2336 109),Z3757,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5293,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R Z6853 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2364 62),Z3776⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1520 62),Z7100,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2667,Z4542⟩,⟨⟨Z652,(R (R Z5746 u63 63) u127 127),Z652,Z652⟩,⟨Z1799,(R Z7459 u116 116),Z1799,Z1799⟩,(R Z2928 u104 104),(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z6748 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z7728 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372,Z4982⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5442 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1228,(R (R Z6875 u68 68) u104 104),Z1228,Z1228⟩,Z2472,Z3859⟩,⟨⟨(R u1 Z389 1),(R (R Z5624 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1637,(R Z7200 u116 116),Z1637,Z1637⟩,Z2683,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5846 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1827,(R (R Z7512 u28 28) u82 82),Z1827,Z1827⟩,(R u57 Z3021 57),(R Z4884 u76 76)⟩,⟨⟨(R u20 Z973 20),(R Z6770 u68 68),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2099 57),(R (R Z7768 u28 28) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3437,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5488,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6919,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u57 Z2516 57),(R Z3895 u76 76)⟩,⟨⟨(R u90 Z483 90),(R (R Z5662 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1695 65),Z7265,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2789 62),(R Z4771 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z7566 u82 82) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z6799 u68 68) u82 82),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2236 u105 105),(R Z7832 u116 116),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3574,Z5216⟩⟩,⟨⟨⟨Z295,(R Z5518 u93 93),Z295,Z295⟩,⟨Z1392,(R Z7043 u28 28),Z1392,Z1392⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),Z4322⟩,⟨⟨(R Z544 u76 76),Z5700,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u106 Z1749 106),(R Z7375 u116 116),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2857,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z784,(R (R Z6717 u68 68) u82 82),Z784,Z784⟩,⟨Z1957,(R (R Z7625 u104 104) u116 116),Z1957,Z1957⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z4960⟩,⟨⟨(R (R Z1128 u82 82) u94 94),(R (R Z6827 u68 68) u116 116),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u106 Z2269 106),Z3665,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5301,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1193 20),(R (R Z6858 u68 68) u104 104),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2423 u45 45),Z3784⟩,⟨⟨(R u7 Z336 7),Z5589,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1559,(R Z7150 u116 116),Z1559,Z1559⟩,Z2671,Z4602⟩,⟨⟨Z657,(R (R Z5751 u63 63) u127 127),Z657,Z657⟩,⟨Z1814,(R (R Z7481 u104 104) u116 116),Z1814,Z1814⟩,(R u57 Z2939 57),(R Z4850 u76 76)⟩,⟨⟨(R u20 Z880 20),(R Z6753 u68 68),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u71 Z2023 71),(R Z7741 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384,Z4988⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5450 u117 117),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1232,(R (R Z6881 u68 68) u116 116),Z1232,Z1232⟩,Z2486,Z3863⟩,⟨⟨(R u65 Z418 65),(R (R Z5637 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1650,(R Z7211 u82 82),Z1650,Z1650⟩,Z2735,(R Z4738 u76 76)⟩,⟨⟨(R u7 Z710 7),Z5855,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,(R (R Z7522 u28 28) u82 82),Z1831,Z1831⟩,(R u57 Z3034 57),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z980 20),(R (R Z6779 u68 68) u82 82),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z7798 u104 104),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3456,Z5037⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5496,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z6933,Z1358,Z1358⟩,(R u121 Z2542 121),(R Z4006 u76 76)⟩,⟨⟨Z499,Z5678,Z499,Z499⟩,⟨(R Z1706 u105 105),(R Z7276 u116 116),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u126 Z2812 126),(R Z4778 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z6021 u68 68) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,(R Z7590 u28 28),Z1894,Z1894⟩,(R (R Z3118 u116 116) u122 122),Z4928⟩,⟨⟨Z1082,(R (R (R Z6804 u68 68) u82 82) u116 116),Z1082,Z1082⟩,⟨(R Z2241 u105 105),(R (R Z7848 u104 104) u116 116),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3613,(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5525 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1427,(R Z7054 u82 82),Z1427,Z1427⟩,Z2623,Z4422⟩,⟨⟨Z551,(R (R (R Z5704 u63 63) u117 117) u127 127),Z551,Z551⟩,⟨Z1754,(R (R Z7401 u28 28) u82 82),Z1754,Z1754⟩,(R (R Z2875 u117 117) u127 127),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩,⟨⟨Z804,(R Z6723 u68 68),Z804,Z804⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7632 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 Z3304 126),(R Z4967 u93 93)⟩,⟨⟨(R u7 Z1143 7),(R Z6835 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2274,Z3677,(R Z5254 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1200 20),(R (R Z6864 u68 68) u104 104),(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u109 Z2431 109),Z3806⟩,⟨⟨(R u7 Z342 7),(R (R Z5597 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7173,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u20 Z2675 20),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z666,Z5800,Z666,Z666⟩,⟨Z1818,(R Z7488 u116 116),Z1818,Z1818⟩,(R u121 Z2955 121),(R Z4857 u76 76)⟩,⟨⟨Z943,(R Z6758 u68 68),Z943,Z943⟩,⟨Z2041,(R Z7750 u28 28),Z2041,Z2041⟩,Z3412,Z4995⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5457,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),Z6894,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2502 u104 104) u110 110),Z3873⟩,⟨⟨Z440,(R (R (R Z5649 u63 63) u117 117) u127 127),Z440,Z440⟩,⟨(R Z1655 u94 94),(R Z7225 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2772,(R Z4744 u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1835,(R (R Z7537 u82 82) u116 116),Z1835,Z1835⟩,(R u121 Z3058 121),(R Z4892 u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z6786 u68 68),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2207,(R Z7813 u116 116),Z2207,Z2207⟩,Z3501,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5507 u63 63) u127 127),Z247,Z247⟩,⟨Z1369,(R (R Z6957 u82 82) u116 116),Z1369,Z1369⟩,Z2560,(R Z4030 u76 76)⟩,⟨⟨Z515,Z5691,Z515,Z515⟩,⟨Z1724,(R Z7290 u116 116),Z1724,Z1724⟩,(R u126 Z2818 126),(R Z4782 u76 76)⟩,⟨⟨Z771,Z6107,Z771,Z771⟩,⟨Z1925,(R Z7603 u116 116),Z1925,Z1925⟩,(R (R Z3123 u116 116) u122 122),Z4934⟩,⟨⟨Z1101,(R Z6811 u68 68),Z1101,Z1101⟩,Z2249,Z3619,(R (R (R Z5234 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5552 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1469,(R Z7063 u104 104),Z1469,Z1469⟩,Z2655,Z4448⟩,⟨⟨Z564,(R (R Z5724 u63 63) u127 127),Z564,Z564⟩,⟨(R u106 Z1758 106),(R Z7413 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2888,(R Z4833 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z6727 u68 68),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1981 7),(R Z7687 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317,(R Z4973 u93 93)⟩,⟨⟨(R u7 Z1149 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u106 Z2282 106),Z3742,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5418 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1217,(R Z6868 u68 68),Z1217,Z1217⟩,Z2454,Z3830⟩,⟨⟨(R u71 Z363 71),(R (R Z5607 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1620,Z7191,Z1620,Z1620⟩,(R u20 Z2679 20),(R Z4710 u117 117)⟩,⟨⟨Z679,(R (R (R Z5813 u63 63) u117 117) u127 127),Z679,Z679⟩,⟨Z1823,(R Z7498 u82 82),Z1823,Z1823⟩,(R u62 (R u57 Z2966 57) 62),(R Z4873 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z6763 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2048,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2048,Z2048⟩,Z3424,Z5000⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5474,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z6906,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2507,Z3877⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z5656,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u1 Z1668 1),(R Z7248 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u62 Z2781 62),(R Z4748 u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1842,(R (R Z7550 u82 82) u116 116),Z1842,Z1842⟩,Z3071,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z1049,(R (R Z6793 u68 68) u82 82),Z1049,Z1049⟩,⟨Z2221,(R (R Z7825 u104 104) u116 116),Z2221,Z2221⟩,Z3528,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5512 u93 93),Z270,Z270⟩,⟨Z1375,(R Z7007 u116 116),Z1375,Z1375⟩,Z2586,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z538,Z5695,Z538,Z538⟩,⟨Z1741,Z7300,Z1741,Z1741⟩,Z2828,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z779,Z6497,Z779,Z779⟩,⟨Z1948,(R Z7613 u104 104),Z1948,Z1948⟩,(R u62 Z3191 62),Z4953⟩,⟨⟨Z1118,(R Z6817 u68 68),Z1118,Z1118⟩,Z2259,Z3642,Z5240⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5569 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1509 62),Z7075,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2661 u116 116),Z4494⟩,⟨⟨(R Z572 u28 28),(R Z5739 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1787,(R Z7442 u116 116),Z1787,Z1787⟩,Z2908,(R Z4838 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z6738 u28 28) u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z7700 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328,(R Z4977 u93 93)⟩,⟨⟨(R u71 Z1165 71),(R (R Z6845 u28 28) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3760,(R (R Z5267 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18214 ok18214)
