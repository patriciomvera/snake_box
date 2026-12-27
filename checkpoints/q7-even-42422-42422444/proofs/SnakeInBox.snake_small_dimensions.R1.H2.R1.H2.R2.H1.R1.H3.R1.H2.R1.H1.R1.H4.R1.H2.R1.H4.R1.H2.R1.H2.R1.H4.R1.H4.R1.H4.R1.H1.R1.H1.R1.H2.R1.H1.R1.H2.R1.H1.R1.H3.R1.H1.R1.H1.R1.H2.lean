import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900825483422728216) (lf 90117) (lf 90117)) (node (lf 1466515) (lf 8043735273822407524396) (lf 1466515) (lf 1466515)) (node (lf 6510321755) (lf 1130507969470382092) (lf 6510321755) (lf 6510321755)) (node (lf 3244321) (lf 1044919782924828692) (lf 3244321) (lf 3244321))) (node (node (lf 253969) (lf 8264916049926136627228) (lf 253969) (lf 253969)) (node (lf 1441187619047702560) (lf 1116992771199991862) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 130307766132933) (lf 1130525563401519142) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490139) (lf 999889283538255904) (lf 3490139) (lf 3490139))) (node (node (lf 14631002258) (lf 100067101294636) (lf 14631002258) (lf 14631002258)) (node (lf 57729796874309) (lf 105560633327680) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 855758700151996424) (lf 7315742765) (lf 7315742765)) (node (lf 116553869885451) (lf 7674737351848366751806) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 10847144912192639614982) (lf 125358016593996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750395977) (lf 119853881704534) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315186360) (lf 76967961591820) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 7114244107))) (node (node (node (lf 1597603) (lf 1117004865827602456) (lf 1597603) (lf 1597603)) (node (lf 135802102669479) (lf 1116987273641852972) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 16846274580) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 891817184522125332) (lf 3408183) (lf 3408183))) (node (node (lf 1543675923) (lf 1026906483658801180) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1026937269984591930) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 1130517867491098672) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506533) (lf 936856480001851424) (lf 3506533) (lf 3506533))) (node (node (lf 14765236364) (lf 109963377180726) (lf 14765236364) (lf 14765236364)) (node (lf 128107132035209) (lf 9150611991234194735176) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577312604388730732592) (lf 693629111553441800) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 475147) (lf 1071978770661621834) (lf 475147) (lf 475147))) (node (node (lf 90068884532267569981440010) (lf 15435874390) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 9150612001129799385178) (lf 6107603027) (lf 6107603027)) (node (lf 25636552766) (lf 7453160222693544607756) (lf 25636552766) (lf 25636552766)) (lf 900805692213133336))) (node (node (node (lf 73735) (lf 119854284357656) (lf 73735) (lf 73735)) (node (lf 34638710399019) (lf 8486367065097252634678) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690051153) (lf 1130500273828397082) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522881) (lf 792716001010778134) (lf 3522881) (lf 3522881))) (node (node (lf 10182981046451145187332) (lf 900805694495195164) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 125907840311491) (lf 123152416636986) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 138004682752062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 8191210146121038413866) (lf 3359091) (lf 3359091))) (node (node (lf 53330676293657) (lf 14630469690) (lf 53330676293657) (lf 53330676293657)) (node (lf 51132458688525) (lf 8486484170782192386124) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403)) (lf 94565113888779)) (node (node (lf 97318390292645) (lf 15301689444) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960574963908) (lf 16845283360) (lf 120960574963908) (lf 120960574963908)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707)) (lf 704536))) (node (node (node (lf 352267) (lf 112160655638556) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 1026920777310191670) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 138002668584992) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 7453367393773962166294) (lf 3391821) (lf 3391821))) (node (node (lf 1269787) (lf 85769423863836) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 918839884214009920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080093924) (lf 138004683096168) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441021) (lf 130854635896894) (lf 3441021) (lf 3441021))) (node (node (lf 15235080355) (lf 12885819456) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 1026937269984608340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974903) (lf 1071961174046130184) (lf 974903) (lf 974903)) (lf 105558888153099)) (node (node (lf 4228259887) (lf 1116987273641410604) (lf 4228259887) (lf 4228259887)) (node (lf 52232909905995) (lf 1130507969201946632) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 101165136265236) (lf 3227925) (lf 3227925)) (lf 954863182198259736)))) (node (node (node (node (lf 155659) (lf 918844280247222296) (lf 155659) (lf 155659)) (node (lf 12349489316) (lf 8265123224305089069100) (lf 12349489316) (lf 12349489316)) (node (lf 6510321749) (lf 999876090942701580) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 107756703186964) (lf 3227943) (lf 3227943))) (node (node (lf 9961448981879765155846) (lf 7084369465202851627036) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 106115624272048) (lf 981890277923356730) (lf 106115624272048) (lf 106115624272048)) (node (lf 1062977070778040516) (lf 138001058709546) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277151) (lf 855780690384781344) (lf 3277151) (lf 3277151))) (node (node (lf 51129505521691) (lf 112161729380396) (lf 51129505521691) (lf 51129505521691)) (node (lf 12101532530700077023300) (lf 918844282260521032) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693645) (lf 936823494652624904) (lf 7315693645) (lf 7315693645)) (node (lf 10469212171) (lf 1071971073274806334) (lf 10469212171) (lf 10469212171))) (node (node (lf 15436406946) (lf 136353133035596) (lf 15436406946) (lf 15436406946)) (node (lf 53331750363153) (lf 1035951066443415638) (lf 53331750363153) (lf 53331750363153)) (node (lf 892989) (lf 792710503452540940) (lf 892989) (lf 892989)) (lf 119853881704459))) (node (node (node (lf 2483101701) (lf 1117009263874179096) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 100061329965110) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 1130496975025029142) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 909835981346619412) (lf 3391803) (lf 3391803))) (node (node (lf 5570256915) (lf 7379562406379015110684) (lf 5570256915) (lf 5570256915)) (node (lf 15235375299) (lf 119852807929914) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 138001461477438) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457383) (lf 1044943972181000224) (lf 3457383) (lf 3457383))) (node (node (lf 6375612447) (lf 119858981978166) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 1117002666804592712) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 7305604282303086018568) (lf 974947) (lf 974947)) (lf 15033171979)) (node (node (lf 1400994) (lf 123159932829786) (lf 1400994) (lf 1400994)) (node (lf 14295916739) (lf 1026943867457142880) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 7010456379322219577356) (lf 17248821441) (lf 17248821441)) (lf 981870486713761816))) (node (node (node (lf 1122313) (lf 1117015860944044056) (lf 1122313) (lf 1122313)) (node (lf 32439015923739) (lf 8265060179407863906358) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457348640) (lf 1130514567479771162) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3342661) (lf 8560036930209727168534) (lf 3342661) (lf 3342661))) (node (node (lf 84023517438318590189256710) (lf 918820091662532636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377215173) (lf 125351842578490) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 1130517868967493702) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375481) (lf 130854233178160) (lf 3375481) (lf 3375481))) (node (node (lf 87046201075363972919787536) (lf 868410) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 100344827939107644646129676) (lf 1008918473831350348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1728691) (lf 855785093397463048) (lf 1728691) (lf 1728691)) (lf 981884780365135883)) (node (node (lf 130303739125925) (lf 15435956326) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856248672278) (lf 16846274677) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326217) (lf 1071950179198124044) (lf 3326217) (lf 3326217)) (lf 15435874328))) (node (node (node (lf 80999653353768227677749252) (lf 123155772080156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228341815) (lf 1116992771199778870) (lf 4228341815) (lf 4228341815)) (node (lf 1035953273856082082) (lf 1130500274499485732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 7674755344256643710998) (lf 3244369) (lf 3244369))) (node (node (lf 50029859659795) (lf 8486484144393913319452) (lf 50029859659795) (lf 50029859659795)) (node (lf 12027736542807803314182) (lf 8043735284817523802176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080077512) (lf 7231754255613330292744) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359103) (lf 936857586492899398) (lf 3359103) (lf 3359103))) (node (node (lf 1315075282931302404) (lf 13422477384) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1712331) (lf 981901274113589332) (lf 1712331) (lf 1712331)) (node (lf 16712130791) (lf 8560172030501967134728) (lf 16712130791) (lf 16712130791)) (lf 105560230330379)) (node (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 12765570287955624935450) (lf 1130517864806744072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 936831191234035732) (lf 3277079) (lf 3277079)) (lf 100062672109592)))) (node (node (node (node (lf 548883) (lf 1026930672914726936) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 1008900882047959084) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 137999044263956) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 855775192826560532) (lf 3195179) (lf 3195179))) (node (node (lf 5435957261) (lf 819740899860201500) (lf 5435957261) (lf 5435957261)) (node (lf 140750441873584) (lf 105560632983610) (lf 140750441873584) (lf 140750441873584)) (node (lf 1062977070777794724) (lf 1130514568553513002) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3440993) (lf 114361557975072) (lf 3440993) (lf 3440993))) (node (node (lf 51129505521677) (lf 123156845821996) (lf 51129505521677) (lf 51129505521677)) (node (lf 114912455614601) (lf 981894675970048072) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 6493929528659879837704) (lf 15906676909) (lf 15906676909)) (node (lf 85767678558219) (lf 8560181070686570725444) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078722576) (lf 1117019159478976598) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056429) (lf 891789696731086860) (lf 2056429) (lf 2056429)) (lf 125351439925259))) (node (node (node (lf 4630683653) (lf 126450683002904) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925158) (lf 1035927976698921014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 1130512368188047382) (lf 6510338135) (lf 6510338135)) (node (lf 3522875) (lf 936859778536783892) (lf 3522875) (lf 3522875))) (node (node (lf 12013756563) (lf 864776897476165660) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 7516897338) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 138003608961118) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 8560054952304818077732) (lf 3457387) (lf 3457387))) (node (node (lf 4228112407) (lf 12214681654) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 954875278302806092) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 855758700152094728) (lf 811059) (lf 811059)) (lf 16643981323)) (node (node (lf 26941055131661) (lf 14630649946) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 1035953266137808996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3252619) (lf 1071941383104970764) (lf 3252619) (lf 3252619)) (lf 1116978477548142616))) (node (node (node (lf 9740205143287027277830) (lf 7517061144) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11584825526706189451290) (lf 9150503894947532996662) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305041) (lf 138004682457114) (lf 15101305041) (lf 15101305041)) (node (lf 3260743) (lf 882806692101259286) (lf 3260743) (lf 3260743))) (node (node (lf 12215050386) (lf 918820093407363100) (lf 12215050386) (lf 12215050386)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 1130517869235929162) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473785) (lf 7674737344151785357360) (lf 3473785) (lf 3473785))) (node (node (lf 2885984291) (lf 112163071557696) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 1026932872743518284) (lf 130305886871749) (lf 130305886871749)) (node (lf 958549) (lf 936849886690279432) (lf 958549) (lf 958549)) (lf 112155286781963)) (node (node (lf 130303739076749) (lf 16643981424) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711852233) (lf 1130485978969063432) (lf 16711852233) (lf 16711852233)) (node (lf 3162383) (lf 1044936278015803404) (lf 3162383) (lf 3162383)) (lf 94561892663320))) (node (node (node (lf 95118293049477) (lf 10469900316) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886466742) (lf 8412724203990356328502) (lf 12886466742) (lf 12886466742)) (node (lf 107598678076773038304280612) (lf 138004682539044) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490133) (lf 101165404782618) (lf 3490133) (lf 3490133))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126457260597442) (lf 1116998268757917760) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630362445917470762) (lf 675614712372822024) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3473791) (lf 1044946176573243466) (lf 3473791) (lf 3473791))) (node (node (lf 11611185285) (lf 126457259802696) (lf 11611185285) (lf 11611185285)) (node (lf 1663175) (lf 1008922872280514644) (lf 1663175) (lf 1663175)) (node (lf 2039929) (lf 8560181037701221892104) (lf 2039929) (lf 2039929)) (lf 1026930672914726923)) (node (node (lf 12886352044) (lf 900814490588217388) (lf 12886352044) (lf 12886352044)) (node (lf 122610245001371) (lf 76973665845260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 765696601867108372) (lf 3277083) (lf 3277083)) (lf 112155286781976)))) (node (node (node (node (lf 1335429) (lf 1008918473160097816) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 1035922479409578028) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 138001460477972) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 104465953177620) (lf 3457325) (lf 3457325))) (node (node (lf 3288604689) (lf 864776894657544220) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 1026932871938015290) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 138001058758704) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 882809985133166624) (lf 3375461) (lf 3375461))) (node (node (lf 10537353356) (lf 11543642156) (lf 10537353356) (lf 10537353356)) (node (lf 13490495625) (lf 8265123239698251857992) (lf 13490495625) (lf 13490495625)) (node (lf 62129722695729) (lf 7305586267904576503816) (lf 62129722695729) (lf 62129722695729)) (node (lf 85769423388683) (lf 8560226107782356140102) (lf 85769423388683) (lf 85769423388683))) (node (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556937) (lf 8486511200076538052698) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 1044912086343385100) (lf 1941725) (lf 1941725)) (lf 774704900767711256))) (node (node (node (lf 13221568645) (lf 1008926169741606936) (lf 13221568645) (lf 13221568645)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393756520478) (lf 138004682424342) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3408193) (lf 130856782643220) (lf 3408193) (lf 3408193))) (node (node (lf 10182728842672787832836) (lf 900805693153017884) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97926681115941660810297348) (lf 1035947767908483130) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 1130512370872401982) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375473) (lf 1071961175925178404) (lf 3375473) (lf 3375473))) (node (node (lf 53328528777241) (lf 13422362682) (lf 53328528777241) (lf 53328528777241)) (node (lf 51132727140427) (lf 112157300277324) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023651) (lf 999873890375434248) (lf 2023651) (lf 2023651)) (lf 864785690750451723)) (node (node (lf 26941055082509) (lf 15033253984) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 126451354255462) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3449251) (lf 891789696731185164) (lf 3449251) (lf 3449251)) (lf 12885426200))) (node (node (node (lf 13422895236) (lf 100066027552796) (lf 13422895236) (lf 13422895236)) (node (lf 4094124061) (lf 954863183674900534) (lf 4094124061) (lf 4094124061)) (node (lf 6913040483) (lf 16845832224) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 130854232965142) (lf 3162443) (lf 3162443))) (node (node (lf 13745439023113) (lf 954848890023739420) (lf 13745439023113) (lf 13745439023113)) (node (lf 7822338331541218279556) (lf 900825485704495168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835916005) (lf 1130531063778312272) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 891817192172601406) (lf 3219847) (lf 3219847))) (node (node (lf 12013838499) (lf 123158187999296) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 9150621000632472748108) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147479) (lf 7231979435594699227144) (lf 8121147479) (lf 8121147479)) (lf 7114014731)) (node (node (lf 1062944631225090188) (lf 864785690750566444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16644735176) (lf 1130494775062216712) (lf 16644735176) (lf 16644735176)) (node (lf 3293455) (lf 1071978766500872204) (lf 3293455) (lf 3293455)) (lf 1116987273641295896))) (node (node (node (lf 112161729912964) (lf 7084324429206577840156) (lf 112161729912964) (lf 112161729912964)) (node (lf 1581121) (lf 1026920778115612726) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 1130507971215212582) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359067) (lf 828759098794573850) (lf 3359067) (lf 3359067))) (node (node (lf 10470252690) (lf 1026906484061798428) (lf 10470252690) (lf 10470252690)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 747672307484491784) (lf 1941613) (lf 1941613)) (node (lf 94560952975371) (lf 7674728344649111994430) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 1026915284114751620) (lf 116561923440716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958087) (lf 1117009263874359380) (lf 1958087) (lf 1958087)) (node (lf 141303956299961) (lf 8560289124092278980616) (lf 141303956299961) (lf 141303956299961)) (lf 112157702848523)) (node (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1130494775330652172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 882790193923571732) (lf 3490077) (lf 3490077)) (lf 125351036928024))))) (node (node (node (node (node (lf 155653) (lf 981890277923356696) (lf 155653) (lf 155653)) (node (lf 12282388643) (lf 954857686519414828) (lf 12282388643) (lf 12282388643)) (node (lf 6241869909) (lf 1130512367516958732) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 96760244731924) (lf 3277089) (lf 3277089))) (node (node (lf 253963) (lf 8412490002516081475612) (lf 253963) (lf 253963)) (node (lf 1441187618913386528) (lf 900825483422728250) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 130307766132901) (lf 138004682555430) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539291) (lf 101166210138144) (lf 3539291) (lf 3539291))) (node (node (lf 1286173) (lf 11543199788) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 882780298318872584) (lf 7584194661) (lf 7584194661)) (node (lf 5771558919) (lf 8560181067388035842110) (lf 5771558919) (lf 5771558919))) (node (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418185) (lf 119854284357718) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056411) (lf 738667307118788620) (lf 2056411) (lf 2056411)) (lf 7516897291))) (node (node (node (lf 106663500726404) (lf 1026937269984591896) (lf 106663500726404) (lf 106663500726404)) (node (lf 135802102669463) (lf 900819985864540214) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 1130488178931875862) (lf 15101304989) (lf 15101304989)) (node (lf 3424567) (lf 1044939574134423572) (lf 3424567) (lf 3424567))) (node (node (lf 1812111379) (lf 85769020981276) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 116555346772026) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 1130525564072607792) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359079) (lf 999906875724562464) (lf 3359079) (lf 3359079))) (node (node (lf 2214846491) (lf 112162400469046) (lf 2214846491) (lf 2214846491)) (node (lf 15638012041) (lf 1035937872975020104) (lf 15638012041) (lf 15638012041)) (node (lf 974965) (lf 6125012661583527231496) (lf 974965) (lf 974965)) (node (lf 12885426187) (lf 1071984268219842634) (lf 12885426187) (lf 12885426187))) (node (node (lf 11544125602) (lf 868438) (lf 11544125602) (lf 11544125602)) (node (lf 6107619411) (lf 1035947768579670106) (lf 6107619411) (lf 6107619411)) (node (lf 210014640521278) (lf 7674521151578461880332) (lf 210014640521278) (lf 210014640521278)) (lf 918820090991050776))) (node (node (node (lf 188423) (lf 1117012562409111576) (lf 188423) (lf 188423)) (node (lf 33539064422427) (lf 9150449851752004452406) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051105) (lf 138001058578458) (lf 53332690051105) (lf 53332690051105)) (node (lf 3547567) (lf 101165136347158) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 900805694897848348) (lf 1237015) (lf 1237015)) (node (lf 125908377182403) (lf 123152819290170) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 1130512371275055172) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 1071961176327831594) (lf 3391859) (lf 3391859))) (node (node (lf 87045020344130017658339344) (lf 15033172026) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 59928820162629) (lf 981896876067078220) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056371) (lf 7305703361494888349704) (lf 2056371) (lf 2056371)) (lf 94565516541963)) (node (node (lf 97318390292621) (lf 15301738596) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 138001460928574) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 7674611223571009454092) (lf 3178761) (lf 3178761)) (lf 14630469656))) (node (node (node (lf 614411) (lf 116558702215196) (lf 614411) (lf 614411)) (node (lf 35738356244535) (lf 1035927976699150390) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 138003608223776) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 7674728322658879438870) (lf 3457357) (lf 3457357))) (node (node (lf 32437539397651) (lf 1116978477548617756) (lf 32437539397651) (lf 32437539397651)) (node (lf 1630279) (lf 918839884616663104) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 630578715964833800) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473789) (lf 936856486981271620) (lf 3473789) (lf 3473789))) (node (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 116555346788436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 7305793433487435923464) (lf 7986798679) (lf 7986798679)) (lf 981890277923356683)) (node (node (lf 3154468903) (lf 7379562415175108132908) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 1130511267736879112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 882787994900283412) (lf 3277077) (lf 3277077)) (lf 100061329932312)))) (node (node (node (node (lf 286731) (lf 109956934729752) (lf 286731) (lf 286731)) (node (lf 1507506) (lf 981879283881033772) (lf 1507506) (lf 1507506)) (node (lf 6510321741) (lf 1130525561656688652) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 108856349032468) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 7379517370382741323804) (lf 1140957193) (lf 1140957193)) (node (lf 1153027620231119024) (lf 1026926274868150330) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1062977070778040484) (lf 1130507971483648042) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3318163) (lf 999895880608120864) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912455614661) (lf 9150503904843137646664) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 999873890375335944) (lf 7315693613) (lf 7315693613)) (node (lf 819740897712504843) (lf 8560289153779092930622) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 126456052375714) (lf 14227783764) (lf 126456052375714) (lf 126456052375714)) (node (lf 62127843385361) (lf 1117015860944044118) (lf 62127843385361) (lf 62127843385361)) (node (lf 761917) (lf 101164465160204) (lf 761917) (lf 761917)) (lf 119854284357643))) (node (node (node (lf 4630585349) (lf 119852807929880) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 981884780365168694) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1130500273559961622) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 999907975236206612) (lf 3440955) (lf 3440955))) (node (node (lf 10403111059) (lf 8043645193033766928412) (lf 10403111059) (lf 10403111059)) (node (lf 8338874188302428700867) (lf 123151745466426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 138001998348358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359083) (lf 1044949469739221024) (lf 3359083) (lf 3359083))) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 1117002666804641864) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 8191047997842755108872) (lf 974931) (lf 974931)) (lf 15435874315)) (node (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1026943867859796064) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7231817308207136849932) (lf 3162371) (lf 3162371)) (lf 1026906483658555416))) (node (node (node (lf 9739988966106397196292) (lf 125351439925272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11584834534455804051498) (lf 8412634131997808754742) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1585320401323032608) (lf 1130517866014703642) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162439) (lf 8560054944608236683286) (lf 3162439) (lf 3162439))) (node (node (lf 84023517546408279781031942) (lf 8043699236229295472668) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111478853765) (lf 1117018059967332410) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 1130525565549002822) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408249) (lf 1071961176730484784) (lf 3408249) (lf 3408249))) (node (node (lf 87046201075363972785569808) (lf 917562) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 100344827939109294114897932) (lf 1008918474234003532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1126035161941164210) (lf 882806691161735176) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 100063074762763)) (node (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419007622332438) (lf 1130480481410842632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178765) (lf 8560081960708442816524) (lf 3178765) (lf 3178765)) (lf 868376))) (node (node (node (lf 81000833945388945089052676) (lf 125354795368476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228341807) (lf 8412697182392592056374) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 1130507971080994852) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8560199059796312801302) (lf 3375445) (lf 3375445))) (node (node (lf 50031738740763) (lf 981870487788011548) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736550504384708614) (lf 954868681233039424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930564976683) (lf 7453115184498247565320) (lf 59930564976683) (lf 59930564976683)) (node (lf 3383707) (lf 1044943977549987910) (lf 3383707) (lf 3383707))) (node (node (lf 11611185315) (lf 119860189937736) (lf 11611185315) (lf 11611185315)) (node (lf 1712327) (lf 981901274516242516) (lf 1712327) (lf 1712327)) (node (lf 16712130743) (lf 7453376393276635529224) (lf 16712130743) (lf 16712130743)) (lf 105560632983563)) (node (node (lf 62126769446957) (lf 7527172396562072010796) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765561280206010400794) (lf 1130525561388253192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326231) (lf 999881586956746772) (lf 3326231) (lf 3326231)) (lf 1116992771199516696)))) (node (node (node (node (lf 548899) (lf 109958679560216) (lf 548899) (lf 548899)) (node (lf 34638307581975) (lf 1026915280154820652) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241755165) (lf 16844587028) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 909820588183601172) (lf 3309867) (lf 3309867))) (node (node (lf 2214731785) (lf 8412535038512355262492) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 1116998268757737530) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130517867088445482) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 122058139484192) (lf 3490145) (lf 3490145))) (node (node (lf 33537050976269) (lf 125355869110316) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638012103) (lf 1008916274136924232) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 828744803935240200) (lf 15906480301) (lf 15906480301)) (node (lf 981870486713761803) (lf 8560226106682844512324) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 32438747504683) (lf 126458065109076) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432137) (lf 7517061206) (lf 14027432137) (lf 14027432137)) (node (lf 2056413) (lf 909804095509004300) (lf 2056413) (lf 2056413)) (lf 125351842578443))) (node (node (node (lf 4630814725) (lf 7114244120) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 100062672142390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 1130514567211335702) (lf 6510338079) (lf 6510338079)) (node (lf 3277119) (lf 1044946171204288532) (lf 3277119) (lf 3277119))) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 14161240211) (lf 14161240211)) (node (lf 55531042054213) (lf 136347495612474) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 138004280049768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506539) (lf 8560081973902582349860) (lf 3506539) (lf 3506539))) (node (node (lf 6375596055) (lf 12214730806) (lf 6375596055) (lf 6375596055)) (node (lf 119860459299010) (lf 954875278705459276) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 882780298318970888) (lf 679987) (lf 679987)) (lf 819749693805658123)) (node (node (lf 33538124898341) (lf 136354072559706) (lf 33538124898341) (lf 33538124898341)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 101164465258508) (lf 3260675) (lf 3260675)) (lf 11543085080))) (node (node (node (lf 1122436) (lf 136347495776280) (lf 1122436) (lf 1122436)) (node (lf 11584834533905444192282) (lf 8265096208204882935862) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17248821457) (lf 137999849668640) (lf 17248821457) (lf 17248821457)) (node (lf 3293511) (lf 936849887629803542) (lf 3293511) (lf 3293511))) (node (node (lf 1491095) (lf 9150503880653881835548) (lf 1491095) (lf 1491095)) (node (lf 125907840311429) (lf 900825484362317888) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227529) (lf 1130525565817438282) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506553) (lf 8560181059691454447664) (lf 3506553) (lf 3506553))) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543)) (lf 5771837451)) (node (node (lf 792728653582860428) (lf 7822239236948668891180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950537) (lf 1130488177992351752) (lf 16711950537) (lf 16711950537)) (node (lf 3211535) (lf 7453367388276404027404) (lf 3211535) (lf 3211535)) (lf 864785690750451736))) (node (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (node (lf 1573055) (lf 1008906379203444790) (lf 1573055) (lf 1573055)) (node (lf 107598678058756990325784612) (lf 1130496976098770982) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359063) (lf 855768595756744730) (lf 3359063) (lf 3359063))) (node (node (lf 85232590957989897477251082) (lf 1008892085552283676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1646665) (lf 8265123235300205346880) (lf 1646665) (lf 1646665)) (node (lf 1630362445917274154) (lf 693629111150739464) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3506559) (lf 1044949475108126800) (lf 3506559) (lf 3506559))) (node (node (lf 15369347237) (lf 13422641224) (lf 15369347237) (lf 15369347237)) (node (lf 1827019) (lf 1026937270387376212) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583272) (lf 7674755336560062316552) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 109958276907019)) (node (node (lf 1450156) (lf 900814490990870572) (lf 1450156) (lf 1450156)) (node (lf 120410684874907) (lf 137998104690700) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 792718200033984532) (lf 3375389) (lf 3375389)) (lf 5771837464)))) (node (node (node (node (lf 1597573) (lf 1026932871938015256) (lf 1597573) (lf 1597573)) (node (lf 105015777091735) (lf 1035922479812231212) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 138001997414420) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 114361557975060) (lf 3178801) (lf 3178801))) (node (node (lf 5436088337) (lf 900805692213379100) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 112157300195386) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238713586335814) (lf 1130507971886301232) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3391845) (lf 936853181466918944) (lf 3391845) (lf 3391845))) (node (node (lf 14765236378) (lf 136350985551916) (lf 14765236378) (lf 14765236378)) (node (lf 128106595131529) (lf 9150566955237920948296) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454063665) (lf 7674521149379438624776) (lf 62129454063665) (lf 62129454063665)) (node (lf 11543085063) (lf 8560289158177139441734) (lf 11543085063) (lf 11543085063))) (node (node (lf 90067113590792198824411146) (lf 14630469718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329734856) (lf 1008926170412744794) (lf 123159329734856) (lf 123159329734856)) (node (lf 140754267504860) (lf 130851279110156) (lf 140754267504860) (lf 140754267504860)) (lf 819740897712504856))) (node (node (node (lf 11074117765) (lf 1026940568519524376) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 864791189785149494) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 137999044313114) (lf 15101321435) (lf 15101321435)) (node (lf 3440961) (lf 130857453813780) (lf 3440961) (lf 3440961))) (node (node (lf 83418980732527781374738436) (lf 8043681221830785957916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 117111478853827) (lf 119853881704506) (lf 117111478853827) (lf 117111478853827)) (node (lf 8781695141208057757862) (lf 1130514569895690302) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408241) (lf 936849888703545382) (lf 3408241) (lf 3408241))) (node (node (lf 53328528777233) (lf 13690830906) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388921869) (lf 112157702930508) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 1044909887320227848) (lf 2023635) (lf 2023635)) (lf 954857684640038923)) (node (node (lf 33538124849165) (lf 15033303136) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509764628) (lf 1117019159479058534) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3482023) (lf 8560027917512914272268) (lf 3482023) (lf 3482023)) (lf 13422362648))) (node (node (node (lf 1638537) (lf 10469457948) (lf 1638537) (lf 1638537)) (node (lf 4362575917) (lf 954863184077553718) (lf 4362575917) (lf 4362575917)) (node (lf 7181475939) (lf 138001460477984) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7231979443291280621590) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768329) (lf 954848890426392604) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412634141899923931268) (lf 900825486107148352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 138004682899536) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375485) (lf 936853188446388286) (lf 3375485) (lf 3375485))) (node (node (lf 15235063971) (lf 125357211287616) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 112157703094348) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 7305766411889671651336) (lf 8121147447) (lf 8121147447)) (lf 7516667915)) (node (node (lf 1062946280693858444) (lf 981879282807029804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16644833480) (lf 1130496974085505032) (lf 16644833480) (lf 16644833480)) (node (lf 3326223) (lf 1071984264059093004) (lf 3326223) (lf 3326223)) (lf 100059450884120))) (node (node (node (lf 112161730035853) (lf 7379472334386467536924) (lf 112161730035853) (lf 112161730035853)) (node (lf 35738356162593) (lf 9150611981338590085174) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 1130512369261789222) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391835) (lf 936849887898239002) (lf 3391835) (lf 3391835))) (node (node (lf 119857237680274) (lf 9150611967044938924060) (lf 119857237680274) (lf 119857237680274)) (node (lf 57729796874311) (lf 8412724209487914467392) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194667) (lf 765686706262409224) (lf 7584194667) (lf 7584194667)) (node (lf 100059182202891) (lf 8191237178713918963774) (lf 100059182202891) (lf 100059182202891))) (node (node (lf 1368103) (lf 13690912844) (lf 1368103) (lf 1368103)) (node (lf 1958111) (lf 1008926169741606998) (lf 1958111) (lf 1958111)) (node (lf 16712130745) (lf 1071984263790657544) (lf 16712130745) (lf 16712130745)) (lf 116555749425163)) (node (node (lf 3959873587) (lf 918828889097732140) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 1130496974353940492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 891797393312530452) (lf 3522845) (lf 3522845)) (lf 7114014744))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150296) (lf 286725) (lf 286725)) (node (lf 12282388627) (lf 9150539918246993887276) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 1130514566540247052) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 12348293140) (lf 3195173) (lf 3195173))) (node (node (lf 253959) (lf 9150359765465805717532) (lf 253959) (lf 253959)) (node (lf 106115691389105) (lf 954868679756480570) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 1130500274902138922) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178845) (lf 999892582073188384) (lf 3178845) (lf 3178845))) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194637) (lf 891787497707831304) (lf 7584194637) (lf 7584194637)) (node (lf 5771558923) (lf 1071965575716585534) (lf 5771558923) (lf 5771558923))) (node (node (lf 127005875298467) (lf 13691076684) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 1117012562409111638) (lf 62128917192781) (lf 62128917192781)) (node (lf 958525) (lf 747674506507747340) (lf 958525) (lf 958525)) (lf 1008926169741606923))) (node (node (node (lf 872488965) (lf 116555346771992) (lf 872488965) (lf 872488965)) (node (lf 105015642841255) (lf 918834384642457654) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 137998775877654) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 909834881834975252) (lf 3522871) (lf 3522871))) (node (node (lf 1812127763) (lf 85769423634460) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 116555749425210) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 138004682637360) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408231) (lf 1044942872669356064) (lf 3408231) (lf 3408231))) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (node (lf 8560226109437932765320) (lf 9150620998433449492552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 958563) (lf 828747002958528520) (lf 958563) (lf 958563)) (node (lf 14227767307) (lf 8560289163674697580624) (lf 14227767307) (lf 14227767307))) (node (node (lf 1409195) (lf 917590) (lf 1409195) (lf 1409195)) (node (lf 5839151123) (lf 119854284488794) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 6272586616372495335436) (lf 17249018081) (lf 17249018081)) (lf 954848888546885656))) (node (node (node (lf 319495) (lf 1026943867054456856) (lf 319495) (lf 319495)) (node (lf 34638576115755) (lf 7822338321638029361206) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332689952801) (lf 1130507970409906202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 855766396733489174) (lf 3195205) (lf 3195205))) (node (node (lf 47832447000599) (lf 9150485866255372320796) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747322053) (lf 1117015860944044090) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 138004682801220) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473779) (lf 8560226092389193351210) (lf 3473779) (lf 3473779))) (node (node (lf 87046200935750735069642768) (lf 15301640250) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388872717) (lf 981896876469731404) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7674638242969750470664) (lf 1859795) (lf 1859795)) (lf 100059450884107)) (node (node (lf 130304007577771) (lf 136354743648356) (lf 130304007577771) (lf 130304007577771)) (node (lf 65427317907527) (lf 138001997799494) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211529) (lf 8191120057635816423436) (lf 3211529) (lf 3211529)) (lf 15033171992))) (node (node (node (lf 1155085) (lf 10469687324) (lf 1155085) (lf 1155085)) (node (lf 4362592315) (lf 100062672371766) (lf 4362592315) (lf 4362592315)) (node (lf 15504007363) (lf 16846274592) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 7674737329858134196246) (lf 3490125) (lf 3490125))) (node (node (lf 50029725442067) (lf 8265123215508996046876) (lf 50029725442067) (lf 50029725442067)) (node (lf 56630687899719) (lf 9150503900445091135552) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 5682227753418909384712) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506557) (lf 1044942878038360132) (lf 3506557) (lf 3506557))) (node (node (lf 15235113123) (lf 112163608428616) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 116555749441620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 7453367386077380771848) (lf 7986798647) (lf 7986798647)) (lf 1008911876090232843)) (node (node (lf 4228243499) (lf 7527136367765052981292) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287955625001034) (lf 1130512367248523272) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 891795194289242132) (lf 3162391) (lf 3162391)) (lf 981884780365135896)))) (node (node (node (node (lf 548875) (lf 981894675969933336) (lf 548875) (lf 548875)) (node (lf 1458340) (lf 981879284283686956) (lf 1458340) (lf 1458340)) (node (lf 6510321693) (lf 138004682342412) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 127550328406036) (lf 3309863) (lf 3309863))) (node (node (lf 2214731789) (lf 7527091322972686172188) (lf 2214731789) (lf 2214731789)) (node (lf 140750441922744) (lf 1035933474257109050) (lf 140750441922744) (lf 140750441922744)) (node (lf 1044961022799544484) (lf 1130511270018580522) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375457) (lf 104465953177632) (lf 3375457) (lf 3375457))) (node (node (lf 18143888187405) (lf 11543429164) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490512069) (lf 8043735289215570313288) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1044909887320129544) (lf 7315497005) (lf 7315497005)) (node (lf 85765799510027) (lf 1071984267414536254) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 15436529831) (lf 119860995244116) (lf 15436529831) (lf 15436529831)) (node (lf 62128917192721) (lf 125351842578518) (lf 62128917192721) (lf 62128917192721)) (node (lf 1711431637323710524) (lf 855760899175251980) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 123152416636939))) (node (node (node (lf 1409392645) (lf 123151745466392) (lf 1409392645) (lf 1409392645)) (node (lf 135802505322647) (lf 1008906378532044854) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 138001058545686) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 1044943972181000212) (lf 3473723) (lf 3473723))) (node (node (lf 12013723795) (lf 8265006121918684200988) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 125351037157434) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 138002266783818) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 1044957166320730144) (lf 3391851) (lf 3391851))) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 12175256454401242972170) (lf 8043735291414593568844) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 974899) (lf 792708304429383688) (lf 974899) (lf 974899)) (lf 868363)) (node (node (lf 26941055131685) (lf 126458467762266) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 9150612004428334268512) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7305604284502109274124) (lf 3187075) (lf 3187075)) (lf 85769020735512))) (node (node (node (lf 79791760533807327459983364) (lf 125351842578456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11584834534455804051482) (lf 918834386655871030) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101321425) (lf 1130525562596212762) (lf 15101321425) (lf 15101321425)) (node (lf 3211591) (lf 8560081966206000955414) (lf 3211591) (lf 3211591))) (node (node (lf 12215050386) (lf 8265060165114212745244) (lf 12215050386) (lf 12215050386)) (node (lf 125907571875973) (lf 7517061178) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243913) (lf 1130531063107223622) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424633) (lf 7305793455477668479024) (lf 3424633) (lf 3424633))) (node (node (lf 1335331) (lf 16643981370) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 991349) (lf 891813890416492552) (lf 991349) (lf 991349)) (lf 105557411708939)) (node (node (lf 130304007577765) (lf 917610) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101239497) (lf 74774642589704) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 855785093665898508) (lf 3195149) (lf 3195149)) (lf 917528))) (node (node (node (lf 81000834017446539126980612) (lf 126454307012636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309023) (lf 981884781841825846) (lf 4228309023) (lf 4228309023)) (node (lf 57731139018789) (lf 1130514568150859812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 8560226081394077073430) (lf 3391829) (lf 3391829))) (node (node (lf 50031738707987) (lf 981870488190664732) (lf 50031738707987) (lf 50031738707987)) (node (lf 127007083520195) (lf 981890277923536960) (lf 127007083520195) (lf 127007083520195)) (node (lf 58830516477995) (lf 7674476113383164837896) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408255) (lf 130855172767814) (lf 3408255) (lf 3408255))) (node (node (lf 125905692565667) (lf 123158724870216) (lf 125905692565667) (lf 125905692565667)) (node (lf 1827025) (lf 9150566961834990714964) (lf 1827025) (lf 1827025)) (node (lf 16577781943) (lf 7674737322161552801800) (lf 16577781943) (lf 16577781943)) (lf 918844280247222283)) (node (node (lf 11215908654132681342992) (lf 8043681230626878980140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287405265141786) (lf 1130531058946473992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 1044917583901540372) (lf 3490073) (lf 3490073)) (lf 105557411708952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875276826345496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578646) (lf 1026915280557473836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105180088500219139439820828) (lf 138000118136852) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3375405) (lf 936842186350477332) (lf 3375405) (lf 3375405))) (node (node (lf 3288473609) (lf 819740901605031964) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 954875276826345530) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1130525563669954602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 127555697704992) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 126455380754476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 1035937872303800392) (lf 13490512009) (lf 13490512009)) (node (lf 1958118) (lf 7010438362724686807048) (lf 1958118) (lf 1958118)) (node (lf 1026906483658555403) (lf 1071984267817189444) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 58827026571307) (lf 14227947604) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206733) (lf 136347495776342) (lf 15101206733) (lf 15101206733)) (node (lf 2105581) (lf 936825693675880460) (lf 2105581) (lf 2105581)) (lf 7517061131))) (node (node (node (lf 9463472261) (lf 7516897304) (lf 9463472261) (lf 9463472261)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 1130517865746268182) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 1044949469739221012) (lf 3350935) (lf 3350935))) (node (node (lf 945853788618670227) (lf 7527172387765978988572) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 55531042086981) (lf 1008926169741606970) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 16846274744) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539307) (lf 855785095276511268) (lf 3539307) (lf 3539307))) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 891787497707929608) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94561892663303)) (node (node (lf 24741897609229) (lf 125359358771296) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879364) (lf 125351842627684) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3318163) (lf 855760899175350284) (lf 3318163) (lf 3318163)) (lf 12214255640))) (node (node (node (lf 13422895236) (lf 136347495825432) (lf 13422895236) (lf 13422895236)) (node (lf 4362575931) (lf 8412670160794827784246) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564942032) (lf 138000118136864) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342663) (lf 999900282413105174) (lf 3342663) (lf 3342663))) (node (node (lf 12215050386) (lf 8043735265026314502172) (lf 12215050386) (lf 12215050386)) (node (lf 125908377182341) (lf 8043681241621995257920) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 138004682850378) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539321) (lf 8560226095687728234544) (lf 3539321) (lf 3539321))) (node (node (lf 11208532131) (lf 12885606464) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323589) (lf 1035940071595622476) (lf 130306155323589) (lf 130306155323589)) (node (lf 991351) (lf 1044936277747367944) (lf 991351) (lf 991351)) (lf 119852807700491)) (node (node (lf 1062946280693907620) (lf 8412535047308448284716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15034122440) (lf 137997836353544) (lf 15034122440) (lf 15034122440)) (node (lf 3244303) (lf 1071967771384430604) (lf 3244303) (lf 3244303)) (lf 1026915279751708696))) (node (node (node (lf 94568470126724) (lf 6715389547731715719196) (lf 94568470126724) (lf 94568470126724)) (node (lf 12886466742) (lf 1008906379606097974) (lf 12886466742) (lf 12886466742)) (node (lf 107598678076771388835266596) (lf 1130500274633703462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424599) (lf 882790193923620890) (lf 3424599) (lf 3424599))) (node (node (lf 85232590957989897410068490) (lf 1008892085954936860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453701) (lf 8412697187890150195264) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355929156955920744490) (lf 74768938336264) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539327) (lf 130857454469224) (lf 3539327) (lf 3539327))) (node (node (lf 125905692565637) (lf 13422690376) (lf 125905692565637) (lf 125905692565637)) (node (lf 1958091) (lf 9150611997831264501844) (lf 1958091) (lf 1958091)) (node (lf 1693419988264583272) (lf 8191291192222633558024) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 981896874993221643)) (node (node (lf 1573041) (lf 9150485875051465343020) (lf 1573041) (lf 1573041)) (node (lf 9224371956933029675210) (lf 1130488178260787212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 101165404733460) (lf 3440925) (lf 3440925)) (lf 119852807700504)))) (node (node (node (node (lf 1335443) (lf 112157300195352) (lf 1335443) (lf 1335443)) (node (lf 135802505339063) (lf 94565517049900) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853149) (lf 138002265882644) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 127555697704980) (lf 3211569) (lf 3211569))) (node (node (lf 5436219409) (lf 918820090991296540) (lf 5436219409) (lf 5436219409)) (node (lf 13624713411) (lf 112157702848570) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335782) (lf 1130512369932877872) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3424613) (lf 1044939574134423584) (lf 3424613) (lf 3424613))) (node (node (lf 120956816408716) (lf 12214288438) (lf 120956816408716) (lf 120956816408716)) (node (lf 15638077641) (lf 8486529204579442917448) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792527921232) (lf 8559964864919107715080) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 11543085067) (lf 1071978770393186374) (lf 11543085067) (lf 11543085067))) (node (node (lf 90068884478223274941366282) (lf 15033172054) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1008926170815397978) (lf 1728595) (lf 1728595)) (node (lf 7986733119) (lf 6272568601973985820684) (lf 7986733119) (lf 7986733119)) (lf 85765799510040))) (node (node (node (lf 13221601413) (lf 1035947767908483096) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 15034212570) (lf 1130494776270176282) (lf 15034212570) (lf 15034212570)) (node (lf 3473729) (lf 693636808134836246) (lf 3473729) (lf 3473729))) (node (node (lf 10182981044251920580612) (lf 8265042150715703230492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125907571876035) (lf 119854284357690) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 1130517868430622782) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457393) (lf 1071961176059396134) (lf 3457393) (lf 3457393))) (node (node (lf 53330676293661) (lf 14227767354) (lf 53330676293661) (lf 53330676293661)) (node (lf 51132458688581) (lf 1117004865827684428) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023603) (lf 7453250292487068925960) (lf 2023603) (lf 2023603)) (lf 94563771711499)) (node (node (lf 90673421238059478307651596) (lf 136354475212896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916741) (lf 136347495825514) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 7231889365801174908940) (lf 3514795) (lf 3514795)) (lf 13690830872))) (node (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 4362575901) (lf 9150539923744552026166) (lf 4362575901) (lf 4362575901)) (node (lf 7181492323) (lf 138001997414432) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 8560145016600784257046) (lf 3342667) (lf 3342667))) (node (node (lf 18143619751945) (lf 9150539909450900865052) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670170696942895236) (lf 8043699256020504772672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 130856782831710) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391869) (lf 999903583229689918) (lf 3391869) (lf 3391869))) (node (node (lf 11476983971) (lf 126456722931776) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 1117004865827848268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974951) (lf 7674701293364533772296) (lf 974951) (lf 974951)) (lf 918839882200645643)) (node (node (lf 3288719403) (lf 1008900880973905964) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 1130500272620437512) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 693636807732150292) (lf 3178773) (lf 3178773)) (lf 864791188308672536))) (node (node (node (lf 918828892453707908) (lf 7822194192156302082076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35738221944865) (lf 9150620988537844842550) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497681061) (lf 1130514568285077542) (lf 130307497681061) (lf 130307497681061)) (node (lf 3440987) (lf 999900282681540634) (lf 3440987) (lf 3440987))) (node (node (lf 14631010459) (lf 85769424027676) (lf 14631010459) (lf 14631010459)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 792708304429285384) (lf 7315742821) (lf 7315742821)) (node (lf 3892510731) (lf 8560172060188781084734) (lf 3892510731) (lf 3892510731))) (node (node (lf 10846928735012479320070) (lf 119860458373196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978771065159878) (lf 1026940568519524438) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17249018041) (lf 675616911396077580) (lf 17249018041) (lf 17249018041)) (lf 123151745466379)) (node (node (lf 1499315) (lf 918828889500385324) (lf 1499315) (lf 1499315)) (node (lf 9224371956382669815962) (lf 1130500272888872972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 936833390257324052) (lf 3178785) (lf 3178785)) (lf 7516667928))))) (node (node (node (node (node (lf 548869) (lf 1116998268757737496) (lf 548869) (lf 548869)) (node (lf 12416606373) (lf 1116987273641639980) (lf 12416606373) (lf 12416606373)) (node (lf 6241869853) (lf 1130517865075179532) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 104457765650452) (lf 3162407) (lf 3162407))) (node (node (lf 385055) (lf 819740897981153308) (lf 385055) (lf 385055)) (node (lf 141300197695665) (lf 105558888153146) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 101166479220778) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162463) (lf 101166881308704) (lf 3162463) (lf 3162463))) (node (node (lf 18143888236557) (lf 109962706092076) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874249) (lf 8412634141893413404744) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 909801896485748744) (lf 7584194605) (lf 7584194605)) (node (lf 123151744958475) (lf 8560226103384309628990) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 12215181474) (lf 13691125836) (lf 12215181474) (lf 12215181474)) (node (lf 62128917192777) (lf 1026943867054456918) (lf 62128917192777) (lf 62128917192777)) (node (lf 893021) (lf 765688905285664780) (lf 893021) (lf 893021)) (lf 1026940568519524363))) (node (node (node (lf 1409359877) (lf 116555749425176) (lf 1409359877) (lf 1409359877)) (node (lf 105015642841239) (lf 954863182198292534) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 1130494776001740822) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 936856480001851412) (lf 3359035) (lf 3359035))) (node (node (lf 3422773267) (lf 1116978477548388380) (lf 3422773267) (lf 3422773267)) (node (lf 15235342531) (lf 1117009263874179130) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 104465953628222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424615) (lf 936857579513495584) (lf 3424615) (lf 3424615))) (node (node (lf 4228128799) (lf 12214517814) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 109958679838792) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7010456377123196321800) (lf 958547) (lf 958547)) (node (lf 704523) (lf 1071984268622495824) (lf 704523) (lf 704523))) (node (node (lf 11544125602) (lf 16643981398) (lf 11544125602) (lf 11544125602)) (node (lf 14698586323) (lf 1117012562409242714) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 828747003226963980) (lf 17249018049) (lf 17249018049)) (lf 85767678558232))) (node (node (node (lf 581639) (lf 123152819290136) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 8043699250522946633782) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457348688) (lf 1130512368456482842) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260741) (lf 1044917583901622294) (lf 3260741) (lf 3260741))) (node (node (lf 84022336846697872777953286) (lf 7822338307344378200092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840344261) (lf 125351439925306) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 1130514570432561222) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 855785096081817648) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919820304) (lf 15435874362) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 100344827939109294114947084) (lf 9150566957436944203852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859763) (lf 8560081958509419560968) (lf 1859763) (lf 1859763)) (lf 864791188308672523)) (node (node (lf 95119232770189) (lf 15435907174) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 138002668888144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 8560054939110678544396) (lf 3227913) (lf 3227913)) (lf 15301640216))) (node (node (node (lf 42334217805837) (lf 119857237147676) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592311) (lf 100063075024950) (lf 4362592311) (lf 4362592311)) (node (lf 15504007331) (lf 1130494776941264932) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 8560181045397803286550) (lf 3178833) (lf 3178833))) (node (node (lf 50031738724379) (lf 8412697168098940895260) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664485213765386246) (lf 954868679890862144) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136355080093896) (lf 630578716770140168) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539325) (lf 130855038550084) (lf 3539325) (lf 3539325))) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898083468) (lf 1117009263874195540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 7674728314962298044424) (lf 7986667575) (lf 7986667575)) (lf 1026926274868150283)) (node (node (lf 4228243495) (lf 864785693971841068) (lf 4228243495) (lf 4228243495)) (node (lf 12765570287955625000986) (lf 1130514566271811592) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 909809593067159572) (lf 3227927) (lf 3227927)) (lf 1026920777309929496)))) (node (node (node (node (lf 286739) (lf 1008916274136809496) (lf 286739) (lf 286739)) (node (lf 1507492) (lf 8412724198492798189612) (lf 1507492) (lf 1507492)) (node (lf 6241820749) (lf 137998775795732) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 855774093314916372) (lf 3162411) (lf 3162411))) (node (node (lf 3288473613) (lf 7822239228152575868956) (lf 3288473613) (lf 3288473613)) (node (lf 140750441922736) (lf 105560230330426) (lf 140750441922736) (lf 140750441922736)) (node (lf 1062975421309026468) (lf 1130512369530224682) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408225) (lf 108863999754272) (lf 3408225) (lf 3408225))) (node (node (lf 33537319477261) (lf 119858310889516) (lf 33537319477261) (lf 33537319477261)) (node (lf 14027399367) (lf 8412670170690432434248) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 130851010674696) (lf 15906676941) (lf 15906676941)) (node (lf 864776894657298443) (lf 7674737355146901635140) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 126456052375714) (lf 123159530176596) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396644407632368042000) (lf 1117018059967332438) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2105595) (lf 882782497342128140) (lf 2105595) (lf 2105595)) (lf 123152819290123))) (node (node (node (lf 2483134469) (lf 125351037157400) (lf 2483134469) (lf 2483134469)) (node (lf 135801968320663) (lf 1026920777309962294) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338139) (lf 1130507970141470742) (lf 6510338139) (lf 6510338139)) (node (lf 3506491) (lf 130855171833876) (lf 3506491) (lf 3506491))) (node (node (lf 14161207443) (lf 8412580074508629049372) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 7114244154) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 138002669437008) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 130857453813792) (lf 3441003) (lf 3441003))) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (node (lf 12175328519691862294538) (lf 8265096220299510841420) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 811091) (lf 101164196823048) (lf 811091) (lf 811091)) (lf 16643981319)) (node (node (lf 33538393350187) (lf 14630600794) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 123152819372128) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139)) (lf 85769423388696))) (node (node (node (lf 9740205138888510980100) (lf 1117018059967332376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11584834534455803985946) (lf 918834387058524214) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 17248821471) (lf 1130531060154433562) (lf 17248821471) (lf 17248821471)) (node (lf 3227975) (lf 855785094336987158) (lf 3227975) (lf 3227975))) (node (node (lf 1237138) (lf 918820093004709916) (lf 1237138) (lf 1237138)) (node (lf 125908377247941) (lf 7527172407557188288576) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 138004682817606) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 7674728336952530599984) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 109964048269376) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 1026932872340865100) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 909828288926007304) (lf 958565) (lf 958565)) (lf 112155286781959)) (node (node (lf 130304007577741) (lf 16643981418) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711950549) (lf 137997836255240) (lf 16711950549) (lf 16711950549)) (node (lf 3326221) (lf 999900281742016524) (lf 3326221) (lf 3326221)) (lf 16643981336))) (node (node (node (lf 81000834017453136398098442) (lf 10469851164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96111964126363120197550110) (lf 9150566945342316298294) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076773038304280644) (lf 1130525563267301412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424597) (lf 1071984264730181654) (lf 3424597) (lf 3424597))) (node (node (lf 85231410240267290920763402) (lf 9150566931048665137180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15503794375) (lf 1026926274868330560) (lf 15503794375) (lf 15503794375)) (node (lf 1630362445917470794) (lf 8559919828922833928200) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3441023) (lf 999910180299456586) (lf 3441023) (lf 3441023))) (node (node (lf 15369281699) (lf 125357748158536) (lf 15369281699) (lf 15369281699)) (node (lf 1958097) (lf 1008922871877861460) (lf 1958097) (lf 1958097)) (node (lf 136356019617974) (lf 8191246156226359771144) (lf 136356019617974) (lf 136356019617974)) (lf 954873077803057163)) (node (node (lf 11216124826914795126800) (lf 8412616112101741101100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066907) (lf 138004682309640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 738675003700232212) (lf 3195163) (lf 3195163)) (lf 109955995090968)))) (node (node (node (node (lf 1204357) (lf 112155958018072) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 16845832212) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 1044931877552914452) (lf 3391789) (lf 3391789))) (node (node (lf 5435957257) (lf 9150404801462079504412) (lf 5435957257) (lf 5435957257)) (node (lf 5033730115) (lf 981896874993221690) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 138004682588202) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539297) (lf 15973416992) (lf 3539297) (lf 3539297))) (node (node (lf 85837127663780156267462668) (lf 11543593004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638012101) (lf 1117002666804428872) (lf 15638012101) (lf 15638012101)) (node (lf 62129722695761) (lf 7231799291609604079624) (lf 62129722695761) (lf 62129722695761)) (node (lf 85769020735499) (lf 8191291226307494019142) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 58827831877675) (lf 14227996756) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206729) (lf 8412724223781565628506) (lf 15101206729) (lf 15101206729)) (node (lf 2105565) (lf 999876089398591500) (lf 2105565) (lf 2105565)) (lf 10469212184))) (node (node (node (lf 11074084997) (lf 136347495612440) (lf 11074084997) (lf 11074084997)) (node (lf 9076653868811560468630) (lf 7379562420672666271798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087583) (lf 1130525562327777302) (lf 6376087583) (lf 6376087583)) (node (lf 3375425) (lf 1044957166320730132) (lf 3375425) (lf 3375425))) (node (node (lf 46731190542357) (lf 7822320292945868685340) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 1026940568519524410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1130511271360757822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3285391) (lf 8191210142822503530532) (lf 3285391) (lf 3285391))) (node (node (lf 35736342732825) (lf 12885426234) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535388921925) (lf 1026932871938097228) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 936823494652723208) (lf 2056439) (lf 2056439)) (lf 94561892663307)) (node (node (lf 33538393350181) (lf 126458870415456) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308438262509879316) (lf 1117018059967430756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935)) (lf 475160))) (node (node (node (lf 13422895236) (lf 94568469331996) (lf 13422895236) (lf 13422895236)) (node (lf 4094124077) (lf 8486457137089800208438) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 138000520839200) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 1044936278686892054) (lf 3490121) (lf 3490121))) (node (node (lf 18143619768341) (lf 8265096193911231774748) (lf 18143619768341) (lf 18143619768341)) (node (lf 8412670172896167502018) (lf 8412616123096857378880) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 1130525566220091472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 882809992917844030) (lf 3187075) (lf 3187075))) (node (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 1035940071998275660) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 130854232850440) (lf 8121147495) (lf 8121147495)) (lf 123151745236999)) (node (node (lf 1062946280693907596) (lf 9150404810258172526636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16644833492) (lf 1130493675550572552) (lf 16644833492) (lf 16644833492)) (node (lf 3260687) (lf 8560226075896518934540) (lf 3260687) (lf 3260687)) (lf 94565516541976))) (node (node (node (lf 112160656171140) (lf 774704901707366428) (lf 112160656171140) (lf 112160656171140)) (node (lf 1564854) (lf 9150593966940080570422) (lf 1564854) (lf 1564854)) (node (lf 107598678076773038304034852) (lf 138001058676774) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490135) (lf 891797393312579610) (lf 3490135) (lf 3490135))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259987013) (lf 981890279399964736) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 738665108095533064) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 196619) (lf 7305793463174249873470) (lf 196619) (lf 196619))) (node (node (lf 15369281669) (lf 136352864600136) (lf 15369281669) (lf 15369281669)) (node (lf 1827015) (lf 116555749605460) (lf 1827015) (lf 1827015)) (node (lf 206716307161204) (lf 8560226073697495678984) (lf 206716307161204) (lf 206716307161204)) (lf 112157300195339)) (node (node (lf 12886352044) (lf 8043699245025388494892) (lf 12886352044) (lf 12886352044)) (node (lf 9224371956933029675162) (lf 137998104789004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473693) (lf 855768595756695572) (lf 3473693) (lf 3473693)) (lf 123151745237016)))) (node (node (node (node (lf 1597587) (lf 112157702848536) (lf 1597587) (lf 1597587)) (node (lf 101717107859607) (lf 1116987273641803820) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 138002668584980) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 882809985133166612) (lf 3359031) (lf 3359031))) (node (node (lf 1204243) (lf 981870486714007580) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 116554004594746) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 1130514568956166192) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457381) (lf 891820483057057824) (lf 3457381) (lf 3457381))) (node (node (lf 120956816408716) (lf 105565330604086) (lf 120956816408716) (lf 120956816408716)) (node (lf 14027399305) (lf 1026930673720262728) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792527921200) (lf 1071939183813246984) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 12214255627) (lf 1071984267951407174) (lf 12214255627) (lf 12214255627))) (node (node (lf 90068884532267570048622602) (lf 15301640278) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 9150593986731289870426) (lf 5839167571) (lf 5839167571)) (node (lf 25636552798) (lf 7231799293808627335180) (lf 25636552798) (lf 25636552798)) (lf 864776894657298456))) (node (node (node (lf 13221798021) (lf 119853881704472) (lf 13221798021) (lf 13221798021)) (node (lf 136352328261814) (lf 8412580088802280210486) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1130496975293464602) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 7010456384819777716246) (lf 3506497) (lf 3506497))) (node (node (lf 10182981046450943836164) (lf 8412616103305648078876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111747289283) (lf 1026943867054456890) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266164902) (lf 1130525565012131902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 8560081977201117233194) (lf 3482023) (lf 3482023))) (node (node (lf 53328528744465) (lf 704570) (lf 53328528744465) (lf 53328528744465)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 8191120055436793167880) (lf 2056419) (lf 2056419)) (lf 1008900880973791243)) (node (node (lf 90673421238057828838834188) (lf 126459138850916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832804037) (lf 137999045009434) (lf 14832804037) (lf 14832804037)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567)) (lf 14227767320))) (node (node (node (lf 221195) (lf 109961632350236) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 981884780365398070) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 138002265882656) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 7305793441184017317910) (lf 3375437) (lf 3375437))) (node (node (lf 1261025489527668744) (lf 1026906483659030556) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8412670172895966150788) (lf 8265060184905422045248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 138004683014238) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 1044939579503476798) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 12885770304) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 1117004865827897420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974935) (lf 8560145008904202862600) (lf 974935) (lf 974935)) (lf 954868679756480523)) (node (node (lf 3288719399) (lf 1026915279751823404) (lf 3288719399) (lf 3288719399)) (node (lf 52233044189259) (lf 138001058430984) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195157) (lf 792716001010696212) (lf 3195157) (lf 3195157)) (lf 900819985864507416))) (node (node (node (lf 139275) (lf 8043555121041219354652) (lf 139275) (lf 139275)) (node (lf 1441187619047702576) (lf 100063075188790) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 125909316706469) (lf 1130517866820010022) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 1044936278955327514) (lf 3473755) (lf 3473755))) (node (node (lf 119857237680274) (lf 1116978477548781596) (lf 119857237680274) (lf 119857237680274)) (node (lf 57729259986953) (lf 1026926275673751616) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 101164196724744) (lf 7315742797) (lf 7315742797)) (node (lf 105557411430411) (lf 1071964476204941374) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 10847144907794593103878) (lf 123158993305676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 1035947767908483158) (lf 1712209) (lf 1712209)) (node (lf 16712016057) (lf 693631310173995020) (lf 16712016057) (lf 16712016057)) (lf 125351037157387)) (node (node (lf 1466531) (lf 9150503889449974857772) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 138001058463756) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 999883785980035092) (lf 3211553) (lf 3211553)) (lf 136347495383064))))))
set_option maxRecDepth 524288 in
private def p26106 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26bc038827904e21f2c31389a30abe10d42d186e90dd61b2479d823b139d40be2bb83a108061b2c1db866d8dbe19b2038d02d12be01c460bc5430415189e06b8c1680e30a14038902f0c4e4082038c94904ae096448b886f1fa201c402987cb01b6035c5e746278aaa153431386eb0d9215da817c949204a08e4498502d98b631147d48c2f1832035c3e5502b850a310a814c55f0862168a813c027183140960fd82690499408e06d80d91825408611e89ce9f6b3ed4071501f806e014a80ecf5717a53efe1c2832919a13ed67df837b0b0632c47da890e9fcb07740ef8c729f73010c64a8c8f1fca04cc7dc501b8532005280cc21b04ed2fd680c901b17e604145fa501b821a041c6085019982630ec0858bf69f7f3efc13b5001a002308c0918c249ed300dc7b4501799220dc4647434f834a06a40d5814d069d40560448fdd9fba3e8a809c6c70c1140466148c1517b6403e06c80c6a01b18042e3c6c70b8d402e5f3837117c93e660228f98a013010c0448fdf0195401e04e8088a00b1bac3135003813202545ea5001824a04ac61d4f99804e012a2e6c6d90b9907be7cc81ee9e9f08447d146c18a6a16347a786c09fff168c7fec58d1e9e1ba27fdcf3d0d313fe62388fbb8a6a3eec34c4ff7807601d27eecfdd0c113fd62e886d70b953f4e01a80748c0f01542dbc593006a047a2dac655011216dc2ed45ad8c0e18342d685b50b86194c7e945b1811217442ea85ad0b62170c3278fd39fa6013a7f9c08905d217547f8c6c70c9d071e0e381a49fdf01140238c7a9fdb054c0bf42eb85320f1c1754feb803a06a27f4c04502fa3e8c0a681a919093f9e2f380c69fcb027c0528f43187d3f8e4e6819712953f6e7ed80889fc31b1c2f34fdf8bce3f7636385d49fb7175c7b180c69fb304ac0978c369fa7001c1744fc580be018461f45e58dae17927cfcf9f0b853ee61e380ca996b08640c345f18d6e17c2071c591196a038c2df8fb903aa3e9e0ae81a89f4b0a1430dc21904e116fe7d385be8c17084413c8f668b7f038c6388c83029e01147e98cb50b7e32940e18c9700c2078c305827704223eac0be460f8baa0222305cfd318ca024c7d98bee8b7f038c6388c83029e32d40d5859103d207540d4801d1e86314402f834f013231921a7c1df008a02247cd85d504f216c41388609042205f2071cfd3196a072c2c780e304ee09cc10c829081c731947e98cb5039632943058bef012a071c64b8c8302a601147e281031f8e314401d807703ba01840d58fa50b7e09c413c81ed1f3a186c66d85ad06ae0d3c2d5860f198a33540cd802b052e038c00a4fd78256031a7e2cfc518c9182e7e9803b00a516fe7e98cb5039632940e38c9702a60774108860b0b7d3d9e0f68f6702f93f167e98cb5039632940e38c970076163c13982911f8a014c5f74fb99f7209ca7eac6d90bdd3f4e1398cb51f723f462c881d71f9f076c7e6c15703513ebe19a837106a60d3c6678cc519b60a5417a8faf06e6337a7e5c6d70c953ebe023812f011217442ea85ad0b62199c327838f085a0b9a65acfaf19693f262fe81449f8709cc13c8fc29f8f160c07e4fc583ba018413b82730436086413c8c391906036c04c8fa5008a3f0e0a18fc19f2e17f2305c04502fa181c2d685c3012a3e9430580db0006012a305c04501b6031c0be85e90d6e182a7d7cfaf1f7f08e41394faf9f5e069464b859304e209e41428c65194a3e9404c81ad036231c4606803b00ea3084029810302362fbc7a180dd004e027c7dec1430172177e2ff86d90bbd3eee37586c09f730a1465a4fb78b6a18327dac43512193ebe7d782729f6700d40294fb18dbe1ab27d7ccb504f2245c48181a5192e066438d871d1f4e0a146328ca51f5b02647cd4fab8c1a02242da85d89f53160c7d04fa798ca3e962c18123024a31447d08c38810b021c0428fa382a605f22dfc5bf18713e8605581009f3f1b5c2e84f9d813a3e6e0f68f998c363e5e2d685d101113e560828c209f27333c1b88cd49f23246426589149f1f05540c346bd8a3e16ee2dd86bc9f1b164429f80370072123a7c5c5550b423cfc2b94f8986fe0d727a1c583020118962aa8f428b7f086c65a41618b7e18920afc15f02c2152a2dec5bd0da53e1e20681390891170636485c10dd23e162aa85a29f0707f41054f818d2616f431f82809eff15842d146378c6e3df6375861e9ef715342bb4f798836166a7bbc0c5042917d62fa866f8d9e19ba2f6c5bd0bd918be34086950c5d3dd633586798dd619e22dcc5b90c460852339c6eb0ce53dce2b38f71818a0f227b7c4470d231b3436786909edb15441cf83b49ed7005c00f82d89ed30c8c02c4f678c0e1b5c30d4f658ca23d8e35b85e89ec3163434e86cf0dc105660ac815b0a953d7e21083628d0f1b5c3434f5d88420d9a7adc5130b350c6e18d80569eb31b5c3334f5797ce0f8c5f54f558b1a09fc36e86df0c713d4e0bb816f00453d46214859a9e9f1bac36d4f4d8a9a15d42388f4b8d961a6e36f869a9e93144c7a3c4210b353d1620083e69e8715d47a0c5a11e7f1b2479ec6eb0dd13cee2a685590aed3ce605980fa9e6f151429d818709793cd62a68f338ab615da798c3a90756008a797c50113993cb60fd826304aa092a795c401085a3ca61d183e486130e0418445738a9a15ca184c2e50611) (q (ReplayFast.packedGroup 6 0x1ab61bb837b199d067e03d86ad033e31c61bd8cd48d5b31c40f2805f025a010404485d50d8e18242e986d90c22091c03d842b20ba31f40a981a103363fb4280845d09de126435686df0dda167a0cfcc7103ca017c096804101121754363864f0ba61b6430885d10dae199c123807b20b603948218493066a0ca419d907d033e06ac1bd80791819417663881e500be04b402080890ba61b6430885d10dae199c123807b20b6410c19481a102a60dec641505b86da0dec66d50438b060bf482e838e98e301ec1bd8c971f4e0984835812d00be010404485d10dae170c0e38377199d071e0e382fd06da336a0e3c041009e00940148c0d038e31c280cc5d50d8e182464b8fa719060984835804120b6053c0d4817d003a084410980cd187140560f081e718e931b60208c7b191e06a40a6817e980b0dbc636407b80f6301466f4c6f8246318a602c07b198201ec6028c6f025e017c80a8097211940560f28041011217442ea86d70d8e199c3278371199e423402082fd0b0610d421782e7071e0a4c19a833298df01ec6378cc181c63302137c041199e3314015826e98df301403d9015210a31ba80ac0950116025c84583691942411c6034c6f80f609848358c05025e017c02080890ba21b5c2e58c6e9f5f00940364c6f80be160c64b81a5035206ac0108157066631c419a8faf005201b46064c0587c601ec66a45b180823e8a03dc37506de01ea2d6c0950b610396020829901c903a602080e585fa0ba203dc07b19a6335c1bc8ccb05320bf46028cbf01ca325407490191fb116ae7d1901b0b5903a613b82fd00f6334c14c80412122084404b805f0082193c32886c70d6e17542f4808903c632041158c6320864222072c2770422335c04b805f00823e9c0d48c81029a055c6378029009e170c36b85ab002a03a40729014980b01ec1bc8ccb05fa0a6404b805f008204b46028c9503ca425604485d50d8e193c848c2e92037124c28a4c0580823e9c0d48c8102ae079c8498c6e955706bc36040ed812a12542d840eba122022203dc36f01d601ec1f185930b1e0de41ba8cc7213242241e3842f08aa2aaa03dc36f06ea03b40f2901b07c604bc075805f0082422466880a5012e02242e885d30baa1b5c36c86c70cce17bc308864f01de334404b8379198e0bf4602807b0335406e1b7901aa0df06c4837501b81d603b40f2837500be0f8c6688097025e010404485d50d8e193c2e986d90c2217bc2e886d70cce0de466382fd180a066c03d80ef013e033a602c041029a004c0a982e920a631f203dc1030b2616440d58c0500ea01ec01e835c980b33446028067085e0e3a076c3e3025e017c1ba8c6d212d03ae07580e701da426c84a8c37203632fc13b8273042209e481c8c62a12b0dd484a83e3213603b40739089197609dc139821104f240e462f509b81da03ac84d901b197e406680c8cb0a02b017c84f8c9503c6405284fccd7064e017c07085930b220d3c651904718160d8c08e833b10c1406e02f8247192a3e9c1ba81a91902334c0a6815703ce31bc014901b213b0dbc66b501b8082025c04485d30db20de42d7901b1995426e1f1909506ea426665d9019195942561f1909506ea425e1bc8cc6a12b091c075836f07c6017c1ba8c6d8082317c6488cd101263e9c0d482fd18fa055c0f38c6d2127022401490918baa171c027508f99be0f1c61c508d86d2336a845cc9519260f8c1b48c908bb7176c0445089986e0f8c6195087a0f23302842cfa7192d420e62a81051829420606c80c8a0ff010406d80c884df0be402741f1831a07c4108827904dd41f600c8188a0f70f1c619507983ca325a83bc211030d3d662228f58a0eb097c360507383ca091c008801301ea0cac0d045b185fe01042d85071878e40227f3c6c71fcd40e606d9038a087036c821506f84f6091c4ec506da0ae0784645506b9906079c6605069812631927d5cfab02fd419e36f86c30a694196132891ca0c7054c12381ab033541861338a28a09f099c827505f848e09ba028c04100a1417621f843ca0b7325c0e08c70a0b3164c2c7806100c63154648901706d20f1c22a8c93088a1df282bc1e503ba326a82ac445078e2aaa829c493031141462228390a09f160c1328a2aa09b09a43a646138d16184a634cc691f9a3212825d04b18a107060ab81c0a097091c64b50498c6a1952823c1c303493fd67fa80889eb302241c88f590ba1411631d8282838307040d3500da01a050a65ac1551969410e05280c6a08310041d1842d07cd40fe030819a985b1534616503d84aa099413f503b8dda18a636f8628a073010404981250286031c7f08600981f3ea48118c0f01ba309281bc6350b9d40d60e58ff68c771b3431d503382ce08322bac5752063163436586df0db940be17e8f9f81123e7c0264fc19f82051a816c54d205d16f62de8670a0431a442244c2d8aaa15d2609c6ed0cf71b7c33d46cd8d9e1b32608c5d9011115de6228fa9185d01c64a4858f00e20984132826912be24c411c828c80e301c461d8fa91e86309460980170f96014c06c8bd480e31f2c038902d185a304406e85770436308c5e8861f9e86005c0294577985a2524498827103f6158410a861f0c421bac36f86c90c5209342c28577204130466078fa9182130b661686779f52310a313c6770d2a1bca038d02d0b06) (ReplayFast.packedGroup 6 0x6940d4815703b60084171805f008202242e886d70b8603a40e3837c81d30b8c2c1833306a609ba008c2fd000e01041bd8011010e04bc6568c81194609cc13b8279042203a42d58c9481d306a40d2814d03563d9a008c37b000e017c02080e904ee08440088c811946077c0448fdd195500460038011032216c45bdcfe503c631d22d8c01101d209dc108837500be010404485d50d8e182432585b118f9192e02f804116f60222008c0e906ea0bf4003805f008200440d4801d02ae32ac63481df18fa319c014804f0b861b5c3258c0498d3001c0208c9f18d20a64014804f0b861b5c32582e7078e033c6154cab85fa09cc13c8011034a06ac02080890baa1b1c3048f9b04ee08447f48c748023321463981df002131ae123894081d30dd417e800700be010465580e90352055c7d28c79193631ac0ef90929f4b001c02f8041202a1952655c375000e017c0208c6fa0ae1956637808881d3001c02f8c85191631cc0f08011a0361952003c007195600440748f59a12e2f261b7837919910046008800704ee08ac10880e91f4e01ec5e480e2995f022483185d29793017c2c985830b1e0dec1b78bc708aa324c61a8c89014a0f1c5c081992011004600880e9178e416c66f4bc786f64272008c0e9000e3e9c03d8041178e421c660805f008202242e986d90cb618442f780e900f6160c80c8247157603d4079859d0022003c05480a71792336c1b4819b19aa097c28084ed19860cb25e3c05f0b060dd41b78cd1197a2f1c649829903ca091c0448abb0ba613ac276859d0db217bc308865b01ea32bc0794cab825a40020f8c42b18ee3d62074c00701d23e940f880e319530de465541f181d207c40714c0385ce004414c80cb186507c607480071f4a0dec65880e9000e09dc115837b06fe163c2c9845504c240047d3807b00be01042c181f1180602246448199173610c45c04c898b062ad42188aa898070dd4074800704ee08ac13090010082175436385e716f6317c61980db014a0f1c0644b7b8baa1b1c3278c0483e30dfc2c7859308aa160c62a8c29088a0f1c5bd40e981d207c40968cad06ee32e20f8cc891982001c7d38c89210e017c0208089180603a600380e9025a04ac6548c2e81d3322466080071f4e3224843805f008202242eb86b70c661754363864f0ba61b6430885ef00f6406412380f50022003c074819b092606ac0f84ca99952087c82ec187003a0352644c0071f4e01ec02f80410b060dec1ba8379195a322465c8bc5191e332c663824703ca2aec04484eb09da16742e986d90bde184432d80f301ea41cc657c32d0826003c05480a720ea066a656c12d025e32fa63bc37f0b26163c222845518ed32261ba837b000e3e9c02f8041191231bc0448c5b03ca3152644c37f000e3e9c03d805f0082164c2c7845518de022463b8445197e079464a4c778b062ad45cd819904d6322a637d01b0baa1b1c32785d30db217bc07280e9211632ea5ffc273050a3162003cbff01c6001a5ffc00704e60a141b78caf000e0dec637837904e60a145ff8caa98df04bc6374bff800e09cc1428c77000e0dd4139828500be41740f1901b195a0a640728273050a01ec02f864d0db2196c196833b1912411c5ff505d84ee084402080890baa1b1c3278609203603a400981829987104c3604007800e330c65e836f1981330e661800720b5330e0038cc320d6417284bcccf06d6336a82ecc83025a017c02080890ba61b6432d86110bde01ec2c18cdf1792336c80c836919aa091c0a99073157603cc07a819b065a13ac276859d082602a40539074998704b4003807b00be01041ba836f06f2334466b8c7f1992079c04485d30baa1b6436385ef0c9e406c17590911869001e661905d000d418e36c865a9987001c1bd906b06f6017c09680410112174c36c85ef00f6330c81bc2471f5f03d4662c09f014a033c61c4cc380be04b402090190111195602080890ba21b5c2e1804f000a3eaa003c655000e32e41bc8cc0800f195403d805f008204b4003906b0112300e2e986d90c2217bc096805f1f26406483985d30db2196c2f7812d00f6017c7c99019065a091c19a8337067603cc6628c0d0206300601e8076800f04b402f837506f2331c63d81e7011217442e986d70db2172c2f786110cb63004196800720e6323c82381a5180606ac0364c0183ce017c19a83370676330c6019047007a323c83180788cab195465f8c79025e330403d805f00820dd465d82991802301680d80e49803193432786d90d8e196c2ea832d01120cec0f18c01208e322a32ac05f008204b432a906b0112174c36c85ef180a423c03d9090980b1754363864f0ba61b642f7812d05fa01ec02f804105ce004407a824720311956096805f0082195484b808903ca079c6408c73078e06a4613801d019d19561ba812d05fa017c0209099011207940f38c0518e60a6482381a505ce2fe40d58655067640dc7d750998082174c2ea86d90d8e17bc327908b05cd425e1ba85d30baa1b6436385ef0c9e422c80d80e8a123033c841c12d00be007404f81a901ea03c41239082a11704b403d805f00220a6407a8247180941f60448fdf0191400607081232002316c0cfc22b04ed01ee0cf807b20bb0dec660504398aa411c5fb4c07980e411c649419f833e025c82d807a833f01ec1b9819f00f6))) (q (q (ReplayFast.packedGroup 6 0x2aa4024c041009216d46398c2900c6084c0448fdf202117ae19585830b7e3ea4080801d035241e45558189092617ac1b98bc500f70bf404b804100f616d46198c1d00c2009c06c8f9e8bd70cac2f585be9557160c080801d0352027c7d48aab178b04c461c4aaba0f2025c0208c971553018404485d50d8e179c641804118723084109900e8bd70b8c2c18101003a06a483c801f05fa025c1bf8007008216ac1be8333066a337c64b80610112174436b8667071e17a62228c648bb30f141e186c08b7f001c628432b86de16bc1958cbd000e15dc60c80d9204e01041ba837b06f232ec65f8cb905322aaa195c32b06de16bc003858306ea0dec2d585d90b7e312c5e38cd11f5204040318c35013e0f1c554826b0bd11766003837b0b560de41b785af0082160c2ec8c4700c207947d48101011230c404f85d518361b1c06c85e7018e17ac1098c7a8b7f001c1bd85ab06ea0cac1b785af0b0616fc2da8c4919a601840f28fa9020230cc04f83c7155217a613490088b7f16fc7d3800706f616ac1b785af0082160c5e28fa90202007404f81890926039403d865103ca1adc64a8c29182a17a41e39080978b16fc7d3800706f616ac1b785af187e079413745bf800e0dec2d5837506de16bc2c185bf18fa16d46248cd303ce01845e245bf800e0dec2d585830b7e040400e81a9170207945e4c1e718e52e061b785af04dd16fe003837b0b560dbc2d78c3d03ce09ba195c36f0b5e0cac65e80070aee306406c902700e201041ba837b06f232ec65f8b8119710cae1b7832b0b5f024c04b8c608657001c1bd85ab06f20dd42df81e500c20dbc02085830112175436385e7065617ac2d78c4b178e3ea40808c35013e0f1c8408c1e8bd7001c0208583188e3ea40808c31003a027c60d80d920ee031a2d7c0070082160c1378c4919a63ea40808c33013e0f1c8408c1c865716fc03081e5000e0dec2d580410112174c36c85af06f20dd41b7832b179217ac668432b80c2001c03880410b06311c63d8cc70202054c195809f002a009c60d4bc9800e0dec2d583750b0609bc6248cd318fa2f167d481011866027c325c21320e116fe1b7864b0b7e3e9c6498007187e3ea46148c1501b2009c038804106ea0dec1bc85b5192a17645c0c32b15570bf41e3804d05ce19567e585c28b7f192c003837506f60de42df85d90b6a16ac0f385ea8c97022c04b8c068bd7018c003804101121754363864f04de312c5e3901b1f520bac61a45d9800e160c62385b1191d16fe0038583187a16c463945b5800e160c6248c910b633fac08045ab826204d461b8fa9189909be80d807b8082018c2da80e4800f001c049809518ae01ec003809317fd01ee1378cc10b0601ec6358007012a024c62b80070116024c821426f86de001c04b808b012a01ec2c18ca1197a31ac603401184f62a22003c00701c6001c008827704de16ac0ee85b106de084402f8c7f045630d45e48bc7014a04ac83845b184de16ac0ee800704ee0844008805f00823e8c306868b0bb202240978bc68b5709bc008800706de09dc108827304f201046498fa7034a06a463f81ab029a077c7b340078b6233042df85b10bd6017c020826f000e16ac7d3906d0112174c36c85ef00f640da2dfc5b1210a16aa2d8c0110bd6017c020826f000e16ac7d3906d0112174c36c85ef0b6216fc1b78cbc8b7f004403d805f048e03d4051836f183d16c67d3836f192516ae2f5805f008216fc83580890ba61b642f785ab0b6201ec02f8fae8b5716fc66085bf190616fc2f5906b04de325c0d485ab034917ae096812318b516fe2df836f002201ec2c18c6b197916fe1b7826f002231fc6498cbd03ce06a40d2812d0b5705340d585ea84df001c652800700220dbc65040e9848e084c515401181d2038c07480111f4e421c660812d00be010404485d30db2196c30885ef0ba21b5c2e18fa70b5500460748011199e0ddc65680e904de41ac66080e90b7e06a40d2814d0356320c2f5c05f008202242ea86c70c1201ec7cd817d0422413a2dfc05f008202242e986d90cb618442f785d10dae170c2d5c0e9002201ec07085831f26325c82590730b562af41c1832c84df001c65280e9802209bc13b80e9043232a2074c00701d209dc108805f00820dec1bc8c7b1996077c097834f01123f74647426f8022001c03d805f0082160c13785bf1f4e41b41bd837506f232b45e28cc7199632e46478089048e174c55d86d909d613b42ce85ef0c22196c83980f5065a003c05480a706722aac0cd45bf8022017c020837b06f232b463d8cb903ce02242ea86c70c12406c63d80411fda31b2137c00701d30de464e401181d2071c0088fa701d2038c843826e8b63091c66045ab80f6017c02080f50006013a074c01106f603a4656819f1fb103a61ba837b00223e9c17e800700f601042c180e904ee084410c822b0b5616fc0ee85b11702066455445bf85fa017c02080890baa1b1c32785e7180632c4325907a8b63328c1e38c2a8b570b8c64a8c9118520a647dc83c70bd6412417340e986ea001c02f804118de0dd40088fa7000e017c0208c8b190a078432a4011802203a40e3c12d198103a600881c701d20644137c2fd00be010404485d30db217bc2e886d70b8601ec070804f0006330482580f4838f16fc83540e98b22001c1bf8011192e) (ReplayFast.packedGroup 6 0xf8c09f813b08aa066466d4085801e3f140428049032a0ddc1b6804d1982336c1238fef18ca026c04485d30db217bc7ca8cc501dd06560ca82e306d633542c7859308aa337c1f18f59198206662c182470bd22ad20cac53f0a6e13041be837f0276335466f85370a7e13041f18f59198204fe2c182471572320c24a8ce082770c842718f8d00ad01260038bee801f0dbc026800f189630ec04d8048801f0dbc042804d1f8a0dec1bc8049015203340078c6301362f1a066ccd10136317a007c2471fde163c2c984550b060f8c0078ab50db210c432687f5027e3174630829907120b9a054ccbd0136316a007c65b0c2217bc1f18583048e41cc007819b156a068407a80f3065a167428084ed0152029c209825f02762f043604087800e2f5404d8be8810b325c1b78c9318e601140038bdb009a3f141bd8379010a02240488fb317f502166488c8f053230fc64a83e3000e2f6c7e285d30db2196c1968337191a020601c8052809b01340f281e318f101365e48c8a80930de47f7837b1f8a02242e985d50bae1b6436386b70bde18243198049009a07d2007c00f02a603d463e83e3190101361bd8007009a0844040808517a50206003808117c2021602980170199020600380cd002e420c029901c809b09e41bc8fef0102417c0268c3c81030de47f78c79009b054c80d81828093174c36c85ef1916324461f8c9507c64242003c049000e09dc10c8c16800f06540038049009a038a03dc6b70bc50136024827304ee09e4108837b0b06040404f8fc702063ea403d804d207204cc631404d984a04a461b4007809a01ec04080870092001c0208c3d188202140d281a9035609cc13b814d0c1502160038c4900f601242df8c3f04ee0844042860d0a2a1a2c1b783790926194c62580e5188d01ee03d819580920dd4071407b809201ec2d7836f01c501ee024807b04ee08ac7d3826f0b060cac080809f1f8e040c0248277042209cc13c800700e2164c2c78c0f155204840cc819501c61fd43e8836f06f601cc22a87f10ffa3efc3fb432b800e01c42df8c3f03320dbc6258c3b1846164c2c7837b06f2313422a9055188d09be03d832b0b06040404f801d1f8e040c02482770456084413982791f4e01046078aa900c23f0c044826f18490cae024807b04ee08640038c4280f701242a1853706560d3c7d4807b04e609dc1428234869f024c0038c3a865701242c185430a6e0cac139827704f208441a78fa91f8e040411a8103003a027c14281a916f62aa21a7c04904e6001c61e81df20563102195c32b0b06040404f801d1f8e040c7d48049008209cc13b81a904f208446078aa900c202242e885d50dae1b1c2fe85e70286031c612432b809a001c6208c3d000e31240318049008202241a785d5187e1b1c3048f4f04ed013602480070a8614dc1398277050a19dc11a40498092013465d83751981013600380490aee31142c181011832036404f801d065601ec031804d18f23e9c2d68cc107c204cc1bd8cbe87c30104044826f8082300a026c007009215dc026812518b5013619580491936001c2bb8c1901b201ec7cc85c30dae17440ef806300820222024c32b000e01240268fa70b5a0dd413783271f260f8403d83690082325c61c8c2119b6018401380d9205d0f867d485be84df0dcc2d5404d80920dd40268aab211901361ba85be809301242df8fa9178a01240268f93009209bc7d385bf065601ec7d490790082018c0448c390ba21b5c2e180411842009c06c804a809b0124195826f1f4e16fc7d4807b194a2f142df8fa920f201041f085b5192230cc60e8061004e036404485d10dae170c02682fd20b516d683c804100c602242e886d70bfa3ea461c8fc70206408c632827b02850f862df85830202027c7d4804107c2018c04485d50d8e179c61c908f210230821f0c041192230cc60e8cd300c203641e3907c84df01242df8fa904de0cac024906b0b7e160c080809f003a3ea403d81a90b690f7e1f083df0d8109be0988127184901ee049809518ad012619580070082160c1b7837b06f216bc2d5826f1f52040400e809f035216b40248cc71862306c03180d9011217442ea86d70d8e170c2f38f99018e41dc63d40498656160c1378101003a06a42d68fa9000e0dec2d5836f0092062424984a700f516b682b906d190901ee03d8cd91926328403085ac8093160c195826f020200740d4809f1f52001c1bd85ab06de16bc02090150092018404485d10dae170c5ff85eb18fa30cc5c08c1c97ff16bc63f8c35183e2e0606c8f988bd70cac80a800706f616ac5c0426f800e0dec2d5836f0b5e0de46208c491896311c0f0826e86570cac66085eb065616fc7d485830202007404f8fc70206061c10881f504f230e481c8c64955330a481c8c548bd717ac82d832b0bd6423400385ab065641ac2c185bf1f52040400e809f035241a42da45eb8656001c0208583012e17ac35685ab15523e9c83c85bf1f52040400e809f03122ffc1938371202e30c460d806101b20224601c1870baa08447f34bff9f4e41e400385ab012e0dfc020837d0956325c03080890ba21b5c2e18097008230e46108ce1004e0364183804c9553001c2f586ad0b560cac83580970082160c2df8fa90202007404f81a90b6a0c9c1b8901718f630c460d8061042603647ed45b58082)) (q (ReplayFast.packedGroup 6 0x6a45ed400f802231240078fa718a20de46238299188a30fc0f28fc506de01346258c4f05f630ec023812701364252026c4a70a2900460078fa71f8a01340088cbb19820dbc62d8123193602647d385ad06f232e402380890bae1adc34485d30db2196c14c8c8b1786163c2c98583197a0dec22a8cbf07c6111409f832d156a10e427584ed0672090c12485d88023163c026828f001e3e9c0088c9f18be324413d824718e20c82042c15502f10046007804d0b1e0a3c0088fa7010a325c12380e900a502161b7808481d3164c2c18591006a16dc01c8bf506ca227c4518329113902160078379009a163c1478011025a3e9c2d68fc506f604ec0cc80e9069e00d40e385d30baa1b6436385ef0c22193c83985151f4e0de4074812d0926129c02a82e91996332462e8ccd07c6027428d81f080233e9c008837b00910136007808506f60132054c00717b6021c5f48be517da0794023829905f63fca026c00f1f4e3f14656804d197632fc1f18cc1197e001c5f08c5b1f4e0dbc1bc8cbd015232e463b8047053202242e986d90cb60cb419b8081196d0136007804d010b0214024404d801e3e9c1b78085009903a62c7859308aa011c6478ccb1992317412384450ead021680f8fa70b2207cc7d981d8809b001c5ed82470099003e042800f06f63142007c00f010a31142c7828f188230ec13d80e906de3142074cc4d1876001c5e98c4900e2164c2c1858f0b22312c22a844515e60ca456f8fb306c50216042800f1976330463c837b06de316c091805f1936026402281df197e02242eb86b70d12174436b868507c6163c147800717c22f0c2c98583197a115409f844515e62ad421c827d0abe168437486ed0dd61b7c36d86c3021203a4645410989d613b4124858d0a6a042419c839f0829066e0dc808f1f3502160428cd5001e02140cd8ca50382068419580071f662f52195d015190609ec096805f008a416c0d281ab1f390706007808503823ecc02441c18b1e0a3c2c9811d18ca09ec2c18cdf181a0f8c08388aa834316447e781a48337163c007828f010a4054096805f194a068402481c106da0ddc7f78c97048e336c80385d30db218440cd81531905066e01a85930b22066c0d5807918ca0d7413d831b1522146c67041c1801e02142c7828f194a16440eb8c97065606841b6800f010a329464b8153008a4054096805f07121b642e981c119b50e26123805f0c22066c0d88c0c810b02140d281ab001e4054096805f071231f464f8c5f008a09ec7d64389801e02140d281a9003206ac1bd858f051e4054096805f069e014c0038bd917aa400c022827b1f350d3e2c985830b1e315c65183e306de1154650844515e6099455a432b98a641bc5fc4085801e02146488247193e163c1478c5f04f60dec190c5831512334c21a8a86810b0dbc042426f8bae02220d0c58f001e0a3c0088fb30277164c2c881d7023a04ec12381a104de0f8c631906f181509be2c18a8913b609ec0d88bf68343160c62b8bfd1946041c1f1889e8277160c6428bfb18aa3254083827b07c622aa008c0070b062f6c5ee8bd5203a091c0084085810a31cc123800f18ea160c2c7828f18a609ec54483e306f6320202ac2f300a90216007813b202a163c147808506f60114096805f0332091c0a981c70ba61b64308819b035606820e3c1c11942318404c80888383022404e809b18ad068601a85930b223f4c03c860706320d720ccc58f0b2611542c18c8518aa3254649827b07c6111457940858b1e003c14785930b220d8c08e837b0b22075c2c985830b1e11540cc8247010a0f8c44f8a97156a2a244ed8067027a2fda0ccc58f0b2611546428bfb18aa3254649833b04f6111456f413b800e2f6c123837b009902166058c6319ae041c19d889c809b163c2c98455000e160c80e8beb17d22f542228ab4801f003c0d4804d019a0122026c00f0352001c02680cd17a5013600783790352001c02680cd17c1013602f804d06de003c0d281ab208e07047f7808501d303340d44085800e02145f340cd8032014a042c00717b22fa45eb8bcb03ce00bc19d809100db3fd4036400f801e01340e38c50809b0134622837b0b5501361bd8cac801f003c0268c51010a03346608cd505c6150c29b82370276091c2c18a2b07c61ab466f40cd809a33040268cd5010a013462885430a6e003c11b80cd06da03a20cac88704ce2262074c2470b0603a409d8a2a81d3091c02480e90277320c1098c3881d314dc29f84c10b2616445198a310652320c6678a25092a0d8c1ae8ce1006a0c6a066c13b01d1021664b804d8a8614dc0078237009a31146248c3f06f230f4611821300e213b42758bbf0b060dec6238c4d078e28a452f859d048209141ef404d801e02141bc85430a6e08dc0268fc50b060dec0668cbb197232fc61783c707c6266a066c37b06de091c7f785930b1e11540cc9089032a029463e8cc719a6033432541998b0628ac6448c81042630da0cac3e3211232046318bc7014a084c04d8a2d0112174c2ea86d90d8e17bc2f380ef0272031a074c5430a6e08dc003858317b22f445f0901d01d102162a18537046e322c6488c731852084c1bc8c290b060dec6478c95078e0f8c52f400f801e0214628413f997e316c2c985830b1e115465e8445173504ee29b853f0982164c2c78ccf19be) (ReplayFast.packedGroup 6 0xcfc7314c5d8a92082a62dcbdf0891315e5e385b29873153461c4c559e7a1682629c6050769313e2078c40989b10a41b14c4b8b6a311e3658c2c988b38146fa81071b15310e2c6860b204918962a682690c49310636c85ac987f116c2384c3d8846047261dc5ad0d9a1fd261cd0311e6530de19484ee986b0e841db4c338ace3dda618c0c3042930be2d78c2b8b761472613c5eb0c591af635e85ae984b16bc2f1846e8dd71bac2784c1f842a307c2b94c239ffa16820b2c25702c9306e2a3820c9833306460d4c218ab6308260ccc191c0e042c6da45b98b721bba60dcc1b1ce5308610a8f7b183f058436a4c1d8b7a0eda3fbc7f70b592ae655c83b48aeb15342ba4c1b9bee04346d44c19820a041c6c64c1782ba062260ac30508da25ba607c03d00f130364c889790562259a0b2c501032e16cc802824a82c7058c0b2854a981719ec3478448980f01840ee8c10980b05540c44c0380c63e5a5ffc1e7026a183a5fec55d0b412fee0ab81a2964713542688b2297f3140c5e24bf78996133c2638b1e97eb134423b8bef9e9615ca5f6c25b050111d622d847497d700fc3494be986760cdc6c74be78a3e16ec3684be598260f9a5f1c3e306592f8609580a501dd2f7e30485b697bb02c40804bdb808641f25ecc03f00452f5e2b6854a97ab123c287851100f906760ee8151035a06725e9c0ab01a92f460e78078979f09a479a8f3f0b452f2e214807302412f263358bc79e7a167a5e2c45908e12f0e1cf83b68cdf0e7c33745858b12161422c8ff8978311245dfc6090de519be81483b70cde1bba5c0c5a70b352dee20f86ce9523095454846af88de0b8630f86ae85af0b5c00d82e08a4316bc2dd852095bf151c2474ab98c0a16da55ac5a50b351b8e27e86e2955719b434d846f0a5e0ed21f6c43507d92aa627d84f2952f0e9c1e04a9184ca093a52fc173041928ce2d785eb09e928b6167848e945710ac1fb462b8cde18aa514c5a9051928962ec865e93b7118c0114887885e0fa23fbc66f076d1fd62aa8f7a8fa30e141a3c505068d1d5e231846100451b7620686dc8dd717642d946e9874e0fd20bfc40302fd1b9e31d8280837b07ac0de46e589f2166a36fc06300ba1b7a371c06300c21b5a370c6cd0d5d1b7e1c283468dbb017c02e825d027a045236dd0410cfa1b663668f7a8daf116c27a46cf8b52166a129c1fb04d2094a0bfc3a107d5002e02286531fe23edc307800b02fd14d624e85e90a691b1e14c82ff0cab0ba432a804e85d7010c1e382eb1eca032a2e5c5e50b951b1621181208d8702ac07c46bf8a260d9235bc0b101f10c6e01c831a8d6304c410980c68d5b05e40ff820a8d5703e407e80b307e91aa618f805a88d311a42a542a7854e0a942a546a785420b62143c2870b351a8e1d083e4828b10b40a2469f83fa082234ec5e51f911a56212859a8d270a8416e468b881e1632344c17f00260ba2342c57f047d1a06103854a8cef121433ac57f09d119c60e8859a8ccb008416d466382b205e2330c3c7019519762e3804e8cb7125414a82e88cb3140c2da465780f210a408d464f8cce0e3a326cf6108e9192e2c686498c1a0a02150c2a1053e152a2d5c0db0b55066e02e819a80db01740364645808a3eaa076c1df01d9190e2159058802304940084641824a41fa003c007203918d60038f56809f0104027404b8082012a239c54f08e511d62a7847481df017c077417d808a05f20cec061033903c602f80f081eb017c07a42e9808e0ba2034c05d00d10b9e02382e681e7017c0794181808a06020bfc04502fd032e02180ca8193010c06440c78086031a196c063065901ae02e806a80df017403743bb8aa20eea1dcc55107710ede2a883b6865f018c19743b58aa20ed223bc54f08ed11be2a7846e88e3153c23846338d9e1a9a318c6cf0ce9188e36786228c3f1b3c34e45b58dbe16d230cc6df0cc1185e36f86168bc31b1c2f046118dae1962306c6430c81182e32186308bf7190c2fd46098d2a1a4a303c6950d01181634a86708c071a5433245f98d2a195a2f7c6950bf117ae35f86b08bd31afc35445e78d7e198a2f1c6bf0d3d176637586aa8baf1bac35145d58c6a19222e9c6b70c05174636c86448b7f1b64302458d8dce16322dbc6e50b1916d636e858c8b671b6c2c645af8dc616322d6c6e10b1914d63628534802b16cc00a4199812601040cc45ab814a010c7eb41838246060a1fbc58307ed0fe62c183f887f7160c1fd43f58b060fd21fec58307f9167609685aa8b1f001c8054577800e2faa20ac00717d10f860038be687bf001c5f24389800e2f8a1a7c00717b90ce60038bda8657001c5ec4321800e2f5213ec00717a1091e0038bce83e3001c5e541c7800e2f4a0e0c00717c106860038bec828718040a14199a01a012a0c1c05f01460414077413f8d7e186209dc5a91e8d042628981d4815316a47a4408f8c6a1972044c0e9001e0a14139404d80ba023c0dc802f00d1004605080d7018d003e00780890022187c00740118022003c0038be717de001c5ea812700c63e9c2c1837906de013405484930312007408040e9800e2f7a008c00f00220226003861f17c10046007861f0021021e0218045184d00467d4800717b22f9c5ea8bd103ce049c1098bef00c60114003836f010e02242ea86c70c12406c0c1814d02a6)))) (q (q (ReplayFast.packedGroup 6 0x13ec2838a0a96bb2ef428084fb1441287e50f84ff0a0227fa50fca1f0a1a2d7265bccb70b4141c621a8cd0a0df2f9c616506d89961472835c18520d312f41bc84b89fd3143c7f4505f9fda099c65b505b89de416629485a09fa73f4c1924bbd977a141c50f4a1d88623e1a4fdc9fb16b6143450e5057881a102c467467d8cfa18c47b95055853a0cca4fdc5050a0e27ea5dac6310cf9284e5da85070a06284a5dacbb50a162872475c40d080223aa5bec42f16f941461339028a09f15b4233854aa09710d42178b8aa08f411c5cf840711ed411e200840d11dd410e2a2853b208541162008866915b22ac20088aca0870614260503f886a2e1a81cd0211ef540de15683c09877153461d5031a062234c20588f6a063104c2068b4ca05f104c434502d88320e9c01f83c0a057099c7aa50279ede30b25f7c4fd17de3202811c50b0b693dd62018f74a03b0acc80ccc8118a7314c3504f75856a3dd280bc2b515550eee1dd86a0a02b10c42cf5011881e16ba4edc49109160b4c4ed500f8ada08d232ac4310ca92ae62a88ab8969f00ec03e49f989fa27e2597cb2f0a1614244fd4b2f942614345a749f98a0213fc4fc48d7a01e2cbc463840b11ad2cbe2068413165d403e207840908222332806c03b00ed2cd646e84131669331e1338280877718141dd4c518862331c6284c5b8862316a324c6490de9402e22d84fd200f3d842384c8988b613f46444845827a04dc42250018abe10d47ff4ff9977e111a7fac36906cd201640288ae96fb10c45be4ff38ab231027f7d0451ef51b5e27e86d69fdb158413385a09f0b18143504a339466149429384f5190a0faa519c5b3146619e47c2406d805a01b22e8c5570ba23e4a7e1c4cb1fbe3f0c3774fe9858e318a673c4d919cd3f9e7d88fe58d76147278ec4351e393f7e2ae859e9fbb15a425b4f1d85ca3c727bac3a102fe3dd41da4b89886a2e227edc0b720591a463488c2c8b8317047bd4fd985ca126a27bc45d09ed3f5e2688bc68cab40a45df86549f9f0acc7b64e2f85ca38ba7e4c2c7091d3f162f586f10b4105d61698175091d3f0e3668c2c9f7f04f45ef4fb988b63eba170c2e108e13ebe2aa8f4c9f5b1b2c2b94805827220127d5c6e115513e7e2a78f9e9f4b134c6414fa3a07616827cfc4fd08b628ca649c09719252f3e2b08bce856f024c15b4bff808a2ffa175c13305d53d5e1bf8f5699af0bfc66b40f5825e03d2641c4fd19052c8e2638b2287db0e8c1f648878802221a36fc5050dbd3e6604d90509aaf00b46ab447589fa11d27cac0ab019d3e4e27d8c7297f313145fc4f8d84ce3dfa628c4091785004602180109893017c0318c4906ea31427c2c52f07d51dc60f4828e8b7b16f479d476f87a60f3c3b882b50edd062e0aa818a9eef140c23745d18dc23dea0c0c5d103013d9e2018f6696a32d447bb85050a062d3a7bbcb51176a14245ad4b5189f613fc27e8b509ecf104420788ca904f213440f82b5104d3c462698f109eb315b41784bb389a6133426b8bb29eaf0bf46b94f4f8ada117c25b4f3392ee132c4b84f2d92de3c4626b89c497ef0ad41598964964b131426984d116492c765908bf7163932360598c8c9e1f105c776c3a707ed3b9e2a582a10d3b119c01145ab852e0cdc19642b78256036c34e85aa806700cc180846d056d3a8601e80749cef14242374e078a123d326f0c4851b7307f41064db5884a0f026d6c40307420ed26d4c59f1e7e3dea6d1c48109d12f7e5ef844a980f40fc3098c0684eb0a1413a43b18762152a6cfc2830896182431f44538a1e3d42228c45308a2166a6bcc1eb04b60a0a6b9cd7306060c1478c4d739e1e0c1c788404b809618026abc10d011a01aa690c4891a3715141e04d039a6634dc17a8d3499eb0bd468d4cd785f6335a676c3830a0a1472615cc2b1859339e22f8488985730ac3684ce5832e3cb266fc26717f918762e08c2c8b7f16fc30e4cdb9ae60cfc6764c35880630d25e3c5550ae62f1c3644cd9890a33da66bc2f71acd335622d84fd08e1171e22f848a897f116423744bb897e14e425d404b8b8e012a669ccd31cee042c6dc4cd3821a04146d64cd18aaa167a667c2cf09d133361328f84999710642cd4cc9999233d4671810719e533266648ce702163482664c10d020a3392663c66d0d1e195620484488ba3004c00286548b8b0adc2e885c4998b341417a8d02998310047ff4cbf85fa0bec6bc4cbd8a22166a65dc0d71a2532e665c80db01ba378265cce0501b2390a346cbc70d1932de13f8cb18c1a1bd2651cca31ee532b606d80dd1bd132ae75083051d5532a669b8ea705fe3aaa652c45f0979328e339868c99430c8c02d4c9f80a600640c34c9d83be191264dc6370501325e20e812099270e3c32e8668991f00d402b41c5838a07ca646c3ef0201322e0af818681eb0f8c07a46e78dce30b2644c5af0bd613ba642c5eb0cfd320e1598c8188b611ba63fc42308a931f62ca828e98f71454071466f881219ba63cc5990235318e22f8c6298ef16bc2f3834a8d5f140c22d86af09dd31d6100820c98e7117427741d78a2601cc0eb4c71857a0b340114bed84ce2fb2637c28b03d2147a636cee71aae0be47764c6b8ad231a62d3858098cf19cc1e44c65882202dc5e14c6389b61222630c48b0a8e082262fcc5f1b460cdc6cf4c5f8676) (q (ReplayFast.packedGroup 6 0x214e590854f213d1f6620f8e130b520f34410845506ee043408381031bfa1f64288851322611f6670985a9083e11541bb83cd079e1b9441084f9021e044415691350fb20b3c427885510a6153c2698f60a26b041c0868dfd1f2a32b46828d0905f6368c6864821821a091c36747d99042019c3ec4cad81b632b4899c2fd1bc944c607c85d5802e17526fecdfb1bfa0bf4679512f83f609326fac5df1f2a37d2372ce13021a16a420f8247021e04443728c3a9bbf068c67d4d119bbe344467e4e159bba036c6794e1380720f3402c4da580c2017c6d24e1190422cf40628a508177028405d4d579c2a0cec70945d5803e0b6a05dc12501ae043401680bb0291173e06b8d8a80670d146ab80330baa173a707ce111c1e387c7108e2308da12544df40138a221222005c00b05d2003400986448b5714742d590c0a25b10445de50078a9e15d42949006998f0974663512b8996189283accd120ea29da637c2610d7631ba145cf8b051641ba894c5a1051709841454f4b826a3d2a5fccbfd1ff62fe2893c2391f05449612c85b49897153412c8413189543ce11c869e83ab116c2f185eb03aa11c27bcc5831ef13f9e7f384ee8c5f00fc87943e78c5e0f9a88ad1150fe9448e2828984a24313ec27f89868b7315842dc8f7e81d70104075466185320b9a051c0a3024603c22e5c1330cc100466ab85cb0021377e06e80db1bbd3bb620c8eeca23f157c2dc9028a23b32c4768511b881616d21d2c0a1074a0f22789c2f91e2540e62049038a233036406b8d3a983b30742b941d5a136059c0c881d4a22f103c7b651158d9619b47b6428b83d20a2a889c2c918c544460b181a8823f107408f46bf80e61afa860c4fd2181426e27e909aa21f16a463f41758a2605d2640c4fd190128b62878a2c8dbf102c36f50cb883a432a67fc51119fd0d861b8800e86bf0d842cc835ea047153c8114bbf888e2efc2d1510d880a16b2885c16708ed44262178f7ea20f00f408c510584ca32da881c46105861222688c0dd01ae3442880c4b10a951f6e13287daa1ff15b425e50e185aa4382852c40b214934be1d383ab020133fe231816d091530fe1cf90b2973f412c61f8b9e972b05945ca4cbb82ee43a265cc1971521177e65c8d2f197633fa05dc5df01753ed61a78fb503e143f61678366a1f70b0c1d483c0a1f324ec207893c823f03dc08f50cb81ee432a87bc197049543d601c80589f6b06947da81b1067143ce14e8022a1e30ccc230829d091d43be00e8f42a1db0dcc1fd50eb8a9a312a768c25504ca0a02767c257204935166a28ecf05f23b42874d0e30415434e2b690df0a95290e8698a42a1bb09945115065a1ba419448f50e7846a3c96057854a9e373c6c65f8f249a9b0bec1838d4ca1cb306c24550e383fe080401150e18586435a86fc203040a008a86ec26704d224da7a0c5551e8136a62aa8da8a1b714ac1da4a43952609a452150d984ca09542d1903b049d435e63a820d03fe008a86ac20f041a07f411f506182e6076a626c073189920b61329060905720ac41c843510592a16218842f133528e654282691471434e1338265146943462118ab4a15f15548574231840a08c235fc4290d7d3cce7998974a19f09945fe452187061482800c405200143361c18346a1970ebc1fb45218a0a1482864c40f1ea9313e2a68c4e9cc7108c3674e5f8742100c8444d179cc6345c17e8e5e976b159c1d18329080a10d485b8bb507c9431e0c890c5864e13d2861c29b05e1430622d84ee977713245dd50bf89aa13444ba50b7886a42da3b8cf8b20de09843b850bd8ada12e285dcb6b080a2cca85cc3a1073e2bb285bc3a31ee13f9634d8fe4a163158413390b0a11342242d950b5818a42ce2af86270b3d42c60f58cb6a15f157c2b08a68a15b08f41464be58abe10d41d18be50b3d42ae1338ffd17f942a61d083a316cd429e26281b2a14b15347f9469d88ca1a72851c2bf0781428601f82db208300840bc501d8abe03147c686278c4e0f22805d073208117062aa85c09e9707847ce4c678812263262acc670d9111d627e8c5487d311d419486990cf20fa2795c03f0cc530fe2188b8485c313440d9c50b0a9e06cc2da85b320161aec2ec851f035a426a0d9c2e10d761a6c7d88c3f0366426a603c1dd180d31562b98f4b187d302e11f820a8d73315435c46a189fa134c80e45f98bf21a825e0cbc10b452f7e2008c0b1e5528561c28bde9427059c10442e188b6147c0d781b705c2426a346ca1309f6140427e8a148893157c3468448a13f157c62b509d8abe1584530482b885e10c44154fc59f8a426e22d84f09ec33d846405099818a3932642cc8509dd2cbe15082da93f327e4597467d874610b433e9040a12f153c8055095856a36b47c28476a0330ad480c4f419e823dea849c6050da61fd236dc5590db5328e6518446a1232ed47954f89864e3e22847c0d7089142360f589568d7b07ac35e508b84763e0a844c67907cd421e0bb820c9ee70e8c2168f72a10b0abc55c508398e2122258ac55d162942060f5851ea0ff0b3424645d78bae1ae283ec91103d6256283dc155097941d62b0859ea0e7038408d4ff588be12327b7cf6f1ef50b6600c802105b12f5e22f8bd6988311742784bbd8a9a31024fecff506c927ee4fd84ff0a0213ec4fe4a0b94162e942808a0c9417) (ReplayFast.packedGroup 6 0x2fd20e2cfbb08dd068e1ab8c00833713f47b041998ada08da0c9c56104d20964611418d8b423fec66a418383d207520b4c23521ce033a0afcaab1f59052e2a584c102be052a0b1c0190cc9052e1128186829314440b985c6828f14442454127899a3f62088c2df079a0b6a020c0410086011c68c4095812a07740a88029035a07b42df8168821f160c665410d885e334207dc55f0c4e168a060c39f0abe40a42188626806b00d403c406b807601e2034c0c100d201aa079c50f092103be21383c08183043403540bf951a09a4520408b80560a5c19f85c50116013a05dc4fb017617ac277905b0a4a3ff205dc6f10b5e148c2d040a7856239da051c551082216d2046c08d021604146db408d9b56043473a406f9b22382c0838dfa80d736cc0828da680d3042c738404b809627144e884c51395012e02589c3099626fa025c4c709a22722017c18d031208840af402d880a0fa2012c025011a384c025802d076610fc13c80bb005e0174034837700d63e5406980cf013e01bc09181470c02178405f406f9a523494023821b043e349c691812703ce3f02035c37b1a3d01a6012808d1c260ecc21f8279017600bc2d4841f08aa01a41b78d1e80d316a420f845506d60ef4012808d1c26012c016843f04f200bc02e836900d6048c0a385ff0bfa3f542e680a3030601a405380471f2e01bc6a783e31aa5029e6b783e31ad501be0d58635032601bc69f83e31a7901be0d1801d02c6088c068406b811a384c7ca8025005e00b40258279087e0ecc6958d250252051c30085e1017e027c11c80d0805f0ecc21f8279011a0094016804b01ba052c30085e1018100960468e13009616a413c841f087e029c22a83cd06ee03cc017802501de051c2ff85cd00d616a422a8377004a03bc0468279087e051c2ff85cd00de01a2077c123024a37f47ca91331bd101be0d58025008216a422a8377011a017413c843f028e17fc2fe8fd51f2e01bc6568f95019e37f400e809f01de068c0c983731aad01be13c8198809b38d417e8e2c805f107c709804b014e16a41e680f308aa10fc017804d19e100be68483771a0a0bec6868047011a017413c8f95019e37f400e8017003e027c09181470bfe17f47ea85cd1f2e03bc07d806f00d20cd40178cd905b503ee0d581931bbd013620f8e130096029c2d483cd079e03cc22a83771a0a342417d8d0d00ca1b1421f804d01f6333c3d140fb80ca1b1468483830f5d013613c808d024a051c2ff85cd018634241bb8d0505f634342ef8675048e1204242828719ee013467e40f380ca1b1442f40a7889a029c091812902923e546ff40a7811a384c02580650d8a029c079802504f210fc0a3865d0c0103ce2268d0b079a0dac45c8d05078e33c47ca8cf31e1e0da411688ba814f0194362841f014e0ef4226810e814f0dac0468e1300ca1b140258279083e10fc07d8123028e17fc7ea85cd014e3414012806b00d214342268f0f1c560f3c1b4819b1c51029e13c808d009610fc20f8e1301f6048c0a385ff0b9a418c7ea811104c207142268bcd1a160da4683829907c60cbc07880f3065a000c053834102ca01a20e2c11104f20234025843f083e384c07d8123028e17fc2e68fd50c023f84179824700ca1b14012806b00d2113478783cf06d209ac1448227038a033c04f80f0851314340918deb0336379a135c50d05fe048c5f080a5056e036c12b80f10c82159c3d884050ae904460238279011a012c21f841f1c2603ec09181470bfe3f542fe82f306d60174226811106d219dc0e280f304d63e5a0e2c1c505fe342c116c3e31a0d071671b83e31c650446025843f1c2616a420f83cf008e09e40468123028e17f4123805d1f2e044468081e703ca33e46878cfb02ba129c0c4411184f2023409181470bfe17340128069035604420cdc3e3068223bc0798257187504460888b17051d04460f9828881f70bcc1b5824700ca1b14046805d0b5209e421f8cf31bf6010417f8e01089a37fc09481470bfa3e5c07d82271bee071414640fb9c2a37741e387a6809703ec372882105e60dac709819b0206041c4f7810d04f2107c21f83bd089a04446fd8dff05fe04a4700822700963772113c0d3019e086c1158227045a005c00f90e7072a11ec16d4149825204946f541118206043e07e836907e9012e012808d01b6012c0a440fb8dca0dac0468e130336040c08389ef021a043c0888279087e34146798f9519e204941e7844d1a160f1c3558df5029218042fe8fe10d0e032421c809f07ba03ea355c36b1a0a011c02e8279050a114467e84f906aa1aac7cd806718762cf2355c1dd03be33ec7d38cf8833716a41468e1302062084372841f16160f3c1b5819b06d21aaa58dc5a9051d19de6808e2105fe388a0cdc103020e27bc179810d00ca09e46ff8cf3183237ec094804105fe38040e28b171be6066c33b8dee962f368c14341c583c207946f98df1038a0a1a585c36d0dc927d60938e3e93df3f1c0e3485585320ba2410c10d1c2616a420f82471042166a429c5070a0627ba410c3cd104213e40878111187520861e786e506aa043c0888b0b00ce27d458b841f077a11342888b210a9e2ca442a8435163632243ecc32707e91b9608781111c2616a420f845508560f341e786e5104213e43ec8b1710aa27d40338b0b059e214a42ac4f90a22))) (q (q (ReplayFast.packedGroup 6 0xc9c35f413384d207ec0628c208253065c0fd826904ae092a07acecf04d2038451585c081e314f429d80ef041a0ab488540eb8ada24aa072c657023103361cf82b5081e0ed2065c2c507b5025e0b8820c8127154472f40818a26313202ac35320a90146355826704d21fb2027c04f1d7e06d4759404f837206c475840298b2e0482002cb1d16462c94595400381ea366c11782e30052000c0024043840e22b2001c0030fb63652001c02900aa338c0218d99060e013c58a8d911b3604a41bd8375031e365c6c9821101e221ec1e380cb0cc2000c82485c91461013e02a8ce31b320c1c014851b009e36441778974809f124c02a8ce3060e00a428d8d9b06f60dd46cb8d9301ca3fc43348f991b01010e1218b151b2200a409481888053362458a8d91005207d4027805519c6010c6c28d810126366c1bd837500a2365c6c98ff100c62ffc4108d8c80a30154671836f06ea09bc6ca404383e616640218d9904861aba014c04f1b2201546718bf30fb636546cd81f303ea0dd46c980e52092172451880291b0607341438d8a809f124c28a8d9a80870154671804300a2124c0408d85180a172c6c18029162a364417f8d9b009e0dd41bd85c31b26365c7e586611b160f1c33388ea8103014424a80f480a3366c02a8ce306de365432d830706f20dd46c88d9301ca194c8248fb70b92020436380291b0630140288d8481030dbc6ca805519c60dd46c983791b22039482485c90ca63edc1bd8d97060e196c0288d850962025c02a8ce300862fcc001802b0052363c6c18f8f02aa22b41088229162d014602a8ce30086060402882110fba360202ac0550926020202acb151b2232846cc80551b0a1254040cb151b22366c6508d991b020dbc1ba8d951b26196c17d837b0532365c17484451fe219a41c7808117d101560668188808f077c17d8495072219a47f890130d1100166c88d85000a360c0758d9a800b077c023865b0086366c1ba837b1b26365c031829900aa1b940058c111f2e183c24a8fb70b863fc46cc82e711d6084400287ae81d7077c1ba8d9306f6365c02a80630cb6053c67180290dca03aa094cd9b06ea364c1bd8d9700aa0a64031814d008e196c0218bf102f605540ae8d831b0e07740d686e503de30443078c070a36184c7f8819d05ce0ba427688eb078a0f0c1e385351afa091450a40f1826604d451640998252300a021c04313b6365a021c0431b0a007404c80f120a60922078cb151b22027c0788d7d013204cc1e3819f0456402204cc04303c63612021cd9b045636040218d89096a03c46be8133162a36441e3819f013e2f6c80485cf0422084c13a8d8c808703c46be8133162a3644021819f002e02641758ce30456176c824831900b108ae00e822a85d7026400e82eb0457018411542eb81e235f40cf8133162a36441e3809f151a2f6a137c0e51b25092658a8d9101e235f404f865b1b2a0db41b48d9705d6364a121c4a71b3505f605880b303c90016027800502f9078e00e907681e303c407acb151b2103c63ed8d9503c636142e58feb1b0e054c02280ab1afe017c0cf809f17e2366c1bd83751b2e364c09783e300aa0a64137860f0bb619142f88ff1011e125c24c80f501e21984197832d048609241e184eb19851f6e1b78d9a8b97366c25ac65b045f0dbc6ca422b8352361a0f1c7db03c5079625784b50a95078e00e8186833f067c6cd40cb8456032a0cfc1e3013e00741b7837906f60dd46ca8d911b2e364c0cf818f042201540f28d7d078e172c115cf650cc1079600e81e3033e063c5f980af045e08ac6c691111555015617e805519c5067e24983751b260dec6cb83791b22078c04f801d0352361c0f28d8d04ee067c1088b1785d635f2256c4ad2201078e6c281e31fd6361a58ac3791b352c2e1019043209d2aae0f28d8683df01840d681ee8cb7026c6c0431985e60c8c18c8d990cb6363a546c0db1b01290620f83c083030bfc24a818094630bf404b4a2d9afa28561158d8c815b02b479249db86f6366a3eec0db0fb923ae1e387dc915b0a845ec487b9b16199e10f8d7c80ab0bd46c7803900a9053e0a781df008e02741bd83751b2e364c0318d810252111464e8f97092a199c6cc887b05ea0c6c6c7487b871e0c6c5f44821850a362a3eec0d51af9025e04b804e8723027428d83908fb7087c6c547af9ed2338a04cc0991b011b960948d8080d301a462240bf817e099c1328a308ba72fa47134145828a38c419f8d94828b0d1419b8d92819304ac7b185f10ba603240a280f08d5f305c60281d886cf09741b346ab8fb61f72332c6770cc91a1e204840d10c519de33b81410272217233bc959026e21a2332c7c50f7204f43cb465d84ce4372320c25d04aa226a31ad03d1271189e2af8b148c03096c12e887a8bff0bf417a8d688bfb35d417f8f168b9b156462745c5881628521d0c3a1016e0eda2dfc58d0b47183476843e5865213fc64283e4898f154462b44818b06105c2cd447b8a9e3222231c5131ea110e674680db1c9d0fa606c8e18872b130c17f8d7280df334c0374367881a3efa1a0c50f13b50b7e2878488856f10941678d1b14590a5e27f84130b690a261b38363055a0c9c357426b915a10342038af2846b118c0b68a2c845b23ac47984071735089e27d8bbc8443097c20685b483db0ad464041d58a06) (ReplayFast.packedGroup 6 0x17544564169894e127c0b44345986e2c24583433b8676336c19b834519d5098e131814119361aaa630cbd30235317e7d886a4885b097409b8282874b10b41d249e38ab21b62300c6011152097c4f14c5d856a22d2629c25504b222a2584c50909fa2c22295c411081e22d2294c40f056a057c294852b18a639da62ac65b1f5918ae28584fd13e106e620181b88743039c1d0862b225d3136289807303b1060e2dd85030306147a623c65b188d31161bf842b221d30de2828509163d30860f58906983b0aa44ba4c179f02112a608c50f1eb930360c290bc815b02b4067433b867633a2601c2590369049e22e812697a32f440904689873e1a225ffc1730a2231825fec50f02752fde284910c97eb16a41484bf389fe30da5f8cbdb04192fa6106854901dd2f9e12c80a297c30e7c3504bdf856611647e78f851eed2a5e20c8a9697b715241e046c189f61b025ecc54904192f3628890d082bf14240af4bbb98ba03ba5d9c4fb0a392ec6203912497370e9c5bfc2c51b69221612b8259110917fe2ff8d771e263c6225ec5470a7a150c2a48c8b09792dd601f86ac8bff3d5c2ff8d709697143c16784251a412cd616382de965702cc08d434386861472594cb29217e3cb44e14b2993a23c444bb444580ba018c6d74099888a026258ace931b9e041c73e4af991de10d44714af186523dd2574caf1086a2be24fac54f0aa22dd2464c06100ba018c6e048c783d6215a43dc42b1b5120562b883d68d633cc41e043af87462ba21d6c5830a960ebc1d6802282fb0bb40be8022878b317c1e28da1068a39a2333c8c711a623247b3887a8bcb099c12e864a89e3274448d81eb12c5063e0c7800e826315cc3658fb10cce06b4278412d881640ba092cbab08622e32091c123025604940988e7282471794091812d1c8917964fa8e3c87d30fa46a444ef962a23442068b4a81370ebc05a409981360264327434386860cdc27745dd9e6a3cfc7f641b18826103c45b40d588262052061cb350822103c46940b99d8a375c0d88ed481430cbc1054027841608047c180d51c36394c74880d7004e082c35b8e7b020a1e5a013c20b04022ca47d9820f1d223e0c0818e1b1aa2009c06e836d1db602840618e528143028405c85dd0bca1ac47c78eba96530464090841d02012c967c1827086db3e0c13b40c39f06030c1b64b2380c201746df46498c922ff2590c53d0a8e12e258ecb1d16a6143450b4b1d8a1614244ff44c98a122422053c4c908b2029a58cc54f0a06449258bc191049d066e2a7819a849b18a433d824d0a663d12444c4db0b8d1b9e13286e686cf0e1c1b343e787ce44ba0cac19504ca09a44444b158816104c47a4b1182823b42587c13d1da12c0670691191c8d08162a3820521052bfe57f84fd16012aae555884d09fa214256fce191d1a035c7274aab8a0613ec42545c184ca17021fdc0f907f502c605880fe951b09a48144a3b84d23dfa518c5072101196e284865a8743100c1d045f9828217e2143c4cd050d28b62af90148bff0bec2ff4a2b89f613c250ac4252145276e7e88fb48dd3106437448eb80ba369244cc5370a7e14541bc84bc90f715447f94879840a439a43bc4fd1f89208627e90188fef13ec82d47ed8abe42da3eec50921291f4620587d08fb70a6c15283c08f5f2c442188b1886a700f414e835305b51b9629c85470a7e0cb2348c4210a1e0e64163835c82bf102c15a815e8c771a447c345f99da218ec3fa43098bf20c22357c2630d55183e218860e8bc3031435743a5a0423cea06fc0b701bd050e1cf855908123dec81c86cb0d921b4c33686730c122f0c7b683c9074a111c018812501ae02e404d85e10285137626e8c6a8d8f3aac2bf8e908d5f09a40fd911e8c1f04f430742498a0a0922355c1fb18651a262a887f68d0331542b94669880e039c844466797ce15ca330c1371da1196e2079016836b15440da4657816e3072329c25f0a0e16b2322c25d0b5916f620880b70b7a2f0a309c1371e7618ec768460f9f1a32c466345f18b060e9c81686628b9f13ec8374439887235222e5c54f0aa22c3a2e4c17321a9170e2818fe51901168e35c851c8b2f09c4763453584761a7a298c1fb20cd13b61328c3b0fea170436a84430b4513ae29890c4896b099481444b1884e048224cc40f1ffd125e2d390ac81e70b1c0794495892a21e412a8876892b096c12b889887c7097c12c89e08677359c19d8d64878b317c73043c387860f144c04341803a008416c834105b90f1660683c3055e25ba1e1cbf7181906060cb8180872313c4613824a871f1d5c0b9817a86db082c729832f84020342196c2a705e10c660b982eb8b32438456f820c85d31a042c042e7875e0eb47a942d1905a28ea154c2a9098a13344b742a992e2134c4df42878992270a002c00517660a1c26a84cf17610a1e5d98bb708d62ecc5dd4275803a005c0bc4037806e0162137c259177909261c2851c848b0aa41994243935e116c4d5422f98361232115c2b51ced08a62a4908684270b446da41ef88be136c83f41e38a5610443fb41dd8a0a42120dac411036906e620888ba836b02dc3fb419f885a2f7a027c04f1b9636ec0d68dc6833b2dfc2188b98831f0dec0714189874e15541e082ad17dd060627d8c4082f71444247415d886a36a2075c94301d609a47a0414f855a)) (q (ReplayFast.packedGroup 6 0x448a67dc259188533c60ae8932889704e42254b7199e2236c2068b7099e3102420888f494cf15642ad8a6697ff2ccc20988da9643152429e8c8b16412c5609b85e48f5b20ac58a8eef0f461ea419487ac96fb2df46824b89847e2ffa54ccaa1081e2a623abc5570ead06760ce842f1711294e1b88fd28d6f1adc1054a499776082c522c2cb0576438a3f0c7e11492103c52947e188161024522479b8fc210443cd412d825a25fc206886099a707fc1064a63a0f63cda447d05711e522364468a450826223a446c411081e2232343cd570822354a295ccd30d0e263a267c52b099d1d5e2ac855b14c514ae0ae8571098634f42958149163d14ae69e8cfb02ba15c458f87570a56109c6b190fb1a0d27b60b78f3093d70b5416180228eaf14ac67d84c31a7a05742b88b1f0eae27c44f6858b19e20f6c2ad8f7b0b521b1436580650c2e35344f58d6302ce359c0df4d63898643847fa4d4d821e2a5c6a4c48721c127b669e89f119e2156c5de890704ae24e2295c4c319f634f40ae8571163e1d5c2958d3d1a9227b42ad89f117793526483825f10bd27b669e8cf093d727ac20289ec9a7f144c34a4d3d82ba135c695c9331a47252c3e681331349335e2098c3a8eaf117c3ab4395872a335c6b183011ad934866a68d5105fe3ba2685c5550b41341e11f8cba99f715c41ec4b278a1e3de24f9c87104be24624f8c9f1164e14044f94cf182ba24824f8c4fb0a0e27c2675c411081e2342669c411081221a2665c25f04ba2412639c257032e2ae429786ea977326e44a4886f049a26ba42bc25904ae215a5abc6b116ab107c1ed4ae388fe341a50dc2c105bd286624684cb1a3d25ae01d81208fb3117c834448d891a286a0bec17d099644844e6417d82fa2ee427f8b568eaf0b3c16f46d995c614344f345198a221b3a246c4fb0a0e28620bec4fb0a0a2d520aec48d02ba05f41e684ce82fb334c246815d083e05f42c881fd17ae0ea41d58f531a4505f6669845f0ada130c88991031a161224675906921be0b3c0c28cfb19e234820aec17d0aaa334c0ae85110a1e13e42a6899312d6132c48a8983081e1b642d68257128d05760be848d19a635244c98ccb0aaa0b9c28c84cb135a05744d04519934a05744d842e79a7a05dc267816f0eae05cc2c1841705ce1b3c69f8f7b0d963ec43ec84cb0a3221b46d4842b21951f664e48d1f1b5231cc21587d89997334c26190e48b8f21c4265886c82fb171c0fe8cd3091a15c42c8859907b2130c6b28185041a121c6b891270292143c0bb817d0236125427c8d2b0aaa2ef466590f89ae3117c1cb8cf292d7153448c8997134a261c20789e30b5a095c4a545c799a6117c2b681fd0986171c0b78177075a25ac4c5815d131925ae669896b0986171c0bb816f1fd215b40fe845f075a122415690931ad736b44cd911712f935a62078b4492d715b466984c30b8e05bc0fe845f02ee0eb424482ad1ad6135c4b3896b1ad225a26b5c9b1132e26946b4c4032229359e6b384d7120e25cc0cb89389acf3f8c48c49939326132c4cb4d658ada0bbc6524d5792f2104c4314d53881e2182695c95112a617344aa4b4b8a224182246c48d099e334c26188150592353c0b9816f02ee3cc47c1823916961ac407783ff1a5534fe69f89609a9f130c1174d498f92132c3e64d3f8996257269ec9cd0996271a695c9fb092a30ea694cd250996349e4db8409132534964dd8409132d347e797891894372ee42808a1a899f133c2b88f32899f135c26789c8891b334c261845f1a4a2054164848d203e334c68f8d25102a130c16482ef064933ce679848c99e30ccc6784d258ae20f6a691c45f0ada130c2458ff50b220b54161906b19ed348622f82d519ed276e4ed800e9a3f130c669836b1a370dbc7a74d0f927a095c4854d0b85aa130c6904cf999f2003a3abc4c318e21d5c2444d019a02102420589789a0334044c74d07877a152a675c03721ea12424ecc5092235125624a8ceb04b2097c4ec487b90f6443a682d03f172d3406204840f12fd33f620288d499f7160c1d3854a99f302244ed4cf79e62434a679d01f064933c6007821901d133ae12e849499a7449c6694ce989fa2732669ccd309a225844d2855512963cec3648f3d19c709942d04cdb886a33320a1c431028533664a58b131231146609b825d082214620dac39f036914667f78519177916f62de8cd899a7449c669895a99b30f344c84cd3999625121fac43b07ea0da48874ccf830a43fa04dc0f701352f265e48bc2999709947a045178a2e14646cf4cc3886236a21d2c13d07492c0e12e80a28a57217c2098964836314ac0d88b02849b09641349109085e039c12686ec998305c40114cb18b06105c3674cad84be408a589c25720451ebe3d7842f086a2c4a619c073085204722dcc0c503f609a42dc8c3298a709a479e900518a63dfa64dc0c5223d16e631085b90c52314e2158c53225d32262178cc0990b031421a85b8963f2c7c4bb4c5381c23bb2621c0e7080e310a61bc19721352c7e59489210c4a24e2586c5a90ee106e60dc8b0d116d214e1388b2909d208fc76f462b8c56214c58f4b0d8822101c5864c258cba28dc32e826915052c262a78c24960b10342ba48bd917a104c2068b04917b22f420588b4960f0f045f883ab075205c40b580228c8319046298a82893f) (ReplayFast.packedGroup 6 0x15cc3658d5717ce156c2b986cb0d9a153442e89051996194c14b8407059e2a5c4ab48af92c200ac6ab80eb0ab615cc36a860d10e2246409b8bec805717743dc85dd01d6341c6918d531aae25844f3843f0ae208fc457801f0ab615cc36885bb0d963ec42b8823f01a2255406283d91cae0bcc18b84db063a0c8c728895d1ca6344c22e802b0686324a6abc5710b92341a6a9cd231029353601b90d49a47341c2b8823f1a1f2eec16188ae9a0f341c2ee895a9a0f03ac2ad85730d961a6c66a81671a0b15c486a4be790ba24dc5f38952852f217414b895099fb1efc678cc550f792dd61078b75177532ee27d85cf1f1633447a5851c987302dc47e48f9987223e2563cac718aa2a6a4f3c50109f6279a631c38717652bee0b382ad0d7d1e8e20887a2908b1404110480599fa232a1c7cc75071e05ec2a380968fa71f4c422880515f5084e2a4821284c709541314c4fa1c227b2606c46718192a3e2c981209437118450d444580be11124fac54d13e928561d48a148b57140c2d541e38a46078a064c0a5019122c627d8fe6868300641a043e5880a0f92410c40f1041049e2b18126915f32ec10746bf989a431c35f47d3915e1eac0a088f08f3f1e7c12f87d29147228c54782591161228e12e8255114530e607588cf18aa23625b7cf031abe0be477e42ab8a8e14f42a482ab06ea1302597cc2d03061b42595c097165d0b7e16f8a5a94eb28445d78a7502522b0a522cbe9148a0832573cb6f081a2362545c167206e11da533c401081a239a501c549142a084a4f1c893080e29aa4efc8af080e2bd2493ca55081229c2109c21321c5223e0f5903c8b8b09a435544cf8d761bb4894851e875f0ebc5734125a0ae223c2098b4881d717140758511098605cc245854714bd03ae09280eb1f22095c4a580eb024a3e4412b84cb128d03ae26785c50986277c6b6815d099e17140f78d5701d6171e0b7820c81d7049426785c513be0574441891d1e6a1b2479e81ef1aae117c2e383ad01d6249c12b81331219249e516893e923b1ecc12b87b69107247412b89008b8f133c09285c5124e343c0ae81ef1aae117c26189e318c6220c01185c71a9a03ac36486731406095c3d98901121a3dcc4874a038f6e24744a08f73127d220e22f8d631105278e7f482ad1ad618143698d4c93bf215c092499390c6097c485485790ae216c12f8902924f07bc16491131a9e22862cc816f0d61220e17689930555171e2cc85911656152a2e2c5c519e217142e3487b90f6228412f89de90f7095c12c888282fb05f4450825d151517162e28d228fc304cc4a545c589a21f1c4cf813312890b9e1cf85310d9505f612a8259115d04960ae817d024a132c497815d099e04940be887b09960b9c2e283cd1fd22494491840f1aa517160ae817d024a132c497815d0b8a05f443d84cf1fd21f8409284cb05ce15342d689e3124d264e22f836919e5171643d84cf0592049426582e702fa05742a689ed1256216449787b502723fa42e2892290f705f409285c789a20574496417d932621ec0be812509a2133c2e389b50802102c4d58b9b1301264e26783cd10f721ec0be812509a2171c4c884d1081226d243dc17d024a21ec2e34983904610443d5487b89a2133c4c88411081e21ac4c083990bba21ec4ad45c782fa156c09284d1044e27020bec983099e171c1648fe9024a132c173817d13da04b40ae8d529307133c2e38fe902fa3404267812509960b9c61c45c7824a132c26782e702fa26dc2ad8d07177a0b2420689ed0b8d0b9e27d89c71fd234120bec17d099e0f342ad8125099e30e41738fe91326262c4c187be9327103c3de897b130704cc87c42e78996133c26189930f92100c20789ad130603cc28782e68797100c6b442df96ee280c0948aa4824b05745338c4f024a0b7c21384cf07962d443468ce9858a2c1a1e5c4cf05be0f2c4d289bb177a42942008987058a2a5c4d84c4f824a0b7c2678c0b859227b65f480ef02ee27b21e5cce905bd0f263ca86e30f250b7e09282df132e33c42ad83c9137610241e58bbd17961a321e4c3c913490f2e678855b16a2313c4c343c98f9a33c426781251e6a1b24339855b0ae2012c0ae84c3073e03141e483cb08560b8c25e8d710732443c6054d7196a217344c34d2992d6072c03c42df8aaa133c16f8fe902fa2ef44c3840f132d0b7e4c98cf10ab605f416f8d079a522ef216fccf10ab6133c0ae84c30ae205f45de840f130e0b1c16f80f30a1e14fc230813b1a0d35b60f781491fd2359e03c86c49ac700841528f3694330b1c16f84210a1e14fc2cd4125824a286426782c91a9e05bc0bb8f311ac60574533817d1779358e1ff83c0943304940be84cf0aaa28642e38fe917fe2ef250cc555024a05f450c912d13252866092817d099e3fa45ff8c3a82fb133c2618d6302fa28640b980f29ac73fa40a489fa824b1f344388d63024a33a61e684ce824b33c42ad89bb081a3cd45de86d319d218240928f868cd30e8c21a86689acb13e434a8b509ac71554438899708222ef467489c29aaf130c69e4d538a9a16b43668f3b177a156c4934d4d9e763cd449341ef82ee07ba69ec4bd05da438a3d1c40f0f45199e7b386670826101c5964cfd88022332675cceb11b2103c4674ceb8822104c59846678b163d9c67e866697ff33ac5ff4d0589f6))))) (q (q (q (ReplayFast.packedGroup 6 0x8e4425823d07b6107c44d83c1089a14542ff402584f200946b542ab816208f442584e90b460f6a058c7a70161043e087884707062062058c0b115720aaa0a5cd1702960d923d6c837086a210a1b2ccf51a3102c6058820e8557358c1ed40b190960aac058817309c60f3c00281a116f607345fa42ab82e602c427183bb07b502c6058884b02e243a414e816b02e23cc41b89127152e082c6da818705560cca087c381070e207a058c0b117ea02c414883da816305cc42581cd016231ac59481a116f60f6a058c1cd02e6212c27480b1077e082c2a18b80816340d442581cd02e613a42d383cf06ca043c893820b0162028421e835f0bbe1eb21b2c39b084a084c1b249db90be02dc4b349d38a0e09ba148c23d0b4e0a42173c2e7122e117448a42e7923624344818901121615343ab82e70ae5260e5dc893091bf1d5c2ba484b9ac60f6241fc833086a20fa3eec825109620fc3ee881c911b410416e46e990ae15d22ffcd7b1e2a0be478f4395854e008a15fcd4105ea350a0d1c3950bfd052e18182f91cc901a601f820e804b01a46b183db083e052c01282bf03462fc420f888d0472226c1e083ab01a2133c226c5450a76298a0d1c2bf03461134870823918ea03441b58b29099e12f410644cf8f9e269c49a88df018a399a226c369083e1f8c226848702e607cc4ed86ce889b0da420f87e3047216a459481a10b360d54069844d0dd21f3c4d38935099e031473548df934e0b944e542bf847213a423c85a3071e2d744e881f309860dfc2d4828f04c20afa2d1c41f09060f042a086ce804b01a46b183db083e052c3f182390b46009444685ff17e2226e1e087db0a76151417888919f1e41a2446cb291a9e05bc0bb86b0804b107c3f18239004a150429b853f0a863f1c0d0841516520bec10682c307be3d4c178906920ba02d2012c41f0b520094405c37708a900962d4841f0b36352420f87e304722ca4405820d097a280c60080250a2a3c7c408c2fd1e4d202e20f85a90b36202c40881cd08aa0a3c1bd8cb50975204601f841f0b52021425d837b08a9202e10385a90472202c7a4856f1655202e11c803f077a05e42b78158804b34ec0128cee8fc700dc3d5d0f517e1168e27483db083e11e42d185410781168e20f85a90b36120c5f8447985860b5424290d682970f6c2d1836b0f4e052c1b78c6c82971e9c074814b0b52107c2cd81a308f22ca46e880251d2911e624382c305aa438c104414b8b52107c2cd84e709d2120c23c8209051a152429e836f06d6052a2d1c7a701d21eac2d187e30fe735443f983070602352a3f9cd5506063b923f1d0c306f2082c7c18b208f570f6c2d4841f0f4e03a42cd84e90906083a3cdcb8f086a2e822d1cd210f350afe85785a284270afc10947a7806e083a3ced12704ed1e6e6aa8ef305fa3baa350c547041501a61ea806907b114c649a80c5134d133e4c4832913650ace26689ca80d308f41dd82b312d216a411e912700d20acc62f84d912ce0e7c26185cb0d4213ec267888b1806288a267c5a9047a449c03482b318be13644b384c30b961a8427d8567099e1e7429846a189f6202c408855f11350ace11e82b30777348c63442b3847a449c03485a913a6317c26c82b30aa2130c27d80a10d420eec267869b1f4a2ab46658a610326237a1ddc561213a0eec44846a19ae203a427d85a9073e2ae47a48a57018a22343508a2f1806224a159c4c30b5213ec15987a70fc61fcc2b082590146133a159c39f05661f9c3cd86a085670e7c2a884fb0ace0acc4c187ab03261fe262fc5a9047a355c27149d3847a449c05085a913a613646b880e90f7e317c7a48ab898bf295c49280c513152ae62d48d5293a7138c6b68ab90f7e262c06289d28f3b19b463243bb882202dc1dd42b38aa213ec22d82b30d42071420881fb0f39295e16b83c31ca1274e52b8a2713a6049c62f818087770acc1dd8c8280d321c411e80689ae33da41074d6d8a2a3962509c19714092286208840311dd226e1cf8a13099d14c644588b9116e226c2e588bf0ac20e7c22d8531099d01a62d3806905211ade16484db03de444c4508ff4874309641d04069841e1adc81a80689ad7257c4e78d63a24e358a6a8cef31aa20c147714d6990de09644a44d63847a169c13b828c9aaf354c55cc173041d11be2a885af0bc60acc237852f1571354e0f982909a4714f41054d1396d6101c46d4d078b06107465e43cb879642ea11ac235056d27f620584050826239211ac2cf084a143c4fe803b0d6208d403a486390ce100c4314ccb96c2104446f48cd880e10144664c9390d2101c4d44ae7a2223132065c0cb152d078e0f1857491e72b9c204841111e52f9e2088be695f7116c5f78afb19a9199e28090ea85a7161c33342c18a8e08040ff848f05820b4c0114beda1f62fc416a90d691e32e5c20388f097cf100c4554a1388b61a6c8338cd503f2284a1d7d0b9075d2dd60b590d693cf43ec7a94319863205cc1c78a5f21f60b5487142138426082a457c2cf13d91e6612e825b0f3117760b982c9071d00ae01589310bba22ba48fc9c10a062732457c02b12bd17266878b748057172401580eb115e00ac48f48af926624040f585ce8b9315c42e480eb005615c449684fd08b63ebc14bc16721a900ae01585dd0f7100ae2ee88af09f600ac68380eb0ab6) (q (ReplayFast.packedGroup 6 0x1b442dd8d010d8203ac46f825705cd01e6213812100f2303c01d8be8942f09d463a4a13879a0092426cc4f084e2132508cc4f1a1e27b41038ae282bf24f44a1815f127518ee56188a50c761ff2507c55b03f6307a225c385089528061c38c1693d727ac477840511a527ae2098407168d271e26d814891eb2b0c12c88f492ff07bc26d8d3c91e3245c4dc822110dd237648189431292211442d48c594d2225c63287ea917f116c22e89be916f03ac5638aa28d83252c4a182491275159e2b389cf139624d44a689a71332274422e81fb073e154436048b38a122cca32dc7f90cb61fc2457c09721d10e964428a3f14e2224c53583a514c1159e2b38a690ac629f22b3c5650ace2e42450c41f21f519f633e8ba11596039c47d486390c6101c208898c910b299c478484d82de05dc35882c907b520de269846e8fc72134459825915250f163f18836857f141c1e242919a8a0a4415f4843970a0314421487d91f610345d6462799ba189c62b464d8a9e1932013c383004d213612e8255114d19f65d68ba1171e213c33e8a7a897f34447018d2d01b23902087c10f097d0ec615083b09097057487545d197663e242e8449d88b21272424cd130822100c476481f903e10442038a00906f2eac2838a0e905b29542078a4a903f21f4201887e86db102455f435b86b60db235ec5b911c514c629886bd028223da403cd3101b23912026c04d1a191af6403853111651aae0518638878b096c35e433b9596213c53d86ab171d05160a2833b01b20f12181cd5f1dfa0c0c78348139cba035c74e48118172014223cce1f1ab2037474c436586ca28842818a1681b711e43d840b981b602e468647d79abe3a7406e8e228fa71f5c3e9480990122dba407c8b718ba22fa404c8091ab20bfc77b4809860a0bdc6ad47e38a16140c508435b86b6140c3ea47db860a0c1c77c47d784ae096c54947d393c209544f4479f9e1a3c1417f8d608bff2de45098aa6899f133c2ff8bb685a30b44134882d150d17f62fe8307197e35ba3cccd5f1e0e0bf478145ff8a0614245af45d391422db420388dc8b8f28e41328267144d154e5598b95140d14c609c813715f9146e28190aa899f14142818b5288db11b43e94479909204f440343f7881a2cfa1f1c7990f3d0e2e744851b1d350e0687683f686db0d6c3eb43658a0e142c5db435b8a0e142c42643558a860d4601b820c83a744440e942eb841e05c4874414b89d2052a16ac88507c6229a161c8fb17422b2c67d8a7a8567121427242ab9e3e20446bd426d86b60482109ca5f02e6151c0a341c99d560bf475440db9602037406d8dec82972ca40d0410785662742037c06f029502363e38cfd0f9d01be0e48d0301ae09b2001c06f19920be404680030426041c6fc41c981b20724109429186060bf4766426d998a34220a2c1450ba63892109ce0905f2382a0e4c0dd01b6378c17c8de482c713f427d89c282af007c16e415585d62fb2088c11107020e1c4c3411193760e0c4bf402580b60094088823d02ae058c0aa83d482c7084c5dd4157804a044411e815717ea108c1078d290d89055e012811107aa109c2d3823d0416150c2cd8bbb00d22f44148411182220f6c0aac36d1451044601283d9022222bc01283d902220f6c213811b0d8a16a42748b290342398c1ad83591b6a323422a4111804a0f641ed86c5084e044418c8bed02ee01e2088c02507b2109c1ed811b0d8a16a411c84e91652068473184f902aa00f4088816302ae19c4850415787b2109c3ed82ad165213a45e9820d163e20dc267855505aa15ca0aac42717d22c1c085c96b00f102c6213842905ad009642580b1047a00945aa87e28173446468e407d8a621f3a012c10b0392009442580b1047201f411e8b1f19fe0b3c05c814d81d625da05cc9f10171042e03e81ff016208f42e384e881732594483897710be104c12f90ea804b212c03e810b02de07240b18425055a02c411e84e9165206840ab816b04720ef440f815909f20d541a8835b004a154c46485730d961a6c5458b2909d2055c0aa801d01a2053416a89131386267c3e3892d092607cc05c80c5071639247268f8b04da32720e4c10b016208f403e816f09d200741b2410b99a601f6058823d0472072458f884b01620aac0e482c3007e11e411e82cf02e6121c03e810b103d12fe4098809070a203a085cfc7038e07c412381a101d6042c46242c3909602c411e823918ea27ac58f41c9909612fc05882ab007e3cc41df8479047a0b0c59481a1103e13e410381790a262cac2a980250ae61b2c34d8a8b0d923cf436885bb0472175406882db053601041ed85a90ce2072431788c9035609e42ff489b9592213453c8133171917fe2ff89c0897f212c058823918ea03441558479047a0b0c59481a1055a207c1068837218612fa41bc5470a7a061c83444bf899e12fc3ab8572897f13e416ac6d10bd21b2c34d82d5097e32044e342d5937e270c4cf812713810b0e16180eb00490b0e155884b01620b0c16a90d7090e11e40d0881f816208f442583db077e1b3a23cc23d08f213a240ccbd91b690aae058823d0556212c1ed841f17e117fe65d89c28b4709a40fd8c8485570aac058823d10962d5c0bb801706cb212c058823d07b6107c594823911360f0422680d10a2a0d943dd8e3b1cde03646bd43658162) (ReplayFast.packedGroup 6 0x11ac1fa81ed0aaa3d3422d8b4919862ce2092c46b0696059c0f683fb024a401a1fdc46b16a104961a581671f7204921fac0eb0696059c28481ed0aaa30b470386d308b61824092886f18962b043fd844b159907b61fa838f005600941e683f50696059c5a885551e9a14bc22d8b31119e07b440e43f5805603ac1fa855b004a14241a581671c0e15cc22d86cb0d3611dc15a83fb200e0f3446c825915450fee1e68cea87eb00941a581670a1215546168e070d96116c34d8477079a0ad452c434b9b720d2a1dcc2b507710e3e2688986869700d401540d58f4603543d2434393fa2012165c01916e906de0db802484df1004466424982e60e3a102c55118e504c6280813082d315b40b441c58a9e0712101c4fb0ee107b62088656837709542764189883206220dbc5a9143103d62698bde81bf080c10240cd975e2e4c36d8ba481331dc44a5409588460fd201ac0eb004a033403e8035148a025404c8c2d0d961a6c640845b16a21b2479e86d10b763ec42aa8d0121d606ec84d85a10686090449d4099819a00d404a8025148a115204ac025148a01f45a88c2d0d961a6c87985a9012a32043b88827013207b45278a9d02662cea04ccaa514b60b2c1348a0e812b16a40128a4500fa2d442aa877116ee31545ad403580fa03345a88c2d0d961a6c368802505e643cc01a82790492025463a809901be32040c182ad0b322fc206fc07d16a209240928d6921d5026661686cb1f62153427781b721d60e9c20c88f507f60c9c1a586d7013210c447091251561026630e82410c7502565a88c2d0da617b43648f3d0da216ec3658fb10d36155407a88d721d609bc22d8c8119aa16848378fd721360d0c04a81e10482430428e8a95113a1fc43a7809901bd09be46b8555116e09bc47c4455937226142948994849300941e68248869729fc4288acd02662e4a124c07d16a22c3407acc2d0d961a6c2a68bff01ea09246258acd03da2a92124c8fd03da236a0ddc555132e31544c341b7985a1b2479e86cb0a9a13bc87588f5036e449444a845511d906de55e842f0c75057e2aa8abd154a22947ed87fc81eb23448928a9c819b03ac879807d1302033461686d10b7601f44a280f50c4a29c2066c0cd0b5201f43b8889a819b01f45a8408d881e0ad486d8c54806b43cc0758249006a0234680807d0aaa0334264825702bd023601a8d0100fa244c0668257128900d601283cd00fa27e42d48035099202343b88986811b01f461686cb0d3627e40db8b13011a11dc15a893c836f16a42078771132d023603e8553185a1b2433986d10b761b2c30c869b0aaa27e406681bb036e023415a851f132d02362b88e77069614bc1bf910f0856023462a89251ee2262a2a9cc2d0d96155434380cd195a264c62a886089932424623890a806b01f4489807d006a29544118b6102662a8201ac07d006a103c416881b166e04cc54c4035804a30b436584c90d7a01f487582570cb628bc55680c5073e1a0421581f900690b9e15a84768493009452286bc81eb09244e14035884630b4365862900fa0834362811b0a920b9c01a8bd301721f543f380f50ff1132603e89f8891b141c28289e4862f14345a2417b862e05ea142c00f050a03a2245d0f1001d1156134910887cf110428e431d85a2309417280be842b104c1a4407d80fa08541c74317862e051a0fcc31d221d01f66dc807d005600944bf820c80fb36e42b88c1b0916085403e822f189e03ac24785950b3207e410642e797ba046a0fcc571185a1b2c31482c303f227ec01580250d820b9c08d80e1063a115421583e704ae43ac128840f032e26121f3c9471f86252a19dc929135e243c0948940842b36e410a42c3924a242c49e8129132908560158025059a0af486b41618f961ecc3e487cd03021eda03ec07d21e6341203ec57101d601f415b802b004a3fa42aa848b0a7e2ff42b986cb0a9a215c29588dd21d6347c246850722562402066c555185a15d436586e920461322061c9fb21d501f635e83e700fa083416a89f5163a030c2db8605058607e416a89f5163a030c2db86050b1a0584857879b118a09a410a833b1c2203342a942c3914e2a9c5598c650ffd01f61f386bd00fa00941e68b1d05aa0b0c2a7884f14f62e3c56585b90cf90b0e81885b30b6e18242b382c318a619a453487eb143a29da2b3c8a70ffe2acc50e8ac480fb1af41068201148609c4068823f00f90f9e35e87b101860b5410683e7004a25fc2b347b18d7a08343d883e68dd3244c28689808d7b1ba435e86e9123e00aa374c20d00561ba43d8c547040207fc0128c71091e16645ed479b90522d9c2e28a5c8d7b1a1c4fc8857187519a63d886bd112d0f9e138823f03ee13c45218ec6858727ac16188fb11de225c47188d30a9e09a480042c3a15e0b0c2a785b31efa0f9c534866914dd0f9e0fd82691886210c10a42c3858629ec5d0879b0a4e09a407383e6923f009442b89f918760f34096407d80fa393a374c9fb0aaa03ac34386e8849b238c559824d14d117c61068a110be1042e085812091bf2444204890a88d30a8423446818ab21a020b1c163123d122e28788df0915013e02787b280cf21cc4c48067123528863e683850f79237e7e484e688d305642344757883a03dc08d42cb96ca031452d42bb960e0b2c15d8b7500451b063ab80eb0ae6))) (q (q (ReplayFast.packedGroup 6 0x13c27180251e9208342a4820101a202fc178801b03ea01dc0e940bf84e220240868287017d013e01284e303ee03f4012820d0402034408682f10036069405c8075009d043613888111011014601285cb07aa04347a481b100a104363dd89db0219048e3cb84110f7d0436300862b10be259c264896881fb0a1c15489c8808f009411f857b0afa010c27183cf008e00dc1038a97065a04340d1839b0d2a03f41ac85150006049a086c02504c5011e02d8025047e0f3c0218a9709c6011c1068a03073603b63328111195634da023c271087a1ebc61280471d6e3bec2368f0a80a32d4442f8921129e25c412e90aa808f3a8c7408d39182a3ab2021c047218643d4012823f00a215fc2be857b0426114c50882d91ed6010c28a8271034e04340914051804a08fc2bf8213008e009411f857d0af615fc07683d500a205dc10385c30d4d01460128515218643d41a08271034e048c3cf819500a202fc2e382d1016e38ba091c27103ee145461289071d723b0c0d68eca81db430c87a8025079e0b3c076866504c60444654410da0ca1e7a023c025047e092402389ed0afe15f41ea822f08a60432023c025047e15fc2be857b0ace08bc103832d045e05bc0bb8249004a011c0d1807501da0f54228847d05d20eb479c82710006065440440ed879e08d41cd40478a2a009412481f7065a08bc0b78177031618044f885d107aa170c5a7804708a211f406982e9075a3ce41b48271184a11140918f0d1d7a3b2c6b080ed1e09011e21f8515004a09240fb832d045e062c1388c251e1a3c2475e8ecb008e3c122e8c515079e2a5c11a88bd087a1ebc31345c38a1e3d1a2d5cfb30241098e13187ba8acf00dc87a822e84c725b4490894f1272098c4b4456389c2012c0d0455389b21602294c91303d6270a277c36f19e513b63e687b303d61ee20eec40f03b9130628a8048824f10f4260886f10d22194093886c89931044344448d891a1b62260c9a5139225d478e89b0897315ac2d2858088eb0e64348850f058e294c7ae4441a0da11047ef44558ae61b442dd85d08897117437544378aba2f0220cc5fd1e35049e266812687f71b94861848887ef347c28384fb122d0fd6439825912990e062a789d8868726f4204899886770cec4c7840313510cee2008c66829f170c0a788b0861315742af89a085bf254c20489588587140c2858918814f1f143e087c90f76029c3de42b18f7a0ad43df426f84ca09ba0c1cf950305029e1588309014d09be35c8a30845b140c41b4127824e318a0eac56303a9049e2eb812683ab10c462b41838832060a066c9fd0199060e1d3838082e31e5c20387c2819b0d0c13783f6813711d411640998a86118a046c02b00f303ac0388099006a01e404d80cd08d62d445098167185a3ebc36586c908b619b4339808c819b108c2d485830ce2325a046c46b0fba03340468a4d16721fb45a140cd94b22d8c3f68b688137026401a807902e205ac0b3802500e2060c52484270576081c79886b1055a15540698bef03aa026c05a80e10199060e04c803502ce30b4365869b19aa115203cc099006a01c403c810d884625ac6b3407980e2026423589f9006a059c7d7845b00f2115204cc57100e202640af8025021a0f5a0afc0730b522a3c7a4410d885233a204cc46b00e200940af85a907321a34887842b0c3a01c4214809904d224cc086893082bf01c42b88c2d0d9219cc36586290d3600940af8a450196059c66a81828443130418984b88307268c19d89b90f963dcc498415f985a1b2c314815f05be29d42048cd882bf11ac3468c2d0d9618a419a802505e609e416186cb02be060c58982e11291060e2048403089626e20afc6c91e7a1b442dd89170e3a1c6c65d410d985a3e2c130810c824b10a408d8d2f1b6902061b7837501010436365869b19020ab436885bb1f62430428e851f064e0dfc0f48c7d06b9023e2a28a4080e300ac07581250aaa30b4365869b00e233545f78167055a2064092808f00e230b436885130306043461686cb09fa153c0af8b71224a252a0afccb1109244940af410d824a023c0388c2d0da2144c0c1887080e30494047886f00e204344c18c2d0da61824364822107ea2b043fd8a1d155d0fd612c8c52844323cc61686cb12922c644e6410d80e230b453986d30c121fa450e8a6480e300942898c2d0d9615542d48f49196201c41e6810d01ce1fec7ed8aa2821b2e9455d8b6908222c62047cc2d0d923cf43658125066a153c235868d07ea0094179822107f610dc48c808f176204344ee408f9fae30b436885bb0a3a15543648f3d0b4204d483781e1013a1b2c7d886e317de153c22585ab081a023c89287350bb510de61686cb0d360fec66a845b044200941fa846b0d1a1b442dd8fb10a9e13245d889191fae41bc515851d086e027439a8151180d1326092843f05e611ac34683351232112e2aa8bef185a1b442dd86cb1f6241bc28e85ab013a184432743fb922e088601283f508d61a3461686cb0d36153c12f82210146112c22d8cd507f6265c1e689ba889730b4365846b0d1a153c47883f508d61a3401283cd185a1b2c12f80a313290fee2aa813087eb30b4365862910b60fd4437812910b10fd63128874871f324c206904483db07b42008407110107b6504840d10fd049623583f5071e0d2c0b381250b12) (ReplayFast.packedGroup 6 0x43ca0d8c48f0b22152a0d6c4311ff228b20cdc3bd05b903b60cd80ec81cb441c072419b83360bfc17d8d3683373a9c1838d34832b3f7c5ac418b8496182c37a90590721061e2b485528307447425a415b82e601f20a2c23b0079049e1348390823304a41348fa2822303ac7d7410d89f603ac83740f98a52256a076c1c91a75014e012823e8073258c132894c805f00bc25684a7042e12f2019d01f006603b486a4033807208e40194039806603b411f901f041a014c01c8c9f004a0c8c18a822f097a383c06b804b0646034c72e40339f66373480f8eb500b6014c01c8ed71c321aa465083151db63b7c76c8295006503b67d980ed203e04641068121083a2f7207acfb30d8903b607683d300b503be2cc81f503b503b624b867681ab049c17b83051a69034627e854f0336425c2d782ad02ce17ac35f40a7938e009203bc551093101461cf81dc809f10c4204839f145a42cc37686f30cda18248478bc2809b1544808404786e20dac861835c808700ec3388178801701444b980470986010c4bb849312ea13ec616906f0da23a5c5e38f8b03c216ec25284a7026a14747478e83013a002a023c04312ee03ac74a4043808625b402389670f7625a42188e93087a016c0c185de808f0ecc1ea8043808631641e784b912d21eec4b38921018a381472180b7009a3e5463c885e8087010c1e787bb12ce011c42f80b71c09011e0218969079e259c1cf807712de130c62c80a7008e09e402740a78b4a118c4b9882112c9010e4b6804312d101de26c8050809f253c027897480a3145474b404f83ee241c0f58e86809b02dc868885e808f00944a740439d2e0dec2188e92807b009411f8043007a14fc138800f06e215fc1ba8fdc807b009411f80430ad2011c01e8a1108be136403b84d9030d00f6012823f008e010c026857f007a15fc2b48051007e013c0bc808502b641a2028c0ef0a8a01da01ec20d17d231d40ff84bd0536008c01e84b0809b0f540128271047e010c2b481d1040e2fac0268037008e108c03b80f518c2014483280a680a31514211856900a2043c4b5866280a30094612827100a103360e681f6814f0c0c3ed8d5d06023562026c0250d09011e012823f008615a42bf857d03a201dc2a2845f08ca0134023803f05b634fc3314047804a08fc2bf80430afa074403b845f009a0f3c2a28037152e36d406680a706d635940768046814f009411f80430afe15f40e880770a8a117c0268db5079e2a5c06680371aca0e6c0d1804680ef15a4448404d83a2081c012823f008615a45f583d503a200dc012823f0afa01dc1b8836b01a606b41ff842116a2403402680d1028a029a068c979130a26044c38be112f5029e3e687bf0f821f1c5f087ca80ef010c012823f0ad215fc2be81d1089a01da026c5cb009a1eea03bc3d5006e009413880a70c82309403b810d090213e406a810f04ea198c068803b01f103562e580250c8206c432580d501ff04dc3dd4077804a09c41ea80370c82172c61280770372043408782750cc618ac7aa80ff007630640c540a7806e0094053407784e219042e581b9184a0d1403b864b01aa04443f781950fbd0746012823f0afe010c2b4820d0a92151c6459068835b0dac40541878ad208bc3ec8341030d065667d880c81f307dc612827101f21eec60c84bf0317231c4614157921a25540f589a4824f3a7c17f8d328223044444588b9116a22ec5da88c0822304dc51b8ad3159e2b545da8ad8821b200456b8adb15a222a456985030369010e01280430a860d44138800f064e070418e858e81ab1e84407847881630c1c17d8d5a814f09c4832880880ef28dc4008a8315a222a41d08ad480a31eec49089690786031472d404d90be248458a894e808f25bc42f8921129e19942a785e48087010c012823f09c6011c028804d007e013c06a888c809f081c0b5857d0af6118c24f404d808e010c0288025047e013c106820101a2138c87a90c3041a03f4058857d0b3601dc1ea8a0302220e6c6bb8e6d009a036405387c680ef02c41e7826d05ad013e012823f041a0804068804f17960b5c1e78262809f07dc02787ba80a3011c02184e3004a08fc03b8037040e01442bd832d0346043407ad0d101ea0744362410d87aa04941cd40f5a1a21b141ac806a80a3011c021805100ed02fe2138b0680ef138c012823f17d2016c03b83d50b4a083410080d1017e0ddc1b58c7e80ef2fa4012823f00ee309413883d5021e14541e18efe80ef1eec01281f7041a0804068804f920e138c4ba8921129e25a415481eb2131011e0218025047e011c027803f040e01dc2bd869280ef013c1038047007e010c2718025047e03d40b58f3100ed03d6012823f007e03560bc815b0afa15ec1de82e8809f010c02780fd008e43d427180d5021a034405c80f4821f16947a4410d802e055a07ac7bf02461f043e487c701ea1f3206ac0fd09c6009411f83cf041a31d450180d1073602e408786650d8d013e012804e80ef15ec234404f90be1eec490894f12e2097409b82670c91011e0218025047e15f42bd8047009e081c196805101a60f5401b84e30346114427c80fd004a02e403b8f4901aa1e5c3df87b90f8e0974237407789f203f401283e30f7e1f1c091846e80a3034c01b87bb09c6307405c404f80b6010c02383d5004a08fc2bd857d00a2)) (q (ReplayFast.packedGroup 6 0xbfc4b0823b13a20ba436586291f620b0c2c38403136227344a5825b0b8209940cb8cb9085643dc07084eb07f10b0e0ae82ff12c2246412d83f721d50aa611d89d102b608ec4e8815d01e2265c4e182a9188e261a154c9c3047627440ae85550fea1b2c34d8fb1139a058c57d40f1847603c44e8815d02b6270c05f8555055a2fbc4e640f188460bfc4b0891903ee08ec0fe89d10f9a08344d2815d1e761b2c364869b1e7a0b0c605817702de27b4450805b00460b3c242811b015603c415442c393a2269421189c305862a2c1d3907113610bfe0f189d105f31f344d291270fc224ca0f1c3d3004906c64e8887103c6265c05b87f50d961a6c0d889c300e205744e6816319aa2c0c0b390f312c1078e4e881e313a21fd40ad891900fa05bc0bb854d10e21b3411782cf130d078e43889c300e205748938961026e0974373894a836321c4208815b01d627cc1fb81e281832694060899705fe3e3437786cd05f205044dd8f3b0361030613c8211134a00ac06089d085ff269421a89b1129609542dc42fb993614cc80e42f9934a252c15fced10c6e1aba0d8c3cf13a103060a6896104ce084406280c11376034c1e9803d04e2393a0c6c66b1e7a3fb20a6c9a5004a0f4c02789ba824f095c09340bd84760f4c01e400b857e00f4012894f057e19740d8800b0f7600dc05e8967084e2c941f48c611c9d02f63dd82bf004a253c32e80bd12da050432a8968817b05340d88167017a25d44b78025129e0afc32e8bf912e215a449085610b4a1604261818d12e50afe845814c836325d40a6853505f2259415f80bd12de140c4908561004a253c32e81b11846095449c42f985f2241c05e800b029a14d44908561004a253c32e896f189a064443b897285f3053429a8921004a253c12d90b0857f0534207840b12ce0f3c4b6418184b6060205ec14d017a14d401e820f017b053400580ff004a253c0d88173120e0be417d84c3090625d405e81f7193243440a382be85f7002c0bb82f921d200944a78173120e096c0a680ff12ce06c450d8965081e14342c6860d017a18d217cc145029906c6005814d0a9e15444b7896701ff0514687400b90be053407f8145001503fe01280ff129d05364bb814d12ca00944a7897309fe06c442f825d19ad06c60a6896512e613fc4bb80eb004a00ac0d8816705d21b2c34d8cd512de056c05e906f12e906c60a6897312ee03ac03e896f0aaa2fbc1568be9078505360128977036205344838975017a0be20d8c94f05f6217c12e897702b606c44b742fb9796241c4bb80bd01d625d417cc50720dd0bde27e8afa836300944a7846b165225dc0d8885f12d224e430987ba836324e44a78c2d0daa18340d880bd20790ba60ae8c2c85c311745f942df84d20592167c2cf084a1ac2078c1ab09e230b4365869b0d9a07ac12d854d13f6261c875910d045e0ffc4d8887101e201f43ab89e681e3160c07c81fd01e217c216cc0b904361f5a154ce4d1a8e036470b40bd92ea30844a740119c76376c7578e6f017a0042117c25f045d0a6626c8148804f0e6c0134069847615ac0fe90f501d201a43494295858e3042144cab30ffe031451a42879d523a9417c8d3a84db42447b9426388b61932113c6ed145905460a883d10f9d05460a888351986089a120c15d0119040621283cd07a2291413a80cb0202046a113c151079a211a0a8c3cd0f8a155413180eb0ae61b2479e8151145a0b2440b8833084a143c7f4845510610546075826d19861c0c41985550ae61b2479e86d10b761b2c7d8869b19aa077c84d8cd10b9e16840e982e1044e0e340a882410866301a136c55501d615cc3648f3d145a20ba131c385081603ac81381df086220ca125c02521a908d647f88ef0652234a117c4130a1a16b210bc9e104ca27a20a7c4290a26053a100c431089107862af8431098d05960cb81e102c902c63cc80b11e020bfc6ae41df89f630aa0eec197025d076e21a8af483b3108455a412788ba14040cb81fb024d062e8698c8a817b3c546ed833f1e4501ee323807b017905b62a785030b65053e22d807305120dfc0a7414782da051c2c3858b1a4a076c16f81dd03d609940cb818b0a5a32da0c0c56504ce32da0a3cd01224e080403c814703b2249a0a3c1471fd200920a3c201028e076c692912b1a4d051e0a3820102ba05b42c381db1a4a349c2ab85730d961b443648fb10b763cf40c08441137107660b681d904d2080468586ed03be18a409442018686340411e908b03b607740b68197004a13741ff833b0b062e0428785870b16051c45f81fb072207fe130849683c3161c2c5818a83bf2ea42048b7283bb26e4204899483b7250c204893c83b30db455041d38b0e0f9c66841c3847a137401241b1985a099436586d50c521834619827f03d2038458b81d682eb0844015416d91be14ac5e58d00828f2494204892a825f116c2c3858b10ee14b41c8409d83d20422022c53f008a05cc0a3404582ea01140b681a8808b05d45e58fc71892150c29f85370a8214440d8831b13de01140ed808900ab0dd402440459f4e0cac0228583066a01541ab81c307c210541a7809d03be01241bc837b07be15dc14c8be3025e32ba0bac53f02ea160c5e5851102e607645ea810900aa0c6c04441d18ac209a464441198ac204620e4c4010b6e181c80541b99f9a) (ReplayFast.packedGroup 6 0x182c5488750825f01fc2d2842303060694097867107a60514107412f8b4a06942318bcd00c60174030820111d623241b88b23040a0fc46e28f951b3a0f1c3b0877f0ea61e0c3c0825504ca04bc05d420591920dc4591805d00c241541b48dbd1b860bd41e9876f0ed908060d285a508c62f34031805d04020f4c1e782d70786374a100cc3d0b4a16c41f8836918fd069662490ef035231247d4806300c230a4648864306e632520c1c5a500c601840c181a519220da41b98c7e83070f4c0c141a797f6334c0d34183a1a2108c2d28145041e082c29e8581090625ac356413b8e66158486c407f80fe078c39840839f8e312203fc73104f201fc0048001010600940e1908b07a21cac0a3872104021bec38087050e0e060c218813b04d23ef421b42018e521c94027872683ff309c55441df8c161bd4814878283bb018c02e80610fa2289455441c5803e22bc13a41bb84aa24f2080c07903ba06ac2b881bb038a11ac08083da838b07740dd8427035615c408590d48377071442e81c50a1621a40dd885a8197032c1c741dd83ba01e6893807883bb02340ee825b04ae24da0eec15d028e142c87541c5820601c428581c504be05740b390eb02061034879866512b20ba436a860d1af203020e2c10300e2057412f850b200e103461686cb0d3633544dc41b38172011a02bc05701d1036e29880da8313308c2da8c6e830707fc3374171955a0994577416196d2101c46c414f93aa01e44eb413b881a011c098c1390401048e2a786588223137c10940d1881e148204cc1730a69014630d8360808f011c3e3812301820624088814f0f9e0584028823d0b4e070c10487cb0f92026409d40518246053c3e781610a6a1ed408881310182062402387c70a0601442a787b90f96116c068858d0f66182c67287b682c3044409880470f8e01440b390970f95053e08881610181044609881110f8a048c0c48429008e1f1c0608503028e10043e18a03041a082c54b83a7058a2a2c0a285e30f9e1b4414341318222030402387c709a6134400587cf02620f440a341318182011c3e384d10f9e13143e481c30f7204443e2850300a2153c2da86ed0f8241440c141118182011c3e3811102e2030408881e30f72062402387c702461edc3e5814f04ca1ecc0ee81b28223011c3e387cb08b60624060850302461f3c2688555029e044409887b2831303043de81c50f96077c3e28189079e014402387c70a06153c2d6861f0f7e3e9410241df8f82014402387c70f7a0e0411341898312071602387c70182140c028854f0f9e134461686cb0d9a1a6c1c085b5221a1f141ff840f0f861efc1d38a13151643520c4c40f079e1efa09dd0a70f65048e06081890f8a011c3e3850300a204ec3df812303c21f020c4c0470f8e030409d81230f7e01440b087cf07a608b4005417189a608120b0c0470f8e140c02884d121d504ee3cb80470f8e153c0a8800b004a1ee409d84d5185a1b3406085030c8a05c40c487ca82771f3c0a880250f721e5c02387c70182140c005854f06ce0f3c3e2405182c201440a887be80a3014402387c702761f2426280c0827701440e287cf038604ea0e2c04704821f1a028c0470f8e01443e7855519e2247402887cf0a26011c3e380c1165e1f2a028c0510275060e84587b480a30ecc2c480470f8e169c84581c3047a1f043da87c906120e7c22c87b704ae09640fd87b30f2e16140e2816705620264104404780a2011c0b0c02502771ee412a87b680a3011c0b080c100a21f3c0ad87b304b61ee42d487cb01d6080a028c3d302c1011e02887c1008e1f3c0b080c102761ef428285cd079a1efa09dc7c1008e1f3c2ac81610182014428784211fd20b1c3e480eb0305014602387cf0182056c01284ed021a1f2a023c0510f7a143c0b0842107a6016c00587c10abe16940ef84c309b21f2402382e507be058428780c11e9204ec3d987b904de1eda0efc16107a616940ef80bd030d077e3e0800b0a1e03043e483fb05ca133428a8f1e80a3058406087c103be1efc028820587a6002a0efc3cf02c3077c154816109be0f520b0c7cb05f20c045e587b301820b0c28782a90f7e15440a381df0f6e095c2d785eb02c2339c15682048603030418084fb0f950c063cb82a90f7e15440a387c506021ee4332825d18b61f02180c2f90552077c2d3823d0b020f5429c8b3485f31f1451082a9028e06b43e042c38a0a141c3de8bcb0f650aa63e087c505521e5c20680c103be0f4400587c5070e06b2154c1df01ff0f4407f42879ef630b42ad815d0f69077e3e787f50d96077c3e287cf0a9a056c42687970f6621143e541df8f9e1f140a381df144215547b784310f81077e28787cf0f8a03040ef800b1fd20b1c3e480eb050d077e26b838703be1f2a143c5551f8610bc3e1841b030711543e540d581aa0a1a0a6c14103050306060896105860aa449940c18182274401287cd029a0f444cb42c38182422c4e840c1818226ec4d284311a560ba43648f3d05f22584666894a8183030416142c18a1e0b0214fd01f1111066e14f819a81fb0bcc07e42ff881e0ee215dc427057503c612d80f0837b100c35141b188ce333a078c507037903063e680c1211606c2060c0f105fe25843e680c11f0624ca078c0f1058724cc17f8961055303043e640f18552246407889970846)))) (q (q (ReplayFast.packedGroup 6 0x25f415a898c80f742344874067812e3cc2030c92f134226dc0628c9b086214cc07d405f877a0f6202ec2c902aa05dc0b786b10b32444c4e5855d0bba302c7988db5169e164c1e68a97173e411c21e8a1f00be081c03082390ade152c12285151e42017471c8dd918ae044c11a406181b613c40fb8e8a80bf302c2ee82c9079a2a5c21e8b9f02de05dc7988db5169e019c6e7405d80ce3022026c5510d15012644c8048801b14046204009855a02fa000c00d0002017413c802b0012000402e82790056017c03082e90d9618a403d400d8002017413c802b001a1e4417486cb0c2e089c0ad8740801b000402e827900560034000805d04f200ac17486cb0c520132031c4fb0b690176000805d1ef61554000405d8e461b2c7d8806307921d6c00086cb00fe185c02e806102b643cc0b3874304ae06fc280879480ff00040ad86290eb6026403f87328133017c030825704a207ec3a5407f80be018412940638d963ec4031806115521cb2006c00100c601847d582e880130ba437086e2800301fc39180090002003437c813704ba1cc402f805d01321cfc1e7873b0e7a104405b839f076e17d408a40998002003437c80090dba17ec34b8a1d0e790036004800d026e1bda006c00904ba1cc402f805d001a1b7408a8729082202ea006c5ef0c7e003438f8cc700110036004825d00021cc408f807f00be0174030856b018207ac07881f7027e18f413f8261047607f473c86c30465002608f870880030034004805f00c600043c280990be619e41f6877c81330034000800901321e14203807f0eca097402f805d022a04dc38340bb879e1c92041c137008d000604c800900be018c03080bb0d6a1acc3058607021e0004041840707da045c12e8a331f3e13ec3c9411780fe1d82041c00900fe017c030876315221d52000c00901321cc42d280bb0d66181c08786030d6a17ec2f5811f010601fc08b87630f1600042e18774822f002404c873101761acc303810f0bb201fc02f8063080e05fc1f58527079e1d7c3bd825d09f616ca05dc7310012017c03180610176043c554878b079e05fc3bd410f80be018c3c483ed0f0102ee03180610cf202ec0878aa90791043e004807f0ed21e243c8825d080e05b43ca40bb8d06182c03f805f00c20694398806300c213dc05d4099823e018c03080990cfe17ac38b8aa90e310266004811f0e26017c03183ed0e210036004811f00fe017c031800d0e1e1c4c44381590cfe1c2c2f58731023e026438a86e30e2d0036004807f00be018c006825d0ec6221c33f85eb0ed21cc403f806300c21b8c27b876701770a64395400d881a002403f805f00c601740068763110e1a0c2fd811502721bfa006c40d00121cc402f806300c21b7409e85f30bde19e431f8887001a02643c38f9f0f11003609d8280801300243ca800900fe0034026c05f00c21d6c548876a801b002403180610c5a17ac37184f70e561cc414c87928013047c03180610012003438b81ff0099003602f806300c2103400686dd0bee17cc2f59005155201ee5488758801b01fc398806300c21d343b4825901763e7c13481df01321d9a004c06300c2002455486b50d6617ac2fd860b0c0600340268001025d013608f807f00be01843868a910e1d00360068731023e020c03f875d021e1d92006c06300c22aa435a860b0e62047c041805f1522250c0878750801301fc398811f0106017c03087170eb21da43c68a910c5a179c1e987730012043c3bb400980c6017420990cc800313ec00680090002017c031805d00c209742098215009a0d1c7cf8117022a0e0c09b807b057104be03f811f0e1e104c27f87310106018c02e80611552077435987650c06169420b8347069232f41c1876e823f1cc403f812f023d0566133805f00c6221c60991088277099c3a4411f823e017c0ac842b211604ec39c874d0e8e095c812903b147504ee84581590856047c02f805d00c204ec3908a9121b218b42b0813f01e21d2a09dc05f00c204ec39b4159823e0564030818304023a14102874d02821bf2102c0610402060c102908b04e21d1c1348ec0840b047c100806103063a1410282650459081639f873902821be2100c11f00be0184100873f0e721cdc54886290c722c4437c42018402018c02e8061040a1d343ad80f10c2a3cf42ec87f70eb1081608f81590402017c0308257049e18a431c862d0bd604fc305820f040a089a116c05f00c2095c127862d027e017407880c0844f0174030879501e21da2107c06300c2110c140876b15521da2102c06300c2140427a85250b190806100908b03bd0806133904c83bf1d1c13287448307047c0d3415980be018c030876512861cfc3c68a910a02309c279411f823e060c0ac805d00c601846e085b10889056608f837503be060c0ac41df8b62060c02f805d1b61056602e80611b91047e0ef81831866160c040811f08c608041f9833105d615e4573815919810806031805d1ba9077e0ef820e8307017c0318061040a01cc0c182010ed61d6c02f8061152218b430585e70dea12d411386df0f05089e039818283bf060c02f806104021dac3ad8a9104ca077a107c05f00c60184102c7650f1a1e3c55486b50c162a444a1420180be018c02e80610fa2197c80281dd034b1d6454887688307017c03180610eba1de43bb8aa90d6a) (q (ReplayFast.packedGroup 6 0x56c02c805b80e226aa02cc15b05d21b543068059156e239c5cb8b0f224e2bd202cc05904f20ba436a860d00be025c768805b1285017e44f88e50bf21ea202dc2e90daa1834587894080b305742aa804900ae212c13590f302ce026a02bc503224e2bda028c1ed079a207a024c86704b22502020c0eb04ae199a01fc05d000500c612a85be805f04dc15f40018aba16b46118123185e315c31986bb026a127428f81e70001008e1aa81c0804307ac882401f804a000c015401d92a62f9c1d783b48037224c0a789e30ca50066162835e802f16940a28186802710840228518800b001435b8002800b20540ae800309b600142c8829f034100160ad807d002e000c0028fe903de05bc0fe845f0ada004c1d682390ae20b4c24a884a802f000c7f489fa802707f45eb800303de05bc22f856d0846046c0598f53075a0ec4152801a8023143c87e400180023e72002c69f08be136c0088013091216540c3800502ba005c00d84b300320074112820a803b1654146401b89b6117c2778f4e803313c40668ec8802f136c22f80110912164434f856d10f232941768f5280230af416690df0415001634f800506de136c00b901f1dd606c400280110649005e26d80151fd20dc477880171de6117c18684891dca165419b81871311005e26d8fe905e6117c2358311061635547fa80131dca01ac0458dd0802b0014177845f00fa136c0d88eeb09de004626d901f1aaa121c00883751de1004626d82f3092621543288f6301be136c6598bd718e2084404f80af0166395c73f8e1d02560364063400589b63bd2001c00b0036006400b8f83000a00440fe80250006005422881a30cea09245eb81f7052213b403780af019d00560018f83003a006c11d8005002200542748011000a005c00d80031f0608ec00f81a306de008200ac4831a36068a001cf83003a005c11d800507b2107c1e083a907563d4c58380251f0608ec00b8015000a0f6454b841f003a006c00884e501aa07d402382d901723e8408d8ff70006008c13d885c803f14ec00f40239c2e03746a34021896e151400fca4107b100767c1823b0495006e7c1823b004a353200cc5930a823e0c11d800507820f6200bcf8304760f6a002c017003600442b680051f06087c6f08ca4802f006c008801700321a7c00e80168033006400ec23b09d1006601f856d21ea07f407482a102d207145858022802f006c008800503fa43d400e8b290ada052c150820b043e12ec87f84570a8a086c01282ad0032092c0b3803f17d63b9c16d83bf0156020469f851307b6113c2288eed08320dd405880ed003e0d8c3fa81cb0d961a6c239817103b609ec76980171a8d00662a281fd003100762b690f503fa08ec03480e9077a1a842a5401b83fa08340fe801d09c643d407e81a1000a3e0c1118beb003605ac0338468803f011c574813715f1006e01f84e321ea03f40d0801a803b43d400e800521163e0c10f80490436088c00881fd004a007c02f854a803f11fc03e851500721e7a00ec4e7090a14d200ccf2b0419005e17e8ed4800b36e400b823b003215b4002801d003215b428a401d890e005c11d80190ada0acc29b90f500220f6c22880150555006687a8017003208ec159801d07b211fc01f81fd003e301411b401f82de07f410c8f310092152a00ec019002e08ec002401b8336198a002c005056643d40d94019807e005c11d90f503fa006400d814b0d25006e00c8017007e08ec00890f5008207f400f81ab02d6019c00e862f06a60a742ea8335069a0dcc02d81990042062c017801a8043091c0e081f1082a3e9c1ba859d20f20244036401f807e08ec0bc84e90361007600b8019007e43d40fe816b003a1754456859319f23d0c08d900c803b07f4033802504e608ec1ed8a150a2600440fe8199001e062c01784510037128c59482aa8033005c00881fd08fe121487f84b7043200641ba800f15c5006600f8017a1ea177c023401582ba041a008c0110032006c00b829b21ea00747ac81fd004a0e5401f8014802f0a6c87a801d1eb207f40128017218609cc11b8233095e08ec67b83d8803b3d640fe802501d2014413982368037004414d8f5903fa009400d80cf015e0dc42a58273001d006e29f84570a8a00441bb801921ea0a6c7ac82ad03fa009486183711f2a033c13984a103ca117c1fe81a90462175411d81f51652285c0eb810902ce006c3fa86cb0d3611cc0be801d02c643aa00ec9df008e25144cf861310d5006e11d804700720b6200cc0110536006423382f0803343d400e801905363d640fe801b05ba3d4c34f801f84760f6200dc01d05360ef41b8854b059633e47a180e51d41005629a90d48023004401081fd00360a8c00a800f054e15ac5ab83d8802b004400d81fd00b2005402b82a706d602ec3f9401580020a8c149801f004207f410e821904360a9c043838904fa0cac7a180890352071c1a78339014a054c071824706f600c419090030aee005406b810501910046008805b804a09ca008c371001e016c11d8f5907b20f6c008808f0159004602d823b07b20dc400782f106f23d640fe8211046e12ac0f281851e6208a45948bd90076004202dc36b00b60bc43f980e91eb207f425084ab10f2033c80740bb8ad612a427340998a2201142454097812e04e409b8af2812f200c09e883880ff) (ReplayFast.packedGroup 6 0xdcc142401b88461b3c0e78025079a047400d800b01c207340af83d3006a27144cc89cf15e2262200dc095072e0fbc887401982d6334a008cc0b003d00361e88011079a006404680431736002c16284250aaa00ec44280411ef61b2c364867b1e7a006c28980371ede0dfc1ae83271e5200345304037928628ec538401b8aaa3dec36486730d9a1b2c44d8037110a1534005887b003616d4006835b1ee60f1201dc2b702de05dc1674019879a010c5cd800b00220b142129047008e01745cf8045049a012427c851305aa00ec2a7801880930e8c024832706ba0dfc2238ca30d1e2a0453d8897163228d2024c26d033e04e444b4043879a302c21282c507820e740a880111736002c020812100e6010c1b28045009229a453d8a3513ae153c12b81c880930d9485a8b8f1566281c2a7825703a101164a18a770b462e2a021c08d0fea1b2c364867b0ce6010c5c387ed14e1010e8398f4480832e7c0468b7c807716b42da86310d1e1bb483a8f87112e1fb4471403782ea0e9200ccbad171e23ec43e813080230e4c008842519d100465cd84250032004415b803b181601d200cc04507a201041e682c5084a00641b8832503e6138401b856d224e2fc40a8868d008600ec25f84b109e203e40ab81010ab212540288bbc808709d4042869d0441006602082c5084a0d7400c85910b2a01240268b7f084a010c1898b0a8087010c5ec404d80920b1400c842506ba16542c88041181a010c40c4049858a109402283d109c2012c0a88037017101161628425203e2fc2020c3d1224e0b141ba801921aa00ec0928074806f033c1d583c0804f140c45940238a92019a006cbcf1559002e0058957001a009200bc3850359003600683d30016005c401800b002e2bb4579800d2116002c51e85e11511005e006908b047a011c4cd8929087a031402c80488017008c4d58017001a002c14c890f04b6017a00bc045001a03fc01b82670ac2002c00b845f09b20a6459a890f00b226344be89fb04b601da00bc3d3002d002e0138929008209e44d680c119be1bc42dd800b00a60604487400b801a01145e58213022225f42618ced001501064d58023804600de4948027a1160032011c0230a9e243c4a089af03f60b7a011c0c10046140c13385610a9e308c12a8940804701140068267042209e41ff8041004610f41e88037028a31845928edd087220aa011c00d008a01040138267042209e42d2897d08c60f34138802280830ffc013800d04ce084413c81470b4a25f41e9827100463d6a013c00d066a0104205840f009a263419a83d1001605141e78026809b00341e583cf1739010619a800d04ce1584060804d0082134c00583d3135201641c28bbe809b011415680bf00fd0106284846b128209541218b08802b1334005400d936600540ad89ab008226bc4d9800d00560ba4365869b01d633540b38c81008a007c522807e808326cc2aa800d002a00ac17486cb1f621a6c075804505ee26ba00ac9b30182003407580530b9e26ba006c9b300f226ac4a08041136603ac61686cb1f6218a402680eb141a2e940cb8129004a00345368015174501064d980eb00ae26bc4d980eb185a1b2479e86d10b7601344d4890f03a6010200ac2390029015e2d48203135d01360ad89b2807b000c01e404981a63952022c06f009a01241e981c300ca01144768a6d15ee2e743078b82808b01bc02683d1008a140c0378049038601341e980650a9e051c433809712ae17944944049808a01bc026804900ae08f42d380c107a20f4c0a381230d1e01ac474883d173206747c3406b8a06153c2ae84c50311015e0378065008a0134024805707a60e3a032d08b00dd011602289aa80af153c06089571252146c4d6404d80ae01344d94059950a26a2029c07b136100de0128c8f006e03bc3d5404d800605143d380470142177a022c04d06320304026817300ae012402c8045138e03cc26184df0ba62db44e58ba70aa2018c27d844b0d76064404e851e808b01340b980590582082400180450532014a022c04d00b20114288806503b2051c0128003001601244ab8929135219941338a0080cb009400184e717110166026806d00b2002c001802500e201ac032898c80e3130c2668149135901962a880490b6a1bb4026806f053201945a08a4719be2b72032c55107060abc0688c7703d201945a5406f80ae26ca02cc06b00b22632035c4fb0a0a2d0a02cc04d138e01b402b80490aa216d4376821309be23bc4e58b851fbe06d43d6404d80ae26cc035804909be0f440268fe908ea282c0a380590aa2263202cc99b0b6a1bb402c8a2d173101660ea89a8809b01ac1e8804900de0134476805916d62e0c0da884080df137c11e83ba809b01ac1e88049009a1234455895315da06d4401404d80f601ac1e8806d009201344fb88cb165a141c355806e809b01ec035804910ce14141e8898d009a1834037c3d1131a154426f842d20560a0c09e87e5047612e441c406d9ece2cb420988d480d7012402fc02500060304494895700f6417a02bc05f00ae0124060890f0a0e30ea02fc38f10c6016e1e6801e80b30c5c506405780b6016402f850305d21b543068abd00ae23b4330884080b3016c024884b00b2218c034c3cd0005017e0ad88e7156e016c17486d50c1a449c57a86611075016e0ad805a80b3))) (q (q (ReplayFast.packedGroup 6 0x14540bd853f08c21b3c05080a306fa0b8c2ae830d0922130c24d86a50bd23ec437882e1012210d40354015812a139c00a80ab0a2a38ea000c00109c2012c02b80a90a2a338202bc0950012449c0138035024e0112000c08b000a012c056801b0182015c01781ab0a9e025413c808f000102b6025808b012a001422c854f004a03040218035015a08ac1e68010815b1a6434d861f1e7a1aec1178fdf0a3a3114031404180ea01040948070815700941e98a13002200941e980ab008e02dc03140ab8f3a006c2d481f3051d02660388099187d0296218826705f5005600a80c080cb1004202806481470f74199400b8876002a050c4170015027e206813080bb0f4402e409d88120782010c02104ca148c296816480f3000c03f406f9962002a034c0a70129019e0da8046805f00bc031841300d601e404e8069008e01bc06980c51426019c11f81371c8500be04e800d004a000c023804500c600dc015802f004d02760318411002101e603c80cb028d026e07b800a800b00144e2403f800a00fa02ec00500b902660028288812f001410b4095800a272a01cc005007102460028194811f00141fa408d800a1f8a045c005099d022600285fe810f00143e94085800a0b52040c00509e101fe0028a4280fb0014854407b800a412a03cc005206101de0028b6680eb00145344071800a2aca037c00514a101b600289fe80d7001459e4067800a2b92032c0051699018e002887280bf001447b405b800a297202cc0051379015e002872e80ab00145024053800a29da028c005154d013600289d6809300144534045800a2532021c005131101060028a06806f00144d34035800a246a015c00512c5009e0028934803f0014471401d800a225a008c005133100264e78005801200740ad801110ae007c0068005087e004409680eb02b6030a004c01d003e00244a2800502a2267c2fc813312b6449c496401d800a002400e802b128a264401382550286267a013c005087e051c013402b800a10fc0a3815b006a240c0158035000a24f40ad8903003a096c0a1893e806b00740ad8005006a095412b890b0286243201ac55502b6001421f814701d60fdc2ba402b805630ea00ec0090206007442b825902b6251200ec005087e051c004801d128a056c61d89030057141c060401d8182001421f8147003a009e0b18c3a803b001400e843f028e30ec28280271fd2007a00ec005087e051c004801d137e00d42aa89d2803b00142ab84cb003a2c12013c0091302056c4fd401d82c6056c1fb40058012007400289b502b6030483e810d13710016015801f004e03040ad854d05d21b2c7d88005120a24dc1e6850704ae254c2da840f12a21a447f4895f064e3e4c4ae400585d21b5430680c102b600dc0028035111e251a01bc2e90d923cf436885bb02ba433c5188902804f1fd4004855512b61b2479e8ce31289007600f8009018200744da815b1222141c01b802710d204b412f8c3a804f030400e8009136a056c48885070022009a01bc9110a0e0034013c1471876095c4a1401d808e007c004801d02b6006c43585bd133d007600f83cd01d6030400e89a30b52080a00ec0c10b52002400e8203138100760608c2d0d9219cc36585a9008e153403e801d042204cc3f680c5001632c40698b270906252448190f9034e173c03181af1c9500762d4801d036e27ec01389251246220c2e64027818208e4145401d80fa30b43648f3d090632c4838800a801301e4046815d05d21b2c34d801d00120d2c0b38cd50d9a009c02183a7001600dc2a688a317ed002600481670089002601b808d05d2009c02086cb0d360574284800908ed01165ec8043811a009c01b850902ba0ba4365869b003a0d2c0b38477055a11c422b8bc503fa1b2479e8a8b152e164c005854b0ada41c44d0403780f202340fe802705d2016c3648f3d0d961a6c00e803709a2010c5708b39169212d454d4037803a01145ad4027811a00740ae846b16a20ba4365869b004e449c01b847102ce0d2a01bc037003a116c4c2403785d21b2c34d815d0ae20a5c01b4027804e00744bc4027804e449c0dd8952804f007401382e90d963ec434d815d0a9a16d44ca8c81067a4302021d03319a9007604682e90d961a6c0ae804300390116046815d05d21b2c34d804399aa059c6dc401d8082023417486cb003e2f2c00686d50c1a144c2a68051003a32c445180430b0e21bc05180488087228c36a860d0d9a1b2c23585ad02462bfc55588fd0cc22b3200ec01f00a20e642108041001a023417486cb179619ec289800b003a0d741938045224e228c0218403037a048c61c883e803b002c17486c91e7a1b2c33682ad009a43cc6d6801d16c6336c5514051803e003440a404d82ce0ba436a860d0d9619b434d815d055a11cc23b852f0b0e449c1da88d900932094551866115d50116365866d001630d4021c1611546236458c8b76808301e402080430482023417486d10b7628c406040438082023417486cb1f62257c61b893680832414481826504823e2a01dc4270216083201bc50905cd00d60ad8914801f003c2c985aa801f03a401a8055001d006e01285a90036341c21185190a2200dc4448c7b013100de0b9801b81ea006c5fa8b1b006b08e413b401b804a0f4c00d85370a7e158c01a910f03f20c3c1b784b6806b) (ReplayFast.packedGroup 5 0x1418c8001000a017401f8007010207dc11f80110b2d0016007800100160114000800f084e001400380bf055a004c0068a45079a00ac15d816704aa046c04d80090116019413140138022001c00188528017172401e8001148a09d4005400f801e004c0318045000e023404580050a9e00bc2c6860d00ad004e003802a8023001c03c400f801e00040068b28801f003c000800d09d1003e0038001001a000c03f8271007a3b7a003d127000d002e000800d148a0aec008400780160004012800d00ba022c00380050a9e011c0078a4500232924103803a80170004012800d00ba022c0048007000a153c0238019001e109c52282bb149202fc630802302ce081c05a82ad01c2026c03d8065005a002a007c02f001e250c02f819300a5003e017801d013e01c40c98074800f284c000c001000e0214025800f0021001e1eb8021004a0e5c010910f0856002401080ab000e00540098036802b011400380010042012c02a808900ee046412b855f00b6315c11c81b9190d004e2af8bc8801f00dc0338062800f001c0288021028e0244012802f224e0e64887842b0132001e0108001028e024400a8025005e449c0048399221e10ac857859f0dda18a402086ef0c463ec40238005186e17140264001800e010c04880c1004200dc0008005001e02ac00b805880030044010800100b2013c023400f80220e7c0078027000e010c04880130042012c17f866b0c0a3cf42db808f008a006c5468058801f449c0104007802600840078513000e01bc025804500c6004412c8059013a00da003c01f064e003c2898021004a00a405483991f8e063c0038fb31ebd00a6007804b008a018c00880e704b201642178092803f0304007802f0042012c00f8009008a09642d7847b0bd600147c98068803f018c007c021001e118c0398028803b007400f85e1009100560128bfd002a3fa47d984c08003029c000402180220084031802b00962c0c31c803904ba020c14040218056008412a8044804300d40488021005600d4035804b0022010c00185510b6a16dc3768605008a433c04a89c7000a0ad47b68036804300ac01080350096015403680970102154486440218056002412d80c10042011201ac045018200245e580870056008401a406b808a00ac013806b00fa0246021840f002101f60fd825504e201fc0258047047e329c2da864b0c4200cc2b08c31087101ae5e5808104aa417a02bc661008d012e06084fb001100561cc829480271544008400b97ca01aa000c001001605cc025400b812a002422e8001002a0f34009842b001601f41f2804280970254004845d002a0e5c00080130a22)) (q (ReplayFast.packedGroup 3 0x2f0a001c003001e00240038a27014a2a7a003c00f029a262a001c14118a2003c0a38009002603040038551028224fc12a80310a2e3a72000c0010005001e00382d08037001c8324019800e07d200bc00712a9005600389528027001c1384011800e2562000c57f0001003e00083d1007a000a006c001017a000a005c0331a29001e6b1800080070024003800d0016000c02382710002070c03040078016001a006d01b04ee3b84005c00104c2002c2d3828c80174194004d08b0001000e004800b00064192004c0090017078c0004009800609c4003800380020f4c0014007808e082c1978ade800b00f43d340018002) (ReplayFast.packedGroup 2 0x1008e00240698003001200140058013000d002e004801a800b0024005801b0009002e0048012800b001406080030066204c18f80190715001e40380d701ba002a001c00d001e000c00a80110012006c33780168007000c004800f131e051c495899d031a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26106 : (runProg 6 (evenMask 217) (s26106,get4 s26106 0) p26106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h103 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4826 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5269,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2351 62),Z6068,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3471,(R Z7066 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z304 7),Z4930,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5506 u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2598,Z6440,Z2598,Z2598⟩,⟨Z3739,(R Z7408 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5058 u20 20) u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1830,(R (R Z5647 u117 117) u120 120),Z1830,Z1830⟩,⟨(R u62 Z2781 62),(R Z6739 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4011 u76 76),Z7777,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5142 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2041,(R (R Z5792 u107 107) u117 117),Z2041,Z2041⟩,⟨(R Z3119 u122 122),(R (R Z6886 u74 74) u80 80),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4857 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1376,(R Z5310 u120 120),Z1376,Z1376⟩,⟨(R u126 Z2388 126),(R (R Z6168 u55 55) u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3574,(R Z7138 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z389 1),(R Z4973 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),(R Z5545 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6516,Z2642,Z2642⟩,⟨Z3782,(R Z7463 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z5090 u20 20) u84 84),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1863,Z5696,Z1863,Z1863⟩,⟨(R Z2904 u64 64),(R Z6764 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7841 u55 55),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩,⟨⟨Z1049,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z5826,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6911,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4880 u76 76) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1449,Z5438,Z1449,Z1449⟩,⟨Z2456,Z6252,Z2456,Z2456⟩,⟨Z3619,(R Z7191 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z466 u26 26),(R Z4998 u117 117),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1744,(R (R Z5568 u93 93) u117 117),Z1744,Z1744⟩,⟨Z2665,(R Z6600 u55 55),Z2665,Z2665⟩,⟨Z3833,Z7657,Z3833,Z3833⟩⟩,⟨⟨Z777,(R (R (R Z5107 u20 20) u84 84) u93 93),Z777,Z777⟩,⟨Z1933,Z5727,Z1933,Z1933⟩,⟨(R u121 Z2959 121),Z6831,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4239 u117 117)⟩,⟨⟨Z1103,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1103,Z1103⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5894 u80 80),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4910 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,(R Z5475 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6332 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,Z7266,Z3672,Z3672⟩⟩,⟨⟨Z599,(R (R Z5026 u107 107) u120 120),Z599,Z599⟩,⟨Z1764,(R Z5604 u117 117),Z1764,Z1764⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6712 u55 55),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3876,(R (R Z7740 u28 28) u55 55),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,(R Z5755 u107 107),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6855 u55 55),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4435 u107 107)⟩,⟨⟨(R u7 Z1137 7),(R Z5233 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2306,Z5996,Z2306,Z2306⟩,⟨Z3415,(R (R Z7043 u28 28) u74 74),Z3415,Z3415⟩,(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4838 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5285,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),Z6089,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R (R Z7074 u74 74) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4953,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5513 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2607 u122 122),(R Z6456 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3754,(R Z7435 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z656,(R (R Z5062 u20 20) u84 84),Z656,Z656⟩,⟨(R Z1839 u44 44),(R Z5659 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 Z2789 62),(R Z6743 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z7790 u55 55),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5146 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2048,(R Z5797 u107 107),Z2048,Z2048⟩,⟨(R u62 Z3192 62),(R Z6890 u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4866 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,(R (R Z5422 u93 93) u107 107),Z1381,Z1381⟩,⟨(R u126 Z2394 126),Z6188,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,(R Z7152 u74 74),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z405 1),Z4979,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1704 65),(R (R Z5551 u93 93) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6536 u28 28),Z2647,Z2647⟩,⟨Z3789,(R Z7472 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5094 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R Z5703 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6772,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5165 u20 20) u84 84),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5839 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z6923,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4887 u76 76),Z141,Z141⟩,⟨Z1464,Z5457,Z1464,Z1464⟩,⟨(R (R Z2477 u44 44) u64 64),Z6272,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3641,Z7225,Z3641,Z3641⟩⟩,⟨⟨Z515,(R Z5003 u107 107),Z515,Z515⟩,⟨Z1752,(R (R Z5574 u93 93) u120 120),Z1752,Z1752⟩,⟨Z2669,Z6636,Z2669,Z2669⟩,⟨Z3858,(R (R Z7696 u28 28) u55 55),Z3858,Z3858⟩⟩,⟨⟨Z783,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z783,Z783⟩,⟨Z1949,(R Z5734 u117 117),Z1949,Z1949⟩,⟨(R u121 Z2963 121),(R Z6839 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4339⟩,⟨⟨Z1109,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1109,Z1109⟩,⟨(R Z2212 u44 44),(R Z5950 u55 55),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3359,(R Z6981 u55 55),Z3359,Z3359⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z4914 u20 20) u84 84),Z268,Z268⟩,⟨(R u63 Z1566 63),(R Z5479 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2556 u117 117),Z6360,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,Z7278,Z3691,Z3691⟩⟩,⟨⟨Z612,Z5031,Z612,Z612⟩,⟨(R Z1788 u39 39),Z5609,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6723,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3880,(R Z7749 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5764 u117 117),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u121 Z3046 121),Z6861,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4455 u117 117)⟩,⟨⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R Z2319 u61 61),Z6012,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R Z7048 u74 74),Z3427,Z3427⟩,(R (R Z4809 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4843 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,(R Z5295 u120 120),Z1341,Z1341⟩,⟨(R u62 Z2367 62),(R Z6108 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z7098 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z338 7),(R Z4957 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5518 u93 93) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2612 u122 122),Z6472,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3760,(R (R Z7448 u28 28) u80 80),Z3760,Z3760⟩⟩,⟨⟨Z667,(R (R Z5066 u20 20) u84 84),Z667,Z667⟩,⟨Z1851,(R Z5672 u107 107),Z1851,Z1851⟩,⟨(R u126 Z2816 126),Z6753,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4087 u107 107),Z7801,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z1023,(R (R Z5151 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z2055 u39 39),(R Z5809 u107 107),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z3197 126),(R Z6894 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4871 u76 76) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1389,(R Z5426 u93 93),Z1389,Z1389⟩,⟨(R u63 Z2407 63),Z6208,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3596,(R Z7158 u74 74),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z430 65),(R Z4987 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,(R (R (R Z5556 u93 93) u107 107) u120 120),Z1724,Z1724⟩,⟨Z2657,(R Z6560 u28 28),Z2657,Z2657⟩,⟨Z3806,Z7510,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,(R Z5713 u117 117),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z6784 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z1079,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1079,Z1079⟩,⟨(R Z2131 u107 107),(R Z5854 u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3322,(R Z6931 u55 55),Z3322,Z3322⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4898 u76 76) u117 117) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1472 u61 61),Z5462,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u108 Z2491 108),(R Z6292 u55 55),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3647,(R Z7249 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5009 u120 120),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1756,Z5588,Z1756,Z1756⟩,⟨Z2677,Z6656,Z2677,Z2677⟩,⟨Z3862,Z7713,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5116 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,(R Z5740 u120 120),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4379 u93 93)⟩,⟨⟨Z1121,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1121,Z1121⟩,⟨(R u108 Z2282 108),Z5964,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3382,(R Z6999 u28 28),Z3382,Z3382⟩,(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨⟨Z290,(R (R (R Z4918 u20 20) u84 84) u120 120),Z290,Z290⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5488,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2582,(R Z6400 u55 55),Z2582,Z2582⟩,⟨Z3713,(R (R Z7297 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5623 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6731 u74 74),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3884,(R Z7757 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5133 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5771 u120 120),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z3071,Z6867,Z3071,Z3071⟩,Z4491⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5254 u117 117),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2336,(R Z6029 u74 74),Z2336,Z2336⟩,⟨Z3446,(R Z7056 u74 74),Z3446,Z3446⟩,(R (R Z4815 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4852 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1372,(R Z5303 u117 117),Z1372,Z1372⟩,⟨(R u126 Z2380 126),(R Z6136 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R (R Z7128 u28 28) u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z342 7),(R Z4966 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),(R Z5536 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,(R Z6496 u28 28),Z2633,Z2633⟩,⟨Z3775,(R Z7453 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u108 Z1859 108),Z5680,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2891,Z6757,Z2891,Z2891⟩,⟨(R Z4111 u120 120),Z7825,(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩,⟨⟨Z1038,(R (R Z5155 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2067,Z5818,Z2067,Z2067⟩,⟨(R u126 Z3207 126),(R Z6899 u74 74),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4876 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1421 90),Z5433,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2423 u39 39),(R Z6232 u55 55),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3615,(R (R Z7171 u55 55) u74 74),Z3615,Z3615⟩⟩,⟨⟨(R Z461 u26 26),(R Z4993 u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1736,(R Z5561 u93 93),Z1736,Z1736⟩,⟨Z2661,Z6576,Z2661,Z2661⟩,⟨Z3826,(R Z7538 u55 55),Z3826,Z3826⟩⟩,⟨⟨Z771,(R (R (R Z5103 u20 20) u84 84) u93 93),Z771,Z771⟩,⟨Z1926,(R (R Z5721 u107 107) u117 117),Z1926,Z1926⟩,⟨(R u121 Z2955 121),(R Z6790 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4203⟩,⟨⟨Z1088,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨Z2161,(R (R Z5863 u117 117) u120 120),Z2161,Z2161⟩,⟨Z3333,(R Z6939 u80 80),Z3333,Z3333⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4906 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u62 Z1510 62),(R Z5469 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2509 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R (R Z7256 u28 28) u55 55),Z3661,Z3661⟩⟩,⟨⟨Z548,(R Z5017 u117 117),Z548,Z548⟩,⟨Z1760,(R Z5594 u117 117),Z1760,Z1760⟩,⟨Z2694,Z6684,Z2694,Z2694⟩,⟨Z3868,(R Z7734 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5120 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R u57 Z3021 57),Z6848,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R Z1127 u94 94),(R Z5222 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5980,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3388,(R Z7035 u55 55),Z3388,Z3388⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4924,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1606,(R Z5496 u120 120),Z1606,Z1606⟩,⟨Z2587,Z6416,Z2587,Z2587⟩,⟨Z3733,(R Z7343 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5043 u117 117),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨Z2772,(R Z6735 u74 74),Z2772,Z2772⟩,⟨(R Z3983 u76 76),Z7771,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5138 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5784 u117 117),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z3104,Z6881,Z3104,Z3104⟩,(R Z4543 u120 120)⟩,⟨⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨Z3456,(R Z7060 u74 74),Z3456,Z3456⟩,(R (R Z4820 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4830 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1276 121),(R Z5274 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2354 62),Z6076,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,(R (R Z7071 u74 74) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z308 7),Z4931,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5509 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2599,(R Z6448 u55 55),Z2599,Z2599⟩,⟨Z3741,(R (R Z7413 u28 28) u80 80),Z3741,Z3741⟩⟩,⟨⟨Z652,(R (R (R Z5059 u20 20) u84 84) u93 93),Z652,Z652⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨(R u62 Z2783 62),(R Z6740 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R (R Z4013 u76 76) u107 107),Z7780,(R (R Z4013 u76 76) u107 107),(R (R Z4013 u76 76) u107 107)⟩⟩,⟨⟨Z943,(R (R Z5143 u20 20) u84 84),Z943,Z943⟩,⟨Z2042,(R (R Z5793 u107 107) u120 120),Z2042,Z2042⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6887 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4611 u107 107) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4862 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1377,(R Z5419 u93 93),Z1377,Z1377⟩,⟨(R u126 Z2390 126),Z6172,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3575,(R Z7143 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4975 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6524,Z2643,Z2643⟩,⟨Z3784,(R Z7465 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5091 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 Z1864 108),(R Z5699 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2933 57),Z6766,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7842 u55 55),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5829 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6912,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1455,Z5441,Z1455,Z1455⟩,⟨Z2458,(R Z6256 u28 28),Z2458,Z2458⟩,⟨Z3620,(R (R Z7192 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨Z493,(R Z4999 u120 120),Z493,Z493⟩,⟨Z1746,(R (R Z5569 u93 93) u120 120),Z1746,Z1746⟩,⟨Z2666,Z6604,Z2666,Z2666⟩,⟨Z3835,(R Z7659 u55 55),Z3835,Z3835⟩⟩,⟨⟨Z779,(R (R (R Z5108 u20 20) u84 84) u93 93),Z779,Z779⟩,⟨Z1936,(R Z5728 u117 117),Z1936,Z1936⟩,⟨(R u121 Z2960 121),Z6832,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4243 u120 120)⟩,⟨⟨Z1105,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1105,Z1105⟩,⟨Z2200,Z5918,Z2200,Z2200⟩,⟨Z3351,Z6977,Z3351,Z3351⟩,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4911 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1554,(R Z5476 u107 107),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z6340 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,Z7267,Z3675,Z3675⟩⟩,⟨⟨Z605,(R Z5027 u107 107),Z605,Z605⟩,⟨Z1765,(R Z5605 u120 120),Z1765,Z1765⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6713 u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3877,(R Z7743 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5125 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R (R Z5757 u107 107) u117 117),Z1974,Z1974⟩,⟨(R u57 Z3032 57),Z6856,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4439⟩,⟨⟨(R u7 Z1141 7),Z5235,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,Z6000,Z2310,Z2310⟩,⟨Z3417,(R Z7045 u74 74),Z3417,Z3417⟩,(R (R Z4804 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4840 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5288 u117 117),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2362 62),Z6092,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,(R (R Z7075 u74 74) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z335 7),Z4954,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1654 u94 94),(R Z5515 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2608 u122 122),Z6460,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3756,(R Z7441 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z657,(R (R Z5063 u20 20) u84 84),Z657,Z657⟩,⟨Z1845,Z5661,Z1845,Z1845⟩,⟨(R u62 Z2790 62),(R Z6745 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4063,Z7794,Z4063,Z4063⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5148 u20 20) u84 84) u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2049,(R Z5800 u107 107),Z2049,Z2049⟩,⟨(R u62 Z3193 62),(R (R Z6891 u28 28) u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4868 u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1384,(R Z5423 u93 93),Z1384,Z1384⟩,⟨Z2401,Z6192,Z2401,Z2401⟩,⟨Z3593,(R Z7155 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z424 65),Z4983,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1706,(R (R Z5552 u93 93) u107 107),Z1706,Z1706⟩,⟨Z2649,(R Z6544 u28 28),Z2649,Z2649⟩,⟨Z3801,(R Z7481 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5095 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,(R Z5705 u120 120),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6776,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1076,(R (R Z5166 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5840 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z6924,Z3317,Z3317⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4890 u76 76) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1469 u61 61),Z5458,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6276,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3642,Z7236,Z3642,Z3642⟩⟩,⟨⟨Z519,Z5004,Z519,Z519⟩,⟨Z1753,(R Z5575 u93 93),Z1753,Z1753⟩,⟨Z2671,Z6644,Z2671,Z2671⟩,⟨Z3859,(R Z7704 u55 55),Z3859,Z3859⟩⟩,⟨⟨Z784,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z784,Z784⟩,⟨Z1950,(R Z5735 u120 120),Z1950,Z1950⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6840 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4359 u120 120)⟩,⟨⟨Z1114,(R (R Z5185 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2213 u44 44),Z5956,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3372,Z6990,Z3372,Z3372⟩,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨Z269,(R (R Z4915 u20 20) u84 84),Z269,Z269⟩,⟨(R u63 Z1568 63),Z5482,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2560,Z6368,Z2560,Z2560⟩,⟨Z3707,Z7281,Z3707,Z3707⟩⟩,⟨⟨Z615,(R Z5032 u117 117),Z615,Z615⟩,⟨(R Z1791 u39 39),(R Z5613 u117 117),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2729,Z6725,Z2729,Z2729⟩,⟨Z3881,(R Z7752 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z5130 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5765 u120 120),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u121 Z3048 121),Z6863,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4459 u120 120)⟩,⟨⟨Z1197,Z5247,Z1197,Z1197⟩,⟨(R Z2320 u61 61),Z6020,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3430,(R Z7050 u74 74),Z3430,Z3430⟩,(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4846 u76 76) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1358,(R Z5299 u117 117),Z1358,Z1358⟩,⟨(R u62 Z2368 62),(R (R Z6112 u74 74) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3524,(R Z7112 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z339 7),Z4960,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R Z5519 u93 93),Z1659,Z1659⟩,⟨Z2613,Z6476,Z2613,Z2613⟩,⟨Z3762,(R (R Z7450 u28 28) u80 80),Z3762,Z3762⟩⟩,⟨⟨Z669,(R (R Z5067 u20 20) u84 84),Z669,Z669⟩,⟨(R u108 Z1852 108),(R Z5673 u107 107),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u126 Z2818 126),(R Z6754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4091,Z7810,Z4091,Z4091⟩⟩,⟨⟨Z1025,(R (R Z5152 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u103 Z2057 103),(R (R (R Z5811 u107 107) u117 117) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z3198 126),(R Z6895 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1390,(R (R Z5427 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u63 Z2411 63),Z6212,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3610,(R Z7161 u74 74),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z431 65),Z4989,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1726,(R (R Z5557 u93 93) u107 107),Z1726,Z1726⟩,⟨Z2658,(R Z6564 u28 28),Z2658,Z2658⟩,⟨Z3808,Z7520,Z3808,Z3808⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5714 u120 120),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6785 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4195⟩,⟨⟨Z1081,(R (R Z5170 u20 20) u84 84),Z1081,Z1081⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨Z3323,(R (R Z6936 u28 28) u80 80),Z3323,Z3323⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4899 u76 76) u117 117),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1473 u61 61),Z5466,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2497 108),(R Z6300 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3649,(R Z7252 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5010,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1757,(R Z5589 u107 107),Z1757,Z1757⟩,⟨Z2678,Z6664,Z2678,Z2678⟩,⟨Z3863,Z7716,Z3863,Z3863⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5117 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R Z1123 u94 94),Z5212,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2285 108),Z5968,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z4919 u20 20) u84 84),Z293,Z293⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5490 u117 117),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2584,Z6404,Z2584,Z2584⟩,⟨Z3716,(R Z7298 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z623,(R Z5038 u117 117),Z623,Z623⟩,⟨Z1818,Z5625,Z1818,Z1818⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6732 u74 74),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3885,(R Z7761 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5775 u117 117),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6869,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4499 u117 117)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5255 u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2339,(R Z6032 u74 74),Z2339,Z2339⟩,⟨Z3451,(R Z7057 u74 74),Z3451,Z3451⟩,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4853 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1373,(R Z5304 u120 120),Z1373,Z1373⟩,⟨(R u126 Z2382 126),(R Z6144 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R (R Z7132 u28 28) u74 74),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z343 7),(R Z4967 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1689 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u55 55),Z6500,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3776,(R Z7456 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z5071 u20 20) u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1860,Z5685,Z1860,Z1860⟩,⟨Z2897,Z6759,Z2897,Z2897⟩,⟨(R (R Z4121 u20 20) u84 84),Z7830,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨Z1044,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1044,Z1044⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5819 u117 117),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6900 u55 55) u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4877 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1424 90),(R Z5434 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u103 Z2429 103),(R Z6236 u80 80),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3616,(R (R Z7172 u55 55) u74 74),Z3616,Z3616⟩⟩,⟨⟨Z462,Z4994,Z462,Z462⟩,⟨Z1740,(R (R Z5562 u93 93) u117 117),Z1740,Z1740⟩,⟨Z2662,Z6580,Z2662,Z2662⟩,⟨Z3827,(R Z7592 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z773,(R (R (R Z5104 u20 20) u84 84) u93 93),Z773,Z773⟩,⟨Z1928,(R (R Z5722 u107 107) u120 120),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6791 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4215⟩,⟨⟨Z1093,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1093,Z1093⟩,⟨(R Z2162 u44 44),(R Z5866 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3335,Z6957,Z3335,Z3335⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R Z4907 u20 20) u84 84) u93 93),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u62 Z1515 62),(R Z5470 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2512 57),(R Z6316 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7257,Z3663,Z3663⟩⟩,⟨⟨Z551,(R Z5018 u120 120),Z551,Z551⟩,⟨Z1761,(R Z5595 u120 120),Z1761,Z1761⟩,⟨Z2695,(R Z6688 u55 55),Z2695,Z2695⟩,⟨Z3873,(R Z7736 u28 28),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5121 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,(R (R Z5747 u117 117) u120 120),Z1969,Z1969⟩,⟨(R u57 Z3022 57),Z6849,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R Z1128 u94 94),(R Z5227 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5984,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3390,(R Z7036 u55 55),Z3390,Z3390⟩,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4925,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1614,Z5497,Z1614,Z1614⟩,⟨Z2589,Z6424,Z2589,Z2589⟩,⟨Z3735,(R Z7357 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5045,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1824,Z5632,Z1824,Z1824⟩,⟨(R u62 Z2774 62),(R Z6736 u74 74),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R Z3991 u76 76),Z7773,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩,⟨⟨Z917,(R (R (R Z5139 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5789 u107 107),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u108 Z3107 108),(R Z6883 u55 55),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4579 u120 120)⟩,⟨⟨(R u57 Z1248 57),(R Z5264 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,Z6056,Z2346,Z2346⟩,⟨Z3458,(R Z7061 u74 74),Z3458,Z3458⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4832 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1277 121),Z5275,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2356 62),Z6080,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3489,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z311 7),Z4935,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1637,(R Z5511 u93 93),Z1637,Z1637⟩,⟨Z2602,Z6452,Z2602,Z2602⟩,⟨Z3742,(R Z7431 u80 80),Z3742,Z3742⟩⟩,⟨⟨Z653,(R (R Z5060 u20 20) u84 84),Z653,Z653⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨(R u62 Z2786 62),(R Z6741 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7781 u55 55),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨Z958,(R (R (R Z5144 u20 20) u84 84) u117 117),Z958,Z958⟩,⟨Z2044,(R Z5794 u107 107),Z2044,Z2044⟩,⟨(R u62 Z3190 62),(R Z6888 u74 74),(R u62 Z3190 62),(R u62 Z3190 62)⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4864 u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1378,(R Z5420 u93 93),Z1378,Z1378⟩,⟨(R u126 Z2391 126),(R Z6176 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,(R Z7146 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4976 u93 93) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),(R (R Z5548 u93 93) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6532 u55 55),Z2645,Z2645⟩,⟨Z3786,(R Z7466 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5092 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1867,Z5700,Z1867,Z1867⟩,⟨(R u57 Z2935 57),(R Z6769 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4151 u20 20) u84 84),Z7846,(R (R Z4151 u20 20) u84 84),(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R (R Z5832 u117 117) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),Z6920,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1458,Z5454,Z1458,Z1458⟩,⟨Z2463,Z6260,Z2463,Z2463⟩,⟨Z3633,(R Z7193 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z503,Z5000,Z503,Z503⟩,⟨Z1749,(R Z5570 u93 93),Z1749,Z1749⟩,⟨Z2667,(R Z6628 u55 55),Z2667,Z2667⟩,⟨Z3839,Z7680,Z3839,Z3839⟩⟩,⟨⟨Z780,(R (R (R Z5109 u20 20) u84 84) u93 93),Z780,Z780⟩,⟨Z1937,(R Z5729 u120 120),Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6834,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4315 u93 93)⟩,⟨⟨Z1106,(R (R Z5181 u20 20) u84 84),Z1106,Z1106⟩,⟨Z2206,Z5926,Z2206,Z2206⟩,⟨Z3352,Z6979,Z3352,Z3352⟩,(R (R (R Z4761 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4912 u20 20) u84 84) u107 107),Z247,Z247⟩,⟨(R u63 Z1557 63),(R (R Z5477 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2547 121),(R (R Z6348 u55 55) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,Z7273,Z3677,Z3677⟩⟩,⟨⟨Z606,Z5029,Z606,Z606⟩,⟨Z1773,Z5606,Z1773,Z1773⟩,⟨(R Z2716 u84 84),Z6715,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3878,(R Z7746 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5127 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R (R Z5758 u107 107) u120 120),Z1975,Z1975⟩,⟨(R u57 Z3033 57),Z6857,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4443⟩,⟨⟨(R u7 Z1143 7),Z5236,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2316 u61 61),Z6004,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,(R Z7046 u74 74),Z3422,Z3422⟩,(R Z4805 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4841 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5289 u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2364 62),(R Z6100 u55 55),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,(R (R Z7080 u74 74) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z336 7),Z4955,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5516 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2610 u122 122),Z6464,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3758,(R (R Z7444 u28 28) u80 80),Z3758,Z3758⟩⟩,⟨⟨Z663,(R (R (R Z5064 u20 20) u84 84) u107 107),Z663,Z663⟩,⟨(R u108 Z1846 108),Z5664,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2792 62),(R Z6746 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z4067 u93 93),(R Z7796 u55 55),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5149 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2050,(R (R Z5804 u107 107) u120 120),Z2050,Z2050⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6892 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4869 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1386,(R Z5424 u93 93),Z1386,Z1386⟩,⟨Z2402,(R Z6196 u28 28),Z2402,Z2402⟩,⟨Z3594,(R Z7156 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z427 65),Z4984,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,(R (R Z5553 u93 93) u107 107),Z1712,Z1712⟩,⟨Z2652,(R Z6548 u28 28),Z2652,Z2652⟩,⟨Z3803,(R Z7486 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5096 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1893 u39 39),Z5709,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z2941 57),(R Z6782 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨Z1077,(R (R Z5167 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z5841,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z6925,Z3318,Z3318⟩,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z4891 u76 76) u120 120),Z163,Z163⟩,⟨(R Z1470 u61 61),(R Z5460 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u108 Z2485 108),Z6284,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3644,Z7246,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5005,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1754,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1754,Z1754⟩,⟨Z2672,Z6648,Z2672,Z2672⟩,⟨Z3860,Z7705,Z3860,Z3860⟩⟩,⟨⟨Z811,(R (R (R Z5113 u20 20) u84 84) u93 93),Z811,Z811⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4371 u93 93)⟩,⟨⟨Z1115,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1115,Z1115⟩,⟨(R u108 Z2279 108),(R Z5957 u74 74),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,(R Z6992 u28 28),Z3373,Z3373⟩,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z4916 u20 20) u84 84),Z270,Z270⟩,⟨(R u63 Z1572 63),(R Z5485 u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2576,Z6380,Z2576,Z2576⟩,⟨Z3708,Z7285,Z3708,Z3708⟩⟩,⟨⟨Z618,(R Z5033 u120 120),Z618,Z618⟩,⟨Z1794,(R Z5617 u107 107),Z1794,Z1794⟩,⟨Z2738,Z6726,Z2738,Z2738⟩,⟨Z3882,(R (R Z7753 u28 28) u55 55),Z3882,Z3882⟩⟩,⟨⟨Z897,(R (R Z5131 u20 20) u84 84),Z897,Z897⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5766,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u121 Z3059 121),Z6864,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4471⟩,⟨⟨(R Z1203 u20 20),Z5250,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2321 u61 61),Z6024,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,(R Z7051 u74 74),Z3437,Z3437⟩,(R (R Z4813 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4849 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1364 u28 28),(R Z5300 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2370,(R Z6124 u74 74),Z2370,Z2370⟩,⟨Z3527,(R Z7113 u74 74),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z340 7),(R Z4963 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z5532 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6484,Z2623,Z2623⟩,⟨Z3763,(R (R Z7451 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨Z676,(R (R Z5068 u20 20) u84 84),Z676,Z676⟩,⟨(R u108 Z1853 108),(R Z5675 u107 107),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6755,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z4099,(R Z7817 u55 55),Z4099,Z4099⟩⟩,⟨⟨Z1027,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1027,Z1027⟩,⟨(R u103 Z2058 103),(R (R Z5812 u107 107) u117 117),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 Z3201 126),(R Z6896 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R u63 Z2413 63),Z6216,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3613,(R Z7165 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R Z436 u74 74),Z4991,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1729,(R Z5559 u93 93),Z1729,Z1729⟩,⟨Z2659,(R (R Z6568 u28 28) u55 55),Z2659,Z2659⟩,⟨Z3809,(R Z7522 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5100 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6786 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4197 u93 93)⟩,⟨⟨Z1082,(R (R Z5172 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2157 u44 44),(R (R Z5857 u117 117) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3326,(R Z6937 u80 80),Z3326,Z3326⟩,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4901 u76 76) u120 120),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u62 Z1504 62),Z5467,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2504 u80 80),(R Z6304 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3651,(R Z7254 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5013,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1758,Z5590,Z1758,Z1758⟩,⟨Z2680,(R Z6672 u55 55),Z2680,Z2680⟩,⟨Z3864,Z7725,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1962,(R Z5743 u117 117),Z1962,Z1962⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6846 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4391 u93 93)⟩,⟨⟨(R Z1124 u94 94),Z5216,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5972 u80 80),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3385,(R Z7026 u55 55),Z3385,Z3385⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4922,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5491 u120 120),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2585,Z6408,Z2585,Z2585⟩,⟨Z3719,(R Z7299 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z625,(R Z5039 u120 120),Z625,Z625⟩,⟨Z1819,Z5626,Z1819,Z1819⟩,⟨(R Z2744 u61 61),(R (R Z6733 u74 74) u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3886,(R (R Z7768 u28 28) u55 55),Z3886,Z3886⟩⟩,⟨⟨Z909,(R (R (R Z5135 u20 20) u84 84) u120 120),Z909,Z909⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5777,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6875,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4523⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z5256,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨Z3454,(R (R Z7058 u28 28) u74 74),Z3454,Z3454⟩,(R (R Z4818 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4855 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1374,(R (R Z5307 u117 117) u120 120),Z1374,Z1374⟩,⟨(R u126 Z2384 126),(R Z6148 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,(R (R Z7135 u28 28) u74 74),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z344 7),(R Z4968 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1692 65),(R (R Z5539 u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u55 55),Z6508,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3778,(R Z7459 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u108 Z1861 108),Z5693,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2899 u55 55) u64 64),Z6762,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7831 u55 55),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨Z1046,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨Z2083,(R Z5820 u120 120),Z2083,Z2083⟩,⟨(R u63 Z3230 63),Z6905,(R u63 Z3230 63),(R u63 Z3230 63)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4878 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1433 90),Z5435,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6244,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3617,(R Z7173 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R Z464 u26 26),Z4995,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1741,(R (R Z5563 u93 93) u120 120),Z1741,Z1741⟩,⟨Z2663,Z6584,Z2663,Z2663⟩,⟨Z3829,(R Z7604 u55 55),Z3829,Z3829⟩⟩,⟨⟨Z774,(R (R (R Z5105 u20 20) u84 84) u93 93),Z774,Z774⟩,⟨Z1929,(R Z5723 u107 107),Z1929,Z1929⟩,⟨(R u121 Z2957 121),Z6823,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4219 u107 107)⟩,⟨⟨Z1100,(R (R Z5176 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u108 Z2164 108),(R (R Z5869 u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3337,Z6974,Z3337,Z3337⟩,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4908 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 Z1516 62),Z5471,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2518 57),(R Z6324 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7263,Z3670,Z3670⟩⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨Z1762,Z5600,Z1762,Z1762⟩,⟨Z2700,(R Z6705 u55 55),Z2700,Z2700⟩,⟨Z3874,(R Z7738 u28 28),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5122 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,(R Z5748 u117 117),Z1971,Z1971⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6851,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4427⟩,⟨⟨(R u7 Z1132 7),(R Z5228 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z5988,Z2295,Z2295⟩,⟨Z3412,(R Z7037 u74 74),Z3412,Z3412⟩,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4927,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1620,Z5501,Z1620,Z1620⟩,⟨Z2593,Z6428,Z2593,Z2593⟩,⟨Z3737,(R Z7359 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5051 u117 117) u120 120),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R u62 Z2777 62),(R Z6737 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R (R Z3995 u76 76) u93 93),Z7774,(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5140 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u103 Z2024 103),(R Z5790 u107 107),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u108 Z3116 108),(R Z6884 u74 74),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z5265 u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2347,Z6060,Z2347,Z2347⟩,⟨Z3469,(R Z7063 u74 74),Z3469,Z3469⟩,(R (R (R Z4823 u76 76) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4836 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z1316 90),(R Z5283 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2358 62),Z6084,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,(R (R Z7073 u74 74) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z314 7),(R Z4952 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1650,(R (R Z5512 u93 93) u107 107),Z1650,Z1650⟩,⟨Z2605,(R Z6453 u28 28),Z2605,Z2605⟩,⟨Z3750,(R (R Z7434 u28 28) u80 80),Z3750,Z3750⟩⟩,⟨⟨Z654,(R (R Z5061 u20 20) u84 84),Z654,Z654⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨(R u62 Z2787 62),(R Z6742 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z4023 u76 76),Z7789,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z5145 u20 20) u84 84) u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2047,(R Z5796 u107 107),Z2047,Z2047⟩,⟨(R u62 Z3191 62),(R Z6889 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4865 u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1379,(R Z5421 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2393 126),Z6184,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,(R Z7147 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z404 1),(R Z4977 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1701 65),(R Z5549 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z6533 u28 28),Z2646,Z2646⟩,⟨Z3787,(R Z7469 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R (R Z5702 u117 117) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z6770,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7848 u55 55),(R (R (R Z4155 u20 20) u84 84) u107 107),(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z5833 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R Z6922 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4886 u76 76) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,Z5456,Z1461,Z1461⟩,⟨(R (R Z2475 u44 44) u64 64),Z6268,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3637,(R Z7200 u80 80),Z3637,Z3637⟩⟩,⟨⟨Z514,Z5002,Z514,Z514⟩,⟨Z1750,(R (R Z5573 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2668,Z6632,Z2668,Z2668⟩,⟨Z3854,(R Z7688 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z782,(R (R (R Z5110 u20 20) u84 84) u93 93),Z782,Z782⟩,⟨Z1948,Z5730,Z1948,Z1948⟩,⟨(R u121 Z2962 121),Z6837,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4319⟩,⟨⟨Z1108,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨Z2207,Z5934,Z2207,Z2207⟩,⟨Z3353,Z6980,Z3353,Z3353⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4913 u20 20) u84 84),Z267,Z267⟩,⟨(R u63 Z1560 63),(R (R Z5478 u107 107) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2548 121),Z6352,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7276,Z3689,Z3689⟩⟩,⟨⟨Z609,Z5030,Z609,Z609⟩,⟨(R Z1787 u39 39),(R Z5608 u107 107),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6716 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3879,(R (R Z7747 u28 28) u55 55),Z3879,Z3879⟩⟩,⟨⟨Z864,(R (R Z5128 u20 20) u84 84),Z864,Z864⟩,⟨Z1976,(R Z5759 u107 107),Z1976,Z1976⟩,⟨(R u57 Z3034 57),Z6858,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4447⟩,⟨⟨(R u7 Z1146 7),(R Z5244 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2318 u61 61),Z6008,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R Z7047 u74 74),Z3425,Z3425⟩,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5292,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u62 Z2365 62),(R Z6104 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R Z7086 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z337 7),Z4956,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5517 u93 93) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2611 u122 122),Z6468,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3759,(R (R Z7446 u28 28) u80 80),Z3759,Z3759⟩⟩,⟨⟨Z666,(R (R Z5065 u20 20) u84 84),Z666,Z666⟩,⟨(R u108 Z1849 108),Z5666,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2815 126),(R (R Z6747 u55 55) u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4071,Z7798,Z4071,Z4071⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5150 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2052 u39 39),(R Z5805 u107 107),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 Z3195 126),(R Z6893 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4870 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1387,(R Z5425 u93 93),Z1387,Z1387⟩,⟨(R u63 Z2404 63),Z6200,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3595,(R (R Z7157 u55 55) u74 74),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z428 65),Z4985,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1723,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1723,Z1723⟩,⟨Z2655,(R Z6552 u28 28),Z2655,Z2655⟩,⟨Z3805,(R (R Z7488 u55 55) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5097 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1897 u39 39),Z5710,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z2945 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨Z1078,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1078,Z1078⟩,⟨(R u121 Z2128 121),(R (R Z5847 u117 117) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6926,Z3319,Z3319⟩,(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4892 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1471 u61 61),(R Z5461 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u108 Z2486 108),Z6288,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3645,(R Z7248 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z5008 u117 117),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1755,Z5587,Z1755,Z1755⟩,⟨Z2674,(R Z6652 u55 55),Z2674,Z2674⟩,⟨Z3861,Z7707,Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5115 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R Z5739 u117 117),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4377 u93 93)⟩,⟨⟨Z1118,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R u108 Z2280 108),(R Z5960 u74 74),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3380,(R Z6998 u28 28),Z3380,Z3380⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z271,(R (R (R Z4917 u20 20) u84 84) u117 117),Z271,Z271⟩,⟨Z1574,Z5486,Z1574,Z1574⟩,⟨Z2581,Z6392,Z2581,Z2581⟩,⟨Z3710,(R Z7292 u55 55),Z3710,Z3710⟩⟩,⟨⟨Z620,Z5034,Z620,Z620⟩,⟨(R u103 Z1797 103),(R Z5619 u107 107),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2740 u55 55) u61 61),Z6729,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3883,(R Z7756 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5132 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5770 u117 117),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6866,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4475⟩,⟨⟨(R Z1205 u20 20),Z5252,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2334,(R Z6028 u55 55),Z2334,Z2334⟩,⟨Z3443,(R Z7054 u74 74),Z3443,Z3443⟩,(R (R Z4814 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4850 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R u126 Z2377 126),(R (R Z6132 u28 28) u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,(R Z7126 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z341 7),Z4964,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1666 1),(R Z5534 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z6492 u55 55),Z2629,Z2629⟩,⟨Z3764,(R (R (R Z7452 u28 28) u55 55) u80 80),Z3764,Z3764⟩⟩,⟨⟨Z677,(R (R (R Z5069 u20 20) u84 84) u117 117),Z677,Z677⟩,⟨(R u108 Z1858 108),(R Z5678 u107 107),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2890,Z6756,Z2890,Z2890⟩,⟨(R Z4107 u117 117),Z7824,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z1032,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1032,Z1032⟩,⟨(R u103 Z2061 103),Z5817,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u126 Z3202 126),(R Z6898 u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4874 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1393,Z5431,Z1393,Z1393⟩,⟨(R u63 Z2417 63),Z6224,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3614,(R Z7170 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z453,Z4992,Z453,Z453⟩,⟨Z1735,(R Z5560 u93 93),Z1735,Z1735⟩,⟨Z2660,Z6572,Z2660,Z2660⟩,⟨Z3823,Z7536,Z3823,Z3823⟩⟩,⟨⟨Z770,(R (R (R Z5102 u20 20) u84 84) u93 93),Z770,Z770⟩,⟨Z1925,(R Z5719 u107 107),Z1925,Z1925⟩,⟨(R u121 Z2954 121),(R Z6788 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4199 u93 93)⟩,⟨⟨Z1087,(R (R Z5173 u20 20) u84 84),Z1087,Z1087⟩,⟨(R Z2159 u44 44),(R Z5860 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4904 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 Z1509 62),Z5468,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,(R Z6308 u80 80),Z2507,Z2507⟩,⟨Z3658,(R Z7255 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z547,Z5014,Z547,Z547⟩,⟨Z1759,Z5592,Z1759,Z1759⟩,⟨Z2683,Z6680,Z2683,Z2683⟩,⟨Z3866,(R Z7733 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5119 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z5744 u120 120),Z1963,Z1963⟩,⟨(R u57 Z3020 57),(R (R Z6847 u28 28) u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4393 u93 93)⟩,⟨⟨(R Z1126 u94 94),Z5220,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5976,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3386,Z7029,Z3386,Z3386⟩,(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4923 u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5492,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2586,(R Z6412 u28 28),Z2586,Z2586⟩,⟨Z3722,(R Z7300 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨Z1821,(R Z5629 u120 120),Z1821,Z1821⟩,⟨(R (R Z2745 u55 55) u61 61),(R Z6734 u74 74),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),Z7769,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5136 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5783 u117 117) u120 120),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6876,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5260,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2344,(R Z6044 u80 80),Z2344,Z2344⟩,⟨Z3455,(R Z7059 u74 74),Z3455,Z3455⟩,(R (R Z4819 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4856 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,(R Z5308 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R Z6152 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,(R Z7137 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z387,(R Z4971 u93 93),Z387,Z387⟩,⟨(R u65 Z1694 65),(R (R Z5542 u93 93) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z6512,Z2640,Z2640⟩,⟨Z3780,(R Z7461 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5089 u20 20) u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u108 Z1862 108),(R Z5695 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z6763 u55 55),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7832 u55 55),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨Z1047,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z5821,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6909,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4879 u76 76) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5437,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3618,Z7179,Z3618,Z3618⟩⟩,⟨⟨(R Z465 u26 26),Z4996,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1743,(R Z5566 u93 93),Z1743,Z1743⟩,⟨Z2664,Z6592,Z2664,Z2664⟩,⟨Z3830,Z7641,Z3830,Z3830⟩⟩,⟨⟨Z776,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z776,Z776⟩,⟨Z1931,Z5725,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6826,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4227⟩,⟨⟨Z1101,(R (R Z5178 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u108 Z2173 108),Z5890,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3339,Z6975,Z3339,Z3339⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4909 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1520 62),(R Z5473 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),(R Z6328 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,Z7265,Z3671,Z3671⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5023 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1763,Z5601,Z1763,Z1763⟩,⟨Z2706,(R Z6708 u55 55),Z2706,Z2706⟩,⟨Z3875,(R Z7739 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R Z5750 u120 120),Z1972,Z1972⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6854,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4431⟩,⟨⟨(R u7 Z1135 7),(R Z5229 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2297,(R Z5992 u28 28),Z2297,Z2297⟩,⟨Z3413,(R Z7042 u74 74),Z3413,Z3413⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4929,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5503 u117 117) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2596,Z6432,Z2596,Z2596⟩,⟨Z3738,(R Z7360 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5052 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1828,(R Z5640 u120 120),Z1828,Z1828⟩,⟨(R u62 Z2780 62),(R (R Z6738 u28 28) u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z3999 u76 76),(R Z7775 u55 55),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5141 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2030,(R Z5791 u107 107),Z2030,Z2030⟩,⟨(R u108 Z3117 108),(R Z6885 u74 74),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4599 u107 107)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5266,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2348,(R Z6064 u28 28),Z2348,Z2348⟩,⟨Z3470,(R Z7065 u74 74),Z3470,Z3470⟩,(R (R Z4824 u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26106 ok26106)
