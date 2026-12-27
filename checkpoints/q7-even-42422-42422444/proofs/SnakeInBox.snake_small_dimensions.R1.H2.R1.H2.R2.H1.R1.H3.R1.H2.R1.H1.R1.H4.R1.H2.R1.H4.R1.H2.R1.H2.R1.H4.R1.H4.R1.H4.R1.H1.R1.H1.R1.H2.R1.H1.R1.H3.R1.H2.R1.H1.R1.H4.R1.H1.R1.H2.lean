import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s28271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112156226453544) (lf 57349) (lf 57349)) (node (lf 1080969475564880016) (lf 126458065109076) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885013) (lf 8191327228716233981974) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 3288604689) (lf 8265105215404137693238) (lf 3288604689) (lf 3288604689)) (node (lf 11732412989545260630046) (lf 1130484879457419272) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 909831590682116158) (lf 15504007363) (lf 15504007363)) (lf 3408193)) (node (node (lf 85232590957989897477251082) (lf 16643981370) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5973286981) (lf 138001460477984) (lf 5973286981) (lf 5973286981)) (lf 16175177933) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 8634085142770878251080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396644405983100600336) (lf 999900281473581064) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 7986667575) (lf 10469457948))) (node (node (node (lf 4630585349) (lf 819240) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 1117010363385938006) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 8191210137324945391642) (lf 6241869909) (lf 6241869909)) (lf 3277077)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389105) (lf 765688910721662988) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726957799) (lf 130857454469230) (lf 135805726957799) (lf 135805726957799)) (lf 3244369)) (node (node (lf 33537319477269) (lf 8265096213702441074752) (lf 33537319477269) (lf 33537319477269)) (node (lf 58829979623499) (lf 138001058709546) (lf 58829979623499) (lf 58829979623499)) (lf 1080995317913796814) (lf 864791188308672523)) (node (node (lf 10994736881380318601226) (lf 8486457149184428113996) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 102762974726248130400632900) (lf 828755799320117260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410315055288) (lf 8855337961075482624028))) (node (node (node (lf 352267) (lf 7527136373262611120182) (lf 352267) (lf 352267)) (node (lf 9076653869361651826838) (lf 15704342618) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 999906875724562464) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 10256632915856606773254) (lf 1080973869248479290) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 1130507970007253012) (lf 15235375299) (lf 15235375299)) (lf 136355549880550) (lf 3473755)) (node (node (lf 4228128799) (lf 123158187999296) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 138001461477438) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919587504) (lf 6711623691)) (node (node (lf 4228243499) (lf 123158993305676) (lf 4228243499) (lf 4228243499)) (node (lf 14967054551) (lf 7969687075554907602964) (lf 14967054551) (lf 14967054551)) (lf 2105595) (lf 8634031075386093895708))) (node (node (node (lf 81605370723245044590002182) (lf 7896125297933001785398) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 94905178124558541550665754) (lf 1117021358502264932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018337) (lf 999900283755282474) (lf 53332690018337) (lf 53332690018337)) (lf 3260715)) (node (node (lf 12416360585) (lf 14227767354) (lf 12416360585) (lf 12416360585)) (node (lf 116561655931074) (lf 1130534358420930582) (lf 116561655931074) (lf 116561655931074)) (lf 131407411765419) (lf 3408231)) (node (node (lf 53330676293661) (lf 954873078205808712) (lf 53330676293661) (lf 53330676293661)) (node (lf 909391) (lf 1130525565817438282) (lf 909391) (lf 909391)) (lf 2023603) (lf 7822239228152575868956)) (node (node (lf 1450033) (lf 9150548947436481200212) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 828753600967917590) (lf 53332287332425) (lf 53332287332425)) (lf 3195139) (lf 1053928081826021404)))) (node (node (node (node (lf 548869) (lf 13690830888) (lf 548869) (lf 548869)) (node (lf 12282388627) (lf 131955623329876) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 855768595756744730) (lf 16711885001) (lf 16711885001)) (lf 3260685)) (node (node (lf 11879456909) (lf 1008906378532306998) (lf 11879456909) (lf 11879456909)) (node (lf 105565935550622) (lf 1130494775062216712) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603345246266892386) (lf 1071961177267748926) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3547567)) (node (node (lf 86871888846994) (lf 900825485301841984) (lf 86871888846994) (lf 86871888846994)) (node (lf 14564270277) (lf 16846225440) (lf 14564270277) (lf 14564270277)) (lf 62129856929895) (lf 3187075)) (node (node (lf 127005875364007) (lf 1080973869248708680) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 1044942874816839688) (lf 5839167571) (lf 5839167571)) (lf 16577781975) (lf 864776896402423836))) (node (node (node (lf 73735) (lf 16107044904) (lf 73735) (lf 73735)) (node (lf 101717107957927) (lf 9150666042126304673878) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 972870983906312224) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 105559156588602) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922736) (lf 909804098395127820) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257831) (lf 1044953873557159998) (lf 15638257831) (lf 15638257831)) (lf 3375445)) (node (node (lf 85837127663780156267462668) (lf 116561118134336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291179273090748661770) (lf 1130522265135022122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1076488969238724782) (lf 475143)) (node (node (lf 11879669901) (lf 116561923440716) (lf 11879669901) (lf 11879669901)) (node (lf 119311307530437) (lf 909828289194442764) (lf 119311307530437) (lf 119311307530437)) (lf 1007723) (lf 7896125283639350624284))) (node (node (node (lf 81000833945388945089052676) (lf 864791190724673590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711622839) (lf 1053965465221365856) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756454942) (lf 999917870841004064) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326241)) (node (node (lf 84023517546408279781031942) (lf 963882476215304250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 1130534358286712852) (lf 55530505183301) (lf 55530505183301)) (lf 136355549880520) (lf 3318163)) (node (node (lf 6375596059) (lf 128655746220096) (lf 6375596059) (lf 6375596059)) (node (lf 121509793849485) (lf 138003608961118) (lf 121509793849485) (lf 121509793849485)) (lf 1007735) (lf 819211)) (node (node (lf 7449600047) (lf 13691027532) (lf 7449600047) (lf 7449600047)) (node (lf 14967038163) (lf 127555698065428) (lf 14967038163) (lf 14967038163)) (lf 2105565) (lf 963856088875843612))) (node (node (node (lf 1433759) (lf 8486421108292781178934) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 16643981412) (lf 4362575931) (lf 4362575931)) (node (lf 141302345490649) (lf 909828291610361904) (lf 141302345490649) (lf 141302345490649)) (lf 3260721)) (node (node (lf 101165137297544) (lf 123151745499194) (lf 101165137297544) (lf 101165137297544)) (node (lf 14430052547) (lf 1130500273828397082) (lf 14430052547) (lf 14430052547)) (lf 9224435015574619766954) (lf 3309935)) (node (node (lf 87046201075363972919820304) (lf 9150539933640156676168) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1695947) (lf 1130534362850115672) (lf 1695947) (lf 1695947)) (lf 1859763) (lf 819740900799725596)) (node (node (lf 62126769446953) (lf 1080980466318393428) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449987498056) (lf 8191147084731138834454) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3285391) (lf 128653330300956)))) (node (node (node (node (lf 286739) (lf 1008923970718318632) (lf 286739) (lf 286739)) (node (lf 12349489300) (lf 1080981565830021206) (lf 12349489300) (lf 12349489300)) (node (lf 52232909905947) (lf 7010555466210603302938) (lf 52232909905947) (lf 52232909905947)) (lf 3211535)) (node (node (lf 1543675923) (lf 12214550582) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 1130507969201946632) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 127556503666756) (lf 61029808365607) (lf 61029808365607)) (lf 3342661)) (node (node (lf 1286173) (lf 7822338327135587500096) (lf 1286173) (lf 1286173)) (node (lf 14564270217) (lf 138001058676774) (lf 14564270217) (lf 14564270217)) (lf 110620845065368920025317422) (lf 3416479)) (node (node (lf 126456052433063) (lf 128656283091016) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (lf 1693419988264583256) (lf 8855301932278463594524))) (node (node (node (lf 9740061023700435124228) (lf 918834384642457654) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015642841239) (lf 1053965465221333082) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241755165) (lf 118759604551712) (lf 6241755165) (lf 6241755165)) (lf 3195163)) (node (node (lf 1220755) (lf 1116998268757737530) (lf 1220755) (lf 1220755)) (node (lf 1614019) (lf 1130534357749841932) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1044953873959813188) (lf 16040911015) (lf 16040911015)) (lf 3490133)) (node (node (lf 86321998758028) (lf 117660629778496) (lf 86321998758028) (lf 86321998758028)) (node (lf 113263389532354) (lf 138001058758704) (lf 113263389532354) (lf 113263389532354)) (lf 7584210993) (lf 12885426187)) (node (node (lf 1941645) (lf 117661435084876) (lf 1941645) (lf 1941645)) (node (lf 972894631594852500) (lf 1044939576550342668) (lf 972894631594852500) (lf 972894631594852500)) (lf 1007725) (lf 8633995046589074866204))) (node (node (node (lf 112160656195725) (lf 7896107283534492270646) (lf 112160656195725) (lf 112160656195725)) (node (lf 1581241) (lf 126458870415456) (lf 1581241) (lf 1581241)) (node (lf 123160269340878) (lf 882806693175001126) (lf 123160269340878) (lf 123160269340878)) (lf 3260711)) (node (node (lf 14429905047) (lf 1053954470104891450) (lf 14429905047) (lf 14429905047)) (node (lf 97926090784102505085681668) (lf 1130496975025029142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 59930564976683) (lf 3490145)) (node (node (lf 10671579287) (lf 918844281186779208) (lf 10671579287) (lf 10671579287)) (node (lf 990904631520952460) (lf 1130514569895690302) (lf 990904631520952460) (lf 990904631520952460)) (lf 1007699) (lf 819740897712603164)) (node (node (lf 16040468655) (lf 128656551526476) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 828747003898052630) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018081) (lf 1008892084881145884))) (node (node (node (lf 1187857) (lf 954863182601158710) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 9150666053121420951658) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668572) (lf 1071957878195994672) (lf 140752589668572) (lf 140752589668572)) (lf 3522871)) (node (node (lf 118759605043336) (lf 123152013983802) (lf 118759605043336) (lf 118759605043336)) (node (lf 15503909065) (lf 1130514567479771162) (lf 15503909065) (lf 15503909065)) (lf 7315742821) (lf 3482023)) (node (node (lf 6644097059) (lf 8634040106774604464200) (lf 6644097059) (lf 6644097059)) (node (lf 1958095) (lf 828747002958528520) (lf 1958095) (lf 1958095)) (lf 958565) (lf 918820090991296540)) (node (node (lf 91882494649641645491159056) (lf 8634085149367948017748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930391) (lf 972878684648833046) (lf 136904298930391) (lf 136904298930391)) (lf 3482023) (lf 1116992771199516712)))) (node (node (node (node (lf 1597587) (lf 123152013983784) (lf 1597587) (lf 1597587)) (node (lf 30239992635415) (lf 8634085150467459645526) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 909828290133966874) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326223)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 35738221944865) (lf 1130534357481406472) (lf 35738221944865) (lf 35738221944865)) (node (lf 1612353544697692198) (lf 127557845844056) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3342667)) (node (node (lf 51129505521691) (lf 8633995066380284166208) (lf 51129505521691) (lf 51129505521691)) (node (lf 128107668906121) (lf 1130525563401519142) (lf 128107668906121) (lf 128107668906121)) (lf 132507192090831) (lf 3383707)) (node (node (lf 162730942472200) (lf 7896161338824648720460) (lf 162730942472200) (lf 162730942472200)) (node (lf 963886882651390098) (lf 7453178237092054122508) (lf 963886882651390098) (lf 963886882651390098)) (lf 136905775456473) (lf 7896107269240841109532))) (node (node (node (lf 13490069641) (lf 100062269489206) (lf 13490069641) (lf 13490069641)) (node (lf 7010591510958326464662) (lf 128649974808666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 972881979022753824) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 14295474325) (lf 109957203165242) (lf 14295474325) (lf 14295474325)) (node (lf 1663171) (lf 1130494775867523092) (lf 1663171) (lf 1663171)) (lf 132506789404873) (lf 3342681)) (node (node (lf 120956816359564) (lf 1008911876358930496) (lf 120956816359564) (lf 120956816359564)) (node (lf 1679437) (lf 1130522265537675312) (lf 1679437) (lf 1679437)) (lf 141303419363561) (lf 13690830855)) (node (node (lf 3288719399) (lf 13690945612) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587159) (lf 8191327223218675843084) (lf 48934106587159) (lf 48934106587159)) (lf 893021) (lf 954848888949997596))) (node (node (node (lf 385035) (lf 8855337975369133785142) (lf 385035) (lf 385035)) (node (lf 34638710399003) (lf 136354475212896) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008928926440472734) (lf 127555698212902) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522857)) (node (node (lf 14563860629) (lf 116554944118842) (lf 14563860629) (lf 14563860629)) (node (lf 117111747289283) (lf 1130514567211335702) (lf 117111747289283) (lf 117111747289283)) (lf 58830516477995) (lf 3424613)) (node (node (lf 14966579351) (lf 8855355999663247949896) (lf 14966579351) (lf 14966579351)) (node (lf 1062970472097415308) (lf 1130534361105285182) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 111830139851395718072385586) (lf 819740897981153308)) (node (node (lf 12819226791) (lf 8265105231896812109908) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 101165136347158) (lf 66526426882133) (lf 66526426882133)) (lf 17248821441) (lf 8486511165991677591580))) (node (node (node (lf 139277) (lf 8634031089679745056822) (lf 139277) (lf 139277)) (node (lf 35738356211743) (lf 138001460928574) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913040483) (lf 8191327243009885143088) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 50031738724379) (lf 15435874362) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200129730) (lf 137999849668640) (lf 126458200129730) (lf 126458200129730)) (lf 7315693645) (lf 3252619)) (node (node (lf 56628540153895) (lf 1053952271081750600) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510190665) (lf 828755799051681800) (lf 6510190665) (lf 6510190665)) (lf 8121147479) (lf 85768618328092)) (node (node (lf 12953460881) (lf 1053958868151599188) (lf 12953460881) (lf 12953460881)) (node (lf 16711885015) (lf 7969849206241004863510) (lf 16711885015) (lf 16711885015)) (lf 3211529) (lf 918839882200645672))))) (node (node (node (node (node (lf 90117) (lf 112156897542184) (lf 90117) (lf 90117)) (node (lf 3959873587) (lf 8855491114249139077204) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 8781623039076013375510) (lf 136904298930377) (lf 136904298930377)) (lf 3178765)) (node (node (lf 270353) (lf 963870382527004726) (lf 270353) (lf 270353)) (node (lf 106115691372719) (lf 1130485978969063432) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442819) (lf 972881985465417790) (lf 15772442819) (lf 15772442819)) (lf 3440961)) (node (node (lf 85232590957989897410068490) (lf 7822320312737077985344) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4899512329) (lf 138002265882656) (lf 4899512329) (lf 4899512329)) (lf 1974509) (lf 3473785)) (node (node (lf 88859811120682653817520134) (lf 9150593976835685220424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716463577138528272) (lf 127555697967112) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 16712130791) (lf 7527136358968959959068))) (node (node (node (lf 1409392645) (lf 15435874344) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 14362116182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869901) (lf 1044939577489866778) (lf 6241869901) (lf 6241869901)) (lf 3162391)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 106115624272048) (lf 1130496974353940492) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040927463) (lf 1044942878440718398) (lf 16040927463) (lf 16040927463)) (lf 3260753)) (node (node (lf 33537319477261) (lf 954868680830386240) (lf 33537319477261) (lf 33537319477261)) (node (lf 58829979639883) (lf 1130507971483648042) (lf 58829979639883) (lf 58829979639883)) (lf 1080995317913796782) (lf 900819985864507399)) (node (node (lf 90068884532267569981440010) (lf 8634031101774372962380) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 7453250294686092181516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531562716496056) (lf 9150485866255372320796))) (node (node (node (lf 614411) (lf 7822284278442500816950) (lf 614411) (lf 614411)) (node (lf 9076653868811560468630) (lf 16107044954) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 127556502716448) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 10256777031044682629126) (lf 1117002666804314170) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 1130514567077117972) (lf 1613893) (lf 1613893)) (lf 131957033582792) (lf 3490139)) (node (node (lf 6375612447) (lf 1053947873035321408) (lf 6375612447) (lf 6375612447)) (node (lf 5167947789) (lf 138002266783818) (lf 5167947789) (lf 5167947789)) (lf 1153054011731837104) (lf 737287)) (node (node (lf 7449468971) (lf 1053954470105088076) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 855765297221861396) (lf 122610110881943) (lf 122610110881943)) (lf 2056429) (lf 9150539909450900865052))) (node (node (node (lf 1302673) (lf 918834385582129206) (lf 1302673) (lf 1302673)) (node (lf 94905178124558541550600218) (lf 15704342628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338081) (lf 127555698245674) (lf 6510338081) (lf 6510338081)) (lf 3178801)) (node (node (lf 14563844233) (lf 117653784674362) (lf 14563844233) (lf 14563844233)) (node (lf 116561924366530) (lf 137999044313114) (lf 116561924366530) (lf 116561924366530)) (lf 129207851638955) (lf 3457383)) (node (node (lf 53330676293649) (lf 8265096218100487585864) (lf 53330676293649) (lf 53330676293649)) (node (lf 6375989323) (lf 138004280197194) (lf 6375989323) (lf 6375989323)) (lf 2056403) (lf 7896026204447548293148)) (node (node (lf 35737416622121) (lf 117661971955796) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 1044928582104989718) (lf 66526963769429) (lf 66526963769429)) (lf 3219847) (lf 10469802012)))) (node (node (node (node (lf 155655) (lf 1053958868151468072) (lf 155655) (lf 155655)) (node (lf 1515699) (lf 136353669906516) (lf 1515699) (lf 1515699)) (node (lf 9150593986187843240136) (lf 972862187813208090) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3293453)) (node (node (lf 11879456905) (lf 100062269751350) (lf 11879456905) (lf 11879456905)) (node (lf 105565935485086) (lf 1130496974085505032) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603345245797105732) (lf 909834889216999492) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3195205)) (node (node (lf 10604478619) (lf 8633977051981774651456) (lf 10604478619) (lf 10604478619)) (node (lf 15638012101) (lf 138004682096672) (lf 15638012101) (lf 15638012101)) (lf 62129856929871) (lf 3219847)) (node (node (lf 12215238823) (lf 1117002666804543560) (lf 12215238823) (lf 12215238823)) (node (lf 6107603027) (lf 1044953869933281288) (lf 6107603027) (lf 6107603027)) (lf 16577781943) (lf 8265006121918684200988))) (node (node (node (lf 188423) (lf 16643981352) (lf 188423) (lf 188423)) (node (lf 105015777091751) (lf 131955757547606) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 101166881308704) (lf 6510321693) (lf 6510321693)) (lf 3293463)) (node (node (lf 1220629) (lf 105559827677242) (lf 1220629) (lf 1220629)) (node (lf 140750441873584) (lf 909804098797781004) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911075) (lf 1044957172092092478) (lf 16040911075) (lf 16040911075)) (lf 3391829)) (node (node (lf 86322065875085) (lf 8265105220901695832128) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918090) (lf 1130525563669954602) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1974385) (lf 475147)) (node (node (lf 1400973) (lf 963882476483821644) (lf 1400973) (lf 1400973)) (node (lf 119311307415701) (lf 972878683977744396) (lf 119311307415701) (lf 119311307415701)) (lf 1007707) (lf 918820091930968092))) (node (node (node (lf 9887797105876965343236) (lf 105565330604086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953526455) (lf 1117015860944076896) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393488019486) (lf 828755801064947750) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162407)) (node (node (lf 12282159251) (lf 112156226453562) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 1130488178931875862) (lf 55531042054213) (lf 55531042054213)) (lf 1925227) (lf 3342687)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (node (lf 130305886871693) (lf 16846225592) (lf 130305886871693) (lf 130305886871693)) (lf 974947) (lf 15435874315)) (node (node (lf 11879702699) (lf 8855473095452583051340) (lf 11879702699) (lf 11879702699)) (node (lf 14430134423) (lf 1044939577087213588) (lf 14430134423) (lf 14430134423)) (lf 1941725) (lf 8634040082585348653084))) (node (node (node (lf 1695903) (lf 8855355989767643299894) (lf 1695903) (lf 1695903)) (node (lf 4094124061) (lf 128658296356966) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564942040) (lf 972878686393663536) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309873)) (node (node (lf 118757323341960) (lf 128649974726714) (lf 118757323341960) (lf 118757323341960)) (node (lf 15503794371) (lf 138001058578458) (lf 15503794371) (lf 15503794371)) (lf 9224444022773874507946) (lf 3408241)) (node (node (lf 10625756967207516225552) (lf 116561655005256) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14966972619) (lf 138004280361054) (lf 14966972619) (lf 14966972619)) (lf 1728691) (lf 8855256896282189807644)) (node (node (lf 11215908654132681310224) (lf 1117009263874228308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311441764553) (lf 1044931880639922198) (lf 119311441764553) (lf 119311441764553)) (lf 3318163) (lf 131951865233436)))) (node (node (node (node (lf 548883) (lf 14362001448) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 1117010363385856086) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7969786158045244817434) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 1812111379) (lf 1008906378800791606) (lf 1812111379) (lf 1812111379)) (node (lf 35738356260913) (lf 1130514566271811592) (lf 35738356260913) (lf 35738356260913)) (node (lf 65428391780391) (lf 999910180299456586) (lf 65428391780391) (lf 65428391780391)) (lf 3162443)) (node (node (lf 18143888236565) (lf 7896125303430559924288) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012041) (lf 1130507971215212582) (lf 15638012041) (lf 15638012041)) (lf 13503521126143666798638) (lf 3441021)) (node (node (lf 26940786663433) (lf 9150666034429723279432) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 6125012663782550487052) (lf 14295916691) (lf 14295916691)) (lf 206716307161204) (lf 9150449837458353291292))) (node (node (node (lf 9740205138888510980100) (lf 954863182198292534) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015642742935) (lf 1080987063388209242) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 122058139484192) (lf 15101305045) (lf 15101305045)) (lf 3244315)) (node (node (lf 14295408787) (lf 12885426234) (lf 14295408787) (lf 14295408787)) (node (lf 13624713411) (lf 1130485979774369812) (lf 13624713411) (lf 13624713411)) (node (lf 16577781927) (lf 8191327257303536304202) (lf 16577781927) (lf 16577781927)) (lf 3359063)) (node (node (lf 120956816408724) (lf 1008911876090445888) (lf 120956816408724) (lf 120956816408724)) (node (lf 1053955576194228418) (lf 1130507971886301232) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7584194609) (lf 918844280247222283)) (node (node (lf 129754184630412) (lf 1008918473160212556) (lf 129754184630412) (lf 129754184630412)) (node (lf 990909030104334484) (lf 7969903243938975268876) (lf 990909030104334484) (lf 990909030104334484)) (lf 1007709) (lf 9150503880653881835548))) (node (node (node (lf 139275) (lf 900819987072614454) (lf 139275) (lf 139275)) (node (lf 16711688377) (lf 128657893703776) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926440472734) (lf 909828290939273254) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309863)) (node (node (lf 963870386419851410) (lf 1080976068271767610) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97926681079912863791333380) (lf 1130500273559961622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030076801099) (lf 3514795)) (node (node (lf 12819095707) (lf 8265060189303468556360) (lf 12819095707) (lf 12819095707)) (node (lf 1062962225558880396) (lf 1130522266477199422) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 811091) (lf 954848888546983964)) (node (node (lf 11745452199) (lf 9150666036628746534988) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 7010456384819777716246) (lf 1777753) (lf 1777753)) (lf 17249018049) (lf 1053928081825939484))) (node (node (node (lf 1140957193) (lf 8265096208204882935862) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244527) (lf 131957099724906) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668568) (lf 7453340386469849055280) (lf 140752589668568) (lf 140752589668568)) (lf 3359035)) (node (node (lf 1269787) (lf 1053965465221333050) (lf 1269787) (lf 1269787)) (node (lf 15503909059) (lf 1130525562596212762) (lf 15503909059) (lf 15503909059)) (lf 7315742797) (lf 3359091)) (node (node (lf 1368103) (lf 9150548940839411433544) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 101164196823048) (lf 16040845519) (lf 16040845519)) (lf 958549) (lf 954848888547131420)) (node (node (lf 12953460911) (lf 8855446078252865290324) (lf 12953460911) (lf 12953460911)) (node (lf 15101272279) (lf 999900282413105174) (lf 15101272279) (lf 15101272279)) (lf 3514795) (lf 12214255656)))) (node (node (node (node (lf 1589394) (lf 15033172008) (lf 1589394) (lf 1589394)) (node (lf 34638307581975) (lf 8855446079352376918102) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 972878684917268506) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178773)) (node (node (lf 10403094675) (lf 12214632502) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702576) (lf 1130485979237498892) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 131407277777123) (lf 1071975470918910040) (lf 131407277777123) (lf 131407277777123)) (lf 3457357)) (node (node (lf 15944730714125) (lf 9150503900445091135552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874296242312) (lf 138004279902246) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507192090799) (lf 864776894657298439)) (node (node (lf 1400875) (lf 954875277229064268) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 855760899175350284) (lf 1744981) (lf 1744981)) (lf 141303956185305) (lf 900805693421453340))) (node (node (node (lf 13422952585) (lf 1053942375476838454) (lf 13422952585) (lf 13422952585)) (node (lf 9076653869361651925158) (lf 819290) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 999903577189629984) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 1745045) (lf 109957874253882) (lf 1745045) (lf 1745045)) (node (lf 1728707) (lf 1130496974890811412) (lf 1728707) (lf 1728707)) (lf 136904835915977) (lf 3359067)) (node (node (lf 1302559) (lf 8486511185782886891584) (lf 1302559) (lf 1302559)) (node (lf 5167996997) (lf 1130525564072607792) (lf 5167996997) (lf 5167996997)) (lf 132507192074417) (lf 13690830859)) (node (node (lf 4228259887) (lf 1008918473428697164) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1044953870201716748) (lf 52232775720983) (lf 52232775720983)) (lf 892989) (lf 8265096193911231774748))) (node (node (node (lf 647179) (lf 9150485880549023481910) (lf 647179) (lf 647179)) (node (lf 34638576115739) (lf 1080990361923141732) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609909481630) (lf 1071957877524906022) (lf 122609909481630) (lf 122609909481630)) (lf 3162411)) (node (node (lf 12416376969) (lf 1035944469373550650) (lf 12416376969) (lf 12416376969)) (node (lf 117111747322053) (lf 1130522263792844822) (lf 117111747322053) (lf 117111747322053)) (lf 109412288176133265261609002) (lf 3457381)) (node (node (lf 14966841503) (lf 9150503904843137646664) (lf 14966841503) (lf 14966841503)) (node (lf 1695823) (lf 1130514570298343492) (lf 1695823) (lf 1695823)) (lf 2056439) (lf 7084369465202851627036)) (node (node (lf 16040452263) (lf 963886875201421396) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 855766396733489174) (lf 53332287348809) (lf 53332287348809)) (lf 1157561459784024256) (lf 8634085118581622439964))) (node (node (node (lf 2214731785) (lf 9150539923744552026166) (lf 2214731785) (lf 2214731785)) (node (lf 96111964126363120197550110) (lf 138002266234954) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1044953872617635888) (lf 7181475939) (lf 7181475939)) (lf 3277119)) (node (node (lf 50031738707987) (lf 1080992560946430010) (lf 50031738707987) (lf 50031738707987)) (node (lf 126458200178888) (lf 138000118136864) (lf 126458200178888) (lf 126458200178888)) (lf 16175177963) (lf 3375481)) (node (node (lf 30239724199971) (lf 1080973869248626760) (lf 30239724199971) (lf 30239724199971)) (node (lf 7583932489) (lf 855785093397463048) (lf 7583932489) (lf 7583932489)) (lf 8121147447) (lf 1053928081825677340)) (node (node (lf 16174817457) (lf 1117009263874310228) (lf 16174817457) (lf 16174817457)) (node (lf 123709622493385) (lf 8191210135125922136086) (lf 123709622493385) (lf 123709622493385)) (lf 3227913) (lf 12885426216))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767592) (lf 155653) (lf 155653)) (node (lf 1499315) (lf 128657088397396) (lf 1499315) (lf 1499315)) (node (lf 15101272265) (lf 8781650060673777647638) (lf 15101272265) (lf 15101272265)) (lf 3195149)) (node (node (lf 401425) (lf 8855401025763917086774) (lf 401425) (lf 401425)) (node (lf 106115691372703) (lf 1130488177992351752) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520133) (lf 999903583229689918) (lf 59930162520133) (lf 59930162520133)) (lf 3473729)) (node (node (lf 87421711769747) (lf 7896107289032050409536) (lf 87421711769747) (lf 87421711769747)) (node (lf 48933166948361) (lf 138003205521440) (lf 48933166948361) (lf 48933166948361)) (lf 1941709) (lf 3506553)) (node (node (lf 88859811120685952419553286) (lf 123158724870216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473472877428752) (lf 1071957875511640072) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 16712130775) (lf 7822284264148849655836))) (node (node (node (lf 4630618117) (lf 1080992560946429992) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 126458199326806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869853) (lf 8191327230915257237530) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 12013756563) (lf 900825483422728250) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231119024) (lf 138001058463756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 8191264200311683235902) (lf 131407277777063) (lf 131407277777063)) (lf 3293521)) (node (node (lf 85837127663781805736280084) (lf 8634031095177303195712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979607107) (lf 1130511270018580522) (lf 58829979607107) (lf 58829979607107)) (lf 1080995317913600174) (lf 12214255623)) (node (node (lf 15704899755) (lf 8855392030659290234956) (lf 15704899755) (lf 15704899755)) (node (lf 102762974726246480931749908) (lf 855785093665898508) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153058409375531192) (lf 109961632350236))) (node (node (node (lf 1155085) (lf 7896071254737473241142) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 16643981402) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034767) (lf 972888576092618784) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 10256777044238822162438) (lf 13422362682) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042021443) (lf 1130522263658627092) (lf 55531042021443) (lf 55531042021443)) (lf 136355080093896) (lf 3539291)) (node (node (lf 2080595991) (lf 12885721152) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939107644646129676) (lf 118759604789336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1153054011731804336) (lf 737291)) (node (node (lf 4228243495) (lf 1080976068271964236) (lf 4228243495) (lf 4228243495)) (node (lf 16577667287) (lf 999880487445200916) (lf 16577667287) (lf 16577667287)) (lf 2056413) (lf 116558702215196))) (node (node (node (lf 1433745) (lf 8265060179407863906358) (lf 1433745) (lf 1433745)) (node (lf 94905178115550791936065562) (lf 1117024657037197412) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288929) (lf 8191210146121038413866) (lf 6510288929) (lf 6510288929)) (lf 3211569)) (node (node (lf 14564139157) (lf 117654455763002) (lf 14564139157) (lf 14564139157)) (node (lf 116561924391109) (lf 1130494776270176282) (lf 116561924391109) (lf 116561924391109)) (lf 9224444023324234498250) (lf 3359083)) (node (node (lf 10625612834976808796176) (lf 954873078876897352) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449731147) (lf 1130534361910591562) (lf 7449731147) (lf 7449731147)) (lf 2056371) (lf 819740900128636956)) (node (node (lf 62126769446959) (lf 1008922871206723668) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 7010555464011580047382) (lf 66526426865737) (lf 66526426865737)) (lf 3227907) (lf 126454307012636)))) (node (node (node (node (lf 155659) (lf 1117009263874179112) (lf 155659) (lf 155659)) (node (lf 1466517) (lf 117654455795798) (lf 1466517) (lf 1466517)) (node (lf 52233044189211) (lf 828753601236353050) (lf 52233044189211) (lf 52233044189211)) (lf 3326221)) (node (node (lf 96766755176584) (lf 1053942375477100598) (lf 96766755176584) (lf 96766755176584)) (node (lf 864796144030826654) (lf 1130500272620437512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603345246266892356) (lf 972885284000301124) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3227973)) (node (node (lf 10470252690) (lf 9150485886046581620800) (lf 10470252690) (lf 10470252690)) (node (lf 13490495625) (lf 1130496976098770982) (lf 13490495625) (lf 13490495625)) (lf 62129856929839) (lf 3375485)) (node (node (lf 15436464295) (lf 13422592072) (lf 15436464295) (lf 15436464295)) (node (lf 6107619411) (lf 7010429357724455305228) (lf 6107619411) (lf 6107619411)) (lf 16577650871) (lf 864776897073512476))) (node (node (node (lf 319495) (lf 864791188308705334) (lf 319495) (lf 319495)) (node (lf 105015777091735) (lf 136353804124246) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 972874282441244704) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 1243008891726479364) (lf 1053947873035026490) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1597507) (lf 1130514566540247052) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 8781650082664010203198) (lf 15504007335) (lf 15504007335)) (lf 3424597)) (node (node (lf 121506572230797) (lf 963875880085143616) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 138004279935018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211053) (lf 900825483422728199)) (node (node (lf 1450125) (lf 8265105227498765598796) (lf 1450125) (lf 1450125)) (node (lf 990910679573217476) (lf 127555697999884) (lf 990910679573217476) (lf 990910679573217476)) (lf 1007675) (lf 8265060165114212745244))) (node (node (node (lf 13758505101) (lf 7527172402059630149686) (lf 13758505101) (lf 13758505101)) (node (lf 136902151184567) (lf 15033204832) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913148743045081579550) (lf 828759099599880230) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211559)) (node (node (lf 14429642899) (lf 112156897542202) (lf 14429642899) (lf 14429642899)) (node (lf 55531042086981) (lf 137998775877654) (lf 55531042086981) (lf 55531042086981)) (lf 61030211084331) (lf 3408225)) (node (node (lf 6375596055) (lf 136352327729216) (lf 6375596055) (lf 6375596055)) (node (lf 130305886822541) (lf 138004682702958) (lf 130305886822541) (lf 130305886822541)) (lf 974931) (lf 16107044875)) (node (node (lf 11879702695) (lf 126457528238156) (lf 11879702695) (lf 11879702695)) (node (lf 16577716439) (lf 1044953870738587668) (lf 16577716439) (lf 16577716439)) (lf 140754267504860) (lf 9150548916650155622428))) (node (node (node (lf 1695919) (lf 112162400469046) (lf 1695919) (lf 1695919)) (node (lf 4362575901) (lf 131956831289446) (lf 4362575901) (lf 4362575901)) (node (lf 123709958095064) (lf 999900284157935664) (lf 123709958095064) (lf 123709958095064)) (lf 3359031)) (node (node (lf 118759605059732) (lf 131948912263226) (lf 118759605059732) (lf 118759605059732)) (node (lf 14430101705) (lf 1130507970409906202) (lf 14430101705) (lf 14430101705)) (lf 1941613) (lf 3441009)) (node (node (lf 2886000675) (lf 8265105225299742343240) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 1130534363252768862) (lf 16040714443) (lf 16040714443)) (lf 1126035161941164210) (lf 100066027552796)) (node (node (lf 11216124826914795094032) (lf 14227816532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043093) (lf 855785094336987158) (lf 136903762043093) (lf 136903762043093)) (lf 3350935) (lf 136349911810076)))) (node (node (node (node (lf 548899) (lf 131948912263208) (lf 548899) (lf 548899)) (node (lf 34638307680295) (lf 14362034262) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 855785094605422618) (lf 50033349713947) (lf 50033349713947)) (lf 3260687)) (node (node (lf 1812127763) (lf 8486511180285328752694) (lf 1812127763) (lf 1812127763)) (node (lf 35738356260897) (lf 1130525561388253192) (lf 35738356260897) (lf 35738356260897)) (node (lf 1612353545167495266) (lf 127556906319946) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3195211)) (node (node (lf 18143888236557) (lf 8265060184905422045248) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502109321) (lf 1130514568285077542) (lf 119310502109321) (lf 119310502109321)) (lf 13503521126143398363182) (lf 3506557)) (node (node (lf 162730942472230) (lf 131954818023496) (lf 162730942472230) (lf 162730942472230)) (node (lf 14430134467) (lf 828747003226963980) (lf 14430134467) (lf 14430134467)) (lf 1693419988264583256) (lf 105563585773596))) (node (node (node (lf 79791760605864921497911300) (lf 100061598400566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322663) (lf 1117015860944044122) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 15570763808) (lf 15101305037) (lf 15101305037)) (lf 3277083)) (node (node (lf 10537312403) (lf 918844280247222330) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 1130488178797658132) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 1044953874362466378) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490135)) (node (node (lf 120956816408716) (lf 105559827890240) (lf 120956816408716) (lf 120956816408716)) (node (lf 128656686547147) (lf 1130511270421233712) (lf 128656686547147) (lf 128656686547147)) (lf 1657386792662171696) (lf 963880277192015879)) (node (node (lf 1433647) (lf 112156897656908) (lf 1433647) (lf 1433647)) (node (lf 990910679573102740) (lf 8191264172823892541452) (lf 990910679573102740) (lf 990910679573102740)) (lf 1007677) (lf 112160655638556))) (node (node (node (lf 253969) (lf 8265042165009354391606) (lf 253969) (lf 253969)) (node (lf 2039993) (lf 9150666047623862812768) (lf 2039993) (lf 2039993)) (node (lf 123160269340830) (lf 972878685722574886) (lf 123160269340830) (lf 123160269340830)) (lf 3408169)) (node (node (lf 10134659209) (lf 1117004865827602490) (lf 10134659209) (lf 10134659209)) (node (lf 112713432342723) (lf 138001058545686) (lf 112713432342723) (lf 112713432342723)) (lf 61030076801067) (lf 3375461)) (node (node (lf 14966579355) (lf 918844281857867848) (lf 14966579355) (lf 14966579355)) (node (lf 1062970472097464460) (lf 1130525565012131902) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 811059) (lf 1008892084880736284)) (node (node (lf 12819226795) (lf 131955086458956) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 8191048005539336503318) (lf 53332287348821) (lf 53332287348821)) (lf 17248952545) (lf 10469720092))) (node (node (node (lf 2214731789) (lf 954863183272247350) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244511) (lf 136355146301546) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589652184) (lf 8191210149419573297200) (lf 140752589652184) (lf 140752589652184)) (lf 3391803)) (node (node (lf 32437539397651) (lf 15033172026) (lf 32437539397651) (lf 32437539397651)) (node (lf 117661570236610) (lf 138004279803930) (lf 117661570236610) (lf 117661570236610)) (lf 7584194661) (lf 3391859)) (node (node (lf 30239321546787) (lf 117661166649416) (lf 30239321546787) (lf 30239321546787)) (node (lf 6510207049) (lf 972852292208558088) (lf 6510207049) (lf 6510207049)) (lf 2023543) (lf 963856087936090140)) (node (node (lf 16174686383) (lf 9150593983432754987092) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 127555698081814) (lf 136903762043081) (lf 136903762043081)) (lf 3547567) (lf 136347495383080)))) (node (node (node (node (lf 872488965) (lf 128649974808616) (lf 872488965) (lf 872488965)) (node (lf 65425170161703) (lf 9150593984532266614870) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810525) (lf 999900282681540634) (lf 1810525) (lf 1810525)) (lf 3195157)) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702560) (lf 137998104789004) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15638257891) (lf 127558248497246) (lf 15638257891) (lf 15638257891)) (lf 3178833)) (node (node (lf 33537051025429) (lf 112163071557696) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 1130534359494672422) (lf 1663051) (lf 1663051)) (lf 132507192058031) (lf 10469212171)) (node (node (lf 10994520702000933650442) (lf 8265096220299510841420) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51133264076869) (lf 828753600296828940) (lf 51133264076869) (lf 51133264076869)) (lf 1153058410315186392) (lf 900805694092541980))) (node (node (node (lf 106507) (lf 12214288438) (lf 106507) (lf 106507)) (node (lf 9076653869361651925142) (lf 15435874394) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 127556100014112) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 14295474325) (lf 1035937872303685690) (lf 14295474325) (lf 14295474325)) (node (lf 1859779) (lf 1130500273425743892) (lf 1859779) (lf 1859779)) (lf 136905372803273) (lf 3391835)) (node (node (lf 2214846491) (lf 8634085138372831739968) (lf 2214846491) (lf 2214846491)) (node (lf 6241755211) (lf 138004279984176) (lf 6241755211) (lf 6241755211)) (lf 1153054011731837160) (lf 14227767307)) (node (node (lf 7449485359) (lf 8634085144969901506636) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856315822162) (lf 828747003763834900) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 761917) (lf 954848889621086236))) (node (node (node (lf 385055) (lf 109963377180726) (lf 385055) (lf 385055)) (node (lf 34638576050203) (lf 15435874404) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 828759099868315690) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 14563860617) (lf 1053958868151468090) (lf 14563860617) (lf 14563860617)) (node (lf 954875284611965122) (lf 1130525562327777302) (lf 954875284611965122) (lf 954875284611965122)) (lf 131407411962059) (lf 3506533)) (node (node (lf 999903581552459926) (lf 112163608428616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 647243) (lf 1130534361507938372) (lf 647243) (lf 647243)) (lf 2023651) (lf 7379517370382741323804)) (node (node (lf 16040583343) (lf 8634040113371674230868) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 972859988789952534) (lf 66526963769431) (lf 66526963769431)) (lf 3162371) (lf 9150593952646429409308))) (node (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893935505438) (lf 138003608412254) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1071984266475061296) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 15704342586) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 126458200178882) (lf 138000520839200) (lf 126458200178882) (lf 126458200178882)) (lf 15906726093) (lf 3408249)) (node (node (lf 56628540137507) (lf 1117002666804461640) (lf 56628540137507) (lf 56628540137507)) (node (lf 7584096333) (lf 909828288926007304) (lf 7584096333) (lf 7584096333)) (lf 7986798679) (lf 1080949679992553500)) (node (node (lf 16174686353) (lf 14227898452) (lf 16174686353) (lf 16174686353)) (node (lf 15101272277) (lf 1044939577221431318) (lf 15101272277) (lf 15101272277)) (lf 3260681) (lf 13422362664))))) (node (node (node (node (node (lf 286725) (lf 1117004865827602472) (lf 286725) (lf 286725)) (node (lf 1466515) (lf 9150666041026793046100) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 101165404782618) (lf 16711950553) (lf 16711950553)) (lf 3244301)) (node (node (lf 9731940489) (lf 117659958689846) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550638) (lf 137997836353544) (lf 105565935550638) (lf 105565935550638)) (node (lf 13134604257418382426180) (lf 127556101013566) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522881)) (node (node (lf 86871888846994) (lf 8265042170506912530496) (lf 86871888846994) (lf 86871888846994)) (node (lf 5973286921) (lf 138003608223776) (lf 5973286921) (lf 5973286921)) (lf 1957999) (lf 3539321)) (node (node (lf 88859811120685952352403462) (lf 1053952271081832520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12396716473472877395984) (lf 1044939576281907208) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 16712130743) (lf 7896071240443822080028))) (node (node (node (lf 4630683653) (lf 15704342568) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730988573316399126) (lf 128657222615126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321749) (lf 101166210138144) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 14161240211) (lf 954868679756480570) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922744) (lf 1130507969470382092) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577798375) (lf 8191327250706466537534) (lf 16577798375) (lf 16577798375)) (lf 3342673)) (node (node (lf 85837127663781805736280076) (lf 9150539929242110165056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99739700883462732043010058) (lf 1130514568553513002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1080995317645164718) (lf 12214255627)) (node (node (lf 1450155) (lf 9150539935839179931724) (lf 1450155) (lf 1450155)) (node (lf 102762974726248130400518164) (lf 882806691430170636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2056315) (lf 7822338307344378200092))) (node (node (node (lf 9887580933094851559428) (lf 8265006136212335362102) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515703) (lf 1035951066443448416) (lf 1515703) (lf 1515703)) (node (lf 53332690034719) (lf 999910174259494944) (lf 53332690034719) (lf 53332690034719)) (lf 3277089)) (node (node (lf 10256777044239291965446) (lf 954875276826345530) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734412161093) (lf 1130525562193559572) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621465800) (lf 3277151)) (node (node (lf 4228112411) (lf 126456722931776) (lf 4228112411) (lf 4228112411)) (node (lf 112713566560397) (lf 118759604838488) (lf 112713566560397) (lf 112713566560397)) (lf 1153054011597586608) (lf 15033171979)) (node (node (lf 7449468967) (lf 1117004865827799116) (lf 7449468967) (lf 7449468967)) (node (lf 14564384919) (lf 828753600833699860) (lf 14564384919) (lf 14564384919)) (lf 2105581) (lf 8265105201110486532124))) (node (node (node (lf 1695889) (lf 918834386253217846) (lf 1695889) (lf 1695889)) (node (lf 94905178124557991190806554) (lf 16107044964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600517664) (lf 855785096081817648) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244337)) (node (node (lf 14564139145) (lf 14362001466) (lf 14564139145) (lf 14564139145)) (node (lf 13893181635) (lf 1130496975293464602) (lf 13893181635) (lf 13893181635)) (lf 9224444023324234498218) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 8634031099575349706824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449862223) (lf 1130525566756962392) (lf 7449862223) (lf 7449862223)) (lf 1859795) (lf 8264961085922410414108)) (node (node (lf 35737416572945) (lf 1053958868151517268) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769417) (lf 7969786155846221561878) (lf 66526963769417) (lf 66526963769417)) (lf 3252619) (lf 8855491083462813499420)))) (node (node (node (node (lf 286731) (lf 14227767336) (lf 286731) (lf 286731)) (node (lf 1515669) (lf 1053959967663145046) (lf 1515669) (lf 1515669)) (node (lf 51133398212635) (lf 828755800259641370) (lf 51133398212635) (lf 51133398212635)) (lf 3162383)) (node (node (lf 1204243) (lf 1080963973643976758) (lf 1204243) (lf 1204243)) (node (lf 105015575691422) (lf 138001058430984) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 999906881764573252) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 10604470418) (lf 109964048269376) (lf 10604470418) (lf 10604470418)) (node (lf 15638143177) (lf 1130500274633703462) (lf 15638143177) (lf 15638143177)) (lf 61030076833871) (lf 3391869)) (node (node (lf 15436529831) (lf 126457259802696) (lf 15436529831) (lf 15436529831)) (node (lf 14430150867) (lf 5682272791614206427148) (lf 14430150867) (lf 14430150867)) (lf 2039929) (lf 8633941003393546321948))) (node (node (node (lf 1122313) (lf 900819985864540214) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 123152013983834) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 104465953177632) (lf 6241820701) (lf 6241820701)) (lf 3162395)) (node (node (lf 10182981046450943836164) (lf 1080969471201902650) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033730115) (lf 1130525561656688652) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 8191327254005001420868) (lf 16577847527) (lf 16577847527)) (lf 3473749)) (node (node (lf 121506572181645) (lf 8634040102376557953088) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206375243971) (lf 1130534359763107882) (lf 129206375243971) (lf 129206375243971)) (lf 62129856946225) (lf 1053947873035026439)) (node (node (lf 1941681) (lf 963882477154910284) (lf 1941681) (lf 1941681)) (node (lf 990910679573217428) (lf 7453340366678639755276) (lf 990910679573217428) (lf 990910679573217428)) (lf 2056427) (lf 918820092602056732))) (node (node (node (lf 13758603405) (lf 7822320307239519846454) (lf 13758603405) (lf 13758603405)) (node (lf 16711622839) (lf 8855473106447699329120) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162959) (lf 855785095410728998) (lf 123710025162959) (lf 123710025162959)) (lf 3227943)) (node (node (lf 12282224791) (lf 1035940071326974010) (lf 12282224791) (lf 12282224791)) (node (lf 55531042021381) (lf 1130494776001740822) (lf 55531042021381) (lf 55531042021381)) (lf 59930565173291) (lf 3440993)) (node (node (lf 6375858207) (lf 7822338331533634011208) (lf 6375858207) (lf 6375858207)) (node (lf 1062970472097464516) (lf 1130511271360757822) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1007715) (lf 16643981323)) (node (node (lf 12819243183) (lf 8855491109851092566092) (lf 12819243183) (lf 12819243183)) (node (lf 14967038103) (lf 693636808134836246) (lf 14967038103) (lf 14967038103)) (lf 17249018097) (lf 117658213859356))) (node (node (node (lf 113261375897744) (lf 7896161326730020814902) (lf 113261375897744) (lf 113261375897744)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 127555698294832) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408183)) (node (node (lf 118759605059720) (lf 737338) (lf 118759605059720) (lf 118759605059720)) (node (lf 15503843529) (lf 1130511268944838682) (lf 15503843529) (lf 15503843529)) (lf 7584194667) (lf 3457393)) (node (node (lf 3422871587) (lf 963880278131654728) (lf 3422871587) (lf 3422871587)) (node (lf 1827023) (lf 138004683096174) (lf 1827023) (lf 1827023)) (lf 991349) (lf 900805692213379100)) (node (node (lf 11216124835161333678096) (lf 1008922871475208276) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564384981) (lf 909828289865531414) (lf 14564384981) (lf 14564384981)) (lf 3449251) (lf 100062269456424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638307680279) (lf 1008923970986836054) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961290) (lf 882806692369694746) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293455)) (node (node (lf 5570224147) (lf 9150593966940080570422) (lf 5570224147) (lf 5570224147)) (node (lf 35738356162593) (lf 138004279656456) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 999917876880851032) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244363)) (node (node (lf 33537319477275) (lf 918839883811356736) (lf 33537319477275) (lf 33537319477275)) (node (lf 128106595131529) (lf 1130522264866586662) (lf 128106595131529) (lf 128106595131529)) (lf 132507192090855) (lf 3539325)) (node (node (lf 162730472685576) (lf 136352864600136) (lf 162730472685576) (lf 162730472685576)) (node (lf 14430134419) (lf 7010456379322219577356) (lf 14430134419) (lf 14430134419)) (lf 206716307144792) (lf 7822320292945868685340))) (node (node (node (lf 9740205152083120300038) (lf 1008906378532044854) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135802505322647) (lf 15033172058) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 130854232637472) (lf 15101304989) (lf 15101304989)) (lf 3326235)) (node (node (lf 1286293) (lf 963880277192015930) (lf 1286293) (lf 1286293)) (node (lf 15235326147) (lf 137998641659924) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803303) (lf 1071984269159415896) (lf 136905372803303) (lf 136905372803303)) (lf 3277145)) (node (node (lf 990878240020267148) (lf 12885639232) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128656686538946) (lf 1130514568956166192) (lf 128656686538946) (lf 128656686538946)) (lf 132507192107241) (lf 1008916274136809479)) (node (node (lf 3288719403) (lf 1053954470105006156) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 8781559983183671934988) (lf 1761367) (lf 1761367)) (lf 958525) (lf 7896161312436369653788))) (node (node (node (lf 253963) (lf 900819987743703094) (lf 253963) (lf 253963)) (node (lf 16711688377) (lf 131956428636256) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 999900283486847014) (lf 123160269275294) (lf 123160269275294)) (lf 3457321)) (node (node (lf 12416376981) (lf 13690830906) (lf 12416376981) (lf 12416376981)) (node (lf 117111478853827) (lf 1130507970141470742) (lf 117111478853827) (lf 117111478853827)) (lf 61030076604459) (lf 3391845)) (node (node (lf 12819095703) (lf 8633995070778330677320) (lf 12819095703) (lf 12819095703)) (node (lf 8707854107422429315212) (lf 138004280098878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987) (lf 10469310492)) (node (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1044919786011836438) (lf 48934106603593) (lf 48934106603593)) (lf 17248952513) (lf 1008892085149630492))) (node (node (node (lf 3288473613) (lf 8486457137089800208438) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211759) (lf 136355548954736) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 1044942877501194288) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 50029725442067) (lf 819258) (lf 50029725442067) (lf 50029725442067)) (node (lf 126457663258818) (lf 1130534358689366042) (lf 126457663258818) (lf 126457663258818)) (lf 7584194637) (lf 3506547)) (node (node (lf 30239724216359) (lf 109957874401352) (lf 30239724216359) (lf 30239724216359)) (node (lf 7584096335) (lf 828753600028393480) (lf 7584096335) (lf 7584096335)) (lf 8121147495) (lf 1008892084880883740)) (node (node (lf 132504104607919) (lf 123159530176596) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564384969) (lf 1071957876451164182) (lf 14564384969) (lf 14564384969)) (lf 3178761) (lf 475176)))) (node (node (node (node (lf 1409359877) (lf 131948912345128) (lf 1409359877) (lf 1409359877)) (node (lf 65425170161687) (lf 123159664394326) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321755) (lf 127555698114586) (lf 6510321755) (lf 6510321755)) (lf 3227925)) (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (node (lf 1441187618913386528) (lf 1130494775330652172) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 128108608643239) (lf 1071978769453793374) (lf 128108608643239) (lf 128108608643239)) (lf 3211601)) (node (node (lf 18143888187405) (lf 7896161332227578953792) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829040083011) (lf 1130500274902138922) (lf 58829040083011) (lf 58829040083011)) (lf 131407411994831) (lf 100059450884103)) (node (node (lf 10994736874783047434250) (lf 954875277900152908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 7453232280287582666764) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410315186360) (lf 8633977032190565351452))) (node (node (node (lf 221195) (lf 7379562420672666271798) (lf 221195) (lf 221195)) (node (lf 9076626847213796245654) (lf 1080992560946430042) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927826794610844) (lf 972885277557686304) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522845)) (node (node (lf 1237015) (lf 1053952271081603130) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 138001058529300) (lf 14161633475) (lf 14161633475)) (lf 1117024664621465800) (lf 3440987)) (node (node (lf 2214846487) (lf 9150593972437638709312) (lf 2214846487) (lf 2214846487)) (node (lf 5167996941) (lf 1130534360165761072) (lf 5167996941) (lf 5167996941)) (lf 9445818464107210014896) (lf 14362001419)) (node (node (lf 3154468903) (lf 9150593979034708475980) (lf 3154468903) (lf 3154468903)) (node (lf 14564384979) (lf 7010456383720266088468) (lf 14564384979) (lf 14564384979)) (lf 14020074998952721350716) (lf 8486457122796149047324))) (node (node (node (lf 647199) (lf 7822338321638029361206) (lf 647199) (lf 647199)) (node (lf 94905178124558541550665770) (lf 1080992560946430052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338137) (lf 855785095679164458) (lf 6510338137) (lf 6510338137)) (lf 3244331)) (node (node (lf 14564139159) (lf 1080980466318344250) (lf 14564139159) (lf 14564139159)) (node (lf 112163609419970) (lf 138004279771158) (lf 112163609419970) (lf 112163609419970)) (lf 131407411962027) (lf 3539301)) (node (node (lf 35736342749213) (lf 7896161336625625464904) (lf 35736342749213) (lf 35736342749213)) (node (lf 778319) (lf 1130522267282505802) (lf 778319) (lf 778319)) (lf 2023635) (lf 7527091322972686172188)) (node (node (lf 8781505959783715651750) (lf 8855401042256591503444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882121) (lf 127553415413782) (lf 66526426882121) (lf 66526426882121)) (lf 3187075) (lf 123155772080156))) (node (node (node (lf 139273) (lf 963870381855916086) (lf 139273) (lf 139273)) (node (lf 11732417495893667069982) (lf 138004682154094) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 882809992917844030) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 85232590831888008332066826) (lf 16107044922) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646665) (lf 16845832224) (lf 1646665) (lf 1646665)) (lf 1941739) (lf 3424633)) (node (node (lf 88858040197222780681601030) (lf 13422510152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7584096329) (lf 972878683709308936) (lf 7584096329) (lf 7584096329)) (lf 7986798647) (lf 1116978477548388380)) (node (node (lf 132504104607889) (lf 8634112170965712289876) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368585) (lf 8781505945485701529622) (lf 14564368585) (lf 14564368585)) (lf 3293449) (lf 954875276826345512))))))
set_option maxRecDepth 524288 in
private def p28271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ce2d3829104d20a1c53c8b411b6e080c13086730e321bec70582551c19383e0f4829a9c1b16bc53a4e0b8af6164a704cd8b0cbd19fe33987190cfd1bfe38086fe9c0f2bb46a88ad69c0b02ac1084e039aa22baa355c7110d55380605b82109bff08446ee8aea9bfb09441534dfb834a2c8a6f8c2911be233c26fcc5af1be222b26fbc02d0b5e354c6fac1a515cd37ce1508aea9be316bc6db8271129137be5a8836516b137b60a9828e9bd7026c0874d5182a235426f4c01d003e2a9c5608de7813604ac086461d8c3a1c2c2fc4de59bba08426f1cae709ae2bc26a2c0631a89115622a8a849bc306dc0dc8b0c9bbf0d8c6e54ddd813635a26edc20f15013766581813f15b136e66dc8acb027a2b326ebc13b15f604f409f8ae71aa22b426eac0c1012a024455a4d77833e01846bb865c8cb71c2432d4dd38b5e345c5934d8382da360a6e8c6f90c9d373e0608ad09b8319146dac6f90bf5177e01681931b6908b66ae81bd05120d842f38dc10bbe055c6a8822d15ca0a1c57c8291027a036c06b8a89157200a40898d6e8bbf0a246e085e7159e177c09f8af89b8316bc0208d7b1619179e0408af88bbf0a24567802b1aba0d840de80610c1e184c2ef85e70c82189c6e68b0d15f2370401585af0182030c10983b7050e0a440b5845d08a22c642218a411a2e135c58a4dcd8b5e35ea6e5cd171629372601580611b2e03226e0c08f012a37026e3c08500c1371638c86729b870acc1ac4dc19ad22b926dfc06b051d36f6040807d150d36ee2d789489b7304fc0a28ae28ccb197433281ec9b6f16bc44f4db5803e00c26d9c70b0c0935366a681ec9b63084c6a94cdb8ab216fc66d86f29b5f36ac5574d5b891215646ad86d48c9b0104016816d1b4e067c3268dad8e1619722f5c5eb0c9d36ae1b78da28c33183c38486028bdb01842f686189b53184c0304da782da06026d2c5c10aca156c11f82ab050d368e1e7845a9b4316bc1b28d9f9a2e2cda6cec6270181366e68b8af08bd302542f44d898062001406041ef83de0182332c70b0cc92cc60ec8d88851307646c481d91aba1704144813b02b6055c0a982ab050e084c5984d999b2e01822f4c5e900c1362e37c86269663361c6c98b31037a2b5457f8aeb0056025404080c11b16365e31385eb8df2184a2f4c5e90c290a260ec85c1051107be30b81ef0bd619aa6cac4d715b1364e01f804115cd3646574814515a5363e38486229ad700ac6b54d8d8062352e0308d4b0bed362e56a8b4900560d9c0304d898456062a31ac6e70c69361e2d781a49b0b0a8411582868bd317a431480c09b0706e401680611a9e184c14885e7050e193c109817e9b030a4410982869aff05140604d7d8b8616bc0d98d7b83aa06926bcc6311aef1c2c3084d758bbe35ce32081668bc7025401585e29a8b17046a24d71851601bc148835b1adf05940308d6d9a9619026b5c09500c2178e30786110c26177c2f185e70c8218c4313816701fe110c0614d6982a6043a6b3c6290dce19426b2c0c10062358e31187090bed35863218d5f8e1618726aecd5d04a22d326aec287048e2d326adc7190de5356632980610bd6185a6abc6071aab179c30f80ac9aa705b40bf4d518142043a6a7c1eb1a9b01843318d4b8e12183a6a4c5af06c6351e68b8b648ddf07640c645f18be21bba6a2c06501160a26155828a850f0a2403482869a8701ac145467185b610e41d645f58bea19c22cec4bb0b3917ce2f987048cff19fc14e4d4181a208fa092c0f90249348669086728bdf1bfc2f78683053534fe10282109a7b161c69dc2490b4134a62c385d3049a168268fc5cf1a3d1b3e233857307121b3c35683a287db0e3c1f68d289a730a74112867f0cdb1c643364d3782b60a3269ac255042134ce25e853c9a63058414e4d2f817204ca696c38f07de34ae21d8d2981720eba693c25101760842692c58507f2174c35dc2530b411ab638086ac8c731aec38c86389a471c6435d4d218e321bea68fc4b70b391ace25e859c83ff1c6435941f783fe07dc03745378a6e173268ec5bf0e2617bc36c84889a371bfc38086ce9a3315cc1eb83890741339615c8ce49a2f0da415c83369a2b17442d24d138c961c243314d1180ce115a687c36f02b20f3c2294d0d85ee162417a4d0b85ee342624e84a70ad9341e2b8848d1a0b16fc36c87010e25340e1b482f49a030dac19b4cff86e601ba67ec43506a933ee2ae856707a133e62e985a499ef160c2d14cf5886a0d62679c5050b9933c62d788fc99df022c01d4ced862e00ea675c7090d3933a6058801a99cf07442934ce586d20cc2671c5c10b8a11d222aca9308262a52228c45500d61142670c5bf05361c3c388868099bf10f42e64cdd8b7e1aec66dc7190e1933662b785930912335e37e86d78e221b5a66ac50519a710d42e64cd18ad6157c0a881530479333e2d584230642106a666c41f0831332e2e8824f1437101c2d049f3814e0422457c8af13e60f6450d48af87ba0f8c4ef47918ade0f9c2cb45958ade15ec2ca477d8f2209a4136877c8f231e4413588ae99930e44663c39300353316285850d00c1330e2d6820304e209a412f4cc1883e16ac221838d082d32fe65f83dd07be241a65fc90507ce24aa65eccbd10a20f9c4404cbd87ba0f7c42a4cbb82f206522c8c56f0b2132e61bd837f137d) (q (ReplayFast.packedGroup 6 0x1b9c37c86150c6603f407f8dcb007e04ec2b2855b08262c640ad8243162637c4139832300c10c7e03485af063e3a1c6fe8e931b320d7c3024d998082010c6e946059bfa3a2c73c8153027600a43028b2315f601ec6f480610c26366437c80051b3937a66fe806b00d216bc0e48e5d165d366673c8dfd15f601ec7498e8b027600a430786130e121be430186270182023c0868111008e38ca302c07f1d1639e40a9813b005218140028de9018207046cc460580fe3a2c73c8153027601a40148605021a023c06086290dce185403081c1038606342588b589cd307040db8b328c0b3a4c0a9813b00d601a401485af0c0a01fc71980610382070c72e8b589c673a2c73c81531aa204ec01485650ab6184c30a86f90dce189c06080911c6639a44488e95848e08f2719ca9d1bce2ada302c11100e63a2c73c8153027601ac01480471c66181c30282ff0df21c2c3138611018e01841db81c103862d6425882fa9d2737f47458e7902aa054c09d802916aa2c1c595807b0082070474980610c1e184c38486f90c06189c060808f000a02440868ac70222379c0238aae9d2705542d78e919d1a3a3e68b8b609d1b01ac03485af06ca39745b64e8b863e01a42d78e7d1d0f3a1c744c1a516193a1e18f80f31c4201ac03485af1cee2c5426b8b1d0a523a162518b1a9d07007400f8a9f1bce2ae26efc5af1bbd3a060e48b2e9cff16bc7324e7d842639ee034818a9cf30c7c0798e211aa22b3c6fe8ad11cee2b6426b8e7515c139de2d78d169ceb01ac0348e6d8b5e397625885289cb7118c1c34e5185220802390c06b00d216bc2528528863f03cc710815502a6354409d80291ca22b3456b8add00f6071472c87211cb606b40308a9b0c1e184400e87090e16180c2f08e3515a205b418f4e5380d216bc6a98ab3834a2b42390cd5102a6394456b81c5159a01ec55985650ab605cc12180290b820aa45698193052e1c8472e4e51805e3944729807b1b7a2bf2729ce51156635440a985650ab605cc12180f31c42055409d806b00d200a4736819316762bf47238e531c9539b6559813b1cda07146b24e7380d216bc6a98e71834a2bea6b2c0290bfe1b24329817f0022001c6b24d89834a2caa2ffc0290bfe18ac6c44e6f86ce35222f5c5eb030939b65598d5102a615942ad8173048605540148de916022d5403d80310bfa394e3738e691121394603480631ca2080403f8ab31aa2054c2b2855b02e6090c0798e2102aa04ec03580291ca6392c37388911cde06b47364e6f82aa2c247348b6d0a762daa584cb090a762c2a736c02900fe03cc710806900d604ec0aa8ab31aa2054c2b2855b02e6090c7298e4b0dce17142e185af09ae39b46e18b609cdb2acc6a881530aca156c0b982430b5e22447348e6b9a2e2c0a734c6470c5204ec01480c1018e023c221810d0222059a729c5c50b8239a47314e5180fe2acc6a881530aca156c0b98243052239447298e6302aa17142e08e699c6a2cac23884631131398e71a8afa9ca7071455980f31c42055409d806b00d200a472586e70cf609fa728cab301e638840aa8153027601ac0348029160201ec71a8b231c961b9c3148647018205940478e52956703cc710815502a604ec0358069005216bc559821b1ca22c045aa819302ee01ec5998b571c6a2c8c0208e5f0522398c2928b591ccf135c732cd1716a1398e29d8b5906ce39862318d6d80c235b40b54e5f9c6a2c8c035806300d217142e185af040206b429d8b5909ae2d446e1c3351b860cda559c1531aa200a42e08acd15ae01ec0e28ab3055239340c982970e6239766a88acd02a62b5c14b815515ba396409d8d4e956735440d68a9b003a055456e8e5902a62b5c0e28acd00f604ec0148e5b00c2184438585e10c1e1c242fb860301e638840188175063f0c7c0868111008d0c7e6a88acd00d616bc00c808f01360cdc00b8ab315b20c7c08f80489cb7010401e8ad103522a6a72cc5af06c6395e68b8ad89ca3054c03480290b5e086c6f48b0100f600c42fb87090c1e394472ac1bf1bf5394e088810c9ca3054c580807b02aa2d5409d80290b5e345c5a8804306c60182727c35f00c13936599821b15a5392e0df816d008216bc30a865100c2061c247850f0a5235245b64ded839e37b2724cdf11159391e2d781a5163d391657b825d165d390e19b8b368d1b1be43464e418a76149230cc61900c138fe30880609af309740308d7901f933ae030838719d6183a71ec61d015937566ea80c1011e043271dc13b021636e271ccb1f04ba2cca71bc115154b06b45524e358b5e388a719c02900e6011c0198e319b6a181a717c095018138b612e819c9c57107c1c68443083138a62218a4c9c4f054c0e7828a832b0654712c6570e05384670880609c47072c0d24dfd8b5e37f2710c6731c2e00bc1238ddd9aa215942ad80e91bba08f233ac7110ce9387e014807b027e05940608d8b0c8938762e285c11c3711d42284e198d4e19f43064e178ce6091c57546838dfe1a0a2f6c5ed0d4d37f60e981a48ce719cc2e08df11bf209bc6fe4e158b26384e2df86fd0e221c3a32bc6f10cad384637386149c1b170406bc0d7054d17ce2f986b09c1707340c54d1b9a36119a6ffc2a1050d19ce3398cf09bcb15946f24db7845a2c3a35ec7110d7919ce33985af129209442b28dff1681) (ReplayFast.packedGroup 6 0x4ec73986530d9218ac7174aa58c0a060c18f8ae3111b00fc10d81c5027600a471786290dce19443308e7303262bf4731866b82da38b2334c6f90c4e38ba302c18315f117ee44885e384e223ba116c0691b0d060e302888d030608b42f182131bfe2c422f1c605111a060c0ad8b19063e2b9403d813b005238bc31187090c820dd6231816a845b22343028183017e01ac03485c10b8616bc5878da5045a07ae29485250946151a0c1c15b00f60c7c09d806b005216bc0c185e306ea191432386f90dce17942fd86270c9e185433481eb0062064c0bb817515d22cec01f809500c2005c1b182ad1c8507ae03d813b0052000c00280c303d6064c0bb8e4f167507ae1db807b00d601a4014803705fe07ac72381bf1b4e123c17d41eb80f607aa1bac5e302b601ec09d816b06ea188c3848663154a07ac3354aa582b6064c335c46316750dd609d807b02ca05ac2e0818304260a1c2f182ab02b60c7c1ba819315d22cec0898461157a039459c4375827601ec0b585c10306084c14385e30556056c18f80291b3a00fc04a8ab90186199c3358aa50df21b2459d85fb0c2e06e401b837500c136765798aa5018602441078ab49573056c09d809501862a9459d81eb837207aa552c443102d178e0c1821302b637fc5a4831f15d600fc03d813b005238d471b8b210bc606fc727418382b601ec18f813b00d601a40148e5d154a38845748e3515ce392c373864715d60594150811103052a9609d8e5d00f600a401f80951c5e387c3148111022a1b9c0c186150ca236741508aa4911b181418f813b15723a2472e888d15da2ccc04a8e1f022a06b4553488d9d1204ec55c8e5d017e15942ad82430c0a0c7c03580690b8a16bc4468e2115d238d40d68135030607ec2928af7111f345c6f1488d827601ec0e2806b00d200a42e085af007e02547178e1f0c52189c08886e70df2060c30a8679055207ec030827b0a4a097407c8e33111a142c4474e8995720c7c302813b00522b945898e2f1d26189c54f86f90cf206ac58681c11b87097413d4ab9817e0c7c0ae86051b862b945898e8902262ae41078b109d130c7c572807b027601a401485af1d1609747444e93863e2b9401f860500f604ec08a81650c8e1b9c304801d008d3a2e04a803f1d1603f26e1c31f0b8a17046e181351d2606b41544dc3863e086c576803f1d3201ec05f813b00c600a474b8e9f003a00845538b4f00a206b41a38e4d16a2064c0dc835d1a9d181603d80bf063e04ec03180290522181410982871b86086c576803f1d263a5c74c8e9f003a00845538b4f00a206b41a38e4d16a2064c0dc835d1a9600da74fc31f15da025401f80bf02ba01ec09d806b005217142e085af006617dc38485dd0c46005c06182ad076e0cdc2288b5108ea0abc5a78e9d86120bd274cc0690b5e05b46fd4e97817e0c7c0ae83071d2e3a72749c31f04260a1c10d8aed012a01ec09d802902223a640b386450df217ec3138e9301860edc74ec2ff00d60c0c5a78e9b85620bd274cc31f04260a1c10d80bf02ba117422884651d2f0f045a94e938b8a0c7c09a8213050e02fc03d8029006e064c0d68e4c9d1718cc31886f90e16189c32180c31cf3059c1db8de988ba11426e1c2910c0a084c143807b063e04ec01485c515ca2c4c01f809504e22c446e18111026603f405c80e50c6618c44708b170df21c2c313864301860f540b34dc3863e2b942e285c10f02044c0b08ab911ea039423a4605852201ec05f831f027600a4302818315ca00fc71786230c521c2437386030bee18546e1806100f600a46f48031003a2a7c0d68b0f035637826f4c31f15ca00fc03d81e3161e06b454f8dcb803a39e26e1c5650ab616bc6ef8b1902b6090c58988911be20c8c6e54183863e04ec035806300d217142e185af030639746f48ae91c4238d41008af50a762bdc6e18de29bd304ec72e807b005200fc71786290dce18543288de91b39397603d8193037235926f4c029027638bc31486e70c461c2430181831bd23972743c48f0a51397603d806300d200a41008e871cba071c719853b1c6a2cb2743c03f00d216bc00381a5154639e608a80469cbb185401f813b00c2194403580690b5e061c24785291c66143c52088fd01f21fa2719ce35165d37a6014813b1c5e18a437386610ca2185401f807b00d601a42d7816d037e01840c3848f0a52067c0ce8e4b0a1e09740ad8b58830701ec09d80291bd200fc71786230c521c2437385f70c2a19440c18193035a367609d806b00d216bc723816d037e01840c38da1091e14a459f4605863e171409a86051bd200fc2e2831f026a00a409d8de91c5e188c38485f70c521b9c32881830326189c37c8633012a04440348d9d01fe03f420981ad1c8e2cec0cd815b1c71060e03d813b00d601a401485af1aca00c40dc81bf038e001c72381830352123c2948b2e9bd301ec18f813b1bd235940dc81bf15d206a45734de9863e064c7194d9d863e04ec01485af1b3a1b9c3148e2f1b35367603d85fd1bd23672719c1ad15d137a632885c5063e04d42d78d17000e38cc0c98de89c6701ec09d806b00d200a42d78d65030607140e3848f16a214a46ae4d9d8b8a0c7c09a80290062064c6ce8de9835a2cda6cec06b0b5e013c19a4605863e044403d80bf027600a42d78ae5007e025471786290c4e))) (q (q (ReplayFast.packedGroup 6 0x2d8256fc183045a143c0c98b3b0c162daa400c13b00c2184c37c864f00d216bc6d38d88830719ac03580690b5e08b4294848f063e04ec014818310022b8c03d88eb034a364c573816d030123ae2d783631b3520060c1866b00d601a42d7822d0a52123c09d8029007e2004475807f03020d8c73548eb80d216bc0b68e70900300fc0c1866b00d601a42d7822d0a52123c09d802900f62004003816d034a374c1b18d8c90030d7c0c041838306064c18f822d15be141c03585af00d2149440088ea95bf2ba43058af491d72c2457e480180d616bc034822d0a52143c40088e989462cf2400c5af0b8a170430584711a2e38d42318b63165a104c12e88e8830719ac03580690b5e08b4294848f0c0a055c2878183027600a47038b011d322d5401f807b06be06040c988008cd708b430281570cd607140dc88019666182c5ab466b8c0a055c58981c103762c3471a8b0e845b18140ab822d081b10340e381c91625103658e81c516b108b603f860502ae143c03485af045a2c745ac8b6d081a0694597440d863e2bdc01f813b0052352403086110e161974335422d80fe18140ab850f063e16bc2068b1916aa2bcc1168b2b04ba20041b28e8e900308b4595816d063e2bcc01f813b005216bc03086110e1619740d184d71d1d103603f860502ae170456f82a9081a3314475880115f22c4c58a8d59161d37d614b8936900301a46fa88010326391a6fac5c102ae0aa403485af1d3206947238afb164e356614b8413126d20061b3813b005200fc03086130df2193c2e08157055205fc1098df51ab2200458184130bf537d60348dcb8b5e37ea6acc801052e35642fd4801807e0d9c49b88011ab3104c59b4cc5863e01a42d78df4881b1704302815715be0aa41b3831f027601042068ae515da2b8c574816d03260a5c4004adf863e16bc56f8e21111f38d44474adf881a398c1b3807f027600a401f8061081a23ac30a86e70d8e183c384860315be104c59381a91b962ab256fc13b1567118c22448eb80d216bc18e81a51ba5103603f85af0c0a055c1b3813b005200fc03086150dce19ec68b840c8823118c47a440d827616bc33382950c962d4214ac5a70b5e097413e88ef050223f414a84130822103426a84cd162a29ec10e821519b5199e2d786671601223626b88ea8ccf2c0c12e84d7082623aa302c18300d216bc3028ab2830335640c046058306143c56e8e59159e181418f8acb007e04ec0358069005216bc0df866715c214a4247888d0302194c364861700fe0182446c19315a6182c56f46678306143c56e831f159616bc73b8ad90c97104c2f0c4d71481143e0c18159159e143c0c98ad315be182c18f8acb02b62b5c71a8ad104ba181401f81c5159a01ec09d80290bc22b842d781a30cba1c2c68b861115b20d94030460b80d601a42d78e408bc316bc57084d71cad143e0c18159159e181418f8acb007e056c56b81c5159a01ec09d806b00d200a42d7850f0bc22b84294848f0302194c68b86c915b2185c2f4c35d00c11786302831f159600fc0e2807b027600a42f086530d92185c1b080608bc307140bf82710fed143e0c18159159e181418f8acb007e056c56b81c5159a01ec2b2855b048604ec0358069005216bc2f08181091e143c2948ad315c2345c56c836500c2183c30887090e16180c32e85e915a2097426b81a28a1f181418f8acb007e2b3403d8ad7027600a42e081e1055237e43338ae10a1e2002302c0690b5e05b455945e18052060c0ac815b15ae0c7c5658acf159a01ec2f0803f038a15942ad8243027601ac03485c10b5e194c32586c90e12185c33186051c9a0aa40f88df90a5633142928ae08c0b05640c1831f15962b3c0ad8ad7038a04ec32986c90c9e1be433c860b0bd22b4412e827c8bd30c7c0ac8acb007e2b3403d81a91b962a6a2f0c1c5027601a42d78e530c9e1be433c827b04ba2aca0c1c5650ab602fc0c186050bc217a41378243111936ee2d783651cd5223610d8dbb111a071418f813b00d237dc32786f90cf209fa6ddc31f15c6064c10d8afd1cc6369612e883c954b38d459045e9830617a45804801838e00a403e80610c1e184c38486f90cc6193c0f881810a1236ea333c1b900d601a42d785290a4a123c29581811a2607c22f4c0690306367458385e10c0a0c7c03585af15c617a440086670372071c57e8b0b03f61492333c31f15c600fc09d806b00d200a42d78aff05422bf403e8aa5161614a4292848f0a5607c433386f90c9e369c7384aa595fa0d9c6e68d8315f517a618f8ae3007e04ec03180690052064c57f8afd1cc637fc15085e88bc3060c18f8aa51b3a17845714d9d82b62c022f0c03f154a0a4430281830276018c0348029160e17840c98d9d050e2bf473185e98426080403f81bf16120d9c2f44d9d8276018c03480291d322ccc5ab82011c6a06b429d8e5f16462a9c5ac81bf00e60d9c6bb45e180d2060c5528b07052218142d788011caa3a6404a803f027601ac01485af00fe0d7c030860f0c22184c384870b0df217dc2f086310d2a193c0c0848f1a2e2d4420980ff02223674156800905ee0bfc01a4d9d80c600a400b8327003a0ce40288aa6957302f41d946f58e221bd42ac48018c0a060c2e285c3050e084c73b8b0308262ae40dc81bf15fa2bec0d48a9d06aa0cfc4004ab98052) (ReplayFast.packedGroup 6 0x85e2f08b5081ef363410f815b01ee16bc10b831f1a2e33ac6f7431f842e3634034806b0306087c0ad84cd02b203dc18f8dfd1b2604ec01485af00c2183c30887090e1617dc318865d0d2a2afc68b8669012a040c12e8b511d2e0cb433cc009006519a656b8ad9002a0cb210bcd8d00d201ac0c1821f02b613346fe82170cd1087e0c18dfd0cf23634034806b099a35740e1821f1b0a2c8233ccd8d0306087c6ce80f7063e37f46c9813b0052018433c8d8502ae357418f81831bfa364c09d802900c21844385869501ee16bc6a48d171ab2004c04a832d15b135666a485af1a2e0c7c0c18dfd1b2604ec01480610c261be431386110e161a5430787090bee03dc56a8b4d076e35641968b429ab301ac01482ad00120bd417f80329a93060c6fe8b208cf3185437386c70c221c2c34a865d0c62364c09d85af02ba19e408080ff00262acc12e8b591a2e0cb45a84ab38c2a1b9c3638ab315f519e609d80630b5e044433c8abf19d62c0468b811516a22a9c26b832b06720142675c25d11dd2afe5ac825d14f73684081467995f63314595844902c2383449b466784ba16bc19244d595ba104c56c40fb96da104c6a340f7830604ec03580690b5e199c0ad815901ee133407d86791a2e39b46f7825d14fe29ec26a4a7f95c20d9456c4a7b80523a2a33ccdfd1cda085a266c4cd0382070c7368b58899b37f45918e6d0c9503ee07b866702b20c7c0c18dfd1b2604ec0358069005216bc03086110e1618c432e8d171cda133407d80fd002202540d18d9515c103ee33380f7099a184c37c86270c1e1c24320815b088204ec07d825d1a922c02266c6130df2189c30787090c82056c0c18dfd164619e457d40f781ee363426644d59b762c2a266c36106ba351a10bcdd306ca2cba07bc66702b6060c6fe8d8d01ee06863258d5881ef199c0ad8d8d01f20c7c0c18dfd1b2604ec01485af00c2183c30886130e121c2c37c85f70c82197431386691a2e03dc58581a1160503de07b842501f205640ad821f027600a42d38117022a2afc5a68e2f076e0e34109845108ba05ac53f8ceb099a135426b8b5114f6085a675c31f030637f46c98029034637c40038e97006529fe10985a714fe2d646a38df109b2134410b4abf835a2a6a334c31f030637f46c9813b0052018430986f90c4e183c3848641043e2c8c6e981ad0cd1199e18f81831bfa364c09d80291b023674333815d1b1a35740e180610c1e184c38486f90c82189c55f8ddf15ba33ac5834ddf957e060c6fe8d81063e199c0ae8d8d1aba070c6ce8d93027616bc2098d17160635ac56c4abf863e060c6fe8d931b3a04ec0148d810cce05746c68d5d03860184308870b0cba16bc07c8abf043e16bc2098d17160604540d68aac8ccf060c6ce8dfd1b020c7c6c9813b0052055c6c4825d0382018433386110e1618c432e80fd1b4300440ce4d9d80d601a42d78e6d1cde3a42333c1831bfa36040ab8d890382097418f8d93027600a42d780610c22185438586e70cba19ec6c6866716da2afe68b8b610343135c0d046679b12070412e85af0826351c13e8abf1a2e199a55fc5c50b82044c0b088f508de037c06c8abe9a8f16bc6a34d8d9cea060a6c4c5af16aa345c2098b509b03374c2098b2a9ab32c8c0e18b589a93200473c8b4c99d705946c08e2e95672acc5954cc595f6044c55d4b4d8052030a58dc1831bfa0c7c56fce210e43378c57b432d89ae0cb233cc31f030637f4573813b005219e2334c1831bfa2bec18f8ae7027600a42e28aa3026a04543348b2b0cf305645688e2f1d1609c40b2466988261f52325c1c11d0118162318cea8a1f36145a4427b9b6a1a8210fc18300d601a410f827b166639b4144427b8306087c03580690b82170c2d7850f1b4209ec59f432589ae23f200ac1c104ba004c00a8103064a068a287c31f030637f46c9821f163e070409d802900c21854373867b063e087c5748183027601a46fe8b1f03820974140827f8426062a10fc18300d601a42e085c30b5e087c13dc6050a4908be12e88b2843f08bc585831f030608bc1448dfd045a09ec2d7827f15f6135c6dd8d9b04ba0c7c0c18dfd1b2604ec01480610c2a1b9c33d8e7d0501085e10f821719b509fe70b827f15f5142e2098dd284ff0974678427b9bfa16bc6ce8aed16b22c8c5aa864b1cfd08be0c1806b00d216bc3908525051208bc14b8b57030601a4254818c845f1c840c1806b0b5e01a429282890b820aa456f8dfd045a143c13f81831bfa0c7c7228af7027601a4014818b169a084c117827b15c219a433c427f830639ec18f81831bfa364c09d80290a16018430a86e70cf6084c13f450f863e060c6fe8d93027600a45768b590a1e142e2d7850b12912b7e0c18dfd00d616bc03487210a4a0a2411685c10552252c14b8b5906c20a5c18f8aed030637f46c9813b0052143e03086130a1e1be473d8ad70c4e084c71747218b82170c390854290032d540ac8ad68e43060c2e085c30c0919ae30780608c0b1c842a3450f968208bc73d422d9cd206ec5914183863e04ec0358069005216bc287860502ae08b4292852b0cd6060c5728af916262c646ef803f00f6200458781ef852e07ba400c183045a182c58d41838cd601ac03485af045a14a4247850f063e00a40c18af3160e00fc03d8adf100216bc584cd1706ba)) (q (ReplayFast.packedGroup 6 0x149210ecaff01ee073c14582911612087257fc0f7039e0a2c1508afe961300fc01481c71cc1238e08080f7039e0a2c15088e3027a2bfa471c371020235740e780f705160a844718b10955f2c64553c463146d238e07b8101039e0a2c1508291007e00a40e380610c1e1c2457f86411c6e05922f5c5eb00c114ee0a4813d160d11f638586948203040407b85c50b8209f41b78101842a00fc01485af02022a944718b550292345c5a8853b081a2d6403086110e161a5423e8df68a7716bc0e885250a762d5a552c5af06be2c22471c1470202085401f8029154e103403086150dce1b1c47185af1a2e00fc0a3802900c208545578307154a33ac30a86e70d8e18443858695028e085401f8cc4954b0bfc01f81470052018430a86e70d8e18443858631042a0ab400982f502060edc12e825b089a2a945b380df15b92abe308870b0c62183c38485f7028e085401f80291bc62abc12e821f843e040a557c5af1a2e185437386c70c221c2c34a8147042a00fc557844912fe117c71a8dd316520c9c184833b16492a9e07b85af03a207f60fe85248bc300a4030860f0e1217dc01a8007030107f60fe806e8203085401f80290b5e0d6c0808b550292345c1b88b51081a2d64030860f0c221c2438586030d2a37dc0048aa70bc22c8a553c1a9154e0cfc0254df7865a0c9c591833f03522a9a23ec5af1a2e2d442e285c3055a0abc5a78b57061606b41aa82de82030d6c10a803f005216bc0a38371081a018430886150e161b9c34a86c71a2e11f40808ceb198b17142e18aaf08920de419389b91ba606a41aa4aaf96c22cac19381a9067e2aba080c029042a0dc41ad803f028e1034030810101ee184438586310c2a1b9c3638df708fa0c1c17f86170d921ba42e285c1055a33141db82f9091e14541bf8dfb88e228da662c14706b6096c2268add16ce0f1c66241018c221c2c32e8631028e00fc6a38e33002a04026fbc14706b6238e58c844908c62be223ec5af0c1e1c2434e835b042a17042e18de311c60404520897f05de28f42be847d0a12290c1c1853d097a13cc51d8cd914890406308870b0d2a18c40a3835b00ce085401f8d471c660c9c12e8339067e0404558811100a1238e2d78d170c2a1b9c36386110e161a5410a8df71c66097445c82ed11c537de0a3835b00da085401f844d1b0e2d841968b2a9bc7183c38485f70a1d33162b2855b198a034c06f823a998b051c036803f0b5e023c04c81a5020603fc12e8cc48787115c22d85c50aca156c2e081cf05160a3c23a82a1078608fa6dbc0611b2e030a10ac2151b6e378a6f8c5c10b8616bc0ee81ea9bc703dc140450b8b82170c2d7850a9b7303cc09e8db9160208cc1474ddf8b5e0cda6dbc36f042936860de81c7161d367671a8b269b2b086c6c6c4d71075360e0e6806e9acb17042e185af06c2142c6a34cf186060e0253ec21b107923a614b88ac904f00dc33ccdc102d514be014848f0302064c474425b828e00fc12d450f805219e2285c1db0a4a14a4252854689ab00a472680c715a5134e2e285c109270dbc13ec45b04fa115a248c1db1cd90a4e07b8292882b064c207c21b1ac90c7e0dd81c5161d0a562e085c30b5e075c0f5429386e60a0622d84570b8a170413ec3c108e9096e04a821b1b9108562d78d17052a085403d8b06842b0c7c14a8b6d16c208545aa8dcd1656135c12d8b190a1e0a2212dc2950b5e087459d8193104d087607b81cf0a160a2a10ac31f052a2db410a8dfd0cce2caa10ac31f052a2db41b2803f028e00a40e480610c221c2c32e8b19042a2cac26b825d02da068a10ac29516320c7c5b68365007e051c01481c900c21854373867b081e105453e85a71c6a2cec0c98d830a5e096c140827d19e2087410a829309a6336a12dc52f007e051c0e4825b04b21354249849119b5360e0e48d4c9ab3019c1004d539b6e2c426a4c2b301120d6214ac5af1a2e0a525accd5d16b12d9600e804a89ab018430b86c90dd2184c37c864f0302061428a8171043a14bc66d4295863e104c7378149007e00a403f84d5036a018430a86e70cf63524593829516a207640e78b15166e2afe0c98d82852b104c5b285c10b86097414a81cd157d0a56209829516c93526737803f029201fc01481b516ca37f40e58b15166e19a629881931a991356209807f063e2d947378149007e03dc0148d87164e070c03086110c261c2c37c865d0c4e193c334841116a20a3c10984d4882309742084abf8a862cdc29888fe882317142e0847108222c0a334c1c301ee2c5455f8b51051e0a2c1098668957f2c540b681c3007e38b2334c0291aa6064c5a182a1166d0a560a481c308260a54581431f8b5e345c18f8b61007e00a42d7807f06ba2afc03681b503a2076c0ee81d716762c645aa8b2b032605b40a386689a2714842958d4c957f0dc455f4b6b832607c46898d52957f16bc294831f09462daa285c2a1169113561198e2f09a90c7e18f81db03a206d40368413029200fc2d7850b1a2e2afa58dc7090d3a0e0a55fc0290b5e2cdc58a807f06be05b40c9866980c20604307848f0e121484331852b03d9142e18f81d70a150c7e07b85c50b8616bc18f836d066a0cdc03782b3009a0d6218fc4130b5e0dc429484a316c5087e00280328307075c0d240f780fe060c03580690b5e03dc68b8e6d1635) (ReplayFast.packedGroup 6 0x103c56845e1963e07c40b6852e852b0c7c00a80f715d22bc4572807d03260a5422d83cf1596052c2074295802a0a54573816d00862ba40c9807d005216bc10f8af311d6178220acb15082a2b6226ac07b00fa2bf2116c0f7021e026c58f8abb0bbe2c320fece69045a2c7a062c0151c4216bc0fe80c516b2399c06281f59b96072c59140c583fa03dc2e285c30b5e13540628dfd039a0a4c2f18335066e35246c140c58b5e345c0fe840d09aa005471080f7005215942ad86951aa2042c08782930486044400c808f0136072c0fa845b076e223444784d7162a2b64561816d0782086c00f8b5f018a188c31487090dce186c32880af030e0e7c2478b5b05ee0c2c5b1488f9aa22c9c568814b1029223607b845b00522b845648b2f163a052c10d801f02da0f042878b690c4618a438486e70c3619440578187073e123c5ae82f706162dba0fac1cb01ee043c0478d51002a3884014821f0cd220546e98b1515b205b410d80c10c521b9c0fa8651114214240c3481581ee043c0478d51002a3884014804306ca135c5868ad10436030431486e70c2a018403d8afa8cd3005410f80f7021e023c6a88029165e2db428780411cde18a437386150cd2018234ace350bc519a603d8b0a8527171414945e3802a2b7a28acad11c3e2bea26ac06d03fa16bc26a818d1a2e37f400a8e2109522cb45b784d716c5135600a836f043e07f4206807f00da03dc2d784d51aa2043c04781a51a2e0a261ad80151c4200a4144804100c2184c37c86270a1e135c58a832d15b1143e0148ae1065a2c72144c35b00da00a41448b0d15a2010c10d80611b2e373a26ac0151c4216bc4478af6899b052c5708ad90893135c568432d84360302195c1c516190a4e085810f013601bc044813883fb074407b85af06e207f2144c5af034a2c9a10fc14b029e2b746a88af2802b01fc00a421786c2357210ac02916d507c659b83631675068614b88a882ff17ec49b4015802a0d841ae8aa50526351a081c25d043620d2080c5af1b3d005608082150b82170c0818543002a0a246ae817f0a6220540c98d5282ff040408180150512357444685c10b86150c01f80f301ee00a40bf8061029236446d58b3a82ff1844385869502fe2c7c0ea8e4682ff16bc68b8b37042a00fc26b832d065628fc157837b166a2cf41858978802b04042e085c30206150c10a8217155e040c00a8dfd034200fc0148215020217042e18543042e13340a380610c221c2c32e863101e607c200ac01501ee087c0818217020217042e18543042a2c840818217020217042e18543042a2abc081840d007e00a4030860f0e1217dc10b8015163a064c0bf803505fe0c1c1818b6916ba0ac417a83b7078e096c570417f800e05fa00ac217020217042e181030a86085400a8dfd034213340a38448899b16bc5ac8b230a62345c5b34449807e00a403086150dce1b1c6fe8103042a0dbc47184cc83e32cbc7228a7a802b0dbc1e18103042e103401f8029002a2d643348b12802b01b42d781a5002905fe01f802900c2184c37c864f042a064c6a785e302fd005601f802900c2184438586950cba18c430787090bee04042e085c30206150c10a80f3155e351c5978e45002a07c4476837b064d085e08085c10b86040c2a18215007e00a42d78b33167e2c240a38d17039237f459b8061161e184c37c8627042e135459d8b250891135607b845b079e0edc26a4449828e00fc01481c900c2185c36486e90c2a1b9c36386110e161a5430787090bee0854224851506fe0df42878326842f04040cd8216964b29042848a428207040c08083711be1040e080810306e2142a081c0f706e2040c10fc147028a0f0c6d18ad68207087c1b88101007e00a42d7810316260a540c981b9164605b42f0c52f1a25040e10a8ceb020217042e185e10a8e087c0dd8371052a040c25182ff06060bdc1588b248bc300fc014821f03760184308870b0cba18c42f0825d14f517861b885af0a4214940eb84a31659087e080821506e20a5458441f1842a00fc014821e820700fc01480610c261be432786110e1618c430787090cc617dc10a85af161a2c8c0c985e1006a123c00280070a42040c0bf852b04e207c25b3cb5109ae28fa590caaf16b129ee10a803f14f52c2671c88ee955f14c4521488d881a36846ae453b9bc206fc587421780da391a080c101042e0d6c1b0835d0922351a10bc101039a03dc10b81471b71085e10b810101ee0734147823304260a2c6c2826f155e37f42d78b211611085e557810101ee085c248853b09a62d5229dcdfd042a03dc26984cd8b5e2cac5b68d1704ba22345b04217807e00a45578101039a13340308dfd042a16bc5b3853b042d2d9e5578491020114ee30a86e70d8e04046fe82150a752ca6220821c955f04040e68dfd01ee2abc137828f1b0a36e4109823306e23574590c03f00522c840e180610c261be43138e2f15a92abe557836f07852abe0808dfd06e208542d78aaf042f2c8c5ac8d17042d2abe0808dfd06e2068401f802900c2185437386c7042a238c675836f1655238e6fe853b91de112412e846315f50f0e0a3814916a908762e285c108c637ea080c0f7020208741ad83c315490876471810101ee08542e285c1078611c410e8aaf15f1087629d81cf01ee0a2c13785af043a2c265ac8aff83ee)))) (q (q (q (ReplayFast.packedGroup 6 0xa2608a833f0ee109fe2d7883b106a0c84418422b81c204ca10fc25d1b1908560038a8b04ba085207bc3130075015671a805480bb1864025405580aa017410f8aec80bb051c0a283c31b562b5a02acd930b8a170407b8055046601741448b5116b2135c115827d1b1209fa115c36f04550a262b2855b048609741448b1514fa2b62144c5650ab6090c00a82930512086c3338ae0852709742d7871f106a20ec209840f09ae025458e8b6d06de05b422d83b7019218a4373866103390a263338b1c842b001c2d78a891506365454c405d80aa08cc2b2855b01ee090c5918b0d15a2086c269805c83db0d3c081c30d007501766c0889080ab001c0e8805501ee01741b884d303a207b42b2855b0486001c5448a831522115408140f7842a03dc119427f96aa2c042e285c10b5e11c42318a3084671c8470b422d81b62d0a07bc21501ee36ac115c22b16a210445b0422b8b821714238822b16aa199c5b6422b8b5e104c6758b0116b2118c26b8a30842b0744003821500ab0154542421581ee0dc410a4217800e2a5406d8b48842b36ac0e88007042a07b422a421583a2001c477825d152207b6045806e83d709740ecc41311dd06160418b008203001c0418a8681ef2c9c02e8b2f06ca2c340168ae7002a364c57d80f71b562cbc1b28b2b08262aca07bc08300c101760e8800715160156045837100dd005600a81c1037e2c4a00ac32b1645001e003801501ee0764147822b1bca001c0f580158b5e345c00385af1af601546a8800700ba00546ae40c58dce188200ac101002a38846eb84d71bb1017600380f7018a0774145828f0522084c02e83731be1017607b810f011e042c0888d510202017470f814d160d0176566814315b901560628007002a16bc5728ae91af60054080805500ba001c07b85af0bc62b9c0ee828b051e0a4410982150a560dc429241019cee01fc003810101ee0764147822b1bfa06140f680f7000e0a3c0178ddc83db001c07b828b002a16bc2f18ae7036e2ba41b88afe830b001c08080f703b20a3c115828b0b8207b415580f7021e023c0858111000e0764147823304260a2c1488dfd00520a4c28a806706b601046b88061030a2b320f6c007020207ae07b81d9051e08ac00a8aea8203001c2b2855b020207ac6a884d51c4e37b4150823e83d701ec00a8ae28203001c07b85650ab616bc08081b505160a3c148821303d63544085810f047e044404782a1034a14ec28a41eb800e03dc0da828b002a2b940dc8df315d104060808007042e04041ad8007018a37c2080c101000e07ac0ea81ed0082010c59341ed802a38840628007020207ac0ea81dd052a357401480610c1e1c242fb822d09ae2afc58a41eb81ee043c047810b0222354400380290b5e0a2c14781a50522084c28a804100c2183c30987090df21904313816501822b32080c0c5002a2ba45788ae506ba064c00a8af10086001c07b802900c2373430985e315ce1be40ee864f1b620a3a062c007002a03dc2b2855b039e0a2c14782a11c0608fa003c5af000e399400a80071c0e2bb407b810f011e031426a8e21008604045898dfd164607f426b8b5903b607ac0f6814d16aa07c61b9850a83db00a40c2806083d70d6c24841858052184c37c862704fe0302080c015000e381c080813f160104060628007166600547038aed01ee043c04d8ac109aa177c2fb87090c46183c0dc8043011e00a403080c306b60d8c1db845b16a9001e2d78d17002a38840f580071bfa178c6a884cd03d6001c6fe85e301ee043c04d808f0032031426a8d510c9600a40808ad915862c9c00f8041030a01841ad8d64830b00a430786130e121be42fb86270066030c06082ff076e084c0c2410183d6001c6fe85e301ee043c04d808f0032031426a8d510c9600a402185e9002a38846fe840f0052183c30987090df217dc313810109ae2aec6e7801f042600cc06182ff076e06160c5818180da0bd2080c6130df2189c30787090bee00a4564801f0066030c17f83b716de12a417c400783d60314206852f1aa207c406281eb081a14bc26a8d51000e1054080400783d61034062852f1aa2135407b810f011e0a242b2855b048617841ae804301ee043c047810b022213546a8802900c2183c30987090df2180c313850f065a001c741804703562a7a003c0430052018430986f90c9e183c38486630c060054710819303da353c28485fb0302061419080070436012c0d58a9a865b00a4569832d161d178607b810f0136023c00c810b0222354440a888d0cd114be00a80f715ee2ba45788ae500860d94297821f8296087c6d58aca8a5f064c03e80151c4200a4030860f0e1217dc2978acb043617ac2848d4c8a5f064c03e80150a5e02642ef8ab48a5f005401480310042006c1588aee88930a5c0b2440f88922b8214acb37163e135c59f42898b5e01b40d2828883d703141b8850b06e2031414a8d5103d607c60a58141159907ae1b880f7050203141b882951aa203dc087801903d63a142f041eb818a0dc414a8d5101ee135408781eb03ae023c00c831f03e2064c32885e10a5e103c56c45e18b5e14842ad85c10b86158c17b82fd07a20c3c2a3452f82da0104014848f0a5e369c1b1865315ba1b2410d85fe83e3031459b8e4d15a607c40218dc90bc20edc17e41eb8b82170c2d781ea8ca3) (ReplayFast.packedGroup 6 0x38d454540fb808600b400385af03a204041ae80610c261be432780fb030e05b40d28a8a81f707442d7848f06e214a202ac0551bfa03ec0ec823281f703ec5a880551bfa2c8c0ae81d916b2135c5998007152217042e285c30b5e150c29888fb147e03e45a0822b0fcd03ee2e0815d055201546fe80fb166e2c0c5938297045d03ee02a815d0b820aa40d08dfd03be03ec2e281ed007607ac1b7847508a2115c1788069031907b62e285c100c6019c13e41eb880a0fdc22840fb83da07ac12e8b3b160e0a5c07d41a19bfa001c54681a103e20cb20aec1ef16a201546fe8b2303be2d6426b80071522022c58085c50b82170c2d7815d0a7a00ec18c831716a611d41a78b4f08ca0cec4de41ef843a001c549808b00aa077c0e685c10b86057429e800703de2a4a10ec05503be087404585c10b86057410fc0f70a79057604581cd0b820574100421d9bfa001c54c86671515085e0418079153907be1e1818c83bf01540ecc37109210576153824b1c1501560ae8af100aa2bb418f8ae90b820aa4571829703b2077c57b8ae90b82170c2a1841483bf2bb45728e1703be0c8c6fa41df8086077c0408141005a07ba0efc3730b5e14ac29084a315e9076602a815d15da2b9418f8ae915c602045788043028200b457988eb00c2183c3848641052e2bcc571808106e905760ae805516a200fc580813d03b237bc0ef8b3316022c4c5ac85af042e0694034806d0501085e040802d03720184308870b0cba2c8c0b684d7033d077e5a88b5508262d545ac8b01166617142e085c30a8611c42318531146507660ef81d8842b075c29441df86e617040038a910b8616bc140806900c614a4206852483b32c045aa8413043906761b7845682d329042848a3c82bb085402a831f0aca156c2e082a902ba067458a8b37160600b414b808102d22d840ac8243042e2b620cec15d00d2015410a819d02b2361c2b2855b04861704154831f0b5e07640ef8af915f62c2c566821b043d077e0bf8147007e0a5c0408df90646103c01580610c2a1b9c33d81df09ae2c3410bc21b1095077e0a38b1d165e086c6e141d98b5e0a5471c8e48833b170402a82a9000e07641168a8c81f716bc45480fb115905762e080550552057459b8b03052e0cac0d58b030b8a2ab409a841082d32c0c0a3803f1cde018449b88b30c1e03e4384864102c905762e08055055208540ae819d03b206ac220831f0b8a04d46c3806d08ae116c22e83b702d22be45858dbb153a01dc12d8dab159905a60a3803f052e02040ef8a9f022a1c6c0b441df828e00fc0168169022a2ac41b2827e82d316bc0b441d980aa08542e082a90b8a170c2a1847103b22c2c5838413155d07662e085c30a860a5c20a81d916d906762e082a9000e1714546819d09262cea0cec5650ab6085a0aec5c100aa0aa410a81df05420674196815d010e0dbc03744158a62252a208c1150f290cb600385af15322a2c54384d704ba23a20cec0550b820aa4196831f033a07ac58c42a18b5e0a5471c88fc842b08540eb8d86842b08541508007152616bc03580690a4a14a403183c316c50a862d7821500d601a4292852900c601542b2855b0b82170c154841102b2090c150825d081a001c5448a8d150e2a0c14b821b10590a860ac831f054110462e080550552170c0d0840d8a8e0f0e25c803a865b170402a82a903d9085602a821506572c9c12e8b370b820aa45818297116505a60b4878f0f12191c1918e10864b1854030422d8aca156c59d8217882608b40bf80db048506860038a8b151a2a1c22a825d0341085610b8b0d04ba015458785c50b820aa457c82971152104c10a8b1885130d746e3427f84b636bc54d422d8aca156c2e0823b054a05fa10bc055063e17142e082a9033a08561b9827c833b00b40a3803f03da09740b681f50c221c2c32e819c83eb0d74030808501062bf20f6c5c10b8a11c458f8afb16560a5c0ecc41308c624ca0aec0550b8606ca02ac05502ba2bb40ec8e350465076671a8af106ba01a403585af0a52123c0218ae5027607640418ae283b32b9c0b681c5005a001c54280610c262bac37c864f01b6061c10d8aca82bb07640fa805503b22c4c5a8815d16b2135c6f7840d1d3200b401f813b030a35da0aec1d900aa01a403585af0a52001c54885c50b8205745a0832b19dd05760ae81d900aa02fc0ac88011602362459441d98aca156c0ec8b1503da090c56c821b1b4a36720f6c1d9000e08b454941d99c6a015410b85650ab6076412181ed081a085403185af01ee0a8412e832516dd03ee26b80fa83db01543058b631c6a15942ad81d90486015401f813b00c6001c2e285c3002a085c14482a104ba09fc5678a8915f200ac04a835d01060184308870b0c6203f408881ed00a109fe034806b0b5e14a403180070b8a170413f821b15062b5401d832b81ce0bc470d427f82da00b4034806b0b5e14a4247813b0b8a170c13f883b106a061c1a783230ca61b2430b806102020c3467742a180c6001c2e285c115162bec5868ad106ba020c12d83b708a200ec149c40508e90a262e285c306aa04d4149825d04fe0a8410d8af905122a7a150cacd05122a6a149cafb161a2a8c568833f022a086c3af421783b205760ae805483b338d402a8159052609740ec8159042d0a4e2e085c508e22bec6c08aa71655)) (q (ReplayFast.packedGroup 6 0x13ae37c861e89d31c2433542818e120a02273c7090d251396344868689b31a2432c44d58d1218fa269c6d30da1134636986c2899b1b4c35a44938da61ac2248c6d30c7911c637886e288ab1bc434d44118de21b6a144c7190511103e38c86e4881b19f436543ed8cfa1ae21e1c67d0d4d0ee633e869086eb1b24374435b8dce1b1a19ec6e70d6d0cb6373864686571c2c34543238e2e16fa18fc7150b7d0c6638785be862b1c342df42a18e2616fa14ac6f70ab10a263798558802f179400b42818bba005a13fc095005635fa13ec5ab1c55096e21d83ec8487173c35942338b5e139a116c5af09d108ae2d784ea844316bc272421f8b06347a10ec2b91a0508660038a90842f001c54b41fd88ca0c1c41341f58906006a0f7c5db0b9907b62ec8cd283bf176466a41d98a0a0d3a0c2c5c9054905fe629821b17dd040633e869880c30b541a740558e1218ba00ac061168601845a08055002a018407d817f01e615942ad8d51047a19cc2e082a50202061473d810e830b354404d818b01da0194188803a82ff01540308d510b8a170c0c28063007607646f3817f01d907662e285c306a9061602a80611aa217142e1810b021e026c09c80ed010e00ec0bfc315069d018600a805501e6001c0ef8dfd03fa01847038a9116a22c04599802b027e03840218081158202440738b5302fe05545aa81ef043905fe02a80f31c0e2c0400a8b3316a204fc0158dfd03fa085c08540618b82005415480551aa2001c2e2855b0ac601845498b3716062b640708081052e039c5af817f02aa2d8423783d107761184495417f96be354456c8ac3012200ac5818dd9021604440b286450df2189c06183b7077638745b04061802a077c6fe81fd0b820aa402a806101c2039c0bf802b02960764034815503de061455b8b05160e02441dd81f4830b156c6a8856307a217042e2846f02960614040829703d907be1b18e8c83db00ac02181ed021a04446b741859672061459d41ed8056023c0c5821303da03020ecc055002a37f40fe817f029600ac087808f06ba07640f781f583da030a0f7cb05076e0eec70e8b0683b301540858111002a37f40fe817f029600ac02181d901020a5c6b741d980aa00ac00a8dfd03fa03cc55e81d9052a19cc10981eb03db18a4373861503e905fe02180151bfa07f42e082a900aa35445668ad3052e05fc0f781d914fd05fe6fe85af0e5e07642074061808635440038a8d1b7a2a0c543802b02960a5c0f68a81012208640aa8a9506c6018430786130e121be4320862702d603040618213088605fa10cc0071aa22a0c0158043021604440b286450c8e1be437386270c2a030c03083b706b60d8c22d8a9483db170c6f381b283bf005402a8d5101e6001c0ef81ed1c0e2a445a88b1316022ccc09f80e1008602040dc8ac10122039c5a98219021605545aa835f043b0eec6db421996a62c0458981b9027e077c10bc1110102010c14484651aea183a0f6c0551aa2077c00a800703da2a4c58a8b371bb22c0c56c80e10436020414b8ac303d6039c3118b5f0e1219040f8c46502d507b602a8d510aca156c12185c1002a0aa40bf831f01e619cc0ef8043064607b407381ef029607c40318071042e01820f8c055002a35442b2855b04861704154817f01e619cc19181ed01c2039c190803b05fe35440ef831f008607bc0a581f50c1e184c38486f90d3a189c10b8155043204440f88091157a2b14563845f0702020455b4219829635440ef810d1baa023c10d80c3162e0eec58c42179aa2077c085810f0222023c0f841f5808607d20f8c14b0c1e184c38486f90c82189c060821b161e2be42f3844883df35445668ad30282020414b80610c1e1c24320816b02ca2b6c230811115ba055408541ed82fe03cc339832300860c7c6a881df000e2a245468dbd1506086c0a580610c261be43138ddb03d702440604015802a01546a885650ab607ac11e8e0a83d700540d0c2471c15061623083bb143d03ee0038a8e802b015407d8b510b5e388c0038a91011600ec17f8043160203cc703813f162635440ef85650ab6090c33980151646134426c818506ba018430786130e121be4320869d0c4e2d041ae813f000e2a4453c85a701c2039c5608b530122119406080c30702059c10c822107720cf40908cda820306840bf40fb8b5e388c02a8d510aca156c12181010b8207bc15380fb011603cc3398d510b8a17042e181ed0a7a33b41a781eb168507b610081ed00d237aa0f5c17f081e0c840f5886c83df170407d80e10116170c128821f03db17141008069035a04e408541eb84362c3426b8b1c820307442d781a5020106861908ad510da086c588410180aa35442b2855b048603ec04581d1002a040402080f30ce6170467782ff03420a9c10081ad0a562d0c10b817f03be0c8c1908ad5029605720d0c0fb19de0bfc0e8808b01e619cc6a885c50b86158c07080e704a20ebc100817f035a14ac1aa8139021a006417181a1162a2b645618b5f155a2d6c10d839f0686217a0d0c1df06460c840d041df805600b456741a1842e171409c8e3b02bb018458d860e820335445938b0d15f6375c5688043005a086c1ae808300c2184c37c86270c9e030401685af011e0044087818700d63a1a07dc0f30ce635440038a8915262a1c54181c50282086c07d8a9909ae) (ReplayFast.packedGroup 6 0x47c3144ad18a0a013c1ac4ab988762ae2314c0490c5202ba567c1fb055509362c3824d154d2b361c483a0959707a414f4ac9828a051c69c4ac78f920f743eb45eb870217ac35046978d1a1a5a562c37105ed2b0e1a3854585660cc22a0c5410b8e1512560c087007513763418514858315b41b684dd05820cca55fc6fd0dae121a31cc639024d2ade27c8ab6957b0e4416f4abb848e34fa55bc2c9090d2ad6282804f03652ace20484c29563312c62984d718b51bb628786ec955f160c553c5d30b3d2a962e984010b41177e21a85d90bbd2a7e1fa8a82953b160c2cf4835906a119a1f8c3f115052a6e1fe84749533124c1d04a97885a1afa14ac49305292a561908cc095270fec1d64a918af63362547cb8f1726086c5cb4a8d8ade3852545c47b09112a26190841694fb0e2c1d1449b893615b206bc5c901ad29e653c8c148237046c53e4a7b8af62a2208dca7b1786046c5cd466f8cea19ba53eca7d18112a2611285910beb17d43834a8799de0aaa309c0f90c2609822acc01d006638c42ac4a858be60e8a541c5850b411b4636882a08e031c041d04a818ade164437e8a7f8dae0c642a7848894fb2efc08f8b9694f7044c08a8b8c94f32e9408a8c2e947f074c0c642e3839a063215ac2b5071e0b8a32ec2b10cb928ce519845f08ca3102519ccaf08c630fa47dc8fb1966118c62248fb88be119462348ed86e20bea475cbad00462f22474c4f50ee1238e23d8cd8915b1234454ccd70a5d229e23d8486911f14d42f88702845708ac27e833087db0fa41f68600911b007419f80489077104c193483589a60c7a305c0270c1507560ea806e905b345c67284fd04651876182839f006618740574827814a043a40ac02b1b6d2006240858b0ad907e60fc8505009a06ca0a8c1510142034a3f3c3c10f1f0dbc17d470b86d21c2a3c3c43d009e04e22dbc5610b6e34d23b9c1cf051d1c7e2038d148e3710cc23a45b78e36161c2c285750ac21c5c05d871f0ee609a413587850eb61e1c10183890b6e1e323b9c78104da22ca390c77304da229a367c5bd07aa1b3a38fc71b01761c7c135872111c202ac2de85bb0f1e1614473478f8e5e23dc35784110ee311e4244472f87120f541d147218b0e1c7c13582550ba60a9c15581cf051e056c47a840708d91c7e2b087170e361e042b080bb0e2e1f142b087170b0e16142ba87cf07121db410187e30b6f16ec2db85b508f2356a38dc5830ac21c6c13587170fc91c6e2c188f88e330954153471784aa380238ac5d30b991c4e21985cc8e2310cc35941078136041a387c5611a691c3627d85cc8e170ae417b47098b9e1732380c493063d1be62e885cc8def107c23346f38d561b5c243855307411bc62c6823c8dd30e3c1d846e78baa11d2372c38f075d1b8e2c680d104791b6e2ea85cc8923124418f46d989261b4e38285908da31ab41d146cb83aa0a2a364c5d70b991ae621586b88d8f0f8c1d082c306b11ac621086b08d071a0c14e46c384a20aaa35fce130b211ae601f803d0d6f09b40b081268d6b09f435f86ff0b211ace2ec85cc8d630e2c20d46a780860d94274463d85623a72023c1650c7a011a34dc6a7028a1a6a353c6a717a6053461046a78296051c0a78bd48d3705240a38bfa83d7008c01580750d3207ac6c786028d33047c023469588fe088203bc0770682009402e4693886e04e2348c1510142041a345c50506ad11ce202846d88e617242364689808e18f40b34687814a041a33ec2b1079e189a33dc079004a0d0c025466b82b61162257c4ab095e15b2334c43b0b99199e15e82bb0ad9199602081c11af1198e6b380c082ff05fc640466186de0bf232ec30b05ed196e1af84e88cb3055c0374653803a0c0c1a180330ca338c402441a389fa08b207ecd8f1ae5015612e81c100aa196c07e8011034503f612e814701f918ce07e8d550c65193e0ad862e8c9b0fac1c786708a331464037464b8132034a323c48f05ed18fe0b380490c7b36cc321463b84820b822ffc3730bfd18c611b82310ad918be0ee8cfe8c5313ac303462786de0bd2311c3430091188621c83ae8c3f11940b3461b8186359c0c3461780ca018c145461583621732309cdc50629184615882dc8c1f13a46b9460b873e02ba2ffc1dd0a4d144e1ba85128bf70ac417e45eb9b6a00d22f4c37105620bda2f3c1b70cca067a2f2c4f50631178e0ee828a8bc30ac418582e08bbf13f42e645dd9a0a121a2dfc61b01590c8e15882e0856f0c8c272829c84830adc15a856c847308e42b082408b4f05246b541fd805207f202ec03d00b9165e03f8cf08b270d7c72d41eb827e07aa2b2c13f1699156601e8b648a7706fc3264035805200d2018c029006100ce0148032806f00a401b44db8b52136a20bc5ab082d122e2b8848a81fb00fc07e404b807a012a0cfc041033d03fe01f80fe808f00f4023432980860ca20c3c02d030d032601580c8818700ac06140c78056031a060c02b01810c9e0218326809300f402443a78ae60e9a1d2c57307490e8e2b983a2834701040d1452f8ade164a12fc5ad04bd106e2d5841a883316ac20c45298b563332133c5ad04cd09962d6826484c716b413142618b5a098228ac56f0b2d0e862b983a0891b15c424644878ae2121a244c5710911143e38086d886331c4418c450b8e2218ea00bc6f9002d))) (q (q (ReplayFast.packedGroup 6 0x13c454846b587ba1ad22dfc3eb0dc90a0614085be9b470e544004da19c320e026cfcd230a512b5e2088ad6952311ec5484d9b9b3614526cec5911b371bf4545c6d715152d3e5a789ce92a70b341658952988331044fb4d978a1e23a25a1cb4314ad3656213841f13d9362621e8d889b270b2c4d44b9b8b9e161c1248b9a848716141fa82429b2307a429a4d8d87ea168a6c4c5010e11136e23d84da914f16a468288a68d0b1a1414d449782f2125a391c2db1aa9089e01682270e45361e12082de9b0b0f846594d838cce0bf25b4c57116d136065a7848c8d0b17c434246b58af21ad26bfc2511c0135e61ca856c9aeb0dfc53b44199a46106212bc40904ae33e26a6c24f0b4534664f289369687142452846d98af21b6468c4a3581e604ca4d9c5791685266e4d9899a943b0b1c5704529871614a24f2c38b199d266e4f28429083e266a4f2c99d08462792380c54d0e0127ae2d48d4c93c327dc1f3896a912f225c1f0885a92e7109c2108a3492db24841f3890292c721cc1f2885492bf258c4b9895f13c1258e4b1896d1439276620f89ea92c727644fa83df12c525b61ec83e512d928764c183d7143927864f083db12d135ce2bd8577113935c603384529877117c2328c3a987330e42318ca69adf04e404380ea9ad715ec2bc88449acf10a420f88629acb15e42bd88809abb02bc6b081669ab70c546918cce9a5f03cc6974d55887602e41ff83b49aa70dc417a48899112108c4324d4f81e6106a6a6c5ab148135262048cf6988f16ac6234d4786321a0414f4d398852107c4db4d1f871a105a68ac443110d28be517841f085226e2517c9c1084628da3c5c9bb084628ba3c4c789083e1e2a35fc56f0d7d344e16188a899af335c2c84d038aee273267fc5890ad933c61ff83ae99db33b4214842b0f5d33b64dd84310fad33ae67589c108621f7a675c42908561ed266ec9ed084626a266dc4f309e2267a57ac50315e93336666841f084a1eea666c9e508561ee2575caeb0a81331628381e10a8522a627888a9114d32ce16588a715332a6436e4a1387160e245094c6d885e31b200bc02d002d32be1f082cb074131b621084270fa13186210842d1371311e1c58700988b0b3437949b3884210b421389b2988310842138a36987f173c25e85a498570f8c4494c218b0a15b25fdc43508d52fbe0f085070a812f5625e8bc58812169224ac3df0b221c0c2388494978711e42bb8cd8977f162c11f47018ae61c025cdc4b70b3d2e4e25c853c971f15dc2974b8d87b20f8c50b4b6f96de2e343d384290f752e36215843113392dbe2168427085e1eb23c2c91108621e1215bc161056d2db627984f1122d2afe27984f10f5d292e27c8abe9443292c1ea8a2096d70ae41b48332941b0e2c1c48a0c8f8f0f643e34b698b5211ec2788d1c96cf07742a14b6581f21e725b1c06b05192d861f383df14312d7e00c81a500da0cda5aec06903492d6e27a8b3c8d8f0f8c363851496b30b0c5684b558af614ba363c43d0dfa1aac3634b51874a2d3e24986dc969b33743584b49804601725a1c3d90d7d2cfe37e852e967b0c6437e8514967730ac2318c6c92bf0f741f3895e872f0e5c2b64b398de61bf259bc08502b9192e32580ee966b13c44714b3385963462597c3e107aa25c2596c6830b292bd60fd8af4965713bc5324b2985962c72593c6fd0b212c961ed89dc92e70f841f183d512e5298653884f514c12c8e0eb852494670f4c22f846514660e7c5e245eb80fe17aa344c0750d1119960a3866483fb01fc0fe4afd80fe2bf256cc07515b12c8603d8166939f13c44e7412584d60492311c0790c451a660118698963f17542a3465380f2194a2c9c0830b252a4e2198a9295e70d74579410982aa042256dc02315b52b4621e8ad0959f175c5674b1d89e2229a552c25715491cbe213872e963700fc2d780431b352c6608680190b5e042c035833702a6005258bc15515e10fc62e883f0962b02dc55d49f382aa27ca589c37303ae01ba587c36f078218f2586c1cd03212c2e27a8486845708ac1194b098ad608fa583c091003e15946b180328c97192c07847218e4209a4135878494bf1f3c13588e68f5710843d549cf859a229a4e2c9c5139e13dc27a89c2939f271452f84f9139d271627784f309e227123d5c42f085a1eaa582c433075d15f62be857914dd2c0e2c6858b05f12c064c7850913212bfe2c683cf047d1bb627a848d0dda14d2317c0870c5d2bf61838465070d2bee043805095f305540834af780f20d8402e4125884a049257ac5d70a852bce157833b064d2b162518ac495e3029c0874aef8b9e09542cf4aed89fa120c197822095d7140c1004ae9886e1754144452382ae0a32290c52100da148a573c4f9090d2afe2bb8479157e14ba572c4f919b12b8e21c83b295c310841c583a095b3008c56c45ef8bde145256fc13f01022052023c11f00ea011a16ec03d00862e7a0bdc33905b9005e011803d012204fc56d80750c0e180c6c5801709d205ec0604add9b16030a369cc9f1926135c63044cd877a13343694adb823e01d40244ad9823e18fa314c02300ea18a256bc7030a2917b62f683848be717cc28a4a7d8af21642018c07d032606e427488150bee001401842898a0617320b8c42114f905be0b8816f05112b5623d84f109112b4e21c86e48c53) (ReplayFast.packedGroup 6 0xd7c03c833f082603fc31b863502021824193800900913b9e2e481388cb7020c32d4ee58a42149c1b6822c9dc713f434a4ee180ca062a225c46308953b7e17f821c958b0ac456240a7814a029c76e444d86b6113276ec4ad096615b276cc3c31db13b5e76b85968c0b050c3024edb80f600ca6e1c1c31b853b661c08ed7867233926b1cd63006d3b5621983b29da7055c0694dd186ba372615783288c37052c015821b0c3636a46e48dd10022061a30dc00d001e186a59bc531166d3b4610982911ba9023601c808c8c0b0d7c3024ecf828206ec27442418482006a766c06500ce149a765c3b7018512861e781508937128424d4ac586162b1260dc11318353b2649c83e312453b1e4a388f904e22272762c89b128a09c447b4ec3878a0efc2b64ec188f2126257bc34315ed1566039855887070cec1c184d70d3e11f4194438386760e0a75fc07f060e0e1c13d80329caf160c28b8e56961b2c347338ccc9d7b21f4470827112513aee473888704e224c275cc90f04da09a43b74d5b89e6356a75bc161024933fe1c78cfe9b9b10dc6e64a978af22a5a75ac38907b20e8a759c5951a42330a389c5d50e253ac61fd86e69d5f0fec5824ad387de02ec5694b938a022e4a756c50519bd351e215826b0b5a05846a34eab822a059a170c3ab05c13aa62d484f308620c62753c5791b6f335c58e4d398856109c3de49338faa10ac51b47898f1210ac2128932946334e46db8a309d4b02440a680c29d4713d44564ea19b662b6a71bc07f1c6d229e27888a68d0715ec3414e9f89fe11fc11944978afe125a74ecc5917ea086c6434e9984e216b41348ce09d2f0f0410e4e93813a006a748c6f3164d3a3e2d686be872f0e5c00d4e4582f23912746c02900fa06dc1924d5d812204fc6ae4697855e0ca434b82d29d17304c159801495130e345444ccd88fe3332744c43b07653a1e28b8694912f157c44b403580e600d2742c57f02f23902741c43907693a062b9842f063139fe10782aa83bb07742924e7d812a030a73cc153021539d61b585449ce7163c2644bd382822f4a738c32d02d539be00e803290a315ec2bc8850953710cc54d4e6d84060982735c01905bd0ee61dc860c9cd313fc6f94c3b8ba211d230fc0830c3d30e661d8c388fb31d9c3aa81790fb1399e0e9818a839b022c0e6820085fb0da415c82fc9ccb07446ac8ce69cc7034407746f788861bda1c1c35d070520d621588349b1b16146c64e619bf6006c0588210978b09542e78bc49cbf08143784e5d89ea15c4540854b0a92347272dc0bb07fe0ec21e8c56b0ac20f4272cc5af09fa1c5272bc47f096939561228d3e9ca709ac18c42a983f6175c15446f1848e1bc2727c14d0776377a726c2b91a2e20b423f82fc9c9711840a18b208c3b007c30e4b23873e0b42270c4e116453926139829a866713841994e4781f209f2678c43b017233c204bc09701220e8a722c20304450ef61c483bc82cb01ec0b28e439b8200ca682cd0515cd2a1654285909c83080c13882229c77140c2eb81fb0a7d386e2588df6999b13ec70d468b809e1a2a26dc4f109b5332e6368ccc830713840c1462f82b618ba34cc0750d312b262c38cca8e3704f456445a78bb21c6a1a9c03f0b4d0d461a985cb06a138e609f8dde9c6f0c0c01080329c6b37ec38b4a7f8ae229fa719c4230541120624082f49c631b5c2464e2f83d23382716c0bb1c570ff458246838d0614ba713c1610856119a711c06900d614921cbc209072d3886516899707ae282a623c421188d38562b4855d047921ee1c583a490ab215443d4de59c2a25326bcc58d1af120061028800920b37941ec83e51209387e2d585ad11dd38761c883b29c37145c1194ddd9bba08720e5c1cb03a208ca311c0250c45385e159801a9bbf02440614dc389ae067a609cddf0029258e15f833090ab258c1f388548733018c6e1409f8732027c10846f181a2249c37786f09817304c14b8c0a9c2b240413888a2967b15bc59e4c799892329c14b8c789c2310f4197834e90ab213c42a83e310b538366ee82f49c0f162c104856c9c0737ec2b64dff84e223f26fec2b11bf536563f987f704e21fea620cd9518810e5e2c68396816b02d400d4dfb840e006a6fcc15901dd0826104801a9bef076c0c64031805a00c26a0c465185d2cb61388269165927865c18c6f12db064c62c46db886e1b6a49fcdf91bee2782493c58d1a81225e2b5823a90f7225c43d4907920e243449383e1127d241e4b683e507c6241a6fcc99714160f8452c4df787ca0f8c4c24df584d209926f9c4370df1027604e809f0ad91a2e21e868a9be317240994def8af215dc5124a978ade0f6454b4ded89ee2a3266ecc6119b937662ea8dd89bd737ac1f283d912e137ae4b383df13b9379648183df123d378e16588a69bc30e2c21084189bbb162425a4ddb8af62282680c151026519c621b82db0ce20e446ec85c7069e34042364dd9886e11d26ebc5310bd9375603280630519374e15882f894230e2c1c48a109b9f16a45024dbd859a36f26e6c4050dcd372e70c83848833106418a4dc7947a16762c185d1080616726e1c06708b536f6165895a9b7710ec1d74db987ba276a0fbc5d703ee0aaa6dbc4231379356e2d484231ab536c6240801a9b5f0f6450f4dab85b20eca56bcad70911369e2788d9c9b4b)) (q (ReplayFast.packedGroup 6 0x3d4c1e980a705e2386c0d983970b1e05cc017820b0266172c2e4843b0a7a091c0df845103a630e46b2851b1035029e17780a6841726cc1058b3105de0bac6098edd19922bec7a983d305de0bc470d81b3072e163c4d98b3102e600bc05382471c1639ec2a08453037e074c61c811b0ea9074e1178eba839b140c58f41b393660c347a9820b08da338c70d82eb05de3b7458b81d30b96172421b84350a7a2bec0e681b283a70c3417782eb095a386c3738475026607342e381b303562bec4168634836706cc67a81d3034a0cc434a4b7588660ed254bc9b31662028c05f8c02872f26cc59880a3017e300c1cb441599920eca1cbc173005e0bc46b58396845f15e428d87f7045e20221cbc51b0ff508be40785ad04d213dc54b40db9af20e5a051c22f01aa036c7ab8211014608140c58e6100d20bcc069422f9ea61054171818f147e0634377806917be038458a810705462ff45f18bd716ea08ba5efc41517b72aec0c74b7597be2ff414b8bea93670844259c2eb1bf510561868f5d1806382c7aa818b05e22fa4036806909620c447ad802f096612b41758c131d26116c076847304aa26cc5ed8bf916ea2f9c14b84149ebb2cc41758e609807162c6014f5b9ea63d6670d854105c6382c74ac2eb18c5300e1028e94882b300c20a8be69eaf063c06a8aba9b3b04440844c058af23672092c26b024930061368b6897ff1ecc6314bf988be3af475d83d914b12fa66648e5a97cb10dc0994bdb88a630045f48bdb180926ce5f28bf917b62ffa400cc9b0a6231aa3aac7dd0eaa1d9c2bd851a8f670afc40040a785d6304c17580a700350176011805c8f4f1e9c3d987a90f5626ca7aac2510545389622d84729ac733dc712818e981331bc6508c9917b714c40df4bd386c214c41c34a298822122a457c5ad120106fe4578a5514520f54503419f82da06fc0cf4bcf9ac6030a0a3c147028a04fc0a58c08828f2f3c09e814717b52f3e5e98bce86670db41994f53862612a401d806503193d460a9868697bb2f743c04f4f888625d2770cee100753d3625f8c98966f0d8459b4f4b8d0e08427a4cd5102613d1e6b481309e8b01040db8da89e8713dc18a4ab788f22ada7a0c3ff1c75229e2b884f51ca519be79e866f1d091b462b888a6824b0e2c07c85ad064e1b4423081248cff09c433f8f3c995f0f8c0b845f38be632ba5b3c28b039e2d9a79dc4f709ea27225eecf3b0f292dd65ba80db17b9017619f835d00b90ade21582b69e7f29dc41581e912993cf61388e6c9e7709c43b6480598ce14c46444803900613d44024f3993de13c44f84f3794e613c45334f3589ea13bc53144e389c615b20e0c1c50382312a799c0a31da53cc6052810c9e5f15ec4434f2d8af22852059c0b300353aae09e8eaa988b13e46224dc180423702760c13f018d32be2138cae9513108c5444e8d8aee3b02726c0411d190da61b48e4c8ce30fec33846b788561ada6e8c33b1ba11aee2e986ba9c4b093c7124e57896e395a6d5c4391b5539a62d78e689a6701cc7374035803a00d2270c36d09c114062808d329d0f13ec7434f2b9cee00524d9c573136532ce2788cb2844f00ac1134d85884e361224ac5790929169e1fe85a6852710d41494d338b9e34ca70ec2b11c393ca610e83549c1b0da4385821d077e3b746858e0c9d5701d47554e7d828a39f231ac4350c6a11d2793c15303a92c262af8b0897f717545fd4e9188520b341f18e908dcb02ec3724b3996721452334c5030cd134ee2008d3a8933160423c81790931346e18a8dc51cd915fe2bf8e4494fb346c53e4f2584fa045c37b4f238ae61b42695c3fd1a55106621280f90831223e447852e9aef050c6bb4c45885a311250ec3e514391aee2c186ba892f11e424b46138406184a717c26d1c5d3c8613682a09a9312ec6a442a58bae0a9278fca4301f21faa78eca6f14ee142453a4f1b8ae215cc4b24f19845a08840ebc1d70a4d35de0208d769a833504641429587120a543974f17847a1bbc11f44d18b9e3c32233c0f91cd9048626886bd063e1b3409084669e2b09bc7364f13816e03c2788c5ad04061bd21dcc02505a20ee40244f0f849e3c361fc8a829b3b0f746ce4f0b82b211624ecc3d513b13c264cb898507ba25d2783c5d70e193c161c4857915093c0e09f81669bc713c46f147198ba61c62780c66705e9394e2d68e529c9709c44874dc1860a392c6e08eda9ac3187c6b0860a90770d8c41d4eff8542153c243444f889e11b277ec8010035124627c84f314c504961358491024913362bc8443071a133277dc5d50e193be66fd8c130ad9335e66b848c9def16b413586be99a714042ea8cd29deb13ec6728e868e1b16bc38641958a5e07a40ca4e258812161c2d145478bae140c0fd85468a3714bc71281968a33146c28c4ef3859a2b9a778c54f19b12e4e27e851717263bbe2e483588dc7081412386e28bdf07a42f74eed8aee28f42bd88910af22854775c2f318c7006c0588aba924f0814123892684bb321c631825d183d1a1634285348f3710bc3cd4c7d888628aa296c52d0a6631f2774cdf704650a960fd82a48dcb0fbc3724e3b85b63a0a6eec4c91bb937c625c8e3a9bc30f644ec49f59be20aaa4ecc389059a10b41d0497392e627644fa46378b9218d62e3834e864f16ac2b98de0820315a42ae823a81ff) (ReplayFast.packedGroup 6 0x25c11186bd0b7a16ec462825912d625fc35886f3188a0c74161868b12b9025e072809704470f4c49f816f84a202dc465409790a2263437e852d118a25fc4b58f1b10a21bf437d857b0cda080c1118a7b044e1aac2de85bb022222fc3798c45012e0e2c0b882c3059e0b140b780ab0c261ccc14046138dfa1af421e86ce8a5b1af435585bd0b76213c429852d0de60e2c0b88469887a0b0c05586ce84bf2d944bb40e581ca2b9c75c846902423ae45738f1b117e214437e87990cea0c6412f84f50c2623044bd84670f4104860908b310f2d184e42c882f0eba2a94453425f95ce242445d885712ee080c12f44699e3622fc4b4898b1326216c461897d0f46048427a861281cb03941e980b7163e24fa072cae7050e132423483b71952321c06f80e701ca30f45fe8b87179601ec58348cb886e04cc6a880ec90a314bc2bd885c909b213c21088528f331bfc37e8f1b117e256418c895112c219ec4a7452d909e21644c4884c88d32b9c14384c90a5a11a43cc8997190e0f4c75c8ae7050e24140a3852f0e0e139414e820f0a672f2c08f81131762308c560869101d511a6264852d1d722b9c1438b571e361e946548b31132e102c585885108ba232c4ac8707086a33cc2728469195630f40a1808306be0e04351832d02d60a6c29989948a5b2b9c143852d1952257c05b8b1e8a5b02dc29647998f321e5a598c42f084a2582585c8bf06321bf4428899695cf2b9c585883e963f10dc349813315823544075452d82220a1c205845d086e1a4c0998ac11aa221745858b8717962ff461e807b003e04fc2964b0b95ce392c4524ae7918a09c442e4ae38cce342a568c42b151928ce1ee8a328c73091c55a44db8c72106a207c6d5081e136a55ac0bb1a7d02a6054801a954b1d742128852953308442b58dab1cc12566465895912a92a5e21d813895172a2c19f833b174d2a2e645834317512a0621d83af157a0ed253ec0bd05de2af4582485190a21642525c98b12121a0c42b446f887634ac05c83fd08de2c5c09947998f460f643cc4a33888629f24acc4f909ea25624a8c421085a25424abc4f909e2255a4d9c57907121afc2c886fd0d563c442428acc931316f416688d50a96153454c8b0a92e702dc3c348fb885a0b34332854b0a9a2a6457348d5988a2c9a3cdc40718751b3e027868b026e0c746a7412188421e6a08ec43d1cb1045e221811d02e21b3c35481171b3d047608e81210a51234e788848515c123462108b5a84c315ec546425f84d21bf4383867509ca098412f829b01f2066c0f08ab50f39232e27b84f9131122fe2d5897e917b25a46de898a8d0b07a434248b98baa14f245bc3891e4522d6128882d8bb20a9a408c4f90cf51df62ec82aa8edf0e24788475581563952378c26b1cb91b9e20e8e528d6b0e24659469789fe173233dc5ab1c65199627c8e908beb13e423c8d048b9709a479e45a78286059a296ce4302cd146e2c185a0899b17542a144ad89e22a2a229c6970d610ffe2198eb0872f339c119418586d20fbc1ff8d270ac22a9410380bb04a2006c70e8397054a13240c243978b92094469f8f33055633bc074418584a202ec69382070036387421d810d072e12b40c243698176349c2b583af04a20da42e48452895b069c12e4453855633bc07843b380da0a3a1cbc5a704a2349c2b580bb072e3a241d9841d07620fbc1e98ae31cb623d42b08aa51a7e114c256882f117622d43b788b7117215ec27c84430d6a2a0408b8a7c895b02ec1d883ef07a62b8c1bc88c9099a232a1cbc8f50176349c2b08aa5040e15ac00d82d71b560e5c229c8c306f223521cbc251017634fc693856b040e006c1598dab05ae0b0c1cb882f117622d42bd8ea31152292c46088bf1d0e22f21cbc8f504a202ec69f8d270ad6081c00d82b31b560b0c1f383970af6114c1bc88cc88a7164437e86d719ae3a8c454848b09f2234c46884791d0e233a1cbc37910610da673082d717d10d4e23c8a288663161c69d42ef88760ed2117c2711c8a17d45c7422b95f610d40ec420b89ae31a20edc40b03a7257c64c41bf975a047c61a405d80ba00ec7708065031a162c55d8205048e03546018c631a8a199a02ecf5300b906ce6d9867a81c300f40218b98814f3344083405d80ba029c0708d6303660b8c6fb818d031e02ec10686f100d23d640368e25181106ce02e80b105d6006a0d0c39908d9029e071805d97b626cc12889b3061a0684598805d152e399c0c58e7b00da076c073825505e22fa40d984ad05d6029c115845b12e60cdc4a681bf026610f452c8c3911f629d44518a4504e20c8446b41bf8fda29641368c3914ea2da476240a38ae215cc4fd405d80ba26cc7a983111c7606cc59882f11c360c345688505072e05cc01780a31dc60d3c20e824713d611440a381bf0a5a146c40781d307b228cc40841d38d7e32a41368bdc837f15042c781bf0efa3cdc35f41478af23cba051ce1b13662cc417880a3017e0da46018e6680bb26cc073805c80970d7419f83811c32012a02ec1d3072e26cc59880a30366029c02e8091012a2f0202ecf5313662cc467280a705e2386c051805d022204c40d681ab048e11440c58c79036a0d7c6548c0b028e02140418c2c828f00ac1a986651851017605f814700562bec5dd8cb719522f3465a8079039201720e9c9b31662))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272254ac26d152a1f8a55ec0bb0f0d1e3649c857b0a5e1bf433a8abd0b9603cc3c64abd887602ec2bd8415058622a447b4a979aaa33c416b8cc6933b16a44288260933326741ee89988fa315ec29786ff0dfa16a42b784f31d5219ec13084290fa11e8e5be8b8509ae2de2167c7a3059d25be54b8a1707ce25ba54bc3df13192a4e4dd83dd135d1e2605d8b050ac61c4a35fc789197e2a5c2d48a930d7d2a5e3bc8a958b76366a549c4f1128924b629786fd0d7a1b5c05d8f4115aa24b2227c43707fa35bc2274a818f0e34ac1fe8abd05dd24e62bd852f0dfa12b44a246c7809e1b1a49acb271aaa0b0c36b86bd163a1c8c496c917127224b454a893494f72514525c57b1b4d28ce368889a93eb15ec2d48a8c904b13cc130481d903a13d441247af8f5e27e24dbc5030b9a0a1c7628b40935b16a466d88d904d209823e3c19318cd1d960418d5c8ebf1f1c3af867b0ec91d6613682690eb1025e2c780968cdf09a433748fb87c623ea4cfc08517a508be2bb822e8b6315242d8444b86be112a2efc5af0bbd1e6e21b879a81c300fc07040a38ade028a118c2311e65262e1c88daa8d8f109c36349878572383220cc5ad083125f62b88efe87070d741c1497b837a2cda2d8c5b11de1196e0408ece8c37050c32d444b8286112a0e2c1c50c3525de1ef8ea68f6f13c46c246f38de60f8c1ee87b692d32374134892492cb09b4134877a8d7f1afc1308cbc91a7234c549496190da10c43b6420f841e10524aac95512ea0f644b549598fc6109451d495793e210ac3e0495587be0f944f149338f02109447748719266107c21287de84cb348413247618ec210bc21087648ec321c4212876092a31da4212888a921321d421388928fa724243e984230f6124262128431136d234e16b80b311a3332475748ab828e2a32440c56f05422a34287854b0af215ec24388828f1b02e421d81328ef31e343bc826d11551f5e3eb826d12711e36134826b0f1916fe21d85be90e7056c3b9486f81de230476947a78bb20a4a3c2c785110221ca3c2c3e307ba21ba299c7ab0f0a14ca2d9c5b30f8210b43d845b3885e10c44d145338b6616f43d585330f4d232e449842b0ed1230e2bc857b11052306078809901dd03fe6408c85182a03fc5d2488187b22202399c73307c636ba3d7c4f91345184e3d7861288eb2e3423a45bf817a16fa309c6130f7922fe50083e314a121de44a83e310ed22ee7a8815310c7041c108485b90da10b443e485984e2235a42bc89907c621f2429c0b51bf60842428c8510f8a10b43da4851885e1e1621889a88f071e14217842d0f051ebe217842d0f5d213e166891c844f34e411389ee909b10cc372482f9e3e23fa3e3c431084a218a3dcc8f1085223322a8c55107411e8e1ef83e513b51e861798dfa8f3b026470a4799999202cc715479787c60f644d6475d9772309408a8c488a3b28fc77444b58b5a2382067c0cf047106262c5851d031212d2399c9f707ba278a379c7c70f75178e0a985e28d1715a434546cf830a102a345c55d1e2d19de2218a508c2710c44cf453388461ee2296c0631ae1121627d85170a7912066648e0688eb36e44f7446f8562354a1d6c43919920ebc1d682d901650b161628957130d113e01d80ea869b12d41b78480859f25bc1ec8964858b255c27989548553108c4d64285883e28ca140c0ab1575097e142806e844f34e421787d6844709b4740416f859a1232072c997012f217404b822701ca231411181850f4a26342bd856f12d610bc0b7893f0b223bdc37e86ab12fe09661c588d283ef1214788416f92d61e944c6825907a60f644ba812105ca2574166816f116a094422781f702a6305a12cc25904de22d212cc7a50af62c9c33a816f1cd904862ea8120844f21740728eb9118a1e94487816f1e7a19dc37f885082df03e44bf4121886a11d2072c121030a025c09080e5131a25ac49f8985055207ec2eb88fb12ba3ab40278d7c81cb048404b80e50bae11ba072c121012e21742bd88c5131a25ac10180e5086e175c2b788bf0e1a264423d85910dfa1bd41c5897e82432b9c04b885d02de23144878121044e34b4784422784d210ec2ca86fd0cea34bc736416f90ba2b9c04b857b117e23144c6896b121e09a40b7893f130a165421386fd0d7e19d427c8e6d12ba03cc09ac04f087a04d20b7c4370baa09a445f870d132213c4130842112fd04862ea846e812f265c04b818510ba05bc462812115ce09641e9825f044e1bf4428425f95ce0a1c04b879d149602ec264853284b32b9c42e857b02de231409085910dfa19d4736825f044f19d473689950f4a243c45381190d0505be04b818510ba025c09088c5017a10ec573816f07a60ebc1778a81152e158c1a68b1f0bb6337a0b7c57b0876164437e8675146a39b2090c097118a09a40c2890e81cb0f4c0b74097932e089c04b80e504b223140908f1b117e263442e899512fe24fc3d284f501f20c546e28f151169096642e857b1e3609644c64227812e088e462826b0f49025e4cb809701ca089c128822284b322fc4ca896b12fe164427a84211c25089e113857b0b2209644b58f1b117e2654468897e84b31bf435e86ab12ca25dc210838b02e22b842348798844f3c6c45f885910ae21345ad422387a602dc07880ed19de35444fa4097932e039442886fd131a) (ReplayFast.packedGroup 6 0x24f4332892509f20f742c886fd0dae123466482c30592396c48542c581be15ec234852f0dfa19d405b82c5087a013c09b80f30b9623f2162c0df13a215ec29786fd0c66037c05b8be501e619cc355876f09f213b44e287131b9a1ebc1628a1d14711dbe2bd852f0c66037c53e8a050dfa1b5c0b78a628c67037c4e886331a5a037c2bd852f0dfa1b5c3ba8a4913e213e4166876e8eeb037c3ba84f914c51dd621486331a5a037c2bd877507c6373c4b48a8c8eeb10a431980df0af61dd4696857b11ba25a4747463381be27442bd852f0dfa1aac31980df0eee28646f08a488eef15ec3bac66514c518ce2bd852f0dfa1af436b80df0c6627c44d189dd0f5e27e44f38cc1067612323b7c48d149118ce21d80b901be27442488415058615ec29786fd0dae12345314563924a157e1ec88d488d3037c4a4439388421f52113c17108d22b8208cc26d04d21e02073c5cb0232158a06fc55f044e15ec49c852f0dfa037c59a80e709de3cda073c5a904461f8a06fc0e701be15ec29786fd0dae2b4c1c9455f81ce15ec2af89388ac73af414e432195822dda113c0e7073a037c07389390ac615ec29786fd0dae2b4c1138633064216ec2788ec50d061f8c0b08a4c864315ec29786fd0dae2b4c11383208c6716a439086331519089e56a8226864315ec29786fd0b52088c13082690ef20c843bb463389e227f22b1c57b0abf14bc37e8675087a013c10c80b7160e04da299c68710c50e7666982871a2e0052190c3e31b4d08665ac88a882930e2c36340e78af6086429786fd0dae037c0a485a9109a039c4e285330abe0984136839d0641157e42688508a67052406f884d0af6086429786fd0d7a1b5c05b8be501e60e4c299857b0a5e1bf433a80f30b96235a299c9cf13ca28ea1c9cad513f9039e10c80df02920fcc2d48dd907261eac299826101ce2332299c57b0a5e1bf436b826d073b14cc3da439381be05241f98dd9109a08642d48cdb06423374130432184da0e7210cc3930432157c19087828abf2db44fa4393864208642bd8b3f0dae0e4c2998ad5122d14ce4e7877887272b544914321829208645aa80b717ca03cc37e86bd123a346449442198292213406f41498292037c2d4832104320e4c5b7826109e213cc4dd83e319b50e4e1e980bb0dca1ba420e87d105861b444e442198642052406f857b043209b429786fd0dae0e4c29987bb0f5a273c3eb453384da0f8c1cecda50f790e4e1e980bb0dd20b0c4548778843315ec10c83d301761ba416188a912890c8606f81491a5a0e4c2bd852f0dfa1b5c1908533073a039c4dd453395aa27ba190c3e306410e4e1c982690af614bc37e86d701be14cc2af856315aa26ea2b1c9cf11e1157e6968b3513dd14ce0a483e30af6037c6968b3513f90e4e0a480df1a5a08666d28ec882930524573814914f609b452587e28293037c6968149043215ec6d389c8864316a466d87b8843316a42bd84f301ce09842148da713dd052606f8a7b0af6369c13485bd0432272408885950dfa1af43558a3b071605c457089e50642105c0138093029218ca10ccd2d13f9039e2d484f3085a098206fc93901be039c10c8392873b16a427888a9073a2a321c9c39309e2133a1c9c9730af614bc37e85a907262a3429983d904460e7445487c88a672a444fe439384da1f141ec87ce8433086405d83d3160a0e4c2b585630abe090474142198af6086459a8474875313c466c421987a615ec05d8e3b1d06344c4b740e781be15ec49c852f0dfa1b5c10c89c501ce14cc468899d04da266c1ec83a90f5114ce0738a7d01be15ec29786fd0dae2b54267c9fd07b2288a10cc0df07a624e42c7850301ce37643c482190b7214ca10cc57b0a5e1bf433a85a9043209a42e5826109e213cc55f80f9136908662bd852f0dfa16a42b7821907b21dd41368ea9044613c44d743a9939e1f2210cc57b0b52336c546826d11c61ef2073c0df0af624e429786fd01ce2cd42b78ac704da3aa454940e781be15ec59a896f152e11d206fc4cf01be15ec0738219085e369c3f142198af6369c4fe40e7899e0ea43b780e7043213c42778a66843315ec29786fd0b522362073c4350baa334c6d28ec5050e26dc5a980e704311dbe267876f1271236654684ad0ef11dbe2bd852f0dfa19d42d48da50ef209842798abf0ede26d407c85ca919b13c44e444cf816e1e1c267476f89e213cc46644cf875202dc21b813301e6037c2bd852f0dfa1af46d389c9147627944fe43a981be24e43b783a90af626b21d4c57b0a5e1bf42d48da50ef22a3446c84cf11ca1f241d48a16899f0e2447b857b0ade133a46cc8d91e720ea43de49ad9b4e089a4cdc26d0f8920960d583508edf25cc3b747b993360982267ceb3099e3c423b7ca9501be15ec49c852f0dfa19d42d4856f016e2c2c52587b90b963acc0798133083a09844d684f3099e1dbc4d747b98b521ee441288cc961724e4134857b1b4e23da06fc79901bd113e21980bb1a02113a3ccc0bb1c560e443cc48d1817638ac2b585630abe10cc1fe83b511a2361a53ec3fd0176234453e478d84e2383a1d4c1611659037e49c878d017610e44c580df198e0eba06fca4b0af614bc05d898b08721bf433a84151bf62a641d480df01522c1e07985cb11ed1e363c68a9592722a54573c57b0b52292c6768a8d09e6)) (q (ReplayFast.packedGroup 6 0x199406b81ad035e33a41aa81b28ce7094416284c91182085c33942c582461ad417282c50816176410b8cd4858b074c16246b58246074c4c882510921048e739812286b30d6419a412383a60a4409144a799620c0c5c541dd894e3c020e9c1dd03a61ad435dc2510b1e076e677877d03b51ad673981dc8ccb09443be8f55081621ba279c4f3194118ce4af82511931074e0ee82510d6a03bc46081d3116a10ac11b842b1ce6085c31941d384a21ad40ee8e730b1e074a0d9c95f1776199465881b30bf11ad60ee82510b1e102c3be81ad04a2163c20585d91ce6085c66a82e5170632445d6849106861562339c58b0c650d5617282b306a919c672a82050b16035411f466592be102c6588e371715197e032806301160a3c7aa4633840a16ce333801a8b53174c54341258ae604922b1c97f1e9e2612287c211046203a2279cb01132912b603d816a89232e0c1818c9088e732dc2988c7a889f113c52b4469816608420eec1dd08d2265c2348a0b08e60f5c516447394161fb42178a13196629a2234c2510efa2b242038cef085507760ee89971aea29621b4c37913a507760ee831784a21aec2618cf883bb174c12881dd1caa08142c380e301b20aac07d823f035a0b8c5ff863b035e1c541a8843e83bb07743ef81dd0fd60dfc3d241dd83ba0f4c6658985143e293435a89f683bb1c6412883690766077418b8d7b043a1b4c7a7897e889f31f4521431786fe299c18b82cb14110ece0368dbe86d3056c1d9866a862f2c7436a8d23062e28443db431793be237c72389e883c315c46f1412392920da40918a7507a607841288d2904af1df445a81cf08e6056c14741e194a606146928a0507aa289a091ca7504a2174c69282570812352469e85a10a4215840c78c9b042231540e380b1005a048c3be88b5085630c40d68ed3062e2eac5f88c8d004a04fc57b412384a2174c2d08561042234f469281850e321fa4073818f18aa113c055852114e6048c1d18389144d048e40086af0cae124c5a28b4703c206b4618886f175600bc0918199103a0c7a227c879101605e44ff436986d225221cec39d12e2259c1ea89808857094443788b4873b0e7459783d714310e7659289f086d329d4162c2c508020da2162ca73132209441ce8cf9080e0b121cec39d076b1aec261439d9322101c53982c581ce34941bf8a1913e2292427a82cb1b022cca154c06705f508963e2842513d9086605c8a80833f15e41548eec829336c470340f5922a0b3449040a981ea02a444f40f5815203d40a4819f0ec225cc42d419f883a16e42de856f07fa213405d83b50586067c4a88b1d0a1e1d7c7a08aa512ee21fc2128762833f213453e8671089d0526054814916d2226a0a4c0a901ea05240cf897305dd067e0cf821910f9067e44d82ef086e02dc0cf81330a9a21f4079886d139e1b546918ccf1dd9067e23d819f19b10866519889b059a21b20a4c79901eb02a407a81490432215c56980bb1e8232f210cc41d0a2a086437e80bb157a1b5c4658b1d0586105210cc5b91b3624220a4c2c5029202a42d48219073a13c41124219829202a42d48218858b052407a80a90b522b4c05d8f41197a086659e84f11135052607a80a90b1e0b140a4839d0f0a215459a857705e221da0a4c5150dfa1b5c0a48ad51125052628a86fd0dae10ac0a4884b04da12b43b441498a0a1b1c0a4854d0432222a215cad510e90b1607a8ad30b762af416240f5815203d46b3888881eb16a4054819f01ea2cf442b80a901ea16a40cf8b3d07a602ec45586e9058628ca07ac0f501520bbe3ac884a858b02a4162826d0ec61d9c6028768858b35ac49686be81eb03d405480b7033e16a459e8857167a0f4c69682ef0586220207ac0a901ea09a41628833106e20e447d8830873b30ac43a42c5816e10ec20a82c31a5a02a40a388a9113503d642080f51091089642b8b3c833f13c4279886681eb211c47d88431a5a21146b583dd126a36dc164883e81cf255c213842f0fb5037e29786fd0dfe1b5c4be40a9858a037c2bd80a908d214bc37e87070cea13943cc896501ea067c21780e711b9067e06f82c508d225944f582611e6a29cc248839d015103d606f87e88153124416280df08d225940548563085615ec297870709ca1bec33686fd0d5619d42d989f111e6080c13885cb19863904112829d0e3603d40cf81130cbe3ad456e45b382c237fc341456392ca15ec29786fb0cda1bf433a856f0fc21f043ed877b07c6109c2d6820304e2172c6618e411366089438d8095033e382406140a98af614bc37d866d0dfa19d42c780bb15a63d040728b610fd2158c4c588f31bf6080c13885cb044a03cc05f8cc90151158e0b08b2d11f910ae217842b13e1096635582588923124406f89d08923124406f89d10ac6037c162857b0a5e1bf4319866504da16cc130854f0dae298c7798a048ccb1b5c3d887e10f8205be27c816e8c6718cc468866509222742332c26d0af614bc37e8665137a270c2158a7e8ccb09b42bd852f0dfa1bfc2b784310cf629fc51c46338af614bc37e86d70f621f8427c848d19920b0c1648e5b0f3d158e06f8919128613e43198563109a2494166857b1159158e31980df1232250c2bd892f11a2158a319c0df1232250c27c857b127a19944928633125e0fbc05d86e9058622b2319c0df0af6) (ReplayFast.packedGroup 6 0x121627c828999d60e4a12bc17304ae061427c82890a9614bc37e86d7091a0b34504837d13ed095e12b84850bcf151c06b448589f22f0c6b985e714d50a2627c8ae515ae15ec42b425781ae3c1c20e819509f22f0c1c987e504d623e20e6ca5111f628020cac5171be105ce12b80a90512073427f85b10b1e247443687b5101227543c1857b04da07a4546819517863364447885102e6273423b8507094e377434a428984ae073405485af09fe1c4c2ea886d101226e44d4857b0a5e1bf438186ab0cae11c4315895d090a27341448cc5197518ae165862a8eb309ac46b428990da273424b8808839b073414484f90eb2129c04b82c9091a1044381852f06f6376a3acc4f910a21d62144c1cd015216bc2ea84fb05121c4c20e84f90eb30e4c3d187590a5d1e8e2bd82ee8eb31bf436b848d059a1c820e6c18509f21e8c0e6857b0a5e1bf436b848d059a1d623d2c7bf04d6236a0e6c7a30af6035c27c8bc315ca14bc23d86fd0dae123416687a5039a129c25c89fe8f4b2f0c06b85af09f61c643898a008f4713e44b083930eda09ac41e4793859a38c22a3c4b90a8d179e23d8ae482db05b42f3455f8af2157a3c4c2cd0749177627c82cd01bf15bc06f854b0a9217720bec17d0bcd099607c82648aa30b342a846d985961b620d1c4830345045e2d5811689b7109426d441984d61062302c0830c090e0e15783828f0b02ec54c45f387c617ca3c1c4f909ea27523bfc7df1ca623d23acc7590ef715ec43e477784a21df20e6c1fb03991dd62d784ff0e210e4e2d883928edf0b34164896a8e0306f46eb46d987ca1b620d0c1a10401012e03c804a8aa315bc2a886fd0b22152438045518d5615423b4c06d1a851d8e3b183dd07ce25d23b1c76313091d9e125877c8ec70f7c50f45518aa20c623afc8e112522804407822f10f91d6642888e113521f1450485ad04d637b23abc2471cc518ae1f28ae08a27144c315439387262a3212bc25104ae035a38dce530f511c6627d8517097222e2242c4b909091aee3ab8425102d08fe11f80d9157510c62188472856f09b415b440f881e2b52155cd7f016e094410382ab054e06b47a3467f84d219fa27bc6bb09ee207a38ac9cb09f2296a27bc4f710051b5651089fa8da7066c75946cf89f22692363c2711c5d17d616685f48d7f13e427a886a8d7713e440146b58fba1f0c1ea87cc8ce319c43c9826b11611a6e53084f1165519ce6cb82a08803100445e467184da09a43bf45198a3208ca067c39908b6193c0674665944e0f64502465f92620f6449443938a9611ca112c225085e0e4a31bc4171a3e0e2c4ed4633916609ac3ca45c59166080c42545c3859a2d4477945a997ba109449b893304e2224229ec8ed0a7914966fc864a81ff1a6c5f68c15012a03fa28dc2d509fa3842279c06d16c50e561ca8c20898f131c2798a648a1f23d44a082711131074e0e98a5085cf0ae41738f1889e713d427c89d28803100427989fa84c3098444d44f3858e0b2c4e3440185920b2c4d3439d99720e721d7c401075e17242d044c789ee13d44e344a79992234a239c5711a3911a650483e314ad0ed67148a3a857f069c15f41a3865e068a1acc5ad11ed074e51e84431449035e0e980d706b20e5e02e892686b3074c32f803a83a7094407d81d283b717142e185af002a3a2c1ac41d381ae34940e980d71cbe08146d18c6283a709440e985d703b60aaa0c9c1931561076e0fd81d3830a076c0e9870b064609441a88637072d074e12880d7076a08446fe84c903a50ed606b82f319d1076e0ed80d7076a397a215c52109e50ed606b81db040a39546d18ce883b7035c69281da83a703940e983c701d1076e1288317030a132417281da8767127476142178b5e11fc67f41d3894e0c041838b8881af085c12885a904a2085c0e980d70d9e02dc12882171caa0844677820705460e9e76980ec842f035c1d385d3042d0e9e1d380d70d9e176410b43a781ae0944789439d9326256c1be8982842f02dc10b40d7830a035a1cbc1ad05550b166fd846883b7124407241b38ba6146a073cc9106862eb206bc0d7058a035c0d980e704a2076a0d9c1b301ad0d5666684c481af035c18bc251159d08360d3839c81e33b9411940d784a20e5c18b835501ae1df431940d7872e035c07888c1034e13fc0f9820d057f0e740fa8ee4841b13fc1ce820d0b5e0afa1cbc31706aa102c2ec821701621df40d380d7072e13fc476839d83ea08ca1cbc5d9042e1df40d3820d0b5e3a7c15fc2bf095d0d5606b8253154e2abc126855d0e320d541d981a709fe0e5a1aac2530ba60aaa18bc251062e0aac2e984c8862f0c5c1da84c8862f13240d380d70b5e174c2cc82170986083423f856d057f11fc27f8ce9057e08b2162c2510bae2a1a10bc2510a1e0a9a06bc25101ae175c15581fb01ad082e03a8d6c8327082c0c987a2841731741058c70824732145f9821b18ad035e06b82510246074e677877c8247035c07381d3073a102c09180e719de00ec35d806500ce29c429284728367039c263825100ba00ec338865e81cf09442d440d781ae0944162831703a6132407880ab042e039c2ec8cd505ca06cc6f58a748367129c4c840e78a421324073839d196e3c746f785910dfa1aac4c884a705860e9c50240d7858a094418b84c901de03c4339842b10de))) (q (q (ReplayFast.packedGroup 6 0x1c2e16e8c55060e2ddc0458c4d18b20c046288ac518b606f41b082ff00ce0ac417a83b7184e11940438b9d007a01c4031867d17c200ac09f80fd0c1e18663b68bc684130b7462a830118a20c1c5bb82b10412309c232808b08da0a3c151850f189d0b7616e8c588bdb0d7c01e80710bda0ece19c833f19ca314a16ec2ff00ce0ecc5628543094631441e383c10e521c2c5f08c570116021c6298a8b05ba00ac6268b9d184e1dbc30184e70c3637440db84cb042a312a1d9c0671622316c30c8c510cba18f43d083b281fb047c07e8e38851f018c0328209051d186630c8c5706c201c41818b770116021c6268b9d184e14c41a1876f08c6372a30cc36105fe01c45878e9718a2314c181804306762ddc045808701ba309c6268b9d17c21dbc0de802b027e18623bfc0dd17c11dbe56d80e3178d1db608881150ec3041c606475f9a662dda3accadb178d1ca65bb83030cba3142392c57109ea0c5203ec69d0c8201f4232816b03d22bf238ac5cf1539121e5ac84868deb161c124859f156634f22f5c3070bd503fe53c80fe821f2d740874415887602f420a46f3848a069c6bd82a28de312946fb46bb91d632540258bac8d73257c2058f4c8d6f04545d6444f91d2113a35ace77002a1a5e06b82868a8f0fe42a343af817615ac1d746838ba2286a339caed18c519362c184c28afb095455a43a992ea15f44c7898d1322265c23c83a88c6712dc577456b8ad634d2310c6f30d69176603d80368a73171c777448189022c542e245378a7214da2e2c1e7015112062e28ef51d0e0cbc23f85af090117160e68ef48b6b2e042098b70876b0ed451145b18792342a2d4c4f50ce5159e0fa8220869f08746e9834e8aa30fec71d45478b0a168a2a1c4a311d915064aa8e208a3f0d7419d85968a3301a428c444784d2111a28cc0630401072e0368d588343072c0d042e785ce249a25cc9fd097228341d144b98d52348c25c8a4c892f125c69f450b834e03c225cca230fc623dc7238a3a8313060425c81888967035c220c2f11cbd10662208418892f161c2e78b9b0b42036423844959a52121620480d688e3081478b446989fa05b2233cb4f0f11111e2b8842d0be90ec631082df07610e764eb82cd14150db63b78d9286d30e7452a836913250d5e3cb899884fb044c13e42eb89f614620d1c50503460cbc0d58cfc858b28f479287e484e709cc16242d585aa068c197882482e713d4216817285cf01747314127887602e46788567024d0b662d78696851316bc27f87b30d290a166fb82e30a8509e62d787b31d0d09d674f822d0a3e258a139c43903460b6419781ab06ad099627a871484af013c21e80b50271085e0aa845a840f176415541e780ee02dc1558d7f0b923b9c1038133035a35a47aa41cd92e601da0b9c9890aa105b617582e6824f13fc09c81ab045a08cc1b68962823307344e6407784ae046403b85711c3e049c0b9857b0a5e1bf4383867509ca079c27a816d0631079e47f882f0b9505ce12b811900ee22843b6889109ea10941c9412780ee095c425857b024d05b635d85a91c1d049e4a58795126e13d42128a8c80ef05cc12b80a90b5e0ce466980770a2e3a1c6668aed063a066c2338097023205b40f383e70a2a1bf409386750d561af475988ef0c56330447082891bf6085a0f3c58f113223d4759876315a624fa0b6c1190f2a24dc4a088b30b8a09943c8407784ae35cc29786fd0dae01dc2dd87710e2501de6b9852f0dfa095c05485af02e6334c2958273088e01dc38384e50df619b46b9825703ce05b47638d310fc905b638384e50df619b437e867504ae02a4265816d05fe1c1c272870308e21bf4285825702e60ce45ee827904e21ae40b087f70e520a7c4bd849683cf079c52840778e0e139437e86bd0d56142c44c88910e4a1db40b0829d053e0a140dd88870c9a20f475e885701f209d429486b115c21adc2228076888f05cc12b8571128e1e5449b894108f2212c35e8d731166391c7888931071619343af42738b1e095c05485af02e6334c6b9852f0e0e139438184710dfa1aac19c84c5012e11a409382731d8e1f946988a5084e705cc12b80a90e0e139437d866d0dfa19d42d78cd30a56132c0f3827302db0a6c14e808102c205b43c042738e0e1394381847117ba09c40b087f7053e2fbc24b41e78a1e206c2bf88f4824f21c438384e50e0a134c37e850b113222443f987250eda20f41f381611d6e03e471384dd053e049c222844704e6079c5a44469928e1fec4258937093218ac4988ad30ebd119e25c81a70a8105b66618e410afe05b2144cebb11ce119c3e7425988f2125212bc17301ae095c2bd8d73028e1db432687610f4e215c2a3883d0de2376a12bc18504ae09642dd85bd0a5e1bf42da870509a61af435580d70ae21dfc12882891ca623bc4708caf07c602ac792821114be0ba46fd428984a21aac06b85710eda1e043e287d5040632bc1c586f5015611e410884b30fc9096629786fd04ae0c5c144857109ea282423488a11486096447f42898b622a3463687c515a227da12bc1730f4e035a0b9c25702e60a244e0886d0f6a24740b0826d10b21a0a144c28904ae1d643da428982e60a2412b84f113a2035c12b880910da1e0c2bd81950a5e2734381817908e23a3212bc17304ae121408cc1190c651c4e4a3826d0fc9) (ReplayFast.packedGroup 6 0xeec225808306b610343518649070201f478140bf817e343c5f040ef835a313205fc04b017e2ddc1898c58817f02fc07e802f01dd03f602580c7861e316203ec1110111012e613804b018e052c03e40c7818e3144044c001067201441a18b9c80fb022406c8be101fa0fe44ba80c718a20edc03e80bb01120edc0718b77018e3144010807b006617e419585f700960f4c62080ab05a20e241d186a903fe0874629812f181a3cc42b183b707a62c4462b83bd0fce27cc2ba84af1a120d32097c4e71b1e09fc41d85810779012e04480e316ee03f40638c510222012c3298b9c8097012c0888b11025604bc60681fd007e04f44ca80e3010600045bb8029004238dc0b285f70bfa0a44196816706ee13a40da81e5040231320fec5030e1103f604480c718a202ec20580e3184e2ddc07e852b0296008403d80330c020f0c1e0859318ad052e04480c70096314207ec4c918b1022605d8089127e3152044c0fd08a2163c62a80c718a20edc180808916ee38dc2fe833d07d2119461340fd8b1e000462b80fd029606de01d8b768297315462b83b7018e31440108305184e11841f68eda81fb31540638c5101fa2ddc182856281fb031c62880d517c20eec1808974818f02ec19140a5807603ba046c3b707760bd41b78c568113000401d408781aa2dda03ec2af043a314a025c303006b038c5bb400386860ee2000c003173a021c5bb8089189a000462b8c27041201c401a81ab189500d6014814308c60d7c02081b71c9a3d14302832d1b6a05ac0f485d88007000462b8c270286118c1af820900e200d41c086a3065a059c0018bc7184e018c3b64035868600d462840038002315c613846306be08240388023023e000c62880351b42012201ac06706720cfc2a28c5280070d0c6d0862280030e6400083b7000631440258b771c6e17dc2fe8d8f065a0f041e78c5517c200d473e8c4f181a052c0528c2708ca3674590404b800631441db800100e2018c0438b9d184e0f041e78c5517c2119409f80fd178e012c30386091b160cb473e8f03181a0444343404b8c46044408a8af91819000e00183610095000e001800105620a3a01acc27027e0edc10480711d8215941098005050e0a4401a4003984e313c03e8b7701160a8c00183c118a9000e03e8b770116313414b81bb0282000c5ce820908ca00f4105808d0e5901f60a08003173a00f41db820900e200a400e83c118aa119401a8edb0bee17f46c784e9065a09dc7558b21018e3034088804d8d222f82001c20900e2021c0448b77189a309c14b8141078231540fe8035000601f201ac4650cf23b6a000c20900e2000401a8c5506662ddc0268b9d01123134613846505ba314418d82c1077e0ad476d8c4f0bfa0a5c0a08e7085832c441b0835d18b6314c1e483cd068e0b0215ac31b009a2e7416e8c51006a31541998b77184e11940448c4d000208240388b11077e3b6c75f86010a5614c41e18c5b18b20e042ff8339056a126a1dfc005077e316c18d83b705ba31440268b9d184e02241998b770002082403883cf158a2f844f0813f179d0efe002800306360edc0268b9d184e02246268001037a2b7c1e78be080fb00a40a0865b00f90c6e1cc800085bb00d462a833316ee01345ce8c2708ca0224626800104120b0c71b85fd0c020cb41e1899f0a3e316c62982b905ba017c2568291052e313c6ea8aff043a1984251831a809b013461342d386ba314a026c33316ee007400082091db617e46d983bf18a20b4c02643bf86662ddc00e82091db617e46d980630686188c56d86188667018c0438b9d184e0ccc088811f022a1d845e34333810e2e741998c51068600d462a8c2708ca082403886230c12183419683c30702017c30f43338002019c58882b1061a0bd42d88c5885a70ce419f81dd9cea314a026c07100c62b6c30c8048806b00040338b1118b20f0418781dd0f1d00060338b1118ae000422f8c5518b20c3c01a81dd05f500d618783c5077e2b8a000cc57000200d462982b905a62e740448c4d037a06dc62d8c4b009a0cca169cc57000200d462982d316ee022c62681bd036e316c0c18c4a85a700d4629835f041201c4169840f9db21802169c2091a6500d61af82090bda1a8434f8db50d1a11f46d98035189a0224045875f173900d61048b11037606f40db8c4f18b60b4c5ce833f0c363144562803516ee103c3ac8c268c372bcc3118413022239e4606440f80ce0ac4186801b05ee3434255809c806b25b401a42d3810e2ddc62c8c5b04122b14628802106760abc6e8840f05a517b6104807107020cfc19d8b9d18a2022462681bd0095000662b835f00022e740438089189a0b745bb8c27041201c41c3c0290d421a746da861b000600ca16ec20900e20e1c4cf852b18b631642518ecc8003315c1af820900e200f40008be1005605342f640018002309a025cc5b00732b1462c4001807a315c1af820905ba0edc385861b000200e40258c52807300a45bb803904391c2e10480710bee1a741c08343067e3144629821d061a39bc5bb42dd98ae050c01e835f041201c416e85ed89d21a741d9838085bb08240148b7700721cd439b83c708d908260338b1105fe0b7462a830706022ddc6288c590116021c1588ac5189a2e7461382f518b614c423281bd0e16315c10481431a1617b41e5802b17c1)) (q (ReplayFast.packedGroup 6 0x4f46b04045806e02945ce40138012004c62b8155008a04447a5404598aa00dc5ce801318ae0dac5618c5100122f1c1cf80271aa22f8461384650ec9004e62a8009178e117c0098c2702860ae404181670c8a362c7278be10142006a009c037173a0c740098c5508be0d7c0048bc702222bec19c834718a20c0402283810d42362c727804c808b00dc5ce808501dd004e5bb807f002500de0048bc70006309a019c009178e000e08f800280470dbc15c83370996339419c8009178e087417f845b00e605540ad86410c9230346138c4f0786044c02a8c4b03060e041b08c5a802731546298009178e2ddc00f830708be0d7c2078032800700245e3800301222f840498c0d008a3d243484003800600245e380230026023401b8b771c7a34ca01bc08f0005004e009800300122f1c0118c5518a60cfc01b830700f9004e03c8009178e008c0098b770092314c6ab888c8093026c00140138006309c06e8be1027e00245e38b0f0092315c081846318a60cfc56c400380122f1c0118c510ca6188c5bb860709d6000c180801280073144311860709d6194c5bb8009178e008c001801398aa02b40048bc701221dfa001c6230c0e13ac03c839f0c16004c001404980f200245e3802306220f041e38c5717c2030c04886251b66357c3118049015e314419c839b0c21026e04d810386120872061c009178e0edc1e38ea517c10296000834700a20acc429409b86120acc1db8009178e3a5c1e38c5717c205346ef86251b66309c1f7817b15b5023617f8001013602340db409b98ae339417f821d076e000419c8347173a026c5f0803b0149026e0048bc7029a377c3128db315b6309a046c2ff1d2e0c1c62a4089879e0872043c0810891007662c85e1003901ce0048bc702b205545f08c27181a044c781401d88ba00245e38c51003a01cc09d808716ee38dc03f85fd065a02241af8c5702aa309c606811302cd02265bb8e370c020f0c22e80351dae314a043c13b18a211740048bc706220874629804306ba0cec61380dd01062b645f08b9d005608ac0888f030c1e190c324847d078637441c284cb0a1a14ac7118c5a80e70074628845d184e021c0398b76810f0c4410e877f18a2314c19d835d0086020c22e8009178e0004015813f15b22e7411581111e06183c3218649036a11f41e1806f1ba20e141b8850d18b501ce01a8c53080a087201ace3704f6147a00ec009178e314462a801d17c20244613846d027e0dbc6b08113042e303200ec46d06de056422d4009810e0024628801d17c203545bb803506be0d7462b8c53079e0ae4631852480971584341401d80e630340a28c270012314400e804b08ba00040448083011a2e7401281150c7d0236028843503b20ae4674407380e6021c236804a80e7007457c405f80423b6a004c009006f023c5bb400980122e7404683b3010e31541838d330c020f0c2fe832d00e60074025845d07020d7c62b810902923032004c08718aa00740008051068e0ce4629835d011e2ddc03f830700be1a8434f8db508fa00cc01b8009035a06ac19489e1158a064a047c00102050236158808718aa0004047809901362f846068145025e2e7407e808d018618b41e181b700bf00740008051010e3154025845d00fe0c1c02f412f856203f404c8be1013630340a2808f010e3154025845d011a030c6c586450291021e043812f18a20eac191412f810e038c5bb803506be0d7462b8e9718a5021e202804a806b0074025845d011238dc13d8596803b012c22e8111003a2e740958c27181a04f40438c510106059c3228db51c6e2ddc01a80e318a900d6588804b003a2e7401a8ae9010e3144613812b181a04f422e81110106059c3228db51c6e2ddc32483c30c820f4c180846d025e33941c0833b18a504be1b0835d18b6314c31784e116d6313c62584cb00a900d60438c51003a2e74613812b181a04f4025845d0222020c0b386451b6a38dc5bb864907861904588833919a600d462a846d0c6a0c041c0836118b618bc2708c4f189601542658d16806b021c628801d173a309c0958c0d027a012c22e81110106059c3228db51c6e00d2043c001010e040c5bb4087803a2e74613812b181a04f4025845d0222020c0b386451b6a10dc588802f025e17640d886db0df206b44f0830b0991017e19c834705a60e0200ec04b0222117402f8c51010e2ddc613801d025f0bfc18382b105c2315200ec0731a6600742fe8c57065a169a052cb77060e0f1c62a40878096017c628800101c611b4186867d0149017e02f8075184d017e02f8c5501c604443298b7680bf04bc5f0805f010e3034025845d060a34cc2fe832d02933aac613405f984e04bc5f08099004a0444025845d1622017c19c80490c120cb40b381430282315c62783cf06de128411882371b06199c58b814880bf309c01281110096117400083430092180c30484e7065a059c02f81430282315c627836f19ca3c9c3278c5315623722097c111025e1824311412f8222012c22e832d1e06309a03ecd3300e6194200ec083003a34cc2fc8db30092223419c81dc809701f4628804b01fb0c2c62c40bf8286020c35086a3070e36d41968d33006e12b45ce81e301dd01f607e8c5500960bfc05f8c5708be0d7c613807d17c203545bb8e371b82180408883c30112165a03ec35f08be) (ReplayFast.packedGroup 6 0x2b5424482cd14d6153c4e688b7023a0b12092c5d30b4215847024045808a1aba084c3550991033e08b8665099e042451384cf024a02a458a80cf0cbe30043e74125899e049406b87a7019e171472a80ab144e278c4d8846707162852092c733022f02ec0c28abb0151045658a80a881fb04cc58b846c819f033c07e8b15040e02a207ec22512b2033c1e980fd0af20f7c08b811511520b0c08fc0bb16e904563e981150f3d045e1ef842502121f4c4bc811581761542084c579166903f64ac85b901fa11ec3e784251dda336207ec7cb084a283a077c7cf085e278a067c8710ec631040678c410e463554518819f058622a43c540cf8852107c1f383dd12ea1c8c4d5405f8e3e1934341405180be0142063c5710bc9031613e86f6818713e43c940c18492004205fc3e51671021e0a08086815f10b43c440ad84260732052c42110f502861b980ce813716bc06d40938842045a048c5710be9023e2d686c6811b172436140838842049203fc48302d901f621685c280f7100c06b407987f2320a03acb15039901ce124849680df03e447a401f8d561af400f405f8b163a1c28b847f0b5e395c10f84b70b9e14042cf8229130d01560c7802a80a3173c25b84fb0a2e395c586853e809b09541d7404585960d4a01ccc1f0d6e30d201bc7c716f500d64a68a5902c21fb2019c163010a0a7a015c179000100a62c38d4c804713d4011889b09ea288c01584f5005200cc2dc82811e0900ce27a89fc8057008c27784f50b7600ac55d8b1518c6298c05584f50b72068c23a84b8805721d444188490fde3b141ec85ee804713d410980231d8a00ac27a89450af6164438384e509ea16ec7078820805713d4267402389ea00a42bd84ef0a5616e44fe8a6314460e2406b825100462a12014c2cf0f4e11d2011c0ab042215a42348e60803f0e2c113401d91422274284889e802334fc00885c101f6038c69e40119a7e02c410285870b65002e0c7800080130944001c0191cc10006613801d18a2000419c801105620b7a000c033173a004400080290641000600584630106000c62983630286010c0048bc7000236a43078d8b0222044c606801d18a2020c0018c5300160d8c0a1804300122f1c3488be10122205472783b718aa18f4035810a800300746288011000206d400f8be10046316c0de80351899008e15885e906e2354c2c484ab0cb20f2c77c401f836a002c23180830286000400f8c4d005614ac01a8c5b0046362c3228e5102d5008e0048bc7003a31440088022806b00cc5ce81c30352312a015c009178e024400e8c510016118c041800318a60d8c0a183850d421a8c6c5832d1c720304727816b076e084c62a829104ee18f42798c4e803f002c23180830006314c1b1814300861c0400f8c5a804738e41db846e803f007401c8c50803b00440198b9d0016118c0018c53006a0c82008c00b08c6020c0018c5306c600245e382ff01fa314401382af067600d41c08b770d420c443468b2318a9002e0018c5306ba007462b80450022316c0118c4f0282007462a8c570006314c0218009178e00040058b77003e01ec76d804d0bfa07041968b1308ca01ca005c01118b6008c627801d18ae00240008083001601440e0805f1625002e00e8c5518ae000c6298009178e00ac0058be1006e31441cf805480bf0564076405198ae004462d83730046313c0a0801d18aa000c629804300122f1c00084e90c8201440898c0d02aa01bc0e88c4d052e07c2028c1410006314c02184e90c82187a026c0290099004600e8c57008a008c62781c90282000c629804300122f1c0088b770052007c03d804d9a963b6a008c01118a2007462b8009006f0c3401b40118046313c0e48141003a31540018c53008600245e3839f00922ddc008802b00162f840288b9d009a015619d800318a60abc0048bc7004e0b4434780c5015e04440898691181901461a086288023000c6298043003a31540118c4f028207240248b7700122f1c008804d173a01d41a08ea11c7d013617f8ac08023007462a8023189e020c0018c53008605040e4804916ee0abc0048bc7073e009c6d48e3f0d4e13ac3468dad0c820b4419c8341173a2bec08880870c16313400881a91b86312a024c029060a01ec6a5805e8047007462a8c5700122f1c000803308ca2e743278c5b00462ddc00f8ebf0a6203ba011c033173a007462a84650106315c02280010c9e316c0ad800318a60dbc011806f03aa06d40e78c4b189a267c29886a507060dd4628851105620c34323404598aa002417f830118a200de33e80ec803b007462b402380060004317815b03aa2ac200ec0c700120f04587836f05ea0aec0118ed50039008e1e0836f0012000401d8f0b01d1004e25b8714800700245e38c270026000c5ce4013984e008c62b814319ca309c0118c5708c60d7c022808306960d2419c8013162205ac1488049006e1a741c2852b07e60fe40f7404999ca309c0118c5708c60d7c041833900263b7c10e8381062202fc5bb4023984e020c00983c11bd2008a022c04518a2004c32286411b6a00dc71b8b770622087201bc0131b1e0f040618c56802700245e38013181a024c01b8b9d18aa01241a38c51009a2ddc03f861d0226309a026c00101ee3162024c04518a200dc5ce800100a204446138009178e31540098c0d0126)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4401e403f975a2f2434c8609065a037464c84650c3e050c64e867d0112324418086ba807b2b040718bad11d6011c5e4400f948e20640bc8892801b003400786fd007a14bc2bb874b0af23bac39f403d801a003c37e8b550e4d003e020872b0cea00f401f85cb001d010639e86bd007e010c3588744807b003401e852f001a15e42bb874b0e62035c178873e807b1cc402b874d0dfa1af433a86d7001a016c02c803f007a01041228e550de62e846f38c0e80b71cac00680591e0e10742eb803f0086010412282a704de098c13385bb0aaa155c244841b0e81015e3988057001a01660f3874880af1cc437e86d70e9213d402b803f008600f412282051caa1dc4244874b08ee162c2b6804b18322ea409580a680af16bc0b281628097162c04e87b3003500363a7800d02b600fc021803d00ae1d1438e87310e8e109413680590e7a1ac436284d5025202ac12a804b1a6901663a780570e8e174454d4057801a1c740ad805704da1cc202bc74f02b600fc021803d0e8a1cc40b084db07160e3439e873f00a71614026400f8c721c9a006c74f02b61e6c082812d016a038401e804300822e8c0068baf0c2e3c9a006c043016a00f4096800f176e043c0708d51172204d45da8aa91556003402d805700b200fc0b383b704b61cc439587450e7628bc39e816d04e209a41c580c91e86356c289400f820a04b405a80e1026a010c01e85e3175e003c1db8043007a03846a88b9100822e8c556805303ae085412184df05ee0e541fc83d080a7014c02d8043007a123c25881c5173d003e096803d008602d407085e3175e35445c88135176a1cfc1dd8bb3001e1024476400f807a010c007800d00ae016424784b1173e086c3318186821f04b4021803d016a2ab46c4874d026a2ed4555816704b61cc439587450e923104134816b0e49041609680b5026a010c01e8041174601b40d284ff007a010c0208ba300da06941b880e11aa2010c01e8bb50442059c1fc8cfa816b02d401e812d00822a8455187470e621cac3a28ce504d2107c0b58d890e921c943a640b5816a16142c182fc816b02d43658105104e2bc408785af09c50416096803f007a2e5c398872b04e21c9c1248b94816b060c0968b5d19ca10f45768105016a04da082caed020a006a0b3c73f0e8e110c3a24135825a06740aa80e1026a3392096c12d1636013c0b385cf0cd2310401f8043007a1d1439d873d0d621b0422a817b068a0b343a4417b89f21d220b6c74502d73714691803f0086010420d872b0e62155c6fa412d825a173c0b3c747009e1cec1be874c825b04b416c861502cb010c01e804116360594551810f155905960278d991af6069400a806d066901ee03d802a821f2d7c087416396322c6a0adc74f029b1214015414b88a2074c64e414188e2036469f412f8a96340c38987e509f210c2093c0d701eb0b5463140e58b1e046409380e506f203d403b80b319922ae409384f90586359445641278232163c0728077023203d40f381cd016617146648ab9025e0f9c73584ff1c2e07d4110822d0a0e066c0a08259123a049c4678eb310d1049e07a80770876171416c81e70b1e049a0a0c91311923acc43041278902176a07ac1cd01ea27040e680f513ee04644a98c4109f202fc04b40f581ea23ec08c81cd12ba03d41f185f3059614542a986fd0dae122a07ac0f502320734093894f10be0504463822f0ffd05061f381cd10be17144d0814106fe26920a0cccd0da6231a093c1270232025a093c4f907ce0b2428a8e310df903d608c81cd03ce03d4093891106f2240a093c1cd03ce23ec48e40f58232079c2c789071882073448a80f513ee13e459c41198282052c08c81cd03ce24740f3855f125104660f38119028207342e280771226049c49588fb123d05060a0814b8b8a07340938076829309a46618e410f1a14ea0a0c119028231040e6856f028e14bc37e86ab02920d5c0a585ad167a21b44d489b1159a0e240fb414b839a235a0a4c4f901be2a3416684b48283073413481470a5e1bf40a08145818623820a0c26911ad04660a0814505e204620a2c4f9178504660a281cd023105162df80768283079c0e6891d00ee16fc09785c50996073462082f11ae621b44e68b8f0dfa1bec383866d09ca235c33a85ad04d209c47208e851986031c019817d053504be0e689c0819b0a0c12f40b381760fbc37480b3071e0ac41d840b3871e396c18682d707d602cc00d80cd01d5049607d8d450075047625f842a815f3bcc2a980ae8057094c2e985a5005612f406b402b825e174c0a0811d024a2a0c015882111d21b742498185029100ae0d98d29031e04740a2802b113105160d98d29031e04740a285d3036634a40a0811d024a2a0c47486dd00aa124c443872f030a21f20a4c81310361cbc4074145913600ac410414194ce061408e84790ba616840a081250aea34a40a2812f14ad05162b888a111fe28242d682030529050608e85d303662a0c6948885031e00ac414412f9a5211b441688730ef904762e985a10ac2084408e81b30176280208ec5d303662a0c51285d30366169409280d7097a0474097413d859a3604057412f81ae0e245368a5d14a213d409786dd092602bc14989cc825f123456a82cd14d6177c4e6411d87aa109c39786af0d521aac2088d230d9a29b452e84f5091a) (ReplayFast.packedGroup 6 0x15406783d30a5e15dc2bc8733144a0eb477a40558c72145429785770b1e24fc17888be8093185c0ed404587a6092c173400d801a0122018c00d006100a60068814802b00340ae4005848e001406084c5000a00a402e80fb008a08142c5849f0ada332404f858b040a00a402e80fb000a127c2b68cc9000a00a4378804501820054144898d12ea265c4aa85791b4e2642022c0290182001410284c500ba127c07d80da805303040028205042213142c58bbf0476026409285b2800b091c1028211016218e402b858b002a01144ca805500521ff406b8b4b000a32645c1863b00b231bc0f4890d1b62036c4824059835a2eb4073855880af011402a8029048e00543fe820501ae397c00282110c720ea435c80b103ea13fc28e81a113c1011602b8e5f00aa00a412380d70c723264022895e80af18e412382050b1601540148b4b000a32645ff863b1d0e32443ab895f019e334c200405580aa015c1238205047d015e123805d01f6015c1028211016233a415d8efc80af0154123814080ab015412382050422162c2c3858d0aba091c00a87fd01c602ec06c89e1081608e40e78057035e142c08e40578b16163406b80458baa011202ac0150b1a162c2c3855d162a091c10280d705c628fc11a818d00ca01a4108810700aa0bac1d440558ffa2654637825d03d2229200ac0150562015402b824719d203a202bc01500aa0ac45818205048e032c07d824080ab0ac402b401580aa0af410282b900b2005406d801905763bf417d80670076199c2c38247098a124202cc055057a0aec00c820501ae091c09280db1dfa1da417d4055848e015402bc03b00ce0e5c17a4055840a035c07d849100aa015c684849d0952225c5848157079606241454057898a2c0c10285cf173634f417c83c71e2d015624884c3092203ec10280d71a1212a444b8bbf02ae0f2c0c0828a80a7282c52c87ed01062402028c063104e3802026c945109e24a2023c4f30cd5011617d88ed0a7a01b40338aea808715c42b98874807f013405d870e807b173c5ea4007800e291401e8495126e001c522803d00a228ea01ec8171122001c522803f12fe09546a4803c806710240154007807e25fc003857700863cb2003c033146e00fc4bf8a3b023214bc10286fd0dae2b5452085af008a290c27a88e919b228f423b85530b1615b466489ed1882001c1f189370eaa2a12022ca3b0dae2b54520803f12fe011402389b91dea13e45e18a3c808f13fc139843905b6083a022c033147600fc4bf811913da001c0618937024e26e2019c047008a290c49b8eed0b1e00fc4bf8a3b00663a8c4f682c307f6047a023ca3b008a290c77684f503ce39542978cd901561bf423d86d70d5629042ef89b9030a02bc4f640459476163c01f897f008a24dc01983ff13d9011651d8eed0a5e1bf436b8ad5008a290427c85df1371011601f897f0ee22b5451e8719148100fe51d804505fe035c49b803313da00fc31c8890807f28ec0228a45007e0bfc109857b015a039403b89b911aa08644f64045808a160c3198053080e011a029c0450b06014c12a868280a7011410f804794860dfc51b4045808a0bfc2618053008e2242029ca3b049a24dc028c0070afa27b2022ca3b147a173c023889115923c3c1988c41142a27b40228b32808f205c51e81790426010201fc03f148a0f941f383df13da28dc4268a14807f205c1e9802b126e00fc4488a3b000e27b40238a1500a2290c10f8a3d09321b8436b8ab7137209543c2405187a628ec0238a1507b628dc17f852b04aa017a023c02b126e001c02989ec807f0f4c5648587049e28dc2d083e107b617244f686e5142900ce01f8032800f00fc0038033948a00cc4dc84f9059a157c05f8bc3142a25fc021c2f11479001e003804312fd001e00384bd1789010e0038817007e0b2c02180470d5e1044594848d0916290427c84791372014451e404796660fe450a40438b9e087c69e8a3d112205e4020c255001500ce19c803f000e14ac3a180750faa09b440b8033146e3bb42ea84350a5e387c37e8e8109e20b645204033801a09b41f181610a2a1374382870709a613947138033053e0d7c0a781e302ba0c9436c844c807f00fc522839b044a1e6c620403f800e0e6c620841d1dda14bc37e86d70baa1c3456a8a40800f0e6c0038a45007e089403a8cdc807f290c0038a4509ea01044dc803f0faa09b41c940419486001c52284f5059a011c06f403f800e01d452240079c3e290c40b84f50736010452080070faa08941368e8103c21bac4bf8d910a1209546a48a3c800f290c40b8041148211ec0f4803f09ea0e6c0218c410ba2335424380070dbe13640cc4043808229040238b688083290c01f85af09fa01043ea8df3146e0dfc021897e808f09a447740438a3638d2020ca43102e07a427a8571085e23bc04788911592351c51b403f948626e4630803f0faa09b4020897f1c3e0df40488dc7146d01064dc837b148500fe4dc8a43007e0dec4bf403f9486205c0f489b9059a1bb41be8a371cd216740b4403d80aa28f2012c25100150016560803b00c6019c038803d01c6035461a8bf5193211945d680050222041c01c4005827e1a247818005004a19146488d8b1d963a6a01ec03b186a022c6378ac1175a2f240df86990c120cb40438c87007e2fd4076813f03d6)) (q (ReplayFast.packedGroup 6 0x1bf435e8015000e0ed420b831d1d0e29344e4837d14cd01260338048809710940034009809600543f18057022e27f4217808d011e033c51185790b221bf43558eb50156101455d80a904a200241d388b4811f01540548015010a0226128807785d2398202dc4a70119015e08b8015149a27f41f185150e0a134c37e86bd0d5602343f18007195e02ac0628abb144602a41fb8251001230c40868c1a8097045400a804b14c6299c58a801511362d5437e86bd040e2934046800700ae27f40118d2d139202645114057802a226c5aa86fd003e0df44e4404b962a016c054402f9042005600a8cc9002a00bc02b8cf100ed00be31c80158096005403b85c501ca16bc574809d13aa012c04e801503ce0224420802f0ff1022627a804b002a1714265809d10da15ec29786fd0df61c1c36b86750cda139446b87710291012e00a81e7015a022421685dd04d2023c025852e811302b400a81e7125209a42b780890dfe0242056c015015a02d441940ad802a012c297857b1079012e06186fc802b005402580450dfa027406188d6802b012c02286fd0d561b5c00a80ad0eaa02ba056c0ad0b5e13fc00a80bd0096011437e86ab013a15bc72a8b15096602ac00d8eb50e3502f620e86b3188100562d68015008a1bf404e856f0f0602f41348319162a214205ec015009602744a5891d02e6015432f40ad813a012c02286fd0dae2b5402286fd0dae05bc4e8404b813a26a458a80450dfe15bc02580919022001a025c09d002a024402286fd0dae1234161848908ee1dc456a85bd0e421e9405e8e55048a16bc27f804b045a06ac5454015815a2c5400a80bf09f2011437f856f000e1c8433d40bf802a02744d44015962a011437e86d715aa02b404e816f011a0bfc29580450dfa1aac48e873913a221443da801513821c6455d8e5f01563ad44d8401584da1c1c272870509a60f8c0b08e27053a0a7c1af814f002902b62eb81fb1cfe395204ec1cd008a1bf436b8ad5157602ac04e808d0046110406786fd0d5602b400340bd91ba1f044538a02815b05c4502409d811a03d40e64061886a0cbc030401f883e0f8c00f404d83ca3922017c57b015a084c0728077086e171477d852f0dfa1b5c3c1848d016e15ec056821300ae079c0728077086e171477d852f0dfa1b5c27f809d0e0617c432b86bd080a2f9409c80f30356001c6a880eb005e065c0bc80bd046608b4283831d0d621e0c0268d91141102f623b847f04ca122205acb550dfa084c03b80e500ae02b446b8145013b0fec04e408380ee020a053c2c70081027e1eb8040813b02f46648dba8133001c1da8a88806b25343f6826d105615c400388af084a00d421a8efb14ee13d40638e2f0dd6364428386731bc900d63f68007129a00d448080f90cfe228c07a8004812f323c6458413182d0236002805681131dec29740578b1e021403b80e5011a015c26481cd0f0602241728097016e1a4c621848d035a104463b8703053214bc06f857b10b5025e1b68040812313d4367408f8af6212a046c041010a035c003808912520f9431584930e0a16544254089810a01dc05e808501ca01dc043c43707fa03f46954085810a035c0438083087602f469681470a5e1bf433a889b160e04ca043c0d71289021606b894501ae02a404180b711363b14143878705ca27f42c7804107ca27241638ca302121b4c47b408380ea226a02dc5d7055500e61658040804702ec7a0401b8012006c15e803900b6179c24a869b138a18e425980231e6d016e01c824501061bcc0fc805b054a03341b88af480b7125412284ed040a1a6c29084c1008a32845a586fd03da036c36b845102963274227805a8073091472a803908fe07d404c868a8073002427685af00721b240fd808c807313b404280870dde001400d82d50b5e081406d824511760a0c24a8e5501e213dc26081ab034e278401c86390ece038c3108c98810f13b4042801b010e001416a8245117616bc10282791dfa0a2413a8bbf0356129401c8f3b0fd5021e2d782bb0c6102161228e55054a0214043851d04720a8c04c81f3057d021e3ce81f4810b16bc72a847f009608b40d38f548107091456789c480eb084c03b8945042601dc03a8821045e23da03ac57b042601dc297870709ca01d43bc8ec5053501d62bd821300ee14bc37e86750152208452e81e914ce33340cd8cc311ed00960bc802480bf11d436a405b94c6142453340418082016c02f85d104aa101c2d08583131d017e00280d7121e01d402d85830c66017c4c685710ffa21744ca81e909ea3a64462405f80be310203ac98f0083123c00287fd10ba05e4002804100b5017e01f805b932e001404b40158376021400a40598b56110c19388b7022620d202bc0050b8a13ec2d780050db601da022c055008a14bc2bc8a2b00ae2c540778a2309ea297c1c940578a2a0154067852f0aee15e4512847f0b5e15d41028cc90ad901567758e5e808b015402b80450a29015602b80550a5e15dc2bc85150b1e033c51287190eea150202bc0550a2a14bc2bb857900ae033c51287190009015e02a852f0a2a015c02c80050aee29741e985491b9a0484097405980aa14541e98e870242339202bc00505e214bc2bb8a5d14d623e4278852f0aee015452e80050a2a0f4c2a685490ade001c6e6812f0fca10645fd40558a2a) (ReplayFast.packedGroup 6 0x3742cc83d301162b0406b804900ce018c1438f53043a3c0417d863d05ea1a1c25b8351055a001c00b8043005e143c75e8ec51d762f7435f8058802f001406b8287024605fc1af8413151e000454580e1177a005c6034023801200fc560800501ae0a1c38f85471882008c013856115de168c2cf80dd0b8e172402e803b19de018c2968687000e3ca410e8e9d0b56001406b828705de00bc75e8ec500721afc683402f823602fc3a8875b03d21daa013cd350011008e004854701c600ec67b82a880370954004401580de1f62004c02300c2002427c8015005e014c02b804b004e02b42b8809d00be006c059805b062a348c7238006802b006c54b8027003602cc026800701be1144011808d008a00240028035050e02a46558503043a150c262804f0d2a105402f8015058609a4368404f813a013401a8023001215c401380e901790136027804d0baa006c21983fd08d5013e00d80b3009e0e44313404f9c5a006a026c0230036013c0264023803602cc029800701be11440118439004e001405d898b0a0a00d41438f2b19e60d3c10e82f51aa6176c7438ca500da32b400a84d7034a3192029c7990035013e05c8086809b011401380ad0142012c00d804d0c720262026c027013a00242b8809b19c101160138082806b0304013c1850037013c01a8061004e0024295808f0036039c064838b000d00d6051801b00be25cc017826b013a012c06b80350f4e015c18a8d23000e006c02f80d71c8e022402d402780ea0c5c00d40258826001a00fc2ed08ad006e0298075009e006c0178083003e09b42b9801b009600d404e82231e42195434086eb0d5a009c01280851596057c02f826f0dc62b2c0f4801b009600d4026805b071222dc1d2853506c200340cc402584da0092013c099004b383c042401f8036012c01a857304da0274111868105020264707829d008a0094089809280372c5402f808300aa25cc0488c4104d2026402980b717ca03cc2e586750d020a6c013842d0036031c00f4091813202c405b8035014609a451a809280a7017c0538b15014e001c0518009015a027401a804b063e124c027802f071603e4140809100a60294791831d058602bc1e98634814f001c05180350132029c02580ad00aa039401740a7814603bc0418c41006a029c04e8269062a371405b813301e6172c02a40ef95d2373435a40e989f2018201ac03501d2018201ac0ef062e0024278801512e600d2077c07509ea0022075c677144902462b980908163029c05880e989f20022058c43d00c1029e21e8061083a03a421b80070b5610ec05182a10d5a00240588057009e029c4ec82f100b5029e027893f014e311a074c05f04d2020a058c0b101d202c407580ef086a0182077c05f000e0214058802f00c2020c07c84390cde0154140805309e200d400a40eb89f202b423c809d083a11ca074c43d0876017c030809d009e111c041409188422d32047c07506fa015a013c08f012207a401340e781ae02ac72a84050eee22d4128877302ae03b2072c0f9012503865e8841317e5037e02b844300b5023620f842301190106181804081b70c1402040d986fe0102067c307008103361ed804081970f84020404d84d20132064c4f90279031e134878c818715c42d4407380e61bd2049c5ad1a35016620f809300b1030600280988097012c01740bf98e630442098c74817b015c04182b7005d02d61bc8040801300245344035801200d2029c00900a502c60048a6e815f00241ce40ad801219c2054c00906d1028600484c6813b0024457409b80123cfa04cc0091bc90246004891a811f00244e9408d801226fa042c0091055020e004894c80eb002453b40618012275a02fc0091201016e0048a2c80af002452c40558012228a027c0091415011600487f4805f00243f640278012201a012c0090fe1007e004880c80370024503401594ea00260178015003e29745c786fb0cda23dc0048b15113605e42bf800b04a23b12004c04f008a009c012801b001213fc2d7858f0bb6173431c843e808b013c00f858f09820054012808d00b601541238405099e326200dc00909fe00240128015004e011437e85af0036017c388861300ad017e00a80450dfa33b402bc0150ade1f8c72988f6809f009402286fd001216bc00a856f09f6013c00d86c90fc61b9c47b404f804a091c02b801f011a002427d85d5050a0094102804f013634fc27d84050162017c10684cc80bf02842364057804e009400484fb008a1bf435e801f0b5e00546768007048e18e472f8abb016210fc1da84510c6e327418e85370acd013e080868b02ae2d9a013c08d004a03d40044025803e00bc00a889b14ba009403a401f802a023c04282ff001216bc02780570046077c47b889b149a27f45aa86fd0d7a009c003801f0a5203e43f140278d7a1aac1f18339099600540038445003e2b8465787e3004e03e42294057802a023c04282f1000e0054004808f010a013c0ca83591186299c47b89c9144614bc79d8423071a098413587e3040e015a027c04f001200540478ef51d8a017c27f847f19ca088202fc5070121013e0478287002a3b1400480850b5e163c01180831d5a013c03085db1d0e0bc45c983b50206017c2288ca680c313fc0308256812300bc00a8a6711ee251479d82690d09023e74a808c80af))) (q (q (ReplayFast.packedGroup 5 0x3214005801b0b0a151c1fc8c83002a02dc38b856b0ad237f401a4015801601a400e800500da008c22b8c850032009c0858c2f002a3052005c0190015005600480050046006c1fc8c8308c2005200cc009003200fc0028d4900060a1c5bd804118fe1784643401b803605e407540278012009c692806900da008c22b8005050e00bc642403581ee31fc5bd8e0305d2036a017c00907f200146418023185e118444c402780d201b40118457000a005c642801d850e00660a68008800b00240a68004802f345444c40058012005c0028d490012005c102826f0b0e08f411d80d100e617040c6806d1b05005e004803f00123b1400e8ebd007200bc75d80230a1e03346208acd0d561b343548d23000603ec01a8c91191a166c00c850519be005c5ee40198012009c7638013003a008c28780b501b2275200bc0cd004639840038019021a005a01ac01d0645005e0628016805f002400e8ec50046143c0598ebd019600e41fc83231919009e004801d091e009c26185cf1e1a002400e8ec5004600fc75d850f019a11e46208ebd00720e241d08a290d5d009e0048ec5003a00fc2a38ebd0072374c648401d803a01dc75d401d8012009c25d8ec7097a3654011850f007e102475e83d5031e00040bc801d18d6212c0f488a0803b00247638d95031e00040bc8409035e39947308c9b00fe0072013c0091b1a3aec011850f007e102475e83d51931008e0048023005e009c01a859d1d8e36540c7800102f23b1423c83f11d76174420185a10ac2156c66a82110156129c75e838900fa21b201ac009004e008c01783f11d76000c01f84070d063af42c1809f16fe374c0208c8c804f0024017802307e2101c3418583006a000c1438026806b002438f8313001200f434185610e2e160c01f8035008a001c021803a808b16dc0044043884210943a9403b8b5620a441080c3104500d60048035005e00f401186830b06063c20383f1000200dc28c864a806b008c143802f80f60022013cb7b1906036c6e98c7e80472b24004401b9026110c40d401788a2035c0028ebd17ba3aec28780cb02e2110c60e86ab01f21b3471388b28007006c5608003016e00ec0288130800700ec004803f1582035c03280630092000c2c283f90a66009c011801701aa0f443338e60802f00241f880050422062c6fd82f3002d009e004806307e2344200bc00501ae0a1c287811b0fb20002001c06700c6116c004801700c600fc560800501ae0a1c236800301aa041c011850f043a03fa011c00501ae0a1c61c8ebd17ba032c3ae84631861000e00b8063000a03b400180d2802f0024011803f01c6101c004852d000a) (ReplayFast.packedGroup 4 0x14035813b02aa056428c8527182a2fb46178c671912025404081b906c200a2006c009000e34941438009091e001c00683f51b1a2a7c059800b0322000400280231912320c64282ed062619741b38b7b18fe008422f89f7001e0b342f5803702f206b429c8864801b0024121800b05da149a003c009091e002c0138c3f000e0dc429340078012009c015800b091e0644000800500460bf4003804706de11646448c83190217ec09d8c2f038e0d9463f800d190e0c4c5bd40078012123c01382fd0056002c002800702a2148c60a8c81004a3212003c02f004e123c0028031000e320c5f683bb1909001e004800b032200040e382fd0056008c279828d0bf604ec0a98007012e005c64b8c9d192630cc1898365001a16d200bc01b002d00c65fb8c9f0776326a017c009091e00bc204800900160014011802b187e149c50f84f306e600c2017c00900160014011802f004e00ac01a85230062287a017c009005e102401ac009000a008c01580471a82287a017c023004e287c017846308ca325a017cc37001230fc005848f032200040028c3506260d840178031990a117c641402f801200ac0058dd5051a080409d8b3b17b200c45b9402788120022005c00b000d0056001804116f5002e004806d00d20194002802308ae009c00c801d1682)) (q (ReplayFast.packedGroup 3 0x5d40bb80330046293c002893b03d2319c7328519039608040d38c8908b201c46178c5f06c22d0c6bb8c848027006400180070046294400483f5001f00146a0400d8032001c41140038016062c004800d001e004c34b80050006035c000801518fe005c01b81cb1d35005634b80050029005e0048013105200140018b7b01ae033c6418c870a8618f40e58804801b002434b8005000600345bd400f8012001434b800316f6003c006c0cf00f1001e002848f000e000c34b8b7b001a003e6e9804118fd00360038697091e001464384c309a20022003c0090016123c0c880010046001c1db8d250486003469b801f091e) (ReplayFast.packedGroup 1 0x904aa0024008801d0012000c01e800900060004204800e8003002400c8007002600340058191000200b40018023112a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28271 : (runProg 6 (evenMask 217) (s28271,get4 s28271 0) p28271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h80 h82 h84 h86 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u86 (R u82 Z895 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s28271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5140 u84 84) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1233 u84 84),(R (R Z5782 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2284 76),Z7287,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3359⟩,⟨⟨(R u7 Z342 7),Z5474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1579 u63 63),Z5960,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),(R Z7735 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩,⟨⟨Z623,(R (R (R Z5586 u63 63) u93 93) u127 127),Z623,Z623⟩,⟨(R u40 Z1829 40),(R Z6316 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u126 Z2812 126),Z3861⟩,⟨⟨Z940,Z5689,Z940,Z940⟩,⟨(R u40 Z2052 40),(R Z6845 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u57 Z3034 57),(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1361,(R Z5805 u114 114),Z1361,Z1361⟩,⟨(R u62 Z2354 62),Z7367,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3417⟩,⟨⟨(R u65 Z424 65),(R (R Z5507 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1637,Z6055,Z1637,Z1637⟩,⟨Z2644,(R (R Z7768 u28 28) u52 52),Z2644,Z2644⟩,Z3691⟩,⟨⟨Z664,Z5610,Z664,Z664⟩,⟨Z1879,(R Z6456 u28 28),Z1879,Z1879⟩,(R Z2872 u127 127),Z4319⟩,⟨⟨(R Z1047 u22 22),Z5712,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2157,(R Z6972 u28 28),Z2157,Z2157⟩,(R Z3120 u122 122),Z4999⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5432,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1392,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1392,Z1392⟩,⟨Z2401,(R Z7465 u80 80),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R Z514 u12 12),(R Z5529 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),Z6136,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2714 u84 84) u114 114),Z3738⟩,⟨⟨(R u7 Z713 7),(R (R Z5637 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R Z6536 u28 28),Z1931,Z1931⟩,(R Z2927 u104 104),(R (R Z4627 u109 109) u114 114)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2220 99),Z7064,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u126 Z3195 126),Z5017⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5455,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1470,(R Z5858 u114 114),Z1470,Z1470⟩,⟨Z2461,(R Z7649 u28 28),Z2461,Z2461⟩,Z3522⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6232,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2761,Z3786⟩,⟨⟨Z774,(R Z5664 u109 109),Z774,Z774⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6664,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2957 121),Z4956⟩,⟨⟨Z1182,Z5759,Z1182,Z1182⟩,⟨Z2253,(R Z7217 u28 28),Z2253,Z2253⟩,Z3319,(R Z5043 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1277 121),(R (R Z5787 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2288 76),(R Z7298 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3376⟩,⟨⟨(R u71 Z363 71),(R Z5481 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5980,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7740 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3620⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5592 u114 114),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u99 Z1846 99),(R (R Z6344 u52 52) u80 80),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2826,Z3866⟩,⟨⟨Z961,(R Z5695 u114 114),Z961,Z961⟩,⟨(R u57 Z2086 57),(R Z6861 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121),(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1369,Z5814,Z1369,Z1369⟩,⟨(R u62 Z2362 62),(R Z7430 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨Z436,(R (R Z5513 u93 93) u109 109),Z436,Z436⟩,⟨(R (R Z1656 u80 80) u94 94),Z6077,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u99 Z2649 99),(R Z7792 u52 52),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3707⟩,⟨⟨Z677,(R (R Z5616 u63 63) u127 127),Z677,Z677⟩,⟨Z1894,Z6480,Z1894,Z1894⟩,(R Z2877 u127 127),(R (R (R Z4417 u63 63) u93 93) u127 127)⟩,⟨⟨(R u86 Z1105 86),(R (R Z5716 u63 63) u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2164,(R Z6995 u28 28),Z2164,Z2164⟩,(R u62 (R u57 Z3129 57) 62),Z5003⟩⟩,⟨⟨⟨Z269,(R Z5437 u114 114),Z269,Z269⟩,⟨(R u90 Z1424 90),(R Z5839 u114 114),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2425 u63 63),(R Z7483 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3475⟩,⟨⟨Z519,(R Z5533 u93 93),Z519,Z519⟩,⟨Z1724,Z6168,Z1724,Z1724⟩,(R (R Z2718 u84 84) u114 114),Z3756⟩,⟨⟨(R u7 Z720 7),(R (R Z5649 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1959,(R Z6560 u28 28),Z1959,Z1959⟩,(R u57 Z2938 57),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2226 99),(R (R Z7135 u28 28) u52 52),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u126 Z3202 126),(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5459,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2486,(R Z7691 u28 28),Z2486,Z2486⟩,Z3548⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5559 u93 93) u109 109),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u99 Z1793 99),Z6252,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2770,Z3824⟩,⟨⟨Z782,Z5670,Z782,Z782⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6700,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2962 121),(R Z4960 u114 114)⟩,⟨⟨Z1200,(R Z5765 u109 109),Z1200,Z1200⟩,⟨(R Z2267 u12 12),Z7245,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3324,(R (R Z5053 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5158 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5793 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2308,Z7344,Z2308,Z2308⟩,Z3384⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,Z5996,Z1606,Z1606⟩,⟨Z2626,(R (R Z7746 u28 28) u52 52),Z2626,Z2626⟩,Z3641⟩,⟨⟨Z652,Z5598,Z652,Z652⟩,⟨(R u99 Z1853 99),(R Z6412 u28 28),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2848,Z3875⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5704 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3092 u52 52) u64 64),Z4988⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5420 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1379,(R Z5819 u109 109),Z1379,Z1379⟩,⟨(R u62 Z2368 62),(R (R Z7449 u28 28) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3443⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5519 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6100,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2658 99),(R Z7813 u52 52),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3713⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5624 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6496 u28 28),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u40 Z2888 40),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5724 u63 63) u127 127),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2186 u122 122),(R Z7007 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3181 62),Z5008⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5445,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5846 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7589 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3503⟩,⟨⟨(R u76 Z529 76),(R Z5538 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1734,Z6188,Z1734,Z1734⟩,Z2729,Z3762⟩,⟨⟨(R u71 Z742 71),(R Z5655 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1972 u104 104),Z6580,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z2943 57),(R Z4906 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R (R Z5749 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,(R Z7178 u28 28),Z2238,Z2238⟩,(R u126 Z3302 126),(R Z5029 u109 109)⟩⟩,⟨⟨⟨Z334,(R Z5465 u109 109),Z334,Z334⟩,⟨Z1554,Z5869,Z1554,Z1554⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7696 u28 28),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3579⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5566 u93 93) u114 114),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u99 Z1799 99),Z6272,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u62 Z2777 62),Z3830⟩,⟨⟨(R u1 Z827 1),Z5676,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6769 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4968 u93 93)⟩,⟨⟨Z1207,Z5770,Z1207,Z1207⟩,⟨Z2274,(R Z7253 u28 28),Z2274,Z2274⟩,Z3335,(R Z5100 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5172 u84 84) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,Z5798,Z1355,Z1355⟩,⟨Z2318,(R Z7356 u28 28),Z2318,Z2318⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R (R Z5493 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1620,Z6028,Z1620,Z1620⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R Z7764 u28 28) u52 52),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3670⟩,⟨⟨Z656,Z5604,Z656,Z656⟩,⟨Z1864,Z6440,Z1864,Z1864⟩,Z2854,Z3881⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5708,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R Z2131 u109 109),Z6926,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3105,Z4993⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5425 u93 93) u114 114),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1388,(R (R Z5824 u109 109) u114 114),Z1388,Z1388⟩,⟨(R u126 Z2391 126),(R Z7457 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3451⟩,⟨⟨(R u76 Z479 76),(R (R Z5524 u93 93) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6120,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2698,Z3732⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5632 u114 114),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,Z2909,(R (R Z4549 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2193,Z7031,Z2193,Z2193⟩,(R u62 Z3191 62),(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5451,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1450,(R (R Z5852 u63 63) u127 127),Z1450,Z1450⟩,⟨(R Z2452 u127 127),(R (R Z7595 u28 28) u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3515⟩,⟨⟨(R u76 Z576 76),(R (R Z5545 u93 93) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1743,Z6212,Z1743,Z1743⟩,Z2738,Z3778⟩,⟨⟨(R u71 Z749 71),Z5660,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1976 u104 104),Z6600,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2948 57),(R Z4952 u93 93)⟩,⟨⟨(R u71 Z1172 71),Z5754,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R (R Z7192 u28 28) u80 80),Z2245,Z2245⟩,(R u126 Z3306 126),Z5037⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),Z5469,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1559,Z5918,Z1559,Z1559⟩,⟨(R u57 Z2509 57),Z7727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨Z609,(R (R (R Z5580 u63 63) u93 93) u127 127),Z609,Z609⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6300 u80 80),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u62 Z2789 62),Z3854⟩,⟨⟨Z926,(R Z5683 u109 109),Z926,Z926⟩,⟨(R u40 Z2041 40),(R Z6819 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u57 Z3021 57),(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R u86 Z1222 86),(R Z5775 u114 114),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u76 Z2278 76),Z7261,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3352,(R Z5116 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5142 u84 84) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1248 57),Z5783,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,Z7289,Z2285,Z2285⟩,Z3372⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5475 u114 114),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1584,Z5964,Z1584,Z1584⟩,⟨(R u121 Z2550 121),(R Z7737 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩,⟨⟨Z625,Z5588,Z625,Z625⟩,⟨(R u40 Z1831 40),(R Z6328 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u126 (R u86 Z2813 86) 126),Z3862⟩,⟨⟨Z941,Z5691,Z941,Z941⟩,⟨(R u40 Z2053 40),(R (R Z6846 u28 28) u52 52),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u121 Z3046 121),Z4980⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5806 u63 63) u114 114) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2356 62),(R Z7368 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R (R Z5508 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6056,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u99 Z2645 99),(R Z7774 u52 52),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3692⟩,⟨⟨Z666,(R Z5611 u114 114),Z666,Z666⟩,⟨Z1885,Z6460,Z1885,Z1885⟩,(R Z2873 u127 127),Z4321⟩,⟨⟨Z1049,Z5713,Z1049,Z1049⟩,⟨Z2159,Z6976,Z2159,Z2159⟩,(R Z3121 u122 122),Z5000⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5433,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1393,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1393,Z1393⟩,⟨Z2402,(R (R Z7466 u52 52) u80 80),Z2402,Z2402⟩,Z3470⟩,⟨⟨(R Z515 u12 12),(R Z5530 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,(R (R Z2715 u84 84) u114 114),Z3739⟩,⟨⟨(R u7 Z714 7),(R Z5639 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 Z1937 40),(R Z6548 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z2928 u104 104),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z5739 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R Z7073 u80 80),Z2222,Z2222⟩,(R u126 Z3197 126),Z5019⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5456 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1471,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1471,Z1471⟩,⟨(R u40 Z2463 40),(R (R Z7650 u28 28) u52 52),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3545⟩,⟨⟨(R u76 Z587 76),(R (R Z5551 u93 93) u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6236 u80 80),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2764,Z3789⟩,⟨⟨Z778,Z5665,Z778,Z778⟩,⟨(R u7 Z1992 7),(R Z6668 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2959 121),Z4957⟩,⟨⟨Z1187,(R (R Z5760 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2254,(R Z7236 u52 52),Z2254,Z2254⟩,Z3320,(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5153 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5788 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2289,(R Z7303 u80 80),Z2289,Z2289⟩,Z3378⟩,⟨⟨(R u71 Z366 71),(R (R Z5482 u109 109) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5984,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7742 u28 28),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3633⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z5594,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u99 Z1847 99),(R Z6348 u80 80),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2828,Z3868⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z5696 u114 114),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R u57 Z2089 57),(R Z6879 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121),Z4984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1372,(R (R Z5815 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u62 Z2364 62),(R (R Z7434 u28 28) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3428⟩,⟨⟨Z440,(R (R Z5515 u93 93) u114 114),Z440,Z440⟩,⟨(R (R Z1658 u80 80) u94 94),Z6079,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u99 Z2651 99),(R Z7794 u52 52),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3708⟩,⟨⟨Z683,Z5618,Z683,Z683⟩,⟨Z1895,Z6484,Z1895,Z1895⟩,Z2878,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z5717 u109 109),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2177,(R Z6997 u28 28),Z2177,Z2177⟩,(R u62 (R u57 Z3130 57) 62),(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5442 u63 63) u127 127),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u76 Z1426 76),(R Z5841 u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2426 u63 63),(R Z7568 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3498⟩,⟨⟨(R u76 Z522 76),(R (R Z5534 u93 93) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1726,Z6172,Z1726,Z1726⟩,Z2719,Z3757⟩,⟨⟨(R u7 Z722 7),(R (R Z5651 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1960,(R (R Z6564 u28 28) u52 52),Z1960,Z1960⟩,(R u57 Z2939 57),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u71 Z1158 71),Z5744,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2230 99),(R Z7143 u52 52),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u126 Z3207 126),Z5025⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5461,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1510 62),(R (R Z5865 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2501 u104 104),(R Z7693 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3550⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5562 u93 93) u109 109),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u99 Z1794 99),(R Z6256 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,Z2771,Z3827⟩,⟨⟨(R Z783 u12 12),(R (R Z5671 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2018 71),(R Z6704 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121),Z4963⟩,⟨⟨(R Z1203 u22 22),(R Z5766 u109 109),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2270,(R Z7246 u52 52),Z2270,Z2270⟩,Z3326,(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,(R Z5794 u109 109),Z1341,Z1341⟩,⟨Z2310,Z7349,Z2310,Z2310⟩,Z3385⟩,⟨⟨(R u1 Z392 1),(R Z5488 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1608,Z6008,Z1608,Z1608⟩,⟨Z2631,(R Z7756 u28 28),Z2631,Z2631⟩,Z3661⟩,⟨⟨Z653,Z5599,Z653,Z653⟩,⟨(R u99 Z1854 99),Z6416,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R Z2849 u63 63),Z3876⟩,⟨⟨Z976,Z5705,Z976,Z976⟩,⟨(R u121 Z2119 121),Z6919,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4989⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5421 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1384,(R Z5820 u109 109),Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R (R Z7450 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3445⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1692 65),Z6104,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2659 99),Z7837,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3716⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5625 u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1920 u69 69),Z6500,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u40 Z2894 40),Z4471⟩,⟨⟨(R (R u86 Z1126 86) u94 94),(R Z5725 u109 109),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z2187 u122 122),Z7023,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3182 62),Z5010⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5446 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u90 Z1433 90),(R (R Z5849 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2449 u109 109),(R Z7591 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3505⟩,⟨⟨(R Z545 u67 67),(R Z5539 u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1735,Z6192,Z1735,Z1735⟩,Z2731,Z3763⟩,⟨⟨(R u71 Z745 71),Z5656,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1973 u104 104),Z6588,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2945 57),(R Z4911 u84 84)⟩,⟨⟨(R u71 Z1167 71),Z5750,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z7179,Z2242,Z2242⟩,(R u126 Z3303 126),(R Z5032 u109 109)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5466,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1555,(R (R Z5870 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R Z2505 u80 80) u104 104),Z7699,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3589⟩,⟨⟨Z599,(R Z5568 u93 93),Z599,Z599⟩,⟨(R u99 Z1805 99),Z6284,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u62 Z2780 62),Z3833⟩,⟨⟨Z917,Z5678,Z917,Z917⟩,⟨(R u71 Z2023 71),(R (R Z6783 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4969 u93 93)⟩,⟨⟨(R u86 Z1210 86),Z5771,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u76 Z2275 76),(R Z7254 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3337,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨Z1358,Z5799,Z1358,Z1358⟩,⟨Z2320,(R Z7358 u28 28),Z2320,Z2320⟩,Z3412⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6036,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2640,(R Z7765 u28 28),Z2640,Z2640⟩,Z3675⟩,⟨⟨Z657,Z5606,Z657,Z657⟩,⟨(R Z1870 u104 104),(R Z6444 u52 52),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2855,Z4069⟩,⟨⟨Z1023,(R Z5709 u109 109),Z1023,Z1023⟩,⟨Z2136,(R Z6937 u80 80),Z2136,Z2136⟩,Z3114,(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R Z5427 u93 93),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1389,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2393 126),(R Z7458 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3452⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5526 u93 93) u114 114),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6124,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2700,Z3733⟩,⟨⟨Z705,Z5633,Z705,Z705⟩,⟨(R u40 Z1925 40),Z6524,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2911,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z5732 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z7032 u52 52),Z2196,Z2196⟩,(R u62 Z3192 62),Z5014⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5452,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1459,(R Z5854 u114 114),Z1459,Z1459⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7596 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3517⟩,⟨⟨(R u76 Z580 76),(R Z5546 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1749,Z6220,Z1749,Z1749⟩,Z2741,Z3780⟩,⟨⟨(R u71 Z751 71),Z5661,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1977,Z6608,Z1977,Z1977⟩,(R u121 Z2954 121),Z4953⟩,⟨⟨(R u71 Z1174 71),(R Z5755 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,(R Z7193 u80 80),Z2247,Z2247⟩,(R Z3315 u127 127),Z5038⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5471,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1574,Z5930,Z1574,Z1574⟩,⟨(R u57 Z2512 57),(R Z7728 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩,⟨⟨Z618,(R Z5581 u93 93),Z618,Z618⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z6304 u80 80),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u126 Z2800 126),Z3858⟩,⟨⟨Z928,(R Z5684 u109 109),Z928,Z928⟩,⟨(R u40 Z2042 40),(R Z6839 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u57 Z3022 57),(R Z4975 u93 93)⟩,⟨⟨(R u86 Z1223 86),(R Z5777 u114 114),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2279,Z7262,Z2279,Z2279⟩,Z3353,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5145 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5785 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2286 76),Z7291,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3373⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5478,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1585,Z5968,Z1585,Z1585⟩,⟨Z2566,(R Z7738 u28 28),Z2566,Z2566⟩,Z3617⟩,⟨⟨Z626,Z5589,Z626,Z626⟩,⟨Z1833,(R Z6336 u80 80),Z1833,Z1833⟩,(R u126 (R u86 Z2818 86) 126),Z3863⟩,⟨⟨Z942,(R (R Z5692 u63 63) u127 127),Z942,Z942⟩,⟨(R u40 Z2054 40),(R Z6847 u28 28),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u121 Z3047 121),Z4981⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5187 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),(R (R Z5810 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2358 62),Z7392,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3424⟩,⟨⟨(R u65 Z430 65),(R Z5509 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1654 u94 94),(R Z6064 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2646,Z7784,Z2646,Z2646⟩,Z3694⟩,⟨⟨Z675,Z5613,Z675,Z675⟩,⟨Z1888,Z6464,Z1888,Z1888⟩,(R Z2875 u127 127),(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z5714,(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨Z2161,(R Z6992 u28 28),Z2161,Z2161⟩,(R Z3123 u122 122),(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5434,Z247,Z247⟩,⟨(R u90 Z1421 90),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2403,(R Z7475 u80 80),Z2403,Z2403⟩,Z3471⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1720,Z6156,Z1720,Z1720⟩,(R (R Z2716 u84 84) u114 114),Z3741⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1949,(R Z6553 u28 28),Z1949,Z1949⟩,(R Z2929 u104 104),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z5740 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2223 99),(R Z7079 u80 80),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u126 Z3198 126),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5457,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1472,(R Z5860 u114 114),Z1472,Z1472⟩,⟨(R u40 Z2472 40),Z7657,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3546⟩,⟨⟨(R u76 Z588 76),(R (R Z5553 u93 93) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1764 u66 66) u114 114),Z6244,(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,Z2766,Z3801⟩,⟨⟨(R Z779 u12 12),(R Z5666 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1993 7),Z6672,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2960 121),(R Z4958 u109 109)⟩,⟨⟨Z1191,(R Z5761 u109 109),Z1191,Z1191⟩,⟨Z2256,Z7239,Z2256,Z2256⟩,Z3321,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5155 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5790 u109 109) u114 114),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2299,(R Z7322 u28 28),Z2299,Z2299⟩,Z3380⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5484 u109 109),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1604 u127 127),Z5988,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7744 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3635⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5596,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u99 Z1848 99),Z6404,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2829,Z3873⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z5697 u63 63) u114 114) u127 127),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u57 Z2095 57),Z6892,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5418 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1373,(R (R Z5816 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u62 Z2365 62),(R Z7440 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3430⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5517 u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨(R u99 Z2655 99),Z7795,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3710⟩,⟨⟨Z687,(R Z5619 u114 114),Z687,Z687⟩,⟨Z1897,(R Z6488 u52 52),Z1897,Z1897⟩,(R u40 Z2881 40),Z4421⟩,⟨⟨(R u86 (R u82 Z1114 82) 86),Z5718,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z2183 u122 122),(R (R Z6999 u28 28) u52 52),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 (R u57 Z3131 57) 62),Z5005⟩⟩,⟨⟨⟨(R u86 Z289 86),Z5443,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1427,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1427,Z1427⟩,⟨(R Z2427 u63 63),(R Z7578 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3500⟩,⟨⟨(R u76 Z523 76),(R (R Z5536 u93 93) u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1729,(R Z6176 u80 80),Z1729,Z1729⟩,Z2723,Z3759⟩,⟨⟨(R u7 Z723 7),(R (R Z5652 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1969,(R Z6568 u28 28),Z1969,Z1969⟩,(R u57 Z2940 57),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 Z2232 99),(R Z7168 u52 52),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5027⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5463 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1516 62),(R (R Z5867 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7694 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3572⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5563 u93 93) u109 109),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u99 Z1796 99),Z6260,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2772,Z3828⟩,⟨⟨(R u1 Z823 1),Z5673,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),Z6708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z1205 u22 22),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2271,(R Z7248 u28 28),Z2271,Z2271⟩,Z3328,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5169 u84 84) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1352,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1352,Z1352⟩,⟨Z2313,(R Z7353 u28 28),Z2313,Z2313⟩,Z3386⟩,⟨⟨(R u1 Z398 1),Z5489,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1609,Z6020,Z1609,Z1609⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R Z7757 u28 28) u52 52),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3663⟩,⟨⟨Z654,Z5601,Z654,Z654⟩,⟨Z1859,Z6428,Z1859,Z1859⟩,(R Z2850 u63 63),Z3878⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5706 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2123 121),(R Z6922 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5423 u93 93) u109 109),Z164,Z164⟩,⟨Z1385,(R Z5821 u109 109),Z1385,Z1385⟩,⟨(R u126 Z2388 126),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩,⟨⟨(R u90 Z472 90),(R Z5521 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1694 65),Z6108,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z7838 u52 52),Z2661,Z2661⟩,Z3722⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5626 u109 109) u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1921 u69 69) u109 109),Z6504,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,(R (R Z2900 u52 52) u64 64),Z4477⟩,⟨⟨Z1129,(R (R Z5726 u109 109) u114 114),Z1129,Z1129⟩,⟨(R Z2188 u122 122),Z7024,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u62 Z3183 62),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5447,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5850,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7593 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3509⟩,⟨⟨(R u76 Z574 76),(R Z5540 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1739,(R Z6196 u28 28),Z1739,Z1739⟩,Z2732,Z3775⟩,⟨⟨(R u71 Z746 71),(R Z5657 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1974 u104 104),Z6592,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2946 57),(R Z4914 u84 84)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5751 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z7185,Z2243,Z2243⟩,(R u126 Z3304 126),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5467 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1556,(R (R Z5871 u63 63) u127 127),Z1556,Z1556⟩,⟨(R (R Z2506 u80 80) u104 104),Z7702,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3591⟩,⟨⟨Z605,(R (R (R Z5571 u63 63) u93 93) u127 127),Z605,Z605⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6288 u52 52),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u62 Z2783 62),Z3835⟩,⟨⟨Z919,(R (R Z5679 u63 63) u127 127),Z919,Z919⟩,⟨(R u40 Z2035 40),(R Z6789 u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3018,(R Z4970 u93 93)⟩,⟨⟨(R u86 Z1212 86),Z5772,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2276,(R (R Z7255 u28 28) u52 52),Z2276,Z2276⟩,Z3339,(R (R Z5113 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5179 u84 84) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,Z5800,Z1359,Z1359⟩,⟨Z2348,(R Z7359 u28 28),Z2348,Z2348⟩,Z3413⟩,⟨⟨(R u65 Z421 65),(R (R Z5502 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6044 u80 80),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u99 Z2642 99),(R (R Z7766 u28 28) u52 52),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3689⟩,⟨⟨Z658,(R (R Z5607 u63 63) u127 127),Z658,Z658⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,Z2858,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z1044 u22 22),Z5710,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2147,(R Z6961 u28 28),Z2147,Z2147⟩,(R Z3118 u122 122),(R Z4996 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1390,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1390,Z1390⟩,⟨(R u126 Z2394 126),(R (R Z7459 u52 52) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨(R u90 Z485 90),(R Z5527 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6128,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2709,Z3735⟩,⟨⟨(R u7 Z707 7),Z5634,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u40 Z1926 40),(R Z6528 u52 52),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R Z2925 u104 104),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z5734,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u35 35),(R Z7058 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u62 Z3193 62),(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5453 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1461,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1461,Z1461⟩,⟨Z2454,(R Z7633 u28 28),Z2454,Z2454⟩,Z3519⟩,⟨⟨(R u76 Z581 76),(R Z5547 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1760 u66 66),Z6224,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2757,Z3782⟩,⟨⟨(R Z754 u80 80),(R (R Z5662 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6628,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z2955 121),Z4954⟩,⟨⟨(R u71 Z1175 71),Z5757,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z7198 u80 80),Z2248,Z2248⟩,Z3317,Z5040⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5472 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1577 u63 63),Z5942,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2518 57),(R Z7732 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨Z620,(R (R (R Z5583 u63 63) u93 93) u127 127),Z620,Z620⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6308 u80 80),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 Z2806 126),Z3859⟩,⟨⟨Z932,(R Z5685 u109 109),Z932,Z932⟩,⟨(R u40 Z2044 40),(R Z6842 u28 28),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u57 Z3032 57),(R Z4976 u93 93)⟩,⟨⟨(R u86 Z1224 86),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u76 Z2281 76),(R Z7263 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3355,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5146 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5786,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2287 76),(R (R Z7297 u28 28) u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3375⟩,⟨⟨(R u71 Z361 71),(R (R Z5480 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5972 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2581 u52 52),(R (R Z7739 u28 28) u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3619⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5591,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u40 Z1836 40),(R Z6340 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2825,Z3864⟩,⟨⟨Z943,(R Z5694 u114 114),Z943,Z943⟩,⟨(R u40 Z2055 40),(R Z6854 u52 52),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u121 Z3048 121),Z4982⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1367,(R (R Z5813 u63 63) u127 127),Z1367,Z1367⟩,⟨(R u62 Z2360 62),(R (R Z7413 u28 28) u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z5511 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6068,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u99 Z2647 99),Z7791,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3696⟩,⟨⟨Z676,Z5615,Z676,Z676⟩,⟨Z1893,Z6472,Z1893,Z1893⟩,(R Z2876 u127 127),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u86 (R u82 Z1103 82) 86),Z5715,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z2162,(R Z6993 u28 28),Z2162,Z2162⟩,Z3124,Z5002⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5436,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5838 u114 114),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2405,(R Z7476 u80 80),Z2405,Z2405⟩,Z3472⟩,⟨⟨(R Z518 u12 12),(R Z5532 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1723,Z6160,Z1723,Z1723⟩,(R Z2717 u84 84),Z3754⟩,⟨⟨(R u7 Z719 7),(R (R Z5646 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1957,(R Z6555 u28 28),Z1957,Z1957⟩,(R Z2930 u104 104),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z5741 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2224 99),(R Z7097 u28 28),(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u126 Z3201 126),Z5022⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5458 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1473,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1473,Z1473⟩,⟨(R Z2477 u64 64),(R Z7688 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3547⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u99 Z1792 99),Z6248,(R u99 Z1792 99),(R u99 Z1792 99)⟩,Z2767,Z3823⟩,⟨⟨(R Z780 u12 12),Z5668,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1997 7),Z6692,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121),Z4959⟩,⟨⟨Z1199,(R Z5764 u109 109),Z1199,Z1199⟩,⟨Z2259,Z7244,Z2259,Z2259⟩,Z3322,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5792 u109 109),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2304,(R Z7333 u28 28),Z2304,Z2304⟩,Z3382⟩,⟨⟨Z387,(R Z5485 u109 109),Z387,Z387⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5992 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,(R Z7745 u28 28),Z2613,Z2613⟩,Z3637⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z5597 u63 63) u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u99 Z1852 99),Z6408,(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2837,Z3874⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5701 u63 63) u127 127),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u121 Z2112 121),Z6901,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071,Z4987⟩⟩,⟨⟨⟨Z141,(R Z5419 u93 93),Z141,Z141⟩,⟨Z1375,(R (R Z5817 u109 109) u114 114),Z1375,Z1375⟩,⟨(R u62 Z2367 62),(R (R Z7444 u28 28) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3441⟩,⟨⟨(R Z462 u12 12),(R Z5518 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1666 1),Z6092,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2656 99),Z7812,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3712⟩,⟨⟨Z696,Z5621,Z696,Z696⟩,⟨Z1903,Z6492,Z1903,Z1903⟩,Z2882,Z4453⟩,⟨⟨(R u86 (R u82 Z1115 82) 86),(R Z5719 u114 114),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R Z2185 u122 122),Z7003,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 (R u121 Z3155 121) 126),(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u86 Z293 86),Z5444,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u76 Z1430 76),Z5844,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2432,(R Z7588 u28 28),Z2432,Z2432⟩,Z3501⟩,⟨⟨(R u76 Z525 76),(R Z5537 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1732,Z6184,Z1732,Z1732⟩,Z2726,Z3760⟩,⟨⟨(R u7 Z725 7),Z5653,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1971 u104 104),Z6572,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2942 57),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z5747,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2233 99),(R Z7173 u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u126 Z3301 126),(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5464,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1553,(R (R Z5868 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2503 u80 80),(R (R Z7695 u28 28) u52 52),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3574⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u99 Z1797 99),Z6264,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u62 Z2774 62),Z3829⟩,⟨⟨(R u1 Z825 1),(R Z5674 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6712 u52 52),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4967 u93 93)⟩,⟨⟨(R Z1206 u22 22),(R Z5768 u114 114),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u76 Z2272 76),(R Z7251 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3333,(R (R Z5096 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1353,(R Z5796 u114 114),Z1353,Z1353⟩,⟨Z2316,(R Z7354 u28 28),Z2316,Z2316⟩,Z3388⟩,⟨⟨(R u1 Z402 1),Z5492,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1614,(R Z6024 u52 52),Z1614,Z1614⟩,⟨(R Z2635 u52 52),(R Z7763 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3665⟩,⟨⟨Z655,(R Z5602 u114 114),Z655,Z655⟩,⟨Z1860,Z6436,Z1860,Z1860⟩,Z2852,Z3879⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5707 u63 63) u127 127),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2125 121),Z6923,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4992⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5424 u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1386,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1386,Z1386⟩,⟨(R u126 Z2390 126),(R (R Z7452 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3449⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5523 u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u65 Z1695 65),(R Z6112 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2697,(R Z7851 u52 52),Z2697,Z2697⟩,Z3729⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1923 u69 69) u109 109),Z6512,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,Z2905,Z4485⟩,⟨⟨(R u7 Z1132 7),(R Z5728 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z7026,Z2189,Z2189⟩,(R u62 Z3190 62),Z5012⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5448 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u76 Z1439 76),(R (R Z5851 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7594 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3512⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1740,Z6200,Z1740,Z1740⟩,Z2735,Z3776⟩,⟨⟨(R u71 Z748 71),Z5659,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1975,(R Z6596 u52 52),Z1975,Z1975⟩,(R u57 Z2947 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R Z7186 u52 52),Z2244,Z2244⟩,(R u126 Z3305 126),(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5468,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1558,(R (R Z5872 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2507,(R Z7710 u52 52),Z2507,Z2507⟩,Z3593⟩,⟨⟨Z606,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z606,Z606⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6292,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u62 Z2786 62),Z3840⟩,⟨⟨Z922,(R (R Z5681 u109 109) u114 114),Z922,Z922⟩,⟨(R u40 Z2038 40),(R Z6808 u28 28),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u57 Z3020 57),(R Z4972 u93 93)⟩,⟨⟨Z1217,(R (R Z5773 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u76 Z2277 76),(R Z7256 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3351,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5180 u84 84) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,(R (R Z5801 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u62 Z2351 62),(R (R Z7360 u28 28) u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3415⟩,⟨⟨(R u65 Z422 65),(R (R Z5505 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6052,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2643,(R Z7767 u28 28),Z2643,Z2643⟩,Z3690⟩,⟨⟨Z663,Z5608,Z663,Z663⟩,⟨Z1877,Z6452,Z1877,Z1877⟩,Z2863,(R Z4313 u93 93)⟩,⟨⟨(R Z1046 u22 22),(R Z5711 u114 114),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2151,Z6965,Z2151,Z2151⟩,(R Z3119 u122 122),Z4998⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5431,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1391,(R Z5832 u109 109),Z1391,Z1391⟩,⟨(R Z2396 u109 109),(R Z7464 u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3458⟩,⟨⟨Z493,(R Z5528 u93 93),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z6132 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2713 u114 114),Z3737⟩,⟨⟨(R u7 Z710 7),Z5636,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 Z1928 40),Z6532,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2926,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z5736,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2217 99),Z7059,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R (R u62 Z3194 62) u64 64),Z5016⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5454,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1469,(R Z5857 u114 114),Z1469,Z1469⟩,⟨(R u40 Z2459 40),(R Z7643 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3521⟩,⟨⟨(R u76 Z582 76),(R Z5548 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6228 u52 52),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2758,Z3783⟩,⟨⟨Z761,Z5663,Z761,Z761⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6660,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2956 121),Z4955⟩,⟨⟨Z1177,Z5758,Z1177,Z1177⟩,⟨Z2250,(R (R Z7200 u52 52) u80 80),Z2250,Z2250⟩,Z3318,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5473 u109 109),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1578 u63 63),Z5950,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2544 121),(R Z7733 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩,⟨⟨Z621,(R (R (R Z5585 u63 63) u93 93) u127 127),Z621,Z621⟩,⟨Z1818,(R (R Z6312 u28 28) u80 80),Z1818,Z1818⟩,(R u126 (R u86 Z2807 86) 126),Z3860⟩,⟨⟨Z938,(R (R (R Z5686 u63 63) u109 109) u127 127),Z938,Z938⟩,⟨(R u40 Z2047 40),(R Z6844 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u57 Z3033 57),(R Z4977 u93 93)⟩,⟨⟨Z1228,Z5779,Z1228,Z1228⟩,⟨(R u76 Z2283 76),Z7264,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3357,(R Z5138 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28271 ok28271)
