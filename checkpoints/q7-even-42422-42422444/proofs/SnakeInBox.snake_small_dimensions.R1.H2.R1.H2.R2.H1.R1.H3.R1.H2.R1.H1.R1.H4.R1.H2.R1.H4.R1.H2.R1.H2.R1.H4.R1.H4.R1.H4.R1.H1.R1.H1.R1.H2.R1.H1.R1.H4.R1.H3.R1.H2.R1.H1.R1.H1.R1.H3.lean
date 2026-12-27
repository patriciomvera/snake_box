import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s14059 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 114360618450986) (lf 155653) (lf 155653)) (lf 114912455598217) (lf 974903) (lf 9150548916650155622428)) (node (lf 5435957261) (lf 52232641372183) (lf 3277083) (lf 981894675969933370)) (node (lf 6375596055) (lf 15101305045) (lf 3252619) (lf 9150593986731289870426)) (node (lf 170432221601814) (lf 66527500755045) (lf 1035937874518523976) (lf 999890383049900052))) (node (node (node (lf 1122437) (lf 14497071192) (lf 1122437) (lf 1122437)) (lf 14832771275) (lf 761917) (lf 1035922479140749356)) (node (lf 1812111379) (lf 66526426882121) (lf 3195205) (lf 1117018059967332410)) (node (lf 15100813469) (lf 1008928926708973726) (lf 3539325) (lf 130854635348078)) (node (lf 1597507) (lf 128108541542600) (lf 1026940571136852058) (lf 999917870841004052))) (node (node (node (lf 221195) (lf 122059750096976) (lf 221195) (lf 221195)) (lf 6376005711) (lf 3260675) (lf 8265123224305089069100)) (node (lf 14563942537) (lf 15101272277) (lf 3490133) (lf 8412724213885960978504)) (node (lf 1368198) (lf 141302345441489) (lf 954848892238331932) (lf 111059801817096)) (node (lf 125908377182403) (lf 1941677) (lf 7822194192156302082076) (lf 7969759136447480545306))) (node (node (node (lf 647185) (lf 8781695132953935151192) (lf 647185) (lf 647185)) (lf 5839167571) (lf 3162383) (lf 1008916274136809526)) (node (lf 18143888236557) (lf 122060556427466) (lf 3457381) (lf 9150593983432754987092)) (node (lf 11879686285) (lf 13134604257418583777348) (lf 109960491499574) (lf 96766418878476)) (node (lf 57729259987013) (lf 7047094321) (lf 7822320292945868685340) (lf 93469628776486)))) (node (node (node (node (lf 1106053) (lf 12752126000) (lf 1106053) (lf 1106053)) (lf 128107668971721) (lf 2039929) (lf 981870487788011548)) (node (lf 3288604689) (lf 14899937495) (lf 3277089) (lf 1117002666804314170)) (node (lf 10671579287) (lf 14832803997) (lf 3449251) (lf 1117012562409242714)) (node (lf 4094124077) (lf 8121032805) (lf 981901276328181844) (lf 14496235540))) (node (node (node (lf 1105927) (lf 13153910852) (lf 1105927) (lf 1105927)) (lf 14832771269) (lf 17181802716) (lf 1026915279751823404)) (node (lf 1243008891726479364) (lf 66526963769417) (lf 3211591) (lf 7896161336625625464904)) (node (lf 1843361) (lf 53332690018385) (lf 3441023) (lf 9126969352)) (node (lf 5570617411) (lf 59930565173291) (lf 1026943869403299936) (lf 87970996813846))) (node (node (node (lf 1400971) (lf 127557845188696) (lf 1400971) (lf 1400971)) (lf 7449731143) (lf 3547567) (lf 1008900881645305900)) (node (lf 14496743560) (lf 15101272265) (lf 3277145) (lf 9150611991234194735176)) (node (lf 7046750217) (lf 9445746397716005191840) (lf 1116978478555529244) (lf 127552476479496)) (node (lf 15369674949) (lf 909415) (lf 774704904928591900) (lf 122056126218266))) (node (node (lf 1187975) (lf 48933972254741) (lf 3178773) (lf 1008922871206674486)) (node (lf 33537319477269) (lf 122060489179290) (lf 3457383) (lf 1035944469642133588)) (node (lf 3288719403) (lf 1892455) (lf 119856096297014) (lf 118756651761676)) (node (lf 44535120453641) (lf 1657384043480219696) (lf 8412616103305648078876) (lf 12752044070)))) (node (node (node (node (lf 106661890015364) (lf 118759067680816) (lf 106661890015364) (lf 106661890015364)) (lf 1044949476249731208) (lf 1693419988130267224) (lf 1008892085552283676)) (node (lf 10805715085) (lf 122060287959190) (lf 3522871) (lf 117654858416186)) (node (lf 14966579351) (lf 6510338139) (lf 3187075) (lf 9150621011627589025888)) (node (lf 12819243169) (lf 8121032777) (lf 1117009264881107028) (lf 972885277557686292))) (node (node (node (lf 581639) (lf 13556596806) (lf 581639) (lf 581639)) (lf 14832672909) (lf 25636487262) (lf 8412616112101741101100)) (node (lf 10256632915856606773254) (lf 119311441764553) (lf 3162443) (lf 954873079279550536)) (node (lf 1876101) (lf 12986944728738600517712) (lf 85771235328007) (lf 972852292208459784)) (node (lf 55531042021443) (lf 1941613) (lf 1117015861950873696) (lf 114359276273686))) (node (node (node (lf 9887580933094851559428) (lf 130857453863016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 14966972619) (lf 3227913) (lf 9150620983040286703660)) (node (lf 50031738724379) (lf 1794139) (lf 3211615) (lf 8265105231896812109908)) (node (lf 1417261) (lf 7181475939) (lf 954857688331354156) (lf 936823494653034504)) (node (lf 98530627489893313900199942) (lf 16040902862) (lf 981870486713974812) (lf 96767761055776))) (node (node (lf 1695883) (lf 120960776315076) (lf 3326229) (lf 1035951066443415606)) (node (lf 120957017759898) (lf 6241869853) (lf 3285391) (lf 1008923971389489238)) (node (lf 7449468971) (lf 61029808136231) (lf 123154631229498) (lf 882787994900283412)) (node (lf 57729796874309) (lf 958565) (lf 8043735265026314502172) (lf 114360350015526)))) (node (node (node (node (lf 1409392645) (lf 8560262124484747264048) (lf 1409392645) (lf 1409392645)) (lf 13893198019) (lf 17181909208) (lf 1035913683316555804)) (node (lf 14026940553) (lf 48934106603593) (lf 3522875) (lf 1026943867054456890)) (node (lf 10625756950164884652048) (lf 123710025195735) (lf 3416479) (lf 1117018059967381604)) (node (lf 12752126112) (lf 128108608659657) (lf 1008923973335646294) (lf 999910174259494932))) (node (node (node (lf 1122313) (lf 15570108486) (lf 1122313) (lf 1122313)) (lf 1062970471896088716) (lf 3162371) (lf 954857686116761644)) (node (lf 117658348609670) (lf 136903762043081) (lf 3260753) (lf 9150548940839411433544)) (node (lf 3691307043) (lf 123710025179297) (lf 85770967105564) (lf 96766150443016)) (node (lf 97926681115941660810297348) (lf 893029) (lf 136347495776263) (lf 8781695096670051434518))) (node (node (node (lf 11611119757) (lf 1044949469739221062) (lf 11611119757) (lf 11611119757)) (lf 6510223433) (lf 3195149) (lf 123151745237046)) (node (lf 119857237680266) (lf 12765570287955625001034) (lf 3514795) (lf 8486484175180238897236)) (node (lf 11068532865974057410602) (lf 1876069) (lf 94567328989228) (lf 999876089398591500)) (node (lf 98531217821735768159698950) (lf 7449944145) (lf 900805692213379100) (lf 118757993938976))) (node (node (lf 927828394321723526) (lf 120960776315076) (lf 3277079) (lf 1117019159478976566)) (node (lf 2214846491) (lf 15101305051) (lf 3457393) (lf 1035945569153761366)) (node (lf 11879686289) (lf 130857454854310) (lf 954873081225707592) (lf 10737680404)) (node (lf 48933703852041) (lf 8121147479) (lf 9150539909450900865052) (lf 130853024677926))))) (node (node (node (node (node (lf 548869) (lf 118758665027626) (lf 548869) (lf 548869)) (lf 128107668906181) (lf 7986798679) (lf 8265123215508996046876)) (node (lf 2214731785) (lf 103367511432038939215151174) (lf 3178785) (lf 1008916274136809530)) (node (lf 10805829787) (lf 1843421) (lf 3375481) (lf 1026940568922259546)) (node (lf 172627352576042) (lf 8121032807) (lf 109960491778120) (lf 1556500))) (node (node (node (lf 13221568645) (lf 14899724382) (lf 13221568645) (lf 13221568645)) (lf 15906513099) (lf 1711431637323710524) (lf 1116987273641377836)) (node (lf 1812127763) (lf 53332287332425) (lf 3227973) (lf 126450951569466)) (node (lf 10805813393) (lf 1008928926708908190) (lf 3359103) (lf 1044957167193227358)) (node (lf 4765294659) (lf 136355080093896) (lf 119856096428122) (lf 1044953867785797652))) (node (node (node (lf 614411) (lf 127557308317776) (lf 614411) (lf 614411)) (lf 5302214727) (lf 3285391) (lf 8486484153190006341676)) (node (lf 10738647176) (lf 136903762026697) (lf 3359063) (lf 1008916274808094792)) (node (lf 15436406918) (lf 123709622460577) (lf 963856091493089308) (lf 114358336749576)) (node (lf 14295834821) (lf 1957999) (lf 8043555121041219354652) (lf 12751945754))) (node (node (lf 647199) (lf 6107603027) (lf 3211535) (lf 1026930672914726966)) (node (lf 33537319477275) (lf 122060556427418) (lf 3506533) (lf 8486529211176512684116)) (node (lf 15906250925) (lf 15906709733) (lf 116557561364534) (lf 12751831052)) (node (lf 40136939708425) (lf 1657385143260479568) (lf 7896107269240841109532) (lf 96768163708966)))) (node (node (node (node (lf 1138821) (lf 107763951239216) (lf 1138821) (lf 1138821)) (lf 119311039013001) (lf 13872496543863466164312) (lf 9150566931048665137180)) (node (lf 5436088337) (lf 122060287959190) (lf 3522861) (lf 1008922871206674490)) (node (lf 12819095707) (lf 1810589) (lf 3473785) (lf 1026943867457142880)) (node (lf 4094124061) (lf 7047258185) (lf 1008922873824018516) (lf 15972810772))) (node (node (node (lf 73735) (lf 114362363281476) (lf 73735) (lf 73735)) (lf 15906513093) (lf 210014640652382) (lf 1116987273641410604)) (node (lf 10182981046450943836164) (lf 12691792317210438565960) (lf 3227975) (lf 8043735289215570313288)) (node (lf 2886000675) (lf 53332690018337) (lf 3473791) (lf 882780298318872584)) (node (lf 6644359235) (lf 61030076604459) (lf 1035951068658057312) (lf 855771900197208086))) (node (node (node (lf 1663115) (lf 130856380121176) (lf 1663115) (lf 1663115)) (lf 14027448523) (lf 3383707) (lf 9150593961442522431532)) (node (lf 118757994446984) (lf 16711950553) (lf 3359067) (lf 1035937872572366920)) (node (lf 7046832137) (lf 9445746397715736690848) (lf 1116978478823964700) (lf 882780298453483528)) (node (lf 8412670170696942895236) (lf 7449927727) (lf 9150359765465805717532) (lf 127553684439066))) (node (node (lf 1302673) (lf 102762974726248130400632900) (lf 3195157) (lf 1035944469373550646)) (node (lf 33537319477261) (lf 1810525) (lf 3391851) (lf 9150621005030519259220)) (node (lf 3288719399) (lf 61029942616135) (lf 9329000502) (lf 122055186694156)) (node (lf 48933166964745) (lf 811091) (lf 900805694495195164) (lf 107763280150566)))) (node (node (node (node (lf 872488965) (lf 122057602613296) (lf 872488965) (lf 872488965)) (lf 1663051) (lf 141303956185305) (lf 9150593952646429409308)) (node (lf 11879456909) (lf 14899929238) (lf 3359035) (lf 1026940568519524410)) (node (lf 14966841503) (lf 6510338135) (lf 3219847) (lf 1117015860944126048)) (node (lf 17248542897) (lf 991337) (lf 1117009265149542484) (lf 999906875724562452))) (node (node (node (lf 1122439) (lf 13959299142) (lf 1122439) (lf 1122439)) (lf 1062970472298791108) (lf 17249018081) (lf 900814490588217388)) (node (lf 10256777031044682629126) (lf 136903762043093) (lf 3195211) (lf 9150539933640156676168)) (node (lf 15302230148) (lf 12986944728738600517664) (lf 109960223064075) (lf 1044909887320129544)) (node (lf 55531042054213) (lf 893035) (lf 1117015862219309152) (lf 118757322850326))) (node (node (node (lf 9887652990688889487364) (lf 936856480001867844) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 16040714443) (lf 3260681) (lf 1116987273641803820)) (node (lf 85232590831888008332066826) (lf 52233044189211) (lf 3408225) (lf 963886875604074580)) (node (lf 33538393350187) (lf 7181492323) (lf 963864887586111532) (lf 1044909887320539144)) (node (lf 98531217785703672605851654) (lf 1958094) (lf 1008892084880850972) (lf 107762877497376))) (node (node (lf 1302663) (lf 14765719765) (lf 3162391) (lf 123152416636982)) (node (lf 990879889489084556) (lf 6510321749) (lf 3375473) (lf 9150593984532266614870)) (node (lf 7449468967) (lf 108203214782563847118798886) (lf 126453166161978) (lf 999881586956746772)) (node (lf 44535120437257) (lf 958549) (lf 8265096193911231774748) (lf 118758396592166)))) (node (node (node (node (lf 4630618117) (lf 8781623053369664536624) (lf 4630618117) (lf 4630618117)) (lf 14698537163) (lf 16712007896) (lf 9150620974244193681436)) (node (lf 14027071633) (lf 66526426882133) (lf 3350935) (lf 1035951066443415610)) (node (lf 1297089471455674384) (lf 122610245099727) (lf 3441021) (lf 1117019159479009382)) (node (lf 17181425840) (lf 136904835915977) (lf 1008923973604081750) (lf 972891874627551252))) (node (node (node (lf 9740205138888510980100) (lf 15972810822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1062970472298741900) (lf 3195139) (lf 9150539918246993887276)) (node (lf 10805764233) (lf 14564384969) (lf 3342673) (lf 8412697192288196706376)) (node (lf 3691372583) (lf 123710025113761) (lf 85771235541020) (lf 12751798280)) (node (lf 13490495683) (lf 892973) (lf 136347495776267) (lf 87971265249306))) (node (node (node (lf 6346382602072256233604) (lf 1071984262045827142) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12396644407632502259728) (lf 3244301) (lf 136347495383094)) (node (lf 119857371897994) (lf 12765570287955625000986) (lf 3375461) (lf 9150566961834990714964)) (node (lf 11879686315) (lf 59930162520133) (lf 1116987274916986924) (lf 84671790792716)) (node (lf 1646665) (lf 7449944113) (lf 981870486714007580) (lf 122056528871456))) (node (node (lf 1140957193) (lf 1761367) (lf 3326231) (lf 136347495776310)) (node (lf 2214846487) (lf 14832853205) (lf 3482023) (lf 1117010363385987158)) (node (lf 11879678096) (lf 15973802150) (lf 963880280480464968) (lf 999887084514967572)) (node (lf 57729796874249) (lf 8121147447) (lf 8265105201110486532124) (lf 96768432144426))))) (node (node (node (node (node (lf 548883) (lf 127554758180906) (lf 548883) (lf 548883)) (lf 119310502109321) (lf 7986798647) (lf 8412697168098940895260)) (node (lf 3288473609) (lf 103367511432038939215151126) (lf 3211553) (lf 1026930672914726970)) (node (lf 10805829783) (lf 15101304989) (lf 3408249) (lf 9150612001129799385178)) (node (lf 172627352576026) (lf 860263) (lf 1117002667811340360) (lf 573460))) (node (node (node (lf 1155205) (lf 15570813032) (lf 1155205) (lf 1155205)) (lf 14027415693) (lf 2105581) (lf 981879282807029804)) (node (lf 46731190509587) (lf 66526963769429) (lf 3342661) (lf 1117019159478976570)) (node (lf 15100813469) (lf 1008928926440472734) (lf 3383707) (lf 1071978764957499486)) (node (lf 5033730115) (lf 136355080077512) (lf 1117012563415990362) (lf 1044957166320730132))) (node (node (node (lf 1155211) (lf 130855843250256) (lf 1155211) (lf 1155211)) (lf 6375989323) (lf 3449251) (lf 981879283881033772)) (node (lf 118757994446984) (lf 14564368585) (lf 3424599) (lf 9150593976835685220424)) (node (lf 3288653833) (lf 141302345375905) (lf 981870490002604060) (lf 118756383326216)) (node (lf 15369576645) (lf 7449960551) (lf 8264916049926136627228) (lf 114359544709146))) (node (node (lf 81605370723245044590002182) (lf 6107619411) (lf 3244303) (lf 109958276907062)) (node (lf 15944730714125) (lf 999920078253801626) (lf 3539301) (lf 1026937270387376212)) (node (lf 130304007577741) (lf 15638241477) (lf 117656804573238) (lf 9395814412)) (node (lf 48933703852103) (lf 1657385143260479536) (lf 8043681221830785957916) (lf 7453277330577507614758)))) (node (node (node (node (lf 1597575) (lf 11811733552) (lf 1597575) (lf 1597575)) (lf 128107132035209) (lf 1693419988264583272) (lf 8412724189696705167388)) (node (lf 5436219409) (lf 122060287959190) (lf 3359031) (lf 116555346772026)) (node (lf 14966579355) (lf 1826911) (lf 3506553) (lf 9150612004428334268512)) (node (lf 4094009373) (lf 860261) (lf 1026937272601968724) (lf 107756837699604))) (node (node (node (lf 188423) (lf 118760409858116) (lf 188423) (lf 188423)) (lf 14027366541) (lf 25636552814) (lf 7822320301741961707564)) (node (lf 1243039678052057092) (lf 12691900403601495457864) (lf 3260743) (lf 8265096218100487585864)) (node (lf 1417349) (lf 53332689952801) (lf 3506559) (lf 74771488473096)) (node (lf 13557596355) (lf 13355938164705535475786) (lf 123154362876000) (lf 91269531746326))) (node (node (node (lf 1155085) (lf 127558247841886) (lf 1155085) (lf 1155085)) (lf 14966989007) (lf 3178761) (lf 1026915280154820652)) (node (lf 14496825480) (lf 16711885001) (lf 3391835) (lf 1117002666804592712)) (node (lf 58827831877675) (lf 9445746396616225063072) (lf 94567328563244) (lf 7674728314962298044424)) (node (lf 56630687899719) (lf 61030076833839) (lf 900805692213346332) (lf 130852219371546))) (node (node (lf 1695889) (lf 102762974726248130400632852) (lf 3227925) (lf 1117009263874179126)) (node (lf 88521223397517) (lf 6510321755) (lf 3441003) (lf 1117009263874359380)) (node (lf 7449485359) (lf 61029942616103) (lf 116557561364538) (lf 127552744914956)) (node (lf 57729259986953) (lf 1666396741098553426) (lf 9150485866255372320796) (lf 11140644902)))) (node (node (node (node (lf 1409359877) (lf 127555160834096) (lf 1409359877) (lf 1409359877)) (lf 12175256455500754599946) (lf 140754200363224) (lf 1026906484061798428)) (node (lf 10805715081) (lf 1777753) (lf 3391803) (lf 1035947767908483130)) (node (lf 1318945) (lf 6376087639) (lf 3375485) (lf 1035953265735155812)) (node (lf 17248542881) (lf 860233) (lf 981902375571374166) (lf 114354578571284))) (node (node (node (lf 1237127) (lf 14496235590) (lf 1237127) (lf 1237127)) (lf 990906280788394124) (lf 2105593) (lf 9150485875051465343020)) (node (lf 84023517546408279781031942) (lf 14564384981) (lf 3178833) (lf 8265105225299742343240)) (node (lf 1368103) (lf 12986944727638820388896) (lf 117656804573195) (lf 82472499068936)) (node (lf 11953868501719538221060) (lf 7315742821) (lf 1117018061242564708) (lf 122055857782806))) (node (node (node (lf 95118293082253) (lf 1044942872669372484) (lf 95118293082253) (lf 95118293082253)) (lf 16040845519) (lf 3326217) (lf 109955995090998)) (node (lf 86871888846986) (lf 52232909905947) (lf 3440993) (lf 9150548947436481200212)) (node (lf 26941055131661) (lf 6913024067) (lf 981879286095626284) (lf 8560226073697495678984)) (node (lf 98531217821732469624815622) (lf 7449976937) (lf 85769020948508) (lf 10737991712))) (node (node (lf 1695879) (lf 14497259716) (lf 3211543) (lf 1117015860944044086)) (node (lf 120956816408716) (lf 6510321693) (lf 3408241) (lf 8486529212276024311894)) (node (lf 1450033) (lf 15973810407) (lf 9329000506) (lf 10334978068)) (node (lf 48933166948361) (lf 991351) (lf 8412670146501176623132) (lf 122056931524646)))) (node (node (node (node (lf 4630683653) (lf 1556550) (lf 4630683653) (lf 4630683653)) (lf 14698504387) (lf 140754200363224) (lf 1116978477548781596)) (node (lf 14027202705) (lf 53332287348809) (lf 3547567) (lf 123152416636986)) (node (lf 1319071) (lf 1008928926708973774) (lf 3473789) (lf 765696606900404250)) (node (lf 17181425824) (lf 136904835899593) (lf 1117010364392734806) (lf 999913472794427412))) (node (node (node (lf 900799099506311300) (lf 127556905664586) (lf 900799099506311300) (lf 900799099506311300)) (lf 5436465227) (lf 3227907) (lf 8043744281021662281772)) (node (lf 14563942551) (lf 16711885015) (lf 3391829) (lf 981894677043822664)) (node (lf 6912663591) (lf 123709890961617) (lf 85771235573788) (lf 107761266884616)) (node (lf 14295802051) (lf 7315693613) (lf 136348770959466) (lf 855771900465643546))) (node (node (node (lf 253969) (lf 8560262142076933308496) (lf 253969) (lf 253969)) (lf 15101206729) (lf 3260685) (lf 954873077803057206)) (node (lf 1286173) (lf 12765561280206010400794) (lf 3391845) (lf 8412724220483030745172)) (node (lf 97318390292621) (lf 107598678076773038304280644) (lf 9328607286) (lf 87970325725196)) (node (lf 44535120453701) (lf 7449747505) (lf 1026906483658801180) (lf 127554087092256))) (node (node (lf 2214731789) (lf 52232775721031) (lf 3162395) (lf 954873077803057210)) (node (lf 6375612447) (lf 1810651) (lf 3359091) (lf 8486511200076538052698)) (node (lf 65424633159703) (lf 1908841) (lf 1008916276754251848) (lf 11140382740)) (node (lf 57730333745161) (lf 974951) (lf 8412679153700431380508) (lf 11409080362))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1071961176328224810) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128106595131529) (lf 7986667575) (lf 8486484144393913319452)) (node (lf 5435957257) (lf 122610110881943) (lf 3244321) (lf 109958276907066)) (node (lf 14966595743) (lf 1810645) (lf 3424633) (lf 1035947768177016922)) (node (lf 1414163272302936090) (lf 8121032807) (lf 963886877550231636) (lf 13959299092))) (node (node (node (lf 1613957) (lf 15973466222) (lf 1613957) (lf 1613957)) (lf 13624713357) (lf 2105565) (lf 1008900880973905964)) (node (lf 46731190509573) (lf 66526426865737) (lf 3162439) (lf 136347495776314)) (node (lf 1319057) (lf 1843297) (lf 3408255) (lf 76974940848136)) (node (lf 5033746499) (lf 59930565173323) (lf 1117012563684425818) (lf 855768601662275606))) (node (node (node (lf 1269899) (lf 122060286967896) (lf 1269899) (lf 1269899)) (lf 6375989319) (lf 3482023) (lf 9150566939844758159404)) (node (lf 14496825494) (lf 16711885013) (lf 3178841) (lf 1026930673317609544)) (node (lf 7046832167) (lf 8302034753247350751392) (lf 85771235967004) (lf 122054918258696)) (node (lf 125908377215173) (lf 909419) (lf 8412490002516081475612) (lf 118757591285786))) (node (node (lf 1187979) (lf 5839151123) (lf 3260687) (lf 1117002666804314166)) (node (lf 18143888187405) (lf 120960977551514) (lf 3424615) (lf 9150611997831264501844)) (node (lf 15906218125) (lf 129757943210180) (lf 117657073008694) (lf 114358605185036)) (node (lf 57729796874311) (lf 1657385142991847472) (lf 8265042150715703230492) (lf 8781442903887011250214)))) (node (node (node (node (lf 1597579) (lf 114361021104176) (lf 1597579) (lf 1597579)) (lf 128107668906121) (lf 1693419988264583256) (lf 8486511165991677591580)) (node (lf 9731940489) (lf 14497276054) (lf 3424567) (lf 1117009263874179130)) (node (lf 12819095703) (lf 53332690034775) (lf 3539321) (lf 1035951066711900256)) (node (lf 1564830) (lf 66527500738633) (lf 116557561544788) (lf 936856480001851412))) (node (node (node (lf 319495) (lf 127556503011396) (lf 319495) (lf 319495)) (lf 15906513037) (lf 25636552798) (lf 8265042159511796252716)) (node (lf 1237015) (lf 123709622509781) (lf 3342663) (lf 8412670170690432434248)) (node (lf 1876141) (lf 53332287299617) (lf 3539327) (lf 936823494652624904)) (node (lf 1613893) (lf 13355938164705535475754) (lf 123154631311456) (lf 10066903062))) (node (node (node (lf 80999653353768227677749252) (lf 130856782774366) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16040730831) (lf 3211529) (lf 1035922479409578028)) (node (lf 1269787) (lf 9150593986187843240136) (lf 3490139) (lf 8043744303011894837332)) (node (lf 11544125578) (lf 6913040483) (lf 94567328596012) (lf 8560172030501967134728)) (node (lf 56630687883331) (lf 1958118) (lf 954848888547098652) (lf 91270202834976))) (node (node (lf 1302667) (lf 121510599237829) (lf 3277077) (lf 1117012562409111606)) (node (lf 87971467575436) (lf 6241869909) (lf 3457387) (lf 8412724221582542372950)) (node (lf 3154468903) (lf 57731273252903) (lf 119856096297018) (lf 130851279847436)) (node (lf 48933703852101) (lf 991349) (lf 7896161312436369653788) (lf 111061815083046)))) (node (node (node (node (lf 4630585349) (lf 7969930285327948841008) (lf 4630585349) (lf 4630585349)) (lf 12175328513094792527882) (lf 17181909224) (lf 9150611967044938924060)) (node (lf 11879456905) (lf 53332287348821) (lf 3506491) (lf 1117012562409111610)) (node (lf 1297054836638056464) (lf 105784551419033653416149022) (lf 3391869) (lf 9150621013826612281444)) (node (lf 17248428193) (lf 136904835916005) (lf 981902375839809622) (lf 118753161953300))) (node (node (node (lf 1368199) (lf 14898937926) (lf 1368199) (lf 1368199)) (lf 1062970472298791052) (lf 2105569) (lf 8265096202707324796972)) (node (lf 14429708439) (lf 15101272279) (lf 3244369) (lf 963880278534307912)) (node (lf 3154436131) (lf 123710025179345) (lf 774704907143184412) (lf 91268592222216)) (node (lf 11953940559313576148996) (lf 7315742765) (lf 126453166194790) (lf 127553416003606))) (node (node (node (lf 10537246853) (lf 8560226106682844512324) (lf 10537246853) (lf 10537246853)) (lf 1712209) (lf 3178765) (lf 119852807700534)) (node (lf 981871590655615114) (lf 52232909840411) (lf 3490145) (lf 8265123246295321624660)) (node (lf 33538124898317) (lf 6913024035) (lf 1008900883859898412) (lf 9395404812)) (node (lf 98531217821735768226848774) (lf 7449976913) (lf 1116978477548355612) (lf 114359947362336))) (node (node (lf 1695903) (lf 14765695172) (lf 3227927) (lf 1117018059967332406)) (node (lf 120957017759884) (lf 6241820701) (lf 3441009) (lf 9150611998930776129622)) (node (lf 401453) (lf 15571148966) (lf 136348770959418) (lf 999883785980035092)) (node (lf 57729259970569) (lf 8121147495) (lf 954848890023739420) (lf 127554489745446)))) (node (node (node (node (lf 9463472261) (lf 13960200272) (lf 9463472261) (lf 9463472261)) (lf 14027415749) (lf 892989) (lf 900814488306368556)) (node (lf 1543675923) (lf 66526963769431) (lf 3178821) (lf 1117015860944044090)) (node (lf 1319069) (lf 8265145767599913156766) (lf 3506557) (lf 13154295876)) (node (lf 17181311136) (lf 136355080093924) (lf 1008926172627337306) (lf 1044949469739221012))) (node (node (node (lf 106507) (lf 118761215164496) (lf 106507) (lf 106507)) (lf 5436465223) (lf 3252619) (lf 8486466138791496826924)) (node (lf 14563860617) (lf 123709622493385) (lf 3424597) (lf 9150566955237920948296)) (node (lf 56628540137507) (lf 123709890896033) (lf 900805696441352220) (lf 9127378952)) (node (lf 15369543875) (lf 1941733) (lf 7379472334386467536924) (lf 91269800181786))) (node (node (node (lf 385041) (lf 8781623070961850581072) (lf 385041) (lf 385041)) (lf 1008921229322158224) (lf 3326221) (lf 981894675969933366)) (node (lf 18143888236565) (lf 122610245001371) (lf 3424613) (lf 1008922871877861460)) (node (lf 11611234445) (lf 13134604257418583777378) (lf 109960223064118) (lf 91268860657676)) (node (lf 48933166964805) (lf 7315726417) (lf 1116978477548388380) (lf 6494019617145101828134))) (node (node (lf 3288473613) (lf 48934106488855) (lf 3244315) (lf 963880277192015930)) (node (lf 2080595991) (lf 14832853149) (lf 3391859) (lf 1008926170412744794)) (node (lf 170432221601830) (lf 7047274597) (lf 1026930675263766600) (lf 91264163037204)) (node (lf 119311039013061) (lf 974935) (lf 963856089278496796) (lf 111062083518506))))))
set_option maxRecDepth 524288 in
private def p14059 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3524a1c3fd0859250608380789263056c0a742af877224c2139c2af04e524fe1f28901888e142a28fc90103a111e623c845d00a1146e26b851a88d7007428f446783ea09a401d846b015500b60168466927b09241b581d2900f05341e388068897112c432493b8616016407b49339266067a49cc38507c924de434842a926b0c0c1a4493391b20d32498c34f06bd24be130829704d924b6094892b833a067c0c7806b02f524a626b852c924f0f1c216492586ba13b626c84ec924710d4214492189fa111c1f4491f8982146a48ec31105da0cca48dc2fb04e5246625e84dd06ba0fac1354917886e04940ce491589a60cc225fc4bf04d9244e1fa840f12230fd4225c44b0a05243e1fa840e921b0a9413581af01ee08ec08a82570669242e1d88428921322ec2054907886e10a2242c2fd05cd013e08b8485009d116622c84a8920b0c1407b4903802e078c0e9890188c600ea47fc24f07a10c6e18d82e091fb042406a48fb878208e21a5c06d07a50d1e1a58427068d23e617c831905c123de040801b00a50086010820f007923d61a0842891e7065c21448f1802607cc477441388260e92477c8a50075236608988d891db044c44442b18562070a475c1a303a122c608780351161238e08c8051090b116424248d588da116a468c8c904b5232e22d80508a43148405448a5889e1164028433f860e09ca048c091067d149624985148a4311cc234451f84d202aa28ec3b9096114660e28517877e0d9a289c3650395144623480a88a1310fc027433f867e097a280c03f114913ee04388d489e303ec47144ef81f6232a273c03f11a100ee015803a80a700fc02940d38082034a0eac03103a9074e01881d2809f00fc02742178086085a0e8c03103a1076601881d883af00c40eb40b3805a02ca058c02d01610856021821480a300fc028426d87e609b2206c3ef081910461f7841084d70fcc135436187e20d821aec3f106b90d7e1f8835e89bf142427344c58a121312247c509091d136628484de8963146428b443d8a0210f2236c50108d9118628884608873144421c449d8a2212c224cc49d0931122e24e848a89af136426b44c189b21302274c4fb09dd138627d84e8897713ec27043ed8a4a0fb224dc49b0975129624d84a4899313c4264448989e2122221dc5130875128628984a088471484211451b8a3e108a28bc5170845145628a842289fb147421144418a36108a1f6c4fd07d9001e2208006887b10f4003443b8876001a21cc439000d0d1601383449103026c4404143806e050a05cc0350171016e022805a807b00cc01e40d5808e035206cc04701b121f6010887c841b026410648e9890e045a19fc22f067d21be21b886e91cf0ae420a4871886e21c2472c3c10465221e19d888688fb144423e48e3813e02c2470c32f04b5237e01980210079229e03e88a691bb0b241a648d9813a093403c48a5914a014a237c4f108dd118e253844c80cb019446c846289230fbc24844b38a2612ca46dc04900f1236628984b30429000e015800288cf019423380b2800700ec00181d090f721ec07948d7896a096a46ac1f304b5234e293842a91a3004c02948cf84a60f4a466c34304bd232e01580b29193114425b446188c20192463c07707a513fe28c84ff07d9128e28084a2895f126c25748a5914a0192462c45108b5230e1768265061e0b6a45bc3ef116d230629384958a32125245fc4bb0936117a455c0450126058445548bd881a22ee21185050a32145a45cc293017a0a2244ac895066522de1fa840c899b146426645078a12141a25ec519097922d6085818e88d711ac289844e916709541e948b1849e01e2457c2550645228e04788a288a3140422840b5805a019423380b48927149424948ad80ee063a22cc51308b121d61f6842310ea13f2217c42f0a47108c43a85228897112c291842e89b721a426d48ab804a016a454c125033d229e07c80e100ca0144452c4610a22115a451c045003e016a232c46500c912ae28084aa841b008410644818096092e12580788887110c03244778a0211da233c4770a021192221c44308cd11ce288847288f313c42404443888611e405844a78a22129a06bc04701ad21b6289846a90d7149c275c51909d510fe22d843f08da02a227cc06b031d050601b8140888f111c27c420187ea10b4435840a8047008c10040db808e036a248c3f510d9070e0e1830704e11126224849085670acc20c48a187ea10ba44fc33307e6098426a84bf04d92276200842e891b1494246440f87de103a44dc2fd0851226615e84cf886a106225fc509097d125e26784d9092d132e29284ca888b1114247818089871494261489786622256283850909a9224e1f9829904c209aa0a7c049029d10ce21983a4912312b4447c4f108f1223608383229117108c26f85090a35222612a8078910f0934442c107063d107621a841c91070c0c11d420d8066083401e4881867621fe126825e90fb00cc04b803c868b00cc103803c867f0d1419f84288643093412f806b06450c761908077063908060198099040200f243dc1070676093419148798262004243bc30b085121d6292851490e7141426ec51909b921c61e0886f860610a2436c40d085a21ae28188698a4a148a433c2cb083121961f783fb081d218e176830f04ca0b62205c3ef0815) (ReplayFast.packedGroup 6 0x15660f0874c8a7f0d441da835e8a27010445341c9827e078c2aa878f0392076c0f18555001a1e3a0fec51303fa07ac41c4513906a07b44244461906602c60f1882a801b00340048512807f00fc009805108b6115c23b8461027602c2055c0e7015508c611884288a670fd421541c983920e92032c043034e0192163c1a704290af6039887701ad02ae02888d50155073e019803f00861c9c1138740836315ac39f413f8ace0b1c21a84170ace0b3409f85670ab2003400481b10ada072c1cb82bd04b216642d581cd0f0906c609f8567052a00d4019857d0af20af406182f30af6045444f413f8ab6005401980350186047c08a8567059a1564043837d052a00a400680090ade04fc1cb81cb0ad614cc2be8579007614fc2bf82f3089e02941dc833309a6157c48c8139036210ea09fc5670ab600542b78035057a0b342ac8087005215c441b87b503d2027c299803b0af6160422681cf087204fc2af457180ea01cc192456f8ace0af403a8073006e0c943fa455b8ace01d40398033057a156a2b6c56d03d207cc3c6456d80661cb40ee872a8ad707a40f988288ad309841354567806a00cc06445638346240a2b0c4a1036915662ac84ce8abb01d40398035051e0c922adc3250e8d156603a8073059a0af4192807500d2097c420455780661cfc0a2880c8aab01d4034825e8007114c25681e90005154617f80f68a9f068c0ef81d086370bf410d831a8a9b023c01e44e989fa13a41d6454b86a20d722a1c3b905e60a8c1c585418366246229ec3b9078e0d4449283ac874f01bc09783a6883b1cdc3f581e30fd90e9e1d38435030e106416683a0874f01bc1d3812f073d0f463f087ef07561fe21d3c23500e2012c02483a7100a20f41e885b7075621421d3c23500e20f440a083a7083a214226cc4d909ed10761e2856a874f04f43fb42e7859a1072172c3c7104d08d61c9837d030e01bc1c6812f0b69061e21a841682af10d4163841880df01bc0c385770aba0fec38e823507de153c4b185050962153c0338045009205ec0bb876102ae1fea11ac2e50ae203cc29e82f105ee08d2172c2f305da08d62b682e70add061e037855d086a050420b81870ae6153c0388067009601240bd8177027a1f943ef857507a20eac3f3418780160e5c099406f830e10dc43383a700e201bc024855b031e0f4c40385bc830f0e9c11a82e50b6616f417385a705da156c1db814d060e0b9c2d38189008a011c0c380d101ea152a172c3a7046a156c2d982e50b250d9e1cc836685cb16f4159c2f307e6252211ac54d05ca150421a823505ce0acc2a88542846b150411a88990a8508d61728541046a22642a8c07100de011c2cb831f0aa108d621a823485cb012c023830d0aaa0bf417245558a82155c44c85548aaf22642cb45558622166a2a6c43500de063c4a7454184f601c40378541063e063c2a688228aa303443e4454d86260c542cf4541886a0b9c11ac41708320bf402580450a82082410182348a8301c4033804b008a003c00585410396097c11a454180e2019c0258045077e255228dc51b06650ea6094819e874f0e9c03783a9031e01c4024854087530ea42d7843700de063c2a2c129033915061e988068763130413543a9874e011402383a90a8225941d383a90a820b9c2a282ed076115064a685408a8f0c2c11b45418a820bcc1d8c3ef1292151a1d4c3a703120fbc024804705ea0ea41d889570ac6145417384cb0ad2034446185670a9a0ad43e0814d0ad5153614a82a903861582287c115018d0ec61d383a907de0bd40c483b1077a108c24c80dd0a1e0b9c4a485a30309143e0c483bd0096011c2c7814d030e0344242858887630fec17a832703120fbc1d884b10a0a103c154850f05ea2522287c29512a2070c2c143b1809601141d883b70a1e163c18381c90471143e193807100de011c2c682e70b420c8c06883110f910ea61d382a505ea06241f7850f075201242b5814d07262012287c18907de0df428789570a6f12c428284108a1f06241f783a990ca141428784b0874f15344b48551129a14dc17b818b07f60e9c2ab84370751154e3bc877501c21d5a1d4c55705ee062c1fd83ef0606242c4b384b101a214144af840f0536154a1d3c3ef00960124152840f0a0a12c42aa84ff0ab20e9c1d487fe8aab012c0238263090a15524b4c045008e0b9c2aa830712d201bc02380d1031e1f0a4b4c0f50a6d259e1f78958857f0afc1384965861203d2079c045008e03ca4b1c3b70ae909ce180827292c30fbc4a4478387de1e0a45dc35106bd1e0e45d871d872610322d1c5a30a8d03ce182812501e514ee131826c85cf012c02382fb05cd1496037894d0a76063c03780b911321e0c2a541878092011c0c3871d0a4914ee4a680af12c214ec1fd839308930604224840c8a47148c2164949831225224b0c06f031e1e0a2d1c0d10b45257e025855511f2155a287c3b307761562222c4450a511126224850e92bb21f40cf495b81a22566292818492af0edc2b5495584be08da4a9c31105b52316025804705cd139e009803b118a139a4a8c58f054a16ba4a7c11f033925360228047061603d225fc44709f9110625f8440923f247c135490987de24223c1c045008e1f0c3b180e50f05252e3c487c701ca1da24a4c3b7029a14542498182928f0ce419249458216)) (q (ReplayFast.packedGroup 6 0x13841b941b78872127c0db464d84c6254a29ac1771241104e33a82a30ccd0a8633482a70cc10a7615084130a6a0a72150c2a10d521932150c6d10dc20a8435646a985360a9c35a464d8d8a0a64379429d8daa0a74359460386a60f141d74093812605ea2dbc06d02f515de187857710c516061d983bb0c8914ce1d985b686130c4c14f85810a6509e618482c504f117c649f88b686cf0efc1b3417386260a7c0b942dd819e0b72108c8a3042116de1dd86528b670e241c886c68b5f0eec1dc864c8b4f169c38082f10c25169e17682f50c15168e44a840e8b4321cc205459f8b3e0bb417885f28b3f1b5c17a85f089c7225c20843b18a960ec4271459b85ee0bbc17986028b3305041bb4597862610aa2c9c2f30ba5163e189842e8b1b0fcc48f458987ee16222c5c129069116261c0840c8b0f0d441da888b06bd13a61a883b509d1161606885e88b0324a4198457f87120e2c3664579801a16122bbc4cd122915b61dc856c8aeb100421645738616141428684bd09ae2432260c4c109c50d9e0e2836681af042406b45718136097a2b6c3890a6d156e275855989ea0f8a1fec3fd079210aa2abc3c90dd1155640787d1065a204a2a6c11d033914ee18883130d9d14d614f82a90d51140638983110e1113c60d9889289230f1c100447f85460a5c35b44618962141445b444b89da0d7a221c2a3054a1b2221fc2a3054a1b3221dc00d0af110ce14e86d288270a8c15282970d7105fe1fe813d02fd0f9e1e3849087572304216437f87721c621b8c401089502b600e80ac8007021c001422984ae08a20e4c045039108be0f6822e86870204028433d820e251a180c09d02f50afe04088f084e70c0415f41a9847a06a209bc10d026d0236139808c82df00640b742af86fe0aba137c2f3125d007e00f854c84d713d41f2423185760a42056c269015907560d181d4845720f442883ab100908a60f481f683fb0e541c986c8839f0ee41b084d907c90726019808f111105ce1fa81728353069410a417f879210b4294848f02fd05ae0b5858b053e161a0b5c2a5053616620b2c30b01ed04ee059847510da02b209cc2ef04c609aa09bc2df01ad024619b8324809f01f4027408d806a0a4403a807312360c8a01fc30d05790036019800d007e00d439a809f087e1d0c1b8823f03ba1cf404881010502023439c83410066064439d408d806600d439a80370e6e05ac04681cf005902461a0800d00660dc421f874303ce07243a3833904b204fc15e85b0805308b43b6400d801a020c042807b06e207a40ed8029101e1d8404887d080530034041807b06e2078c0f581db00ea01a4014825f026e08b42b8882c826f1d741a1876880530dc40f48461001a01ec3b38083035201a40bd819702ca08c2006c37103da07a40ed8037001200a40e484610fe2210c0a2880f001a0d94137813302c6104c214402986e2078c0f581db00ea01a401b8029105a1fac0a2880b02f6058c1f3825e8053076c03a8069045600a41b28229085210cc12f402986e207b4014821f107900a61b881ed007e00dc3fb8145102a00d43db809f03fa00540ed80290086090c0d3813708ea14d43ee84f101f60cf409d8464826f00d43db80370fee00a421d8139026e110c07d87dd0322209221fc34103b601d403488cd0acd10f6080828101650dc61b8834103222072048c075012107de21e81f303ee216221ec85303f621521b8c0370aae1fb21a0c0350066030a19ec477013e13c409c843c82fb039c21f816f81ce01f402840c588da11fa055c01900fa02aa05ac033006a031201fc075007e01a40ed825f0ab500fe01f80330e5a0dc429d803f016a05bc0ed80330e56078439982cb02f902d619e80b4845f079c2ac416f8a7600fc1b88429068202d6019856d0e5d00fe01b80b50efe0dc401f816f045e0f9e1a0833d085108be03a816f00d2076c12f416f87ce07cc05a8794807f0f9c00b81f3016a14ec1b8803f03b601a401a802908c21ebc1118535020220c43ea83c1045e0914041814f0eca1ff40b7850102aa05ec4064535868615521f3c0b50a761e3205ac1ed03d2078c01f853b06e2076c03a80690ae6118412f80370fd61c7c1408101048e0a5401483430fa60adc16580830a6a05142ce80b5082224041f34573806a1dc22b8c3430fa515be1e489428a77156c0ed853b06e2155411588f48ab71e1c3c2803303d21ca229dc55b0f0a076c1b8826f045207a40f6800d10850dc629d830303b615541b8453b83b601d4034803306e214ec396873103be1cac115890704bd14ee1b881db0f0a078c0f587910aaa08ac483437186e214ec3cb81f90f2914ee0f581e90f350dc6019856f0e5907260e4837103d607a441f4371906a07e4419433b8502166215ec911116d0726019873f0e8a07943a141ab85de14ea0d4c7d703d21f520bec3bf074905ce20589370a0500fe3c281db00ea01a42ad81e903da07ac01f87a30f3e1e9419b825e807f156c0f481db0392076c2ad81e303d607a401f81730f1e1e6c160800c807f00dc01a80290f421e743c087730f260d0c19e83410ef608ac10f803f0eee0b8415e403f814603ec041821f045a1e643ac824301c200fa0b9c033006a0cdc19d80c4816b0dc40b984650956076400281ab035202d40be840b07da140a2b7c73103ca1cba2adc0330e51) (q (ReplayFast.packedGroup 6 0x210c019809f040a20ac419801d015211a4253847303c210f4422884111da207a0b2c033004a011406e80df11461f140b38011003e03640dd841a815b027c01280450b6200cc00f81db002206840dd882b003a02b4134816508e116c614a80af019115462a880da8ab7027412f41c3858a070a1c5c3f10772156a1b9c38b06e506ae15281aa812b025446f444585ee034413184450309168606885a08b2f0c34057824a85170b8c47e828a87230e241c88685031617a21abc0f906ad02460898090876f0ffc2cb41e783ce1d3a170c21d05c105661db8158858f090c1634569813a146a1cdc4370735130e11f879082bb0f0444d409382ba024a129c04b04a506f618381bc894b01ec39843b581be16c206dc10901b50ec61da83b088370bf438043038606106a207c2ef0c990d5e03e84a4866303fc39c416182c2024a0f0c1e10f0106c60d88832836f0d3c1ab81b6850b02bc149426784c20fe415282f3081e15bc28285030a1a12f426184d70eee15a414282670662007407d80a9011611b4474475b8586070a220c3f308810c1621b83051266245a21cc2f101a210e2230c3ef08c10e6e182875a85cf0e6c17345c1878e0f2438d451b849e097a277c3f107e61aba225c3b9078e112c2774353870a0d4a22fc0df0a3506d617a85c080a3006c0da845f00a1000611f80008c0710d40ce45a19142149c24a8184898f06340c5862a8557091c195827d03a2131c15540618952113c0e8806100750c5e122832b062d119e050846688f30534301438f85760a3a1b0c361071e1682069c01b00fa038423c80d28f37109c11d45e585ee17923ccc04b04a225023cbc09d10fd180e1d986028f1b06bc109854a8ee305340c481828ab315640cf4361871e0d823aec77105ee0bd437045478782151a3a0c42701ed0cee041833a866f0ce419b433d849a0cf2129c2530e81026e04d824f0f190cde128875c863f093419b831e8f2b08f412d4793810600ea3c8c1dd11d51e3e438825e83af11ec25781d68f1b08244664785821e02e23a0c033012e01e2048c24f0121015602a80f68aa71d042a94781834624f23bfc00503a11dee3f887cf0fea1eb43f6873704820cea36ac1470da91de631682f70b7d1d3e0f481dd0e9d1dde130829b04d91dd61f9867489d30fc42744773878221da0fbc37d03da07da273c07b09cd0dd64598374894b038408c432385fa0c8a242c3c70b590b8624284a505c11dc62fc82f30c2517d617a82f30be914f611d8237035e084c29e4765831a0bd42584761877224223aec2df1109131e25384c688c7118c35a475b824a0d2200bc087002d05ae0b5859c8b5300742d447598802062c29144db924e136c29f4159831205623a2c14106f51c761fd871c8e831d643a087448eb3039c3a2474d87e60bdc25847458eba037c3ad474181ca1eea39fc393071a0e1438b4739814602ca39ac40907491cce0d3824303a51cc6009803a8c630eec1dc8630894b043406a445f894a117a397c1e511c109d616282748e5b0f1c225853e8e570bc42adc18b0961125e1a884bb06bd0eb62ad83ac8857134c293833107b210aa222c49705b5092e20084451139040e08180470136092a394c10301a91c9e11f827f0a9d1ad612181a703a116c605080f901a5119e00a84668b57065421445a98346077c13481b486e709641dc837284cf027c13382848af700342bd45a381a2230a141c2610505078e0f188568b2b0abc18983110b29167e006857d862615ea2b7c2f3054a168a1bcc0370fda0a043fa42fb858a0bea19dc28100010abe157807507a50abe006857d0b3e16c41bc85ab070a04fc006857d06f216ac1e48435006a0abc2d4839d0d6a1ee419d885a855f00342be83790b5615bc29384dd055d0de601b839b06f116b61c98177077617c22cfc5ad0b370e4c1f3459187ea249a2c3c3f70e3a140c434856e85f7071c17d457784f605ac2c882970b61153621a854c800708fc001454b80b2161a265c3b50995147e2cd859e89df0ed42a541c982260722209c2f90aed0bee17d827083e703ec154401783e6005c01d4001800607a444784ef000a000428f42a18542104a36bc365035905660a681588aef0c6417142ed85da15da0e0c1c104ed1a2e401881102aa1da2341c24d06490cd617983348687006c1a1410b8216036a330c6610d060a9c3454661854a1b5a154c09f01650a8615082a90cc11c7e3a28811028a1fca16ac49509fe0b540c240ed81da033229bc3ef0a6d1c0610e82328cc3197433082a50ccd1ba600a803a8daf0aa433e41fb83ce07ec39f42a38c6a192c151863a8b5f030c05b80da8a7714ec2d746d58e9220540a287f68a8f01642a34413882619b2368c4bd112516be36883150dad051e0a387e302921ce22c3c30b11f5156621380f082970bfc1704147828e052c39b4511874a2122265c3510759112e26e85588873132c28a43b183660e2c1d8441b84ba23720dec1bd04ed0ebe21c851082a70f1c1c683bd07e2161c0a984f509ba22ea0b2c4a50369015e02b816485730ae420d415386a20f940a9844b075d150e1d985ae880b100421743af86a20eba1b9c5430ab10d4e1a98405078a04f41b946d387e2161a260c4c106c11b3e12a831e8d6b0e7447346a982ee0f92265c4cb05b50ff618983fc8ceb12c446944e18a16) (ReplayFast.packedGroup 6 0x10040c482630c6a08cc2938529099a06f42478181015e097c11842338802079e49386cc837b1acc13186c90842107c2668919035e022201fc8b70a0612340de81e707f60604057803f04630a541cd828d0539079e14a82a10037006c15e41bd916e140c43481bd0a0a079c1fd8231046609de49386bc84670fec45b850310d208cc11dc9270d6108ce27788b70a0a0fec0c48421083e246413181af09fe0d4428284cd0c66022618580888463249c34341e7899a108420f865d0caa197c48c818904c60c2c0d780890c3d06f61fa81b9924e1b1a0c8c5850d7501de03b81910bc1065e27786b30d921a2435f85ed00ee0ee44ad4195877214da0c9c65d05de197a0acc1590bc1064617b82f10d5505ae39d84e70ec5058e1dc83b30d8d01d603a868882b317b414d85e2801300240de414980120c120a3c0090f310516004848082070024081413f8012236a07fc00911d903d600488d88197002443c4079801201e2008c009002102d602c85050ae613741f5835e81470f04491408d88861b02044c0590a9603d410982dc80ef0bbc2f2405b80b614fa03ac3890d0901ce1dc849680d30bbc2b6405b82b21392027c3bf110500de1408076801300241628567059a2264004813f0b3e0aba01ac4370a8900ce1df886e801b10dc4544009801200342bc401b861a0e6a006c00d02520d02006c01b001200d4019800d04f60b3c064400d801215ec00d8009001a157c15783fb08760d0408a856f061a0a4a00dc009003615ec15a808c80370b0413d8009055e0a7c006857d1225002600d82bb052a002413b804f006e244a027c01b057609dc15582af00ea01cc1928313031e208a00dc2770546006c0b580350462002403a8073064500de17e8594803700cc01a80cb006e00cc38f819110410026151801b001200dc019833f028d002601980370036013c0cb86d504ee0b6419d8009011204cc1b2806900b610940b5823b04121c7a044c033006e006c02781970daa00d40ca833b04ee01cc03a8325069e076c097839f06d2022440481450f5a1df43f6809f02020de412380fe811300cc01b801b009e065c36a833b04ee01cc03a8325084a0b6408a816b055e211c101820904660354183821305ea0b8c19984d309aa133428380890b3a218c2d2408983ce102a027c03700660024214804f0daa0d8c1e08132809f01a40b1401b869e0cec16c835504ee05ac05a807304ee01d419282af006e00cc1d78149028a006c36a82090aa9006e039827700ea0c9415781db00d200d4455819302f6054409780d50112006c104839f06d2013c05187a9065a1ec2027c07301aa013c18340a3903a1f0c12380a2803700d401981b90f6e07fc00d435580d20d5421443af806e1f3c04187ed006a1eb4019877b06f21fd410481ff0b3a091c3fb87eb070e158a1aac163033d0d3e19d827705b201d4039803301aa0c9417185950e8d0cfe03488f302c7058c0bd416b8aee05aa19dc035067608c2149c03505250cee13b82bb0ab90c1e2a483710a710b6e0c5844485b300d4019811f01850b1616582c485830b04162c035006604a406542c3847e0742155c2cd05761672153c5070e39017602e803a85470b142b342778592159a138c34f09c106de1aa81b684bf016418582d1061a108416c82db0426033c43d854683cf0fe41fd8564838306240c585ca837b06f412f830704ee009c00881c10265078e0f3875503c621620dec25f025a06f212fc33f058a055c0378141074e04bc1d283768453009c09941e78452079c3a941bd837a00420fec39d038e0b0c20a842704e106e64268839048e06e20ebc4ed099506e641c87dd10861edc19d874883430f641f0881a82fb16cc2bf871882cf0b3c14e884882b3122c0ac4165871a07f2017c02f0545057e38283110e19028e051828101ff075c05940e1878e0f24387401b8f9620bc3ee876d01fe006a027c7db0ed603843e4401b80360384027415587e20fcc3734053847a096c45f80528257158425440d984d20aaa056c269003a06e2044c08901fe03ec3de40898f4e03e43d5407f87de22f203bc4c308b223da020c06b00ee097a017c2a7054a18ba010c85f07b6205a003c78702ce008447e87c5006a1494003880f115624c40a0876710021fc400c80e5025600bc02081a10022009c41581a3106501060508041075d001e010852502ce23f43e280350f0e01fc096814100221fc40d080ad000e021404481550e8502b63c38015003a1d0c41580d9037600f2003c02f02a2028402080ad0ece057c400812b000e11bc0a280a90e8605940aac0bb0fad02b605080e50a1101fe010878702ce23f43e280a10aa2053c3b388010032039403f81550a1100863c387b102fa193440780ad107e00843a18141028a1fc20bec7870ece00640be87b1013e059c2d881510e521f14072864d101e01fc284464d8c9a05f22d8c17d0b62203c326c191103d16c60a787670f0e05f40b388010b62039439487c48b63055403f878700321ec404f85088aa3059c01280d900b505f63c387b10fae05f43b380ad107e0084061417d813e00640be4471815211b446544698aa203ba0b3c81f023e059c0f0c0ef01ee0bfc085416782c2047c0cf8427116a03c206cc06b031e207a047c0d501b201cc17e82e10021008600f808f008a03043eb81650042)))) (q (q (ReplayFast.packedGroup 6 0x44c0c740a7824e051c36b80ca814b10d430180eb033d00a60148009014a0a54131861d0dda029c09a812f0476194c0c681770e9a13d40db871b0b8224e20dbc39906ea0a2209ac0a7014a098c30e837f00121bb41f982f7052a1a9c33d818b05120c3420240a78012029413186ed0df60a5c05340a584ce029415d81b70cf605043f98135027a07ec38d41b7814a0aec00482670dda0fcc30e82f706fe1e24132861d0d4e062c15d80b705120354186845f0f8d0296133861d0df602940db812f0ca605dc408878911561da44a580e70e521f620dbc2670c3a0dfc13286fb0cf6101c30e86a70316002437683f305ee163a053c08d0e25029600482670dda09841f9861d05ee16ec2dc81db04ee04bc11d8653031a09e405380a50cf6101c2c68875036e0d9c38d427980121bb417b844084ef099c164871300121bb41f9861d05ee0dfc353867b0316101c2c74267886a0b3420c4029801200a4131861d0dda10fc132c17d0e25098e14a84ce836706cc35b86b1052e1b0a0d9c1b308fe0a6437841b388661b7a014c0d10d9a06cc0148395109100a61be80d100521874376817d04760bdc1f986cd0e26096413141b381a200a42de820101a200a430e86ed05ee0fcc0d986cd056e1c4c12c837d0476098e353812f031614d4329423b825e14ca0d9c0d10c3a0b3c0bec129007e00d4075c9451156154a014c0d102fa144406886cd0c3a1bb417b817d06fe1c642a084d303660e944178263056e1c4c12c823b10860cd4075802884c71b343768719036605f41bf82f704c61bea068c157030e133c44c82cb032e034413286c30bd61adc27786c707720ffc343818b0b1d099606883a10596065c1be889904be001c12c86f10dbe1c2c1dc81b304c71304278425f8082083405c80c301361d12068c39701a219940bf86ca81a30e5c165837d113210d406885d50c2217fc2fb8619080e09640e6812f0b920efc44d83bb02ee18241f4830f09ee131414140d1872e0b2c21a83a706ca04c41b18143019610a412f8007074e096438786730d3a04f444d808f0f7e034437f425f844206b211dc3f309fa12ec0d9835d07d61632119c3f9053e2422118c3f5081a01cc2854197832e0bcc17b8610845f007c39b4201829a032a0dfc1bf083506f604581bc8003020c00041fb87320dda0fbc2fd05c105561f7815483e30ecc1d641e781fa0c5a0dec23f0e5d06e61dc872c83430e1c1f341978dbe0bd42fb4021834200820cac1950bba063431441958312062c2e34193878e0eda0c8c265062a10e20c2c129019901560c58054830719c4152866a816f02dc1c7410f8226043c148415982b219a417a85ce80ef17d403b86dc830307dc117874b03e21d420b1c1fb0e8607b4419415d918e063a0acc2f70b2505360df851681130bd4044414987660eec3274139825200fc0ce834901ea0d32090c34b0a3503de0e3827881db002416740cf822601e205ac31304cd023621b81290605022618983ef085612c41ef83d5061101de2fa82f70c1901a606f81848037002400d405581a20bc44ac403f886e0ea200dc4ef007e006c02a86c90cce1a24359840100ee126403440778a5e079a034c401030a033c03482f30d8a104c35c86cd00eb0984493835109fe149a034c3b90a2a21a40f3405582ca015400d803f09de01d41fa807700d21abc32e83b901121264297823a811317840c1808905ea1ab421b86b102ba05343bc40898eb20f1c3584069807e015400d807500ee0fd4277806907ea0ee404484990a5e108c49382f70bd502261528185019e022417b84608113056420985e680d3006c0348527037101de14a867d0cc20a6c17c867f06320a2a03ac3f508221414281886900d208ec208850310d214141fa83b9124e1d342f540698d5e17a40b1874c80ab059401f82ff00aa0a5408f80f7003e033202ac055007e006c208850310d2141424a82ff00d2061444e80cf061a0b8a034c3e70cc9015601f867d00ea01da00dc01b00aa1a240c585ec80ab006c1c8801b007e04e40c585e100d20a540ac82a50bce0be421b83190b15006e00d8689031218d4017c11f1275006e0b2803f05fe02240c4808d052a006c08f80f701e203b402a802f0c59015602a88de811b023405a84910d6102d620f84110842062424886330ee60f0421b80b50d85023624886c6811319f403bc077052a0a6c330867f02420c6447c8905044a0d1a03bc4910d0d00fe01f80770d1217b40c5819680ef05940a4803f00ee13bc0448181011a0fd403b83b90a2a21a42498927030a1af406885ea811b0a5435786bb0bd202342d08437061a04a449a41818d0a0ee4230408980ee02241fd8181121210442828495030a0ee40c841818ec21a120a4c03f072200fc09c818b07ce17aa09cc3e70d0d01a610083c70bd500fe0b284ef007e01a435986c90cce1afc20083b904c60bbc28a83ed06a21b32034c03f029201a2044c66303260652034c4ef03020fec205808900d20fec2058505092a13bc0c281390d560dc4169856c82730fec205850310d213bc1b882770816141425e813905de0b541ad846080d319f403486808113141426684bd0d5e1aec1778263027214dc0d780890c6106062778663032615b20a4c295023e0334063887d01b61562079c12501e605241cd403f807e1acc33386890d7e) (q (ReplayFast.packedGroup 6 0xefc175812512461d72092c159080204944938196824b0564153852881ef0f1c0cb406f80de04bc38b871b0cf21cfc20084da80df0024037861b01321c4432886790dd60fcc20083bb0eca149c493871a80df049438886510e361a9403782b30dd501be00380f700de1c5a082c401020901be1ac873f00dd04960038125086e0c0a093c3f704e21622091c2d1063904761dd86a882170ef41c686a8820b0eac3b840f9828200ea018c0310086090c23240f389b214fa078c23d09f503b623984a70502091c3bf843c81d71fb412387f481d308cc0b9829f07ae138a071c25d077e0714108888281ab0eec1c283c901a903861dd80d5897e1aa2069c6ed05e61c4a068c44b0f1a07c2065c2cd000d02d605a863705ee1712064c3c70ce902e61f883b9016f100c1e483130ce902d617981b4814f023c1ac8056814b1a8c0c4864e80af047c02b893b026502760c7819c811f0e24118808f0132002400388b70a0a12f40cb80a5013a0e2c1fa83b90f06029c348831304de03a42b740a7854a02dc15d80d505121f1c18680e30add027604e818b0d1902961c5869c811f175400480990c2217dc15280b5011e17fa04ec3f1032e147204cc08d000d025e0d5840f01be2472044c3ff0111025607c80d2811f0dc4047830d0509014e040805280ff041405c40378a6e00dc03f408f87f6112203ac13d0d2901c61c686a080df05dc02d40678c3a0bd4389404f87660dfa020c6ed05ee187201bc3f707f6060a014c02505e60382012c3c70aad003e05286db05e217e2005c1f705fa23140084007800e025404b88de800f002c003800f056e03ca007c00f005e002a010c12d0021003e005811f00de002c00780cb004206640cf804f084a109c07881bf0215008600580c302c211a2007c00f00de002c003811f0132030c0cf8741050e109c01280f1002216bc10e814a801f003c1148133004a002c01083a502f6048c0f086028043061c014400b8016001c15b81848017001c44c800a8037070426385de801700240058021074601040138131025a006c075800f000e00dc0338199063615c2033c007006e0c8445c81988083002400580210746050c0478201002207dc36a801b02ca04cc0038011074622ac0bc815b00ea01043cb8569028a22e414481ad052a06bc1158553109a140430a83f507720d82007c5b70ab5002e005800f00ce01c4037812f0f1e0e940e58028804300242cc83a5025e04c41b280cb011e06b40fb8219013a156c010409d8e8a001c0ae88c7033222bc45c402183ee16641d283650a3e22ac0bd8127014e154c2df85d90bd625842f6400d813e04ea003c02102fa0084003809d10fa003204ec0ed0042001c43e811f03321e140634021800e027421a8020813b027400380ed086e008204ec0070133047c0664021823e0082003c009000d00fe01f873680eb01d400d406d80da0db41b7883a80db1fb41b587f8807f1fb40f487f0805303ac00d402182c60672003c029000e21f401f4007805205f400381b3059e027443e88df00da02641e98020813b00a40be83a5003e05d4106836306ca1e6a027c037033100a601480cd023a02e40644029800e013c0138029029e04cc04e8583029a004204ec14f00520344167803f02f6027403a414f81a221c416740d1852a001c0684029809e001c1b28735005101ae0c58190809f06c40c3806b08121cd4167803f11560604027406b800e00a201bc041031d001e003819b006e0e4c204887d007e059a01bc0070e6a066c204887d06ca237c106812f007e007c035806d029e0a74167832501721a2c3d988470ed220d441f80371059066e0cd8129000e102414e8393092106c616780350252058a0cdc0cd000e0e4c14a8490812f01ac04b818f033106061d2812f060105f621a8175812a25720b5c1d70a7d058e3c280c28283005400987568243020c08d40eb8302078a058c6f7062a1c1203ac16300e9029e0d881b701621d0a010c02110c220641ee885c80eb1d2442181e91071001e0038075006a00fc09480a701d617b2053c007076601d401f817502fa18041e383ff085a14ac223839507c9029617b82ef0c1501d601f82cb10fa0612003c007053a0b3c03a86b90d8a0f1c189884b108e231c12a832480eb0ecc3ae829d00ea184c37086f304c20f1c1d8870d025e192c0c6839502ee1d341354075859e0a7412c883f02420f1c4254007899e001c0528187072e0df41d980a70ba617cc2fd860d08020fcc03a40a7814e09641e383e309e621a41db85ef06e617f2053c5cd0bc6178427785e9080201d2052c007079e02942f3860f0bf60f1c0e6883a814b0f3c17283cf000e10d405388ad014a0f1c427884504b20c4c2f140a58ab615c40cf4007886a02940c3839706fa001c1d981fb0a9a180c0cd80c1024e05d445580d502820dec1e188cf11660f4c0bd82e900e20544096851f002206b40d7816b07ca073c27a86dd0da21bba0fdc1fb0149001e0c3837d072e10d40fd854d0c06066c093817501aa050412f800706f60f0c46788b307a605ec1748071025a00440d681af04b213bc1d983e5039e13d4342872b0d7507ee45683d30e89029621a83cf078e02942a6819b0f1622ac06a876f01ca1f32052c0a5023a063a0dbc56b03ba1cf2053c435026a1534301832500e2105c05383a0826b) (ReplayFast.packedGroup 6 0x1fd407b80050ff2072407f875f008e02ac05087be800b1df400187eb003a1fd408980f7000a093409f87e1022a05c400c80f5008e01143df80ef0aa61d7c2988512803308343f183db0fed000e002814d001a1fcc068877d000a08b43af80e70005001600687f300021fbc3be87f1000a022c197875f00321cdc00a80f103f21e4c3f584550936050200cc00d0fe61fc43be87ed00961fac00c85a880971fc407b87f5000a1d7c02280ff0ff20f643fb8207000a007c3af400d8fea0034003403d87961fe2002c77d01ce001200bc07d010608bc3af400d8fda00043f7877d03b6005c164800d04f60a1c35a80810f59005e0ed80010fde1fb40d382430efa03dc0ff820504061fc439b87f70116005401d8235089a129c0e9813300d9003600087ef0fda090c3f5800d0416082439b80910fed00363f580010fde1fc4006820f0e6e005c226849d024606a2006c7f7046a1fc407b83d902750006025875f007a1f3c3be80e7000a00043f5801d001a0254029873680971fb40268063009603dc028404d844a1fc400087eb03ba08fc01e87cf01161fd4196825b096e0484255804d0e6d018e11287f100021fac0ee823f007a1f3c045877d04a2086c3fa806301fa0cb408c825b01ba037c25a87bf01da035c3d64081912207ca031c7ed00021fac2438451002e1cdc25587f5009b0564261403d807a1d7c11287f10fda0034085800d00c600043f5804d0e6e005c226847301ee10f406340638efa027c085404d8182003201ec00d018200f4026873700f61cdc13d80010fd600343be87ed083a03e422684a708e623ac03180eb055202d2029c41d029500f6000800d0182107400680010efa00f43df80e501821cdc3f5801d029500f6081800d017a1eb419b87f50efa027c00087eb0fe21fb40ee823f004f10f4140847b095e23aa000c00d0efa089c3af80010fda087c3f880050102039c07287cf0f7e030439b803f01f2113405e87ad01da0cdc3fa400d8efa00343af87f3044a089c3f887eb004e1cdc00b844f094216a43f64027801a1d7c11387eb044a1fc43f9877d0fda16a424f84a3094e12dc39381bd01521eb200cc4a3096e06f2006c00d0f9e00f43fa877d01ce00143f9815b02220582006c7f30efa003439b807b00321efc072846702ba001200cc00d0e6e1fcc3f681eb094a114c264844f094211342538213004e1fd43be82df0032087c44387eb04f609a40d1854f03aa0ab405682490702049a00cc213001a009c3fa800501ba04da006c7f30fda00343f5821f0fe20794029400d8fda1fcc05d87ad03be1fb40d1877d04d2006413f80b30a9e018c00640b384d2006409540538fda1fcc3be87f1000a020406e80e50f7e02ec3d680b3019e1fd41948052819f0b7c128888c81670c9c02981370fe9014e11f80ed11ad00f63be80190fe601f407e80e70656238a013c73700f61fcc3f7877d0e6e005401387f103f20ca41208150804f1fcc39b877d002a0894110821f04461d7c3f581f50296039c3e785ab0fd1004e231803a80070014001814c800b001401f800500061cda002c005004e1df4009809f0f5a02843df81090fe2006407b83450fee00f405d81db040a1f3c3f9832f07b20f843fc87e304a61fbc029817a815302ec3e740138fe2004c3be4051819e1fa2009c081003211c2002c7f10efa00643f582bf06861cdc22d846d000a07bc00940058fe21fac1a1845b08da0afc39b877d00320014009c7f301521df404f80d2800b0d0c22d846d010209a4235800500a1000e3be8019029500060a7800101661cda000c145000600043e740038efa039c009400184f61fb40a280810efa006401d823f089a129c0e880050216000c44780f7000210f43e780c7828e1fd2059c2270ebe05143f6823f04f61df405987f3018e02ec3e7816f117e06f2063c0f70522051c06340b38efa030405f87cf0f5a05bc07d80b308ad051612b827b0fda1df40f2803f0fe6089c060875f0f9e02fc0b787ad08b611dc0f9410d8efa027c07380190a4207ca04ac213043e08940b187eb0ebe116c22e84770912025408687be812b1df414a825701420d5c04a82ed0662034a086c77d028a043416f831f04f60a1c0b2c1f30f5905163f6877d01ee1fd407e815905521eb4084814482c71df4112816f0ebd058607b814482bb087c3f5415b822a0a54063415984fa0a0406987f282a3234401d40f1802e2324078414f843e1fc20a6c0230e6d050611381408297129403d88a481231fb40418563012201b2059c4a708e6074400280b282831e543f740138116004c477412181fa12e4244812082771fe4099c0ff0fd104c6116875e823f07ac23184a480a70544029410b817a1eb207bc4f90fd1034e05f87ac81a307ac3f6409181221fa205ac2870f5901de1a880590a7a095c068402980ee00a4051c367000d01de02b8076805300a405185ad0169028e051800701ee02d408f806f06ce042c02d80d2823f02d41c283c9023a13d4275847901a503de03b82eb01ee248c1df805680b705dc1c6805a81e70e7428c40b580ee00bc05180f307260f9c05a40a3814601dc21a811f12550496173800681470bac051410b8dce0bcc38640f78d1e0bcc34f40f38c760bcc32540b58c920bcc31c407781ee049403b808f0eba0bac0cb80a3016a042c1c680f2824b))) (q (ReplayFast.packedGroup 6 0x149c38980050df60aec00a8289061a227433d4021886e24b200ac0090042028c00a4021813200a41c985870042052445b80370a0602944348485078e15d43104021825e005600381c300ae005401080990052029c1c9819508c100862a1801580ae029c2cd861500121b9404c870b002a000c005c12d00150056152890f0a1a135c28284cd097a025a009c0070026005415d86770042057c12580af051d008600382bb086e04a401a810f0139005600980b100061a8400486e705b6015c30b401380261bdc35080570c2e005400385b5086e0be41648138802b001438640138cee001c15d82890b2e0e3a000c00100dd003e003802d0041003617e8003800e099c00180150019000e02b8002801b1c241e3800d0e0a04bc3238697020a19ba006c38d00060034323869700b61c22006c00d0e11000e00382670062000c38283b900621a5c01880030e0a182c04c85a707e21c2433783c70eb1000e09780310006001c0098647004e003c36d83f301aa0d9c0374013800e000c1ce81fd00260d9c071858100520c7401583f30db214ec1c28722805700e401580d50c7900e6258852700721bf40c98706807302dc06a86408063023c01c8015825e001c1b38581006205dc24280150e0d00e61c988b70a0621a42c88702800700ec0c580390d2e000c09280750cad00e601d818b0072023c349403b8072181401d808f0c1500ee00181250ba204f43034039825e00e42e1818b0c4900e60c4818d0bb500c632281a10c8500b617f83c100b208740dd82388057005c037802b014e1bd2015c06f025e18fc24286f8800704940014027838e09d2012c23b009d00761f8806a800b062c17a831307fe00141f883b9085d0016002802b0316007417a831307fe00240928719009e05540644005804e062c00e806f02ae009c015818b05ea0c4c1ff80050dc600b438a400583160bd418983ff07e20ee433a80050049009e1fe8527097a125417a818b01720f2429684d7004e00ac0038369003a0c4c1e78031076602dc39281350e4100c6372875b0e3100ae00380f3005500b61d983c70ee900ae00383670316007403783fd0a4e14b424a84bd09ae009c1e783670316007403783fd0a4e13342d1852909be0f2417a831307fe09ec193802b005a0bec1a986ec805b0c743848725076610ba015c66f05f619b200ec2f506260074074402783160bd4189829704c209b4034833280470fc428e401f838e09ca00ec29f0111006600c869f003a029c34c401d80321a7c0978627090a1a7200cc1250d361964000c1430001005e06584ce802b0f241c185f080270e7415c400d878e0c2c1e08076800b0ffc18983f3085d000609e80008007050c000c017001a1fb400187cf00021fbc3be80050fe202ec39b803f002a021c0094005802e000c3e7800d00021fbc3f681a70efa02ec39b80bd002a1fcc08f81eb0ebe018411684a10009005e13d80030f9e01fc006c7ed00061f3c3d6800d002e09fc06087f2802f00043f787ed0f5a005c35a81db001a03dc46f4017895a223c19887bf116a1fa2006c7ad0fda00043f7877d0e6e005400b8019001a1ad200cc0170efa1cdc3d6809f00021fbc3f681a70486000c3e7804303b600fc0f581ed0fe61fdc04d87f900321fd4080843d08ea11ec25984af042e07641e883cd005a021403d87e301261d7a00cc00311021f3a00bc7370f5a1fb400187cf04f60a0413f87f50fe6041c19c80170d0600fa00bc0030f9e0ce4083877d002a00043f787ed034e090c00b87f1010e00ec22684a7093a1ccc1638217078a0b4436787f8802f000c19e87ce801b12b4257888f08aa01741544003802e1eb4001800d0fe21fb400c803f03ca008a00cc0010fde069c22884ab001a1fc4045877d0586009c37487368007003400187f1065a022c07e84870235005e3be809f000600343f8832d011603f408d84870fda11dc21e400d800603f400087ef0efa00343f5801d0032007c00b81db04161cdc3f68083007611440184017803e0064006800301fa00043f7877d0fda005c018803908ee00aa01cc0190efa00343f5801d000603f400087ef002e00c4255845100761ad401387368057107405f815902c9007e00087ef001a1fac001877d0fe6007c3df802b05a2036c287402b8fe600043f78003001a1fac12281a50056079c26884b3042900ae13e87ec803f028406f82d708d603141da40198032007c39b87ed004f0564001401f801a1fac00187ed00be00043f782450ac60da447f803c8033017c3be800d0fd6007400087ef00321cdc3f6841d0025006600087ef001a1fac0d280030efa00640ed820b0fda03643f9401980321eb400f887d0fc5008e05f87f2803f03dc0b4816d0fd21f843fc80491161006600687eb0efa000c0f980190e6e04343af801f0efa027c00087ef048a076c01387ec8033223c229805f0efa00343f5801d0072107401d400d822a003401180c2801b008c00687bf00320b4406d40198fda008c00687bf022a006400087ef00461cdc041802b0006091407e80648033042402380f700f2093c3fc816d02e21f8c3f487e1128a024c234400d8e6e020c3be800d00021fbc00180fd05ae0ed423e8483022d00363be80e70261000e00087ef0006090c3f640058b521faa001c7e9001a0454066877d001a1fcc00187eb04d2) (q (ReplayFast.packedGroup 4 0x4b400a800d000a084c003801911ca06ec0084019825e004c00182570031007e00a8003000a084c019812f04ae004c00cc38d03710056003808d000604bc009838d078e00bc00a80730da614ac00c83110861006600c818b004d00160178015000a000c1e38023031613a400f40238006001c01683c7025e05ac0094005805e000c00284010046007a016c02d070a0d9c01840358802148c1e3800280670f04006823680470f1c493886b0995007e0978012802b002400a801f0066004a00fc003002a0e341e3853f09ba13d408e801f05ee21c4011401f90e2007a00ac0090051000600a8000802700540094025802a0092018c01500dd00b600a80708037005400d402b802a1702013c0150c25008e00a85ca80430054336401f802a18ea00ec0150c55003e00a865a801700543114005802a175a001c0150042002c00186a70046187400780050dda0fcc02a4005802a00840028713001e008c30e80070d4e002c00182b1003e1bec00e8012800b005401186a7064e0012007c015004d002e007800b0041009e097804e800b001c010812f0009003e00a80210b7a003a010c0150046001c353802700420012013c01500121bb41f980230082194c3538189014603540374023802a001c02b867b06ce0002002c01500ce18740c580130046) (ReplayFast.packedGroup 2 0x5c0048001000a003c00980070016016c0014007800a001c00d800d001e05540128034801f003c0518030801f0f240074007800e015c1b380310056003e000800d000a0e140bf800b004206241f980e08003000c0068005003a054c0098007001e0d9c000400d813200a2002c01f008a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14059 : (runProg 6 (evenMask 217) (s14059,get4 s14059 0) p14059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h56 h63 h64 h74 h76 h84 h87 h90 h94 h96 h99 h102 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s14059 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7647 u28 28) u92 92),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1857,(R u63 (R u57 Z3031 57) 63),Z5027⟩,⟨(R u7 Z338 7),Z2207,Z3446,(R Z5524 u93 93)⟩,⟨(R u7 Z723 7),(R u126 Z2386 126),Z3854,Z5821⟩,⟨(R (R (R Z1364 u25 25) u28 28) u31 31),Z2668,Z4494,(R Z7104 u74 74)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u102 Z1952 102),(R u62 Z3193 62),(R Z5217 u91 91)⟩,⟨(R u1 Z392 1),Z2250,Z3633,(R Z5575 u93 93)⟩,⟨(R u76 Z797 76),(R Z2450 u127 127),Z3879,(R Z6597 u31 31)⟩,⟨Z1659,(R (R Z2715 u84 84) u120 120),Z4628,(R Z7167 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7760 u28 28) u92 92),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1986 7),Z3323,Z5285⟩,⟨(R u76 Z590 76),(R u76 Z2281 76),Z3713,Z5687⟩,⟨(R (R (R (R Z964 u81 81) u84 84) u87 87) u91 91),Z2497,Z4084,(R (R Z6842 u28 28) u92 92)⟩,⟨Z1746,(R u126 (R u102 Z2818 102) 126),Z4927,Z7339⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7851,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z2086 57),Z3382,(R Z5447 u91 91)⟩,⟨Z654,(R (R Z2342 u105 105) u125 125),Z3780,Z5772⟩,⟨(R u82 Z1114 82),(R Z2586 u18 18),(R Z4324 u91 91),(R (R Z6982 u28 28) u92 92)⟩,⟨Z1821,(R u56 Z2897 56),Z4992,(R (R Z7568 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7688 u28 28) u31 31) u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1861,Z3071,(R Z5032 u117 117)⟩,⟨(R u7 Z342 7),(R (R (R Z2236 u99 99) u105 105) u123 123),Z3472,(R Z5530 u93 93)⟩,⟨(R u71 Z742 71),(R u126 Z2393 126),Z3861,(R Z5833 u117 117)⟩,⟨(R u62 Z1509 62),(R u56 Z2677 56),Z4560,(R (R (R Z7133 u28 28) u74 74) u92 92)⟩⟩,⟨⟨⟨Z88,(R (R (R Z7741 u28 28) u92 92) u99 99),Z88,Z88⟩,(R u102 Z1961 102),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z5229 u93 93)⟩,⟨(R (R Z461 u12 12) u26 26),Z2259,Z3644,Z5663⟩,⟨(R u96 (R u76 Z803 76) 96),Z2459,Z3883,(R (R (R Z6738 u28 28) u74 74) u92 92)⟩,⟨(R u1 Z1674 1),Z2726,Z4650,(R (R Z7192 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7764 u28 28) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1996 7),Z3339,(R Z5294 u117 117)⟩,⟨(R (R u76 (R Z596 u74 74) 76) u92 92),(R u76 Z2286 76),Z3729,Z5696⟩,⟨(R u20 Z980 20),Z2503,Z4114,(R (R Z6846 u28 28) u92 92)⟩,⟨(R u102 Z1755 102),(R u63 (R u56 Z2830 56) 63),(R Z4933 u117 117),(R (R Z7359 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z319 71),Z2151,Z3412,(R Z5466 u91 91)⟩,⟨Z664,(R (R Z2347 u105 105) u125 125),Z3789,(R Z5779 u117 117)⟩,⟨(R u7 Z1132 7),Z2613,(R Z4340 u91 91),(R (R Z6997 u28 28) u92 92)⟩,⟨Z1825,(R (R u56 Z2904 56) u64 64),Z4996,(R (R (R Z7588 u28 28) u31 31) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z7693 u28 28) u92 92),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R Z1867 u99 99),(R (R Z3097 u28 28) u64 64),(R Z5038 u117 117)⟩,⟨(R u71 Z362 71),(R (R Z2240 u99 99) u123 123),Z3579,(R (R Z5555 u93 93) u117 117)⟩,⟨(R u71 Z749 71),(R u63 Z2404 63),Z3866,Z5845⟩,⟨(R u96 Z1640 96),(R u56 Z2683 56),Z4582,(R Z7148 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u102 Z1968 102),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z5252⟩,⟨(R Z514 u12 12),Z2270,Z3661,(R Z5668 u117 117)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z2475 u64 64),Z3898,(R Z6744 u74 74)⟩,⟨Z1720,Z2772,Z4666,(R (R Z7252 u28 28) u92 92)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z7768 u28 28) u92 92),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u71 Z2018 71),Z3353,Z5305⟩,⟨Z609,Z2295,Z3752,Z5754⟩,⟨Z1076,(R u57 Z2512 57),Z4216,(R Z6864 u99 99)⟩,⟨Z1787,(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z4958 u91 91),(R (R Z7434 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z2183 u105 105) u122 122),Z3420,(R Z5489 u91 91)⟩,⟨(R (R Z701 u74 74) u94 94),(R u62 Z2358 62),Z3823,(R Z5798 u117 117)⟩,⟨(R u7 Z1145 7),Z2632,(R Z4396 u93 93),(R Z7045 u74 74)⟩,⟨Z1830,(R u62 (R u57 Z2970 57) 62),Z5013,(R (R Z7592 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7728,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u102 Z1898 102),(R (R (R Z3120 u92 92) u122 122) u123 123),(R Z5047 u117 117)⟩,⟨(R u71 Z367 71),Z2244,Z3596,(R Z5566 u93 93)⟩,⟨(R Z780 u12 12),Z2428,Z3875,(R Z5858 u117 117)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2695,Z4594,(R Z7160 u74 74)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7752 u28 28) u92 92) u99 99),Z141,Z141⟩,(R u102 Z1975 102),Z3317,(R Z5273 u117 117)⟩,⟨(R (R Z545 u73 73) u91 91),Z2276,Z3692,Z5678⟩,⟨(R u20 Z919 20),Z2487,(R Z4062 u91 91),(R (R Z6829 u28 28) u92 92)⟩,⟨Z1736,(R u62 (R u56 Z2783 56) 62),(R Z4713 u117 117),Z7292⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z7825 u99 99),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u56 Z2047 56),Z3373,(R (R Z5424 u91 91) u93 93)⟩,⟨(R (R Z650 u73 73) u93 93),(R Z2316 u61 61),Z3763,Z5763⟩,⟨(R Z1098 u18 18),Z2560,(R Z4240 u117 117),(R Z6898 u74 74)⟩,⟨Z1791,(R u56 Z2884 56),(R Z4967 u93 93),(R (R Z7449 u28 28) u92 92)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z2188 u74 74) u122 122),Z3427,(R Z5501 u91 91)⟩,⟨(R u7 Z707 7),(R u126 Z2377 126),Z3829,(R Z5807 u117 117)⟩,⟨(R u96 Z1222 96),(R (R Z2664 u99 99) u123 123),Z4474,(R (R (R Z7072 u28 28) u74 74) u92 92)⟩,⟨Z1836,(R u57 Z3021 57),Z5019,(R (R Z7596 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7648 u28 28) u92 92),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1858,(R u57 Z3032 57),Z5029⟩,⟨(R u7 Z339 7),Z2210,Z3469,(R Z5525 u93 93)⟩,⟨(R u71 Z733 71),(R u126 (R u102 Z2388 102) 126),Z3858,(R Z5824 u117 117)⟩,⟨(R (R (R Z1469 u25 25) u31 31) u61 61),(R u56 Z2671 56),(R Z4500 u117 117),(R (R (R (R Z7128 u28 28) u31 31) u74 74) u92 92)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u102 Z1953 102),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5220 u91 91)⟩,⟨(R u1 Z398 1),Z2253,Z3635,(R (R Z5577 u93 93) u117 117)⟩,⟨(R u96 Z798 96),(R Z2451 u127 127),Z3880,Z6701⟩,⟨(R u1 Z1663 1),(R (R Z2717 u84 84) u120 120),(R Z4636 u117 117),(R Z7168 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7761 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1990 7),Z3324,Z5287⟩,⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z2282,Z3716,(R Z5689 u117 117)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z2498,Z4088,(R (R Z6843 u28 28) u92 92)⟩,⟨(R u102 Z1749 102),Z2825,Z4929,(R (R (R Z7353 u28 28) u31 31) u92 92)⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z2089 57),Z3384,(R Z5448 u91 91)⟩,⟨Z655,(R (R Z2344 u105 105) u125 125),Z3782,Z5774⟩,⟨(R u82 Z1115 82),(R u82 Z2599 82),(R Z4332 u91 91),(R (R (R Z6992 u28 28) u31 31) u92 92)⟩,⟨Z1822,(R (R u56 Z2899 56) u64 64),Z4993,(R (R Z7578 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7689 u28 28) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1862,(R Z3092 u64 64),Z5034⟩,⟨(R u7 Z343 7),(R (R Z2237 u99 99) u105 105),Z3534,(R Z5544 u93 93)⟩,⟨(R u71 Z745 71),(R u126 (R u102 Z2394 102) 126),Z3862,(R Z5839 u117 117)⟩,⟨(R u62 Z1510 62),(R u56 Z2678 56),Z4562,(R (R (R Z7136 u28 28) u74 74) u92 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7743 u28 28) u92 92),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u102 Z1962 102),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5233 u93 93)⟩,⟨(R Z462 u12 12),(R Z2264 u12 12),Z3645,Z5664⟩,⟨(R u1 Z823 1),Z2461,Z3884,(R Z6740 u74 74)⟩,⟨(R u1 Z1675 1),Z2735,Z4654,(R Z7193 u31 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7765 u28 28) u92 92),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z2007 71),Z3341,Z5296⟩,⟨(R (R u76 Z597 76) u92 92),(R u76 Z2287 76),Z3733,(R Z5698 u117 117)⟩,⟨(R u20 Z989 20),Z2505,Z4116,(R Z6856 u99 99)⟩,⟨Z1762,(R u56 Z2832 56),Z4935,(R (R Z7360 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),Z2157,Z3413,(R Z5468 u91 91)⟩,⟨Z666,Z2348,Z3803,Z5781⟩,⟨(R u7 Z1135 7),Z2619,(R (R Z4356 u91 91) u117 117),(R (R Z6998 u28 28) u92 92)⟩,⟨Z1827,(R u57 Z2945 57),(R Z4998 u117 117),(R (R Z7589 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7694 u28 28) u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1871,Z3114,Z5040⟩,⟨(R u71 Z363 71),(R (R (R Z2241 u99 99) u105 105) u123 123),Z3589,(R Z5560 u93 93)⟩,⟨(R u71 Z751 71),(R u63 Z2407 63),Z3868,(R Z5848 u117 117)⟩,⟨(R u96 Z1641 96),(R u56 (R u20 Z2684 20) 56),Z4584,(R Z7149 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u102 Z1971 102),(R u126 Z3302 126),(R Z5254 u117 117)⟩,⟨(R Z515 u12 12),Z2271,Z3663,Z5670⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z2477 u64 64),Z3927,(R Z6746 u74 74)⟩,⟨Z1726,(R u62 (R u56 Z2774 56) 62),Z4668,(R (R Z7253 u28 28) u92 92)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z7798 u99 99),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u71 Z2019 71),Z3355,(R Z5308 u117 117)⟩,⟨Z621,Z2299,Z3759,(R Z5757 u117 117)⟩,⟨Z1078,(R u57 Z2518 57),Z4220,(R Z6867 u99 99)⟩,⟨Z1788,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z4959 u91 91),(R (R Z7445 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z2185 u74 74) u105 105) u122 122),Z3422,(R (R Z5490 u91 91) u117 117)⟩,⟨(R Z702 u94 94),(R u62 Z2360 62),Z3826,Z5800⟩,⟨(R u7 Z1148 7),Z2635,(R Z4404 u93 93),(R Z7050 u74 74)⟩,⟨Z1831,(R u62 (R u57 Z2971 57) 62),Z5014,(R (R Z7593 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7729,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u102 Z1899 102),(R (R (R Z3121 u92 92) u122 122) u123 123),Z5049⟩,⟨(R u71 Z369 71),Z2245,Z3613,(R Z5567 u93 93)⟩,⟨(R (R Z783 u12 12) u32 32),Z2438,Z3876,(R Z5864 u117 117)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2700,Z4596,(R Z7163 u74 74)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z7753 u28 28) u92 92) u99 99),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u102 Z1976 102),Z3319,Z5275⟩,⟨(R u76 Z577 76),(R u76 Z2277 76),Z3696,Z5681⟩,⟨(R u20 Z922 20),Z2489,(R Z4064 u91 91),(R (R (R Z6839 u28 28) u31 31) u92 92)⟩,⟨(R u102 Z1739 102),(R u62 (R u56 Z2787 56) 62),(R Z4715 u117 117),(R (R Z7297 u28 28) u92 92)⟩⟩,⟨⟨⟨Z294,(R Z7832 u99 99),Z294,Z294⟩,(R Z2052 u38 38),Z3375,(R (R Z5429 u91 91) u93 93)⟩,⟨(R (R Z651 u73 73) u93 93),(R Z2318 u61 61),Z3775,Z5766⟩,⟨(R u82 Z1103 82),Z2566,Z4248,(R (R Z6922 u28 28) u92 92)⟩,⟨Z1818,(R u56 Z2885 56),(R Z4971 u93 93),(R (R Z7450 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z335 7),Z2189,Z3430,(R (R Z5504 u91 91) u117 117)⟩,⟨(R u7 Z710 7),(R u126 Z2380 126),Z3830,(R Z5812 u117 117)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z2665 u99 99) u113 113) u123 123),Z4478,(R Z7079 u74 74)⟩,⟨Z1837,(R u57 Z3022 57),Z5022,(R (R Z7633 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7650 u28 28) u92 92),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1859,(R u57 Z3033 57),Z5030⟩,⟨(R u7 Z340 7),Z2212,Z3470,(R Z5526 u93 93)⟩,⟨(R u71 Z736 71),(R u126 Z2390 126),Z3859,Z5826⟩,⟨(R (R (R Z1470 u25 25) u31 31) u61 61),(R u56 (R u20 Z2673 20) 56),Z4506,(R (R (R (R Z7130 u28 28) u74 74) u92 92) u99 99)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z7739 u28 28) u31 31) u92 92),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u102 Z1954 102),(R u126 Z3201 126),(R Z5227 u93 93)⟩,⟨Z447,Z2254,Z3641,(R Z5579 u93 93)⟩,⟨(R u96 Z800 96),(R Z2452 u127 127),Z3881,Z6705⟩,⟨(R u1 Z1666 1),(R (R Z2718 u84 84) u120 120),Z4642,(R Z7170 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7762 u28 28) u92 92),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u7 Z1992 7),Z3333,(R Z5288 u117 117)⟩,⟨(R u76 (R Z594 u74 74) 76),(R u76 Z2283 76),Z3719,Z5691⟩,⟨(R u20 Z976 20),Z2500,Z4092,(R (R Z6844 u28 28) u92 92)⟩,⟨(R u102 Z1750 102),(R u56 Z2826 56),Z4930,(R (R Z7357 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z317 7),(R u57 Z2095 57),Z3385,(R (R Z5450 u91 91) u117 117)⟩,⟨Z657,(R Z2345 u125 125),Z3783,(R Z5775 u117 117)⟩,⟨Z1118,(R u82 Z2602 82),(R Z4334 u91 91),(R (R (R Z6994 u28 28) u92 92) u99 99)⟩,⟨Z1823,(R (R u56 Z2900 56) u64 64),Z4994,Z7582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1863,(R (R Z3093 u28 28) u64 64),Z5036⟩,⟨(R u7 Z344 7),(R (R Z2238 u105 105) u123 123),Z3572,(R (R Z5547 u93 93) u117 117)⟩,⟨(R u71 Z746 71),Z2401,Z3863,Z5841⟩,⟨(R u62 Z1520 62),(R u56 (R u20 Z2679 20) 56),Z4568,(R (R Z7145 u74 74) u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7744 u28 28) u92 92),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u102 Z1963 102),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z5248⟩,⟨(R (R Z464 u12 12) u26 26),(R Z2266 u12 12),Z3647,Z5665⟩,⟨(R u90 (R u82 Z907 82) 90),Z2463,Z3885,(R (R Z6741 u74 74) u99 99)⟩,⟨(R (R (R Z1706 u99 99) u105 105) u113 113),(R Z2740 u61 61),(R Z4658 u117 117),(R (R Z7217 u28 28) u92 92)⟩⟩,⟨⟨⟨Z247,(R (R Z7766 u28 28) u92 92),Z247,Z247⟩,(R u71 Z2012 71),Z3351,(R Z5299 u117 117)⟩,⟨(R (R u76 (R Z598 u74 74) 76) u92 92),(R u76 Z2288 76),Z3735,(R Z5703 u117 117)⟩,⟨Z1032,Z2506,(R Z4196 u91 91),Z6858⟩,⟨Z1773,Z2838,(R Z4954 u91 91),(R (R Z7361 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z322 71),Z2159,Z3415,(R Z5471 u91 91)⟩,⟨Z680,(R u62 Z2351 62),Z3805,(R Z5784 u117 117)⟩,⟨(R u7 Z1139 7),Z2620,(R Z4384 u93 93),(R (R Z6999 u28 28) u92 92)⟩,⟨Z1828,(R (R u57 (R Z2948 u25 25) 57) u61 61),Z5000,(R (R (R Z7590 u28 28) u92 92) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7695 u28 28) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1893 u38 38),(R (R Z3118 u122 122) u123 123),(R Z5043 u117 117)⟩,⟨(R u71 Z365 71),Z2242,Z3591,(R Z5561 u93 93)⟩,⟨Z758,(R u63 Z2413 63),Z3873,(R Z5853 u117 117)⟩,⟨(R u96 Z1642 96),(R u56 (R u20 Z2685 20) 56),Z4590,(R (R Z7153 u74 74) u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u102 Z1972 102),(R u126 (R u96 Z3303 96) 126),Z5256⟩,⟨Z519,(R u76 Z2272 76),Z3689,Z5673⟩,⟨Z917,(R Z2480 u64 64),Z3939,(R (R Z6754 u28 28) u92 92)⟩,⟨(R Z1734 u38 38),(R u62 Z2777 62),Z4688,(R (R Z7254 u28 28) u92 92)⟩⟩,⟨⟨⟨Z287,(R Z7801 u99 99),Z287,Z287⟩,(R u71 Z2023 71),Z3359,(R (R Z5419 u91 91) u93 93)⟩,⟨(R (R Z646 u73 73) u93 93),Z2308,Z3760,Z5759⟩,⟨Z1079,(R u57 Z2521 57),Z4224,Z6876⟩,⟨Z1789,(R u56 Z2879 56),(R (R Z4962 u91 91) u117 117),(R (R (R Z7446 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z2186 u74 74) u105 105) u122 122),Z3424,(R Z5492 u91 91)⟩,⟨(R (R Z703 u74 74) u94 94),(R u62 Z2364 62),Z3827,Z5802⟩,⟨Z1182,(R (R (R Z2660 u99 99) u113 113) u123 123),(R (R Z4408 u93 93) u117 117),(R (R (R Z7058 u28 28) u74 74) u92 92)⟩,⟨Z1833,(R u63 (R u57 Z3019 57) 63),Z5015,(R (R Z7594 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z7734 u28 28) u31 31) u92 92) u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u102 Z1902 102),(R (R Z3123 u92 92) u122 122),(R Z5052 u117 117)⟩,⟨(R u71 Z370 71),Z2247,Z3620,(R (R Z5568 u93 93) u117 117)⟩,⟨(R u96 (R u76 Z790 76) 96),(R Z2448 u127 127),Z3877,Z6245⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2706,Z4614,(R Z7164 u74 74)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7757 u28 28) u92 92),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u7 Z1981 7),Z3321,Z5277⟩,⟨(R u76 Z579 76),(R u76 Z2278 76),Z3708,(R Z5683 u117 117)⟩,⟨(R u20 Z926 20),Z2491,(R Z4068 u93 93),(R (R Z6840 u28 28) u92 92)⟩,⟨(R u102 Z1743 102),(R u62 Z2790 62),(R Z4716 u117 117),(R Z7298 u31 31)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7844,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u102 Z2067 102),Z3376,(R Z5444 u91 91)⟩,⟨Z652,(R Z2320 u61 61),Z3776,Z5768⟩,⟨Z1105,Z2581,(R (R Z4316 u91 91) u93 93),(R (R Z6936 u28 28) u92 92)⟩,⟨Z1819,(R u56 Z2888 56),(R Z4973 u93 93),(R (R Z7451 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z336 7),Z2194,Z3441,(R Z5522 u93 93)⟩,⟨(R u7 Z714 7),(R u126 (R u102 Z2382 102) 126),Z3833,Z5818⟩,⟨Z1361,Z2666,Z4486,(R (R (R Z7097 u28 28) u74 74) u92 92)⟩,⟨Z1838,(R u63 (R u57 Z3029 57) 63),Z5023,(R (R (R Z7645 u28 28) u92 92) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7659 u31 31),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1860,(R u57 Z3034 57),Z5031⟩,⟨(R u7 Z341 7),Z2222,Z3471,(R (R Z5528 u93 93) u117 117)⟩,⟨(R u71 Z740 71),(R u126 (R u102 Z2391 102) 126),Z3860,(R Z5828 u117 117)⟩,⟨(R (R Z1472 u25 25) u61 61),(R u20 Z2675 20),Z4554,(R (R (R Z7132 u28 28) u74 74) u92 92)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u102 Z1957 102),(R u126 Z3202 126),(R Z5228 u93 93)⟩,⟨Z458,Z2256,Z3642,(R (R Z5582 u93 93) u117 117)⟩,⟨(R u96 (R u76 Z801 76) 96),Z2454,Z3882,(R (R Z6721 u28 28) u92 92)⟩,⟨(R u1 Z1672 1),Z2725,Z4644,(R Z7179 u31 31)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7763 u28 28) u92 92),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u7 Z1995 7),Z3335,Z5290⟩,⟨(R (R u76 (R Z595 u74 74) 76) u92 92),(R u76 Z2284 76),Z3725,(R Z5694 u117 117)⟩,⟨(R u20 Z977 20),Z2502,(R Z4108 u117 117),(R (R Z6845 u28 28) u92 92)⟩,⟨Z1752,(R u63 (R u56 Z2827 56) 63),Z4931,(R (R Z7358 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z318 71),(R u57 Z2099 57),Z3386,(R Z5452 u91 91)⟩,⟨Z663,(R (R Z2346 u105 105) u125 125),Z3787,Z5777⟩,⟨(R u82 Z1121 82),(R (R Z2607 u113 113) u122 122),(R Z4336 u91 91),(R (R Z6996 u28 28) u92 92)⟩,⟨Z1824,(R (R u56 Z2903 56) u64 64),Z4995,Z7587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7692 u28 28) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1864,(R (R Z3094 u28 28) u64 64),Z5037⟩,⟨(R u71 Z361 71),(R (R (R Z2239 u99 99) u105 105) u123 123),Z3575,(R Z5549 u93 93)⟩,⟨(R u71 Z748 71),Z2402,Z3864,(R Z5843 u117 117)⟩,⟨(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),Z2680,(R Z4576 u117 117),(R Z7147 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7746 u28 28) u92 92),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u102 Z1966 102),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z5251⟩,⟨Z493,Z2269,Z3651,Z5666⟩,⟨(R u90 (R u82 Z908 82) 90),Z2472,Z3886,(R Z6743 u74 74)⟩,⟨Z1712,(R Z2741 u61 61),(R Z4660 u117 117),(R (R (R Z7250 u28 28) u92 92) u99 99)⟩⟩,⟨⟨⟨Z268,(R (R Z7767 u28 28) u92 92),Z268,Z268⟩,(R u71 Z2013 71),Z3352,(R Z5303 u117 117)⟩,⟨Z599,Z2289,Z3739,Z5753⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R u57 Z2509 57),(R Z4200 u93 93),Z6861⟩,⟨Z1779,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z4956 u91 91),(R (R Z7413 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z324 71),Z2173,Z3417,(R Z5486 u91 91)⟩,⟨(R (R Z699 u74 74) u94 94),(R u62 Z2354 62),Z3806,Z5796⟩,⟨(R u7 Z1141 7),Z2623,(R Z4392 u93 93),(R (R Z7000 u28 28) u92 92)⟩,⟨Z1829,(R u62 (R u57 Z2966 57) 62),Z5012,(R (R Z7591 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7723,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1894 u38 38),(R (R (R Z3119 u92 92) u122 122) u123 123),Z5045⟩,⟨(R u71 Z366 71),Z2243,Z3595,(R Z5564 u93 93)⟩,⟨(R (R Z779 u12 12) u32 32),Z2423,Z3874,Z5855⟩,⟨(R u96 Z1652 96),Z2694,Z4592,(R (R Z7154 u74 74) u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u102 Z1974 102),(R u126 (R u96 Z3306 96) 126),Z5270⟩,⟨(R u76 Z526 76),(R u76 Z2275 76),Z3691,(R Z5676 u117 117)⟩,⟨(R u20 Z918 20),Z2485,Z4056,(R (R Z6808 u28 28) u92 92)⟩,⟨(R Z1735 u38 38),(R u62 Z2781 62),(R Z4696 u117 117),(R (R Z7255 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z7810,(R u102 Z291 102),(R u102 Z291 102)⟩,Z2030,Z3372,(R (R Z5423 u91 91) u93 93)⟩,⟨(R Z649 u93 93),Z2310,Z3762,Z5761⟩,⟨Z1084,(R u57 Z2522 57),Z4228,(R (R (R Z6891 u28 28) u74 74) u92 92)⟩,⟨Z1790,(R u56 Z2881 56),(R Z4964 u91 91),(R (R Z7448 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z2187 u74 74) u105 105) u122 122),Z3425,(R Z5497 u91 91)⟩,⟨(R (R Z704 u74 74) u94 94),(R u62 Z2367 62),Z3828,Z5805⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z2663 u99 99) u113 113) u123 123),(R Z4416 u93 93),(R Z7065 u74 74)⟩,⟨Z1834,(R u57 Z3020 57),(R Z5017 u117 117),(R (R Z7595 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z7736 u28 28) u31 31) u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u102 Z1951 102),(R u62 Z3192 62),(R Z5210 u91 91)⟩,⟨(R u1 Z389 1),Z2248,Z3632,(R Z5570 u93 93)⟩,⟨(R u96 (R u76 Z796 76) 96),Z2449,Z3878,(R (R Z6537 u28 28) u92 92)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R Z2714 u84 84) u120 120),Z4624,(R Z7165 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7759 u28 28) u92 92),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1984 7),Z3322,Z5280⟩,⟨(R u76 Z581 76),Z2279,Z3710,Z5685⟩,⟨Z932,Z2495,Z4074,(R (R (R Z6841 u28 28) u92 92) u99 99)⟩,⟨(R u102 Z1744 102),(R u126 (R u102 Z2815 102) 126),Z4925,(R (R Z7322 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7845,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z2081 u120 120),Z3380,(R Z5446 u91 91)⟩,⟨Z653,Z2336,Z3778,(R Z5770 u117 117)⟩,⟨(R u82 Z1108 82),(R Z2582 u18 18),(R Z4322 u91 91),(R (R Z6961 u28 28) u92 92)⟩,⟨Z1820,(R u56 Z2890 56),(R Z4977 u93 93),Z7567⟩⟩,⟨⟨(R u7 Z337 7),Z2198,Z3445,(R Z5523 u93 93)⟩,⟨(R u7 Z716 7),(R u126 Z2384 126),Z3835,(R Z5819 u117 117)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u31 31),(R u56 Z2667 56),Z4490,(R (R Z7100 u74 74) u99 99)⟩,⟨Z1855,(R u63 (R u57 Z3030 57) 63),(R Z5025 u117 117),(R (R Z7646 u28 28) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14059 ok14059)
