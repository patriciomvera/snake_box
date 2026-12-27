import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38079 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 8633913994989921583156) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744801) (lf 125359358771296) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 134704670769240) (lf 15504023779) (lf 15504023779))) (node (node (lf 95118293049477) (lf 12885426187) (lf 95118293049477) (lf 95118293049477)) (node (lf 11812520100) (lf 8486421108292781178934) (lf 11812520100) (lf 11812520100)) (node (lf 50032947060803) (lf 1130494775330652172) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962059) (lf 891789699013197836) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182981046450943836164) (lf 8855247889082935050268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679505) (lf 1130507970409906202) (lf 1679505) (lf 1679505)) (node (lf 2056439) (lf 999906881764573252) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952629915) (lf 7527091331768779194412) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416639157) (lf 1117009263874195540) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 137999850209318) (lf 50033349713947) (lf 50033349713947)) (lf 3260675))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8634031088580233429044) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9150666050922397696102) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442468) (lf 12348882952) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 647199) (lf 123151745466379) (lf 647199) (lf 647199)) (node (lf 128655344124066) (lf 1080963973643943990) (lf 128655344124066) (lf 128655344124066)) (node (lf 1053955576194228418) (lf 1130534357749841932) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1957999) (lf 101165136936982) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 9150449837458353291292) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1103478676466827296) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 891817186803892286) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 105564659515436) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 8855473099850629562452) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 1130534360165761072) (lf 14832853205) (lf 14832853205)) (lf 3260687))) (node (node (node (lf 4630814725) (lf 819754097288069172) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 8412724202890844700724) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295802051) (lf 134701180551176) (lf 14295802051) (lf 14295802051)) (node (lf 65428391780391) (lf 8191020978444014092300) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 2214731789) (lf 15033171975) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 14832738501) (lf 134700107366420) (lf 14832738501) (lf 14832738501)) (node (lf 131407411994799) (lf 909828290536620064) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416458903) (lf 1053928081825906716) (lf 12416458903) (lf 12416458903)) (node (lf 1098979476296319124) (lf 1026932871938097228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 1130494776941264932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303956299993)) (node (node (lf 6375596059) (lf 11543429164) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244511) (lf 1035951066443415638) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913148743045081579550) (lf 1130511271360757822) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178785))) (node (node (node (lf 1188959098322862084) (lf 954863185621057590) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 9150666023434607001652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027664488512300269574) (lf 134705073340424) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500755045) (lf 7305658327697637818380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 15704580202) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 1080966172667199546) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827023) (lf 1130514567211335702) (lf 1827023) (lf 1827023)) (node (lf 16175194289) (lf 101166210678822) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738707987) (lf 125354795368476) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 8634103159368411021388) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054346977364) (lf 1130534359360454692) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2007277)) (node (node (lf 35736342749213) (lf 128654404042796) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144299327646) (lf 15704342614) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321433) (lf 1103492972668338246) (lf 15101321433) (lf 15101321433)) (lf 3244351)))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 105565196386356) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231119024) (lf 9150666047623862812768) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 1103512765488545886) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907479523460) (lf 1008922873824018516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550791341) (lf 112162400469046) (lf 12550791341) (lf 12550791341)) (node (lf 99740291179273090748661770) (lf 1103486371706159116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498250) (lf 8781650055176219508748) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14295408787) (lf 8043600157037493141532) (lf 14295408787) (lf 14295408787)) (node (lf 16174686353) (lf 8855392024062220468288) (lf 16174686353) (lf 16174686353)) (node (lf 1974497) (lf 1130512368456482842) (lf 1974497) (lf 1974497)) (node (lf 2056419) (lf 108864000032838) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236565) (lf 8264961094718503436332) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526455) (lf 9150566961834990714964) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350219) (lf 1103486374122078256) (lf 122610379350219) (lf 122610379350219)) (lf 3227913))) (node (node (node (lf 1597603) (lf 136348502523915) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 981883680853770292) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 136355146301546) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 5534689831825006821388) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1302673) (lf 136347495612423) (lf 1302673) (lf 1302673)) (node (lf 3221594124) (lf 8412724203990356328502) (lf 3221594124) (lf 3221594124)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 891795196571336726) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10256632915856606773254) (lf 8855355975473992138780) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 9150639008433912496192) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1103486373048336416) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 972886378143219782) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 9150503889449974857772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576115739) (lf 9150639019429028773972) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 134703463465030) (lf 15101305037) (lf 15101305037)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 954862086109429812) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 9150593965840568942644) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 134701985955848) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 6125012663782550487052) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288604689) (lf 1053967666190827620) (lf 3288604689) (lf 3288604689)) (node (lf 1450159) (lf 131953610063926) (lf 1450159) (lf 1450159)) (node (lf 15906480269) (lf 1130491477466808342) (lf 15906480269) (lf 15906480269)) (node (lf 1080995317913600174) (lf 828753601907441700) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14563942549) (lf 8634058096983858167836) (lf 14563942549) (lf 14563942549)) (node (lf 1499191) (lf 1117004865827684428) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 138001058660388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445854497302812229816)) (node (node (lf 10805829787) (lf 8634085127377715462188) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 15033172054) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 1103500668712976446) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195173))) (node (node (node (lf 145136608681990) (lf 1080963975187660854) (lf 145136608681990) (lf 145136608681990)) (node (lf 15503515811) (lf 837769592020877366) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 138004682096648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311524) (lf 8781397853597086302220) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013723795) (lf 16643981319) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 119859250413626) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 134700241584150) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 8781505954281794551846) (lf 974947) (lf 974947))) (node (node (lf 87421711769747) (lf 9150638988642703196188) (lf 87421711769747) (lf 87421711769747)) (node (lf 100617327796375) (lf 8855473095452583051340) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 138001058676774) (lf 15101272277) (lf 15101272277)) (lf 17249018097)) (node (node (lf 53330676293649) (lf 7527091336166825705524) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581121) (lf 8412724223781565628506) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 1130525565549002822) (lf 141302345490593) (lf 141302345490593)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8855355988668131672116) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 9150621013826612281444) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 666609712007053320) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828892453707908) (lf 1080980467862077524) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15772115117) (lf 8486457137089800208438) (lf 15772115117) (lf 15772115117)) (node (lf 120410282221763) (lf 1130512367516958732) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 1071957876316946452) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312389) (lf 8855256896282189807644) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 1026926274868330560) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069697327248) (lf 1103503964831989786) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1859763) (lf 999917876880851032) (lf 1859763) (lf 1859763))) (node (node (lf 17594132414484) (lf 9150404810258172526636) (lf 17594132414484) (lf 17594132414484)) (node (lf 16711622839) (lf 8855446078252865290324) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1130512369932877872) (lf 122610245001371) (lf 122610245001371)) (lf 3178765))) (node (node (node (lf 1409359877) (lf 1116978477548142603) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1080962874132316212) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 134700106678280) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 6124985642184786214924) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433735) (lf 704523) (lf 1433735) (lf 1433735)) (node (lf 11879686285) (lf 9150593966940080570422) (lf 11879686285) (lf 11879686285)) (node (lf 5167939596) (lf 134702523645972) (lf 5167939596) (lf 5167939596)) (node (lf 13503521126143666798638) (lf 7231844337501482516506) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10671546515) (lf 8265096193911231774748) (lf 10671546515) (lf 10671546515)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1130512368859136032) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8781650096957661364312) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489035404) (lf 8634031084182186917932) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3959832602) (lf 136353669906516) (lf 3959832602) (lf 3959832602)) (node (lf 14832738461) (lf 134704671424600) (lf 14832738461) (lf 14832738461)) (lf 3227927))) (node (node (node (lf 1105927) (lf 1053941277911760948) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 8855464075059188760628) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 134702925594632) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 7305604284502109274124) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (node (lf 1433767) (lf 9150449853951027707962) (lf 1433767) (lf 1433767)) (node (lf 5302214727) (lf 1103478675795738646) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 8781505953182282924068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118757994446996) (lf 8634085118581622439964) (lf 118757994446996) (lf 118757994446996)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1103490771363348516) (lf 47834326425623) (lf 47834326425623)) (lf 2056411)) (node (node (lf 10671579287) (lf 8634103141776224976940) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 1117018059967332438) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610177917086) (lf 138001460822078) (lf 122610177917086) (lf 122610177917086)) (lf 3309863))) (node (node (node (lf 1155085) (lf 864793387331960843) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 864791189785149494) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 1130485979237498892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 999900281742016524) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7748434236364146507923) (lf 7822194192156302082076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 9150611983537613340730) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695949) (lf 1130491477735243802) (lf 1695949) (lf 1695949)) (node (lf 811059) (lf 8781650069469870669862) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 128656551526476) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 1103490771497566246) (lf 16711885013) (lf 16711885013)) (lf 17248952513)) (node (node (lf 10625756967207516225552) (lf 8264961099116549947444) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362584096) (lf 126458467762266) (lf 4362584096) (lf 4362584096)) (node (lf 17248821409) (lf 1103500669518282826) (lf 17248821409) (lf 17248821409)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8043735278220454035508) (lf 1351843) (lf 1351843)) (node (lf 13356277955) (lf 9150666049822886068324) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264549) (lf 104465953177608) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 253963) (lf 14228185172) (lf 253963) (lf 253963)) (node (lf 102266259734690) (lf 116560447045686) (lf 102266259734690) (lf 102266259734690)) (node (lf 129206509461699) (lf 1103503963892465676) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295408773) (lf 8412553052910864777244) (lf 14295408773) (lf 14295408773)) (node (lf 3691405331) (lf 9150566950839874437184) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 1103472079396962336) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 130854232637544) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397525) (lf 102266124582956) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515701) (lf 8634103163766457532500) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029609626) (lf 1103503966308384816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 8412697181293080428596) (lf 11611185315) (lf 11611185315)) (node (lf 11953940561512599404548) (lf 134700509380616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029942616135) (lf 7231790286609372577804) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 9150611981338590085174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758980237) (lf 1103489670777962516) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090831) (lf 999900282681540634) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 819742003734659206) (lf 116558702215196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557064724) (lf 8855392030659290234956) (lf 3557064724) (lf 3557064724)) (node (lf 48384216432660) (lf 1103503965234642976) (lf 48384216432660) (lf 48384216432660)) (lf 66528373178456)) (node (node (lf 4228128799) (lf 1026915279752052780) (lf 4228128799) (lf 4228128799)) (node (lf 1126004372998078618) (lf 1053962166686400598) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001999) (lf 16443179112) (lf 53332690001999) (lf 53332690001999)) (lf 3162395))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 9150620987438333214772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 138001997414408) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108012517094375590) (lf 7231844329804901122060) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 15435874315) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 8855392020763685584954) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1130507970141470742) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 891813892429758502) (lf 16175194349) (lf 16175194349))) (node (node (lf 118759605141652) (lf 8486529180390187106332) (lf 118759605141652) (lf 118759605141652)) (node (lf 531458844581576742) (lf 8855446073854818779212) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332287348821) (lf 1103503965503078436) (lf 53332287348821) (lf 53332287348821)) (lf 2056413)) (node (node (lf 14966579351) (lf 9150620983040286703660) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 1117019159478976598) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332622901280) (lf 1103503967650562116) (lf 53332622901280) (lf 53332622901280)) (lf 3244337))) (node (node (node (lf 81000834017446539126980612) (lf 1008911878707740736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 918834385313693750) (lf 12416589991) (lf 12416589991)) (node (lf 1777861) (lf 1130491476795719692) (lf 1777861) (lf 1777861)) (node (lf 7181451338) (lf 8191210129628363997196) (lf 7181451338) (lf 7181451338))) (node (node (lf 29139004465157) (lf 94568469331996) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460909) (lf 9150666026733141884986) (lf 12953460909) (lf 12953460909)) (node (lf 1974479) (lf 1130500273828397082) (lf 1974479) (lf 1974479)) (node (lf 2056437) (lf 891817192172601406) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 8633886968994110799916) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 1008922871206690900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040025) (lf 1130522264866586662) (lf 2040025) (lf 2040025)) (lf 3187075)) (node (node (lf 12953329823) (lf 9150404814656219037748) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 8486529217773582450784) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 138002266128458) (lf 7181475939) (lf 7181475939)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 9150422829054728552500) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 8855473106447699329120) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 1103512765085892696) (lf 15772459235) (lf 15772459235))) (node (node (lf 112710479093893) (lf 1053954470104891403) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349391012) (lf 8633995060882726027318) (lf 12349391012) (lf 12349391012)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943843) (lf 8781541968785162420236) (lf 16040943843) (lf 16040943843))) (node (node (lf 10182981059645083369476) (lf 9150395794262824747036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030833297) (lf 954868679890862144) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079629) (lf 1103489671180615706) (lf 16175079629) (lf 16175079629)) (node (lf 2023651) (lf 107764488405060) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 7822239236948668891180) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416639157) (lf 14227783764) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083914) (lf 1103512761730449446) (lf 51683154083914) (lf 51683154083914)) (lf 3318163))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8855392017465150701620) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 131956831289446) (lf 14161600707) (lf 14161600707)) (node (lf 55531914428452) (lf 972881979022753800) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647215) (lf 125353386082390) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1116992771199778870) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 1130485979774369812) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856929895) (lf 7305766419586253045782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 9150611986836148224064) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1130500274231050272) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 8781541996272953114686) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682645) (lf 918828887755554860) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 9150621005030519259220) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 134702926594110) (lf 14832853197) (lf 14832853197)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 819754091852234763) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 8486511179185817124916) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 137999715434504) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 666609717644263436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 8855491097756464660534) (lf 4228243495) (lf 4228243495)) (node (lf 15906480325) (lf 137998642249748) (lf 15906480325) (lf 15906480325)) (node (lf 1080995317913796814) (lf 999900283084193824) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14563942551) (lf 1080949679992782876) (lf 14563942551) (lf 14563942551)) (node (lf 9002839869819446395028) (lf 1035940071327055948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1103478676735262756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303956054201)) (node (node (lf 4228112407) (lf 8265123224305089069100) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 1053965465221333078) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 1103490773108179006) (lf 123710025195727) (lf 123710025195727)) (lf 3211553))) (node (node (node (lf 1188959098322862084) (lf 100064618528822) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 131953475846196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106338197510) (lf 138003608223752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 7453232280287582666764) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 15704342539) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 1116994970223034426) (lf 62126769446957) (lf 62126769446957)) (node (lf 1958095) (lf 1103500666028621846) (lf 1958095) (lf 1958095)) (node (lf 16175177905) (lf 1071957877524906022) (lf 16175177905) (lf 16175177905))) (node (node (lf 85231410240267290920763402) (lf 8634112140179386712092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091735) (lf 8855464088253328293964) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248486510676) (lf 1103478676869480486) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2007261)) (node (node (lf 53330676293663) (lf 9150666019036560490540) (lf 53330676293663) (lf 53330676293663)) (node (lf 864796144299262110) (lf 1117024657037197398) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179297) (lf 1130514570432561222) (lf 123710025179297) (lf 123710025179297)) (lf 3277119)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 7822338320538517733428) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620231119008) (lf 131956428636256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007363) (lf 1130534363252768862) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379332) (lf 1026937272333533268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15772016813) (lf 954863182332723254) (lf 15772016813) (lf 15772016813)) (node (lf 99740291233317385788735498) (lf 1130507969470382092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 1071933684510949388) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516339626131) (lf 8412535038512355262492) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 9150539929242110165056) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843345) (lf 1130514567479771162) (lf 1843345) (lf 1843345)) (node (lf 2056403) (lf 1071965575314260038) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 8412535047308448284716) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 119860995244116) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 1130507971886301232) (lf 121510733439179) (lf 121510733439179)) (lf 3260681))) (node (node (node (lf 873787397950718084) (lf 819740903148535836) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 1008905279020646452) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 5682263784414951669772) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1433745) (lf 136348502523990) (lf 1433745) (lf 1433745)) (node (lf 3020193804) (lf 8486511180285328752694) (lf 3020193804) (lf 3020193804)) (node (lf 5167988804) (lf 1103473178103300116) (lf 5167988804) (lf 5167988804)) (node (lf 61030076833839) (lf 8781541974282720559126) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10256777031044682629126) (lf 9150503880653881835548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 128655746220096) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1130507970812559392) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 8781623065464292442182) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084564) (lf 112161729380396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4161232946) (lf 128657088397396) (lf 4161232946) (lf 4161232946)) (node (lf 15101304989) (lf 138001998348358) (lf 15101304989) (lf 15101304989)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 98965106901044) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 123157382692916) (lf 12148056197) (lf 12148056197)) (node (lf 14295867589) (lf 138000520839176) (lf 14295867589) (lf 14295867589)) (node (lf 135805726941383) (lf 6493947545257412608012) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 1080989263955099748) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 1130493676490096662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317645164718) (lf 855785095276511268) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14564139157) (lf 9150566931048665137180) (lf 14564139157) (lf 14564139157)) (node (lf 34638307680295) (lf 13690912844) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 1103486373316771876) (lf 52232775721031) (lf 52232775721031)) (lf 1121531563521802424)) (node (node (lf 10805829783) (lf 9150593961442522431532) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 1035953265466703958) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123160269373598) (lf 1103503967247908926) (lf 123160269373598) (lf 123160269373598)) (lf 3162407))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 8855274924974350483510) (lf 12282355879) (lf 12282355879)) (node (lf 13893165251) (lf 1103463281961631756) (lf 13893165251) (lf 13893165251)) (node (lf 1621361844068098150) (lf 855785093665898508) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 8634085135074296856634) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972615) (lf 137998776467478) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 7969885243834116915238) (lf 974931) (lf 974931))) (node (node (lf 102815008792731) (lf 128653330300956) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 9150621000632472748108) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1103486373450989606) (lf 15101272277) (lf 15101272277)) (lf 17249018081)) (node (node (lf 10625612834976808796176) (lf 7822239241346715402292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 123159932829786) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304993) (lf 134703462809670) (lf 15101304993) (lf 15101304993)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 9150503893848021368884) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 101165136265224) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 12550791331) (lf 8634031089679745056822) (lf 12550791331) (lf 12550791331)) (node (lf 129206375243971) (lf 1103492968776024076) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177957) (lf 8191210134026410508308) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147990677) (lf 9150404801462079504412) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 1080969471202082880) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 118759604682840) (lf 1728691) (lf 1728691))) (node (node (lf 17594132414476) (lf 100067101294636) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526453) (lf 9150593983432754987092) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1103492971191943216) (lf 120410684874907) (lf 120410684874907)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 1116991671688151092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021381) (lf 137998641561608) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 1117012562409111563) (lf 1695879) (lf 1695879)) (node (lf 11611185293) (lf 123157516910646) (lf 11611185293) (lf 11611185293)) (node (lf 13758980293) (lf 138001058529300) (lf 13758980293) (lf 13758980293)) (node (lf 13503521126143398363182) (lf 828753601236353050) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282159251) (lf 8412670146501176623132) (lf 12282159251) (lf 12282159251)) (node (lf 3557179428) (lf 954875276960628812) (lf 3557179428) (lf 3557179428)) (node (lf 48384216547396) (lf 1103492970118201376) (lf 48384216547396) (lf 48384216547396)) (node (lf 136356019617974) (lf 1071978764487688286) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1302559) (lf 8855392013067104190508) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 1008926169741606998) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265136760400524181660) (lf 138003206307928) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277079))) (node (node (node (lf 73735) (lf 1080962875676033076) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 9150611980239078457396) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 138001460477960) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846534) (lf 7453178237092054122508) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1319057) (lf 15301640203) (lf 1319057) (lf 1319057)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 7584202856) (lf 828759099599880230) (lf 7584202856) (lf 7584202856))) (node (node (lf 972878685320429716) (lf 8855446047466539712540) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 65425170161703) (lf 8412724216084984234060) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 1103492970386636836) (lf 52232641372183) (lf 52232641372183)) (lf 2056379)) (node (node (lf 12819095707) (lf 8855464070661142249516) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 15301640278) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3326247))) (node (node (node (lf 42334217805837) (lf 1053944574500093963) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 9150449851752004452406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630405) (lf 1103466580496564236) (lf 1630405) (lf 1630405)) (node (lf 60480320979018) (lf 101164465848332) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1220629) (lf 8633850931400998748188) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 125356808634426) (lf 12953460911) (lf 12953460911)) (node (lf 15101190349) (lf 1130493676758532122) (lf 15101190349) (lf 15101190349)) (node (lf 679987) (lf 909828291610361904) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 6715425585324827770924) (lf 120409073885339) (lf 120409073885339)) (node (lf 7010591510958326464662) (lf 9150666036628746534988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 1130512369261789222) (lf 16711950553) (lf 16711950553)) (lf 17248821441)) (node (node (lf 10805829789) (lf 8412535051706494795828) (lf 10805829789) (lf 10805829789)) (node (lf 35738289045536) (lf 128657491050586) (lf 35738289045536) (lf 35738289045536)) (node (lf 9445746397716005191840) (lf 1103503968053215306) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 8265096207105371308084) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 108863999754248) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385035) (lf 14227767307) (lf 385035) (lf 385035)) (node (lf 128654538801314) (lf 1026920777310191670) (lf 128654538801314) (lf 128654538801314)) (node (lf 129207314800843) (lf 1130525561656688652) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 891813891356016662) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295670933) (lf 8855274910680699322396) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 119859653066816) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 1130493677161185312) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 8781532989073698357310) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397517) (lf 864785692227010604) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 8855464092651374805076) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 1130525564072607792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 1053936877918584843) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 8634058110177997701172) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910645915652) (lf 137999044263944) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 927837191354318982) (lf 1053965467167572064) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1103490770289606676) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 7969849208440028119066) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805764245) (lf 1008892084881113116) (lf 10805764245) (lf 10805764245)) (node (lf 99517816152213) (lf 9150539935839179931724) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1130525562998865952) (lf 117112149942421) (lf 117112149942421)) (lf 8121139304)) (node (node (lf 6375612447) (lf 1053936877918928940) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1117012562409111638) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 134706147819630) (lf 53332690001951) (lf 53332690001951)) (lf 3195163))) (node (node (node (lf 1237127) (lf 12080701492) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 134703730999304) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 738667311682322444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 1080992562489983082) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1103489670912180246) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 909828290939273254) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 8634103132980131954716) (lf 1269787) (lf 1269787)) (node (lf 531458844581576726) (lf 9150593979034708475980) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426882133) (lf 1130525563267301412) (lf 66526426882133) (lf 66526426882133)) (lf 2105589)) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 15435874390) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510329888) (lf 134703328591940) (lf 6510329888) (lf 6510329888)) (lf 3260721))) (node (node (node (lf 81000834017453136398098442) (lf 1026926274868150283) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589989) (lf 8043699250522946633782) (lf 12416589989) (lf 12416589989)) (node (lf 14497136836) (lf 1103472078054785036) (lf 14497136836) (lf 14497136836)) (node (lf 131407546245323) (lf 8781505939988143390732) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 16175079631) (lf 134702523695130) (lf 16175079631) (lf 16175079631)) (node (lf 2007267) (lf 909831590682116158) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 8855247897879028072492) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 1035944469373567060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1103503965637296166) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 15100813471) (lf 100067638165556) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744825) (lf 8634103170363527299168) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806339) (lf 1103512764146368586) (lf 6778806339) (lf 6778806339)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 102266661453876) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197630113) (lf 126458870415456) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789635) (lf 134705073422430) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 13690830859) (lf 112711552835717) (lf 112711552835717)) (node (lf 12349472934) (lf 8855355989767643299894) (lf 12349472934) (lf 12349472934)) (node (lf 58829979639883) (lf 1130500272888872972) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 909804097522712588) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537312403) (lf 7527091322972686172188) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 8265096213702441074752) (lf 12953460881) (lf 12953460881)) (node (lf 15101173905) (lf 1130511268944838682) (lf 15101173905) (lf 15101173905)) (node (lf 2023635) (lf 972886383511928902) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621714) (lf 819749695953223724) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614297269) (lf 8265123246295321624660) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083866) (lf 1130534359494672422) (lf 51683154083866) (lf 51683154083866)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 9150539922645040398388) (lf 1466531) (lf 1466531)) (node (lf 15235342531) (lf 136354877866086) (lf 15235342531) (lf 15235342531)) (node (lf 57181383196708) (lf 1071961172301299720) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 81605370723245044590002182) (lf 126452897726550) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 12214517814) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212802) (lf 1130488178797658132) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856929871) (lf 7969849206241004863510) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230220957683957892) (lf 7822338307344378200092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 125357211287616) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 134702523744288) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 8633995055385167888428) (lf 121506840682637) (lf 121506840682637)) (node (lf 2039993) (lf 126458065109076) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 138001461477438) (lf 14832853149) (lf 14832853149)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 837768490630152203) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8634085131775761973300) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 134701314785288) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 15033171979) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 1130488178931875862) (lf 13758931085) (lf 13758931085)) (node (lf 1080995317913796782) (lf 101165808025632) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14564139159) (lf 1116978477548617756) (lf 14564139159) (lf 14564139159)) (node (lf 1098977826827436180) (lf 1053954470104973388) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 1130500274499485732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315284696)) (node (node (lf 6375596055) (lf 8855419034664868462636) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 1080987063388209238) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 1130512370872401982) (lf 123710025195679) (lf 123710025195679)) (lf 3244321))) (node (node (node (lf 1188959098322862084) (lf 1026920779659116598) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 16442523656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 8191102043237306908684) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 1117024658043895920) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 12482953274) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 1103503964563554326) (lf 13893198023) (lf 13893198023)) (node (lf 17248952497) (lf 7305766428382346068006) (lf 17248952497) (lf 17248952497))) (node (node (lf 85232590831888008332066826) (lf 8855473069064303984668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107859607) (lf 9150611993433217990732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297302) (lf 1130500274633703462) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1941725)) (node (node (lf 53328528777233) (lf 131952938975276) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144030826654) (lf 16107044950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1103500669249847366) (lf 17248821471) (lf 17248821471)) (lf 3309887)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 918833285802065972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231053472) (lf 136354475212896) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007331) (lf 134706147213416) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 1035944471588290644) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550774947) (lf 8265096208204882935862) (lf 12550774947) (lf 12550774947)) (node (lf 120410416455883) (lf 1103489670241091596) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 7969714097152671875092) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525670547) (lf 8486322014807327686684) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 116561118134336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1974417) (lf 1103500666297057306) (lf 1974417) (lf 1974417)) (node (lf 2056371) (lf 999910180299456586) (lf 2056371) (lf 2056371))) (node (node (lf 15944730714125) (lf 8633895976193365557292) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515703) (lf 8412724220483030745172) (lf 1515703) (lf 1515703)) (node (lf 121510733373595) (lf 1103489672657010736) (lf 121510733373595) (lf 121510733373595)) (lf 3293449))) (node (node (node (lf 1089541) (lf 85770967367708) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 1026919677798563892) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 134699569741832) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 5903624713299868942348) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 136347495612427) (lf 1695889) (lf 1695889)) (node (lf 26391299260428) (lf 8634085132875273601078) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167988748) (lf 1130494775867523092) (lf 5167988748) (lf 5167988748)) (node (lf 13503521126143666995246) (lf 972859989864153110) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10256777044239291965446) (lf 112160655638556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6863008549520194945170) (lf 9150666030031676768320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 1103489671583268896) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 999907975907491910) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489084556) (lf 954857684774584364) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820293658) (lf 9150666041026793046100) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832804045) (lf 134703731900490) (lf 14832804045) (lf 14832804045)) (lf 3162391))) (node (node (node (lf 13221798021) (lf 1008905281637974068) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 8486529193584326639668) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 16443179016) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941351) (lf 828747003226963980) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 1080989262411497483) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 864793388808405050) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 1103473178237517846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1076488969238724782) (lf 999900283352629284) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14564139169) (lf 119857237147676) (lf 14564139169) (lf 14564139169)) (node (lf 34638307680279) (lf 8634058123372137234508) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (lf 1153058410180837560)) (node (node (lf 12819112095) (lf 123156845821996) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 1053967664244621398) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926708908190) (lf 1130525565012131902) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943))) (node (node (node (lf 221195) (lf 12214255623) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 9150422830154240180278) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 1130484879725854732) (lf 15503777987) (lf 15503777987)) (node (lf 1621361844068098148) (lf 909828289194442764) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 9150593969139103825978) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 1130534358420930582) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 8191246172719034187814) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 9150666010240467468316) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 126457528238156) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 1130507971215212582) (lf 16711885013) (lf 16711885013)) (lf 17249018049)) (node (node (lf 10625756950164884652048) (lf 819754093999734836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738289045536) (lf 8486529214475047567450) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101272225) (lf 1103512763877933126) (lf 15101272225) (lf 15101272225)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 112162266251316) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 9150639028225121796196) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 891795194289242120) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 1117009263874179083) (lf 385041) (lf 385041)) (node (lf 15772115119) (lf 8855392018564662329398) (lf 15772115119) (lf 15772115119)) (node (lf 129207314784459) (lf 1130514566540247052) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 7305631311597431685142) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295474325) (lf 100066027552796) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 1116998268757917760) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 134700510019610) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 122058139566174) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944663597068) (lf 837764094462738476) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526453) (lf 123159530176596) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675210) (lf 1130514568956166192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 10469212171) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 12080300084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565911115702338) (lf 134700240912392) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 61029942616163) (lf 828743704692031500) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (node (lf 15906218125) (lf 8486529194683838267446) (lf 15906218125) (lf 15906218125)) (node (lf 14832738507) (lf 1103486372243030036) (lf 14832738507) (lf 14832738507)) (node (lf 13503516619794991923246) (lf 855785094605422618) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12282224791) (lf 8855392004271011168284) (lf 12282224791) (lf 12282224791)) (node (lf 3557179412) (lf 8265096220299510841420) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547348) (lf 1130514567882424352) (lf 48384216547348) (lf 48384216547348)) (lf 2039929)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 12819325083) (lf 1026940568519524438) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 134705074077790) (lf 1826911) (lf 1826911)) (lf 3293463))) (node (node (node (lf 188423) (lf 1116991672695062580) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 125356405981236) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 134703328296968) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 693631315408535564) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1450129) (lf 1080990363466727526) (lf 1450129) (lf 1450129)) (node (lf 1958063) (lf 954865381355978810) (lf 1958063) (lf 1958063)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 7584202800) (lf 855785095410728998) (lf 7584202800) (lf 7584202800))) (node (node (lf 118759605059732) (lf 9150593952646429409308) (lf 118759605059732) (lf 118759605059732)) (node (lf 65425170161687) (lf 8486511192379956658252) (lf 65425170161687) (lf 65425170161687)) (node (lf 4353827965996922093590) (lf 1130514568150859812) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 2105595)) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 1053968763756265558) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 1103490773510832196) (lf 53332690018337) (lf 53332690018337)) (lf 3178801))) (node (node (node (lf 80999653353768227677749252) (lf 12482723851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 105565330604086) (lf 11879637157) (lf 11879637157)) (node (lf 14564253893) (lf 1130488178260787212) (lf 14564253893) (lf 14564253893)) (node (lf 7382851682) (lf 7305766414088694906892) (lf 7382851682) (lf 7382851682))) (node (node (lf 29139004465171) (lf 8855211860285916020764) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 126456320278586) (lf 16174686383) (lf 16174686383)) (node (lf 16174932173) (lf 1130494776270176282) (lf 16174932173) (lf 16174932173)) (node (lf 64877763379250) (lf 999900284157935664) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 102815008776339) (lf 810742496698466348) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843417) (lf 1130514568285077542) (lf 1843417) (lf 1843417)) (lf 1157561459784024256)) (node (node (lf 106113677910173) (lf 8633895980591412068404) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362469408) (lf 131956025983066) (lf 4362469408) (lf 4362469408)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 8412670159695316156468) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 118759604551688) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647179) (lf 119855827861590) (lf 647179) (lf 647179)) (node (lf 128655344124076) (lf 1035927976699150390) (lf 128655344124076) (lf 128655344124076)) (node (lf 129207314768067) (lf 134699570495500) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 972878684648833046) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 9150422815860589019164) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 8855446067257749012544) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 1103473178908606496) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 7969885257028256448574) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 8265006130714777223212) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 9150611997831264501844) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 134701986414640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535))) (node (node (node (lf 2483200005) (lf 1116987274648551468) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 9150566944242804670516) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565911115702276) (lf 134700912082952) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8855473083357955145782) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1103492969312894996) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 8191210137324945391642) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416376981) (lf 1026906483659030556) (lf 12416376981) (lf 12416376981)) (node (lf 101716973625493) (lf 116561923440716) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 134700912672800) (lf 119311307415701) (lf 119311307415701)) (lf 8121139288)) (node (node (lf 2080595991) (lf 1080958476085805100) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 14630469718) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 138004682702958) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315))) (node (node (node (lf 1368199) (lf 12080021515) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 9150639001836842729524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 138002265882632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 828753600296828940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 1117021359509012586) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 1103490770423824406) (lf 1695947) (lf 1695947)) (node (lf 17248952559) (lf 972878685722574886) (lf 17248952559) (lf 17248952559))) (node (node (lf 50029725442067) (lf 8855464061865049227292) (lf 50029725442067) (lf 50029725442067)) (node (lf 531454995955236886) (lf 123158993305676) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 66526963769431) (lf 134701181108260) (lf 66526963769431) (lf 66526963769431)) (lf 2105581)) (node (node (lf 8191210140627843104918) (lf 8855491092258906521644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084410014100092207262) (lf 1080992560946430038) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510280736) (lf 1103512763743715396) (lf 6510280736) (lf 6510280736)) (lf 3309873))) (node (node (node (lf 95118293082253) (lf 1116998268757737483) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275492) (lf 8265060179407863906358) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 1130493675819008012) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7453376395475658784780) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122309) (lf 8412526031313100505116) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686381) (lf 136351925076026) (lf 16174686381) (lf 16174686381)) (node (lf 1843405) (lf 138001058578458) (lf 1843405) (lf 1843405)) (node (lf 2007251) (lf 999903583229689918) (lf 2007251) (lf 2007251))) (node (node (lf 837756402579759250) (lf 9150395803058917769260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653868811560468630) (lf 1053958868151484500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1130525563401519142) (lf 52232909905947) (lf 52232909905947)) (lf 3227907)) (node (node (lf 10805813393) (lf 8264979113515059462196) (lf 10805813393) (lf 10805813393)) (node (lf 106115691323553) (lf 8855464099248444571744) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1130534361910591562) (lf 7181492323) (lf 7181492323)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 9150449850652492824628) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 128657893703776) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 138003608305758) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 116557292945492) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349472932) (lf 9150503894947532996662) (lf 12349472932) (lf 12349472932)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772442827) (lf 8191327223218675843084) (lf 15772442827) (lf 15772442827))) (node (node (lf 12147925139) (lf 7822239228152575868956) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 8412670166292385923136) (lf 16174817457) (lf 16174817457)) (node (lf 16174915729) (lf 1103490770692259866) (lf 16174915729) (lf 16174915729)) (node (lf 2023603) (lf 999907981276201030) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 8043600165833586163756) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 8634058127770183745620) (lf 12953526455) (lf 12953526455)) (node (lf 50033282596890) (lf 134702523875376) (lf 50033282596890) (lf 50033282596890)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 116560312827956) (lf 1859747) (lf 1859747)) (node (lf 14161633475) (lf 131957099724906) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 999917870841004040) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 126450683002891) (lf 1187975) (lf 1187975)) (node (lf 3221594148) (lf 119858981978166) (lf 3221594148) (lf 3221594148)) (node (lf 1679437) (lf 1103469879568367636) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 8191210135125922136086) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 8633995046589074866204) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 126456722931776) (lf 12282388627) (lf 12282388627)) (node (lf 981901281160872082) (lf 138001058627616) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 1071961172301643838) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572181645) (lf 8855355984270085161004) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 8855491114249139077204) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 134703329247300) (lf 15101305045) (lf 15101305045)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 864790088797028363) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8855446060660679245876) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 137999849668616) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 8781325796003048243212) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 1035953267681312868) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 9150666024534118629430) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 1103469879702585366) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 8191210140623480274976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416458901) (lf 10469687324) (lf 12416458901) (lf 12416458901)) (node (lf 1098979476296204436) (lf 1080976068271849548) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 134702523777060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410315284664)) (node (node (lf 6375858207) (lf 119858310889516) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 1117015860944044118) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123160269373646) (lf 1130514569895690302) (lf 123160269373646) (lf 123160269373646)) (lf 3277089))) (node (node (node (lf 145136138895364) (lf 1035927978913873974) (lf 145136138895364) (lf 145136138895364)) (node (lf 12282290339) (lf 7822257256844736544822) (lf 12282290339) (lf 12282290339)) (node (lf 12027736550504854511622) (lf 134706147213320) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621357445551800420) (lf 747674510937079820) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10403111059) (lf 16107044875) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8634058113476532584506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 1130525562327777302) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 855775195645329446) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590957989897410068490) (lf 126454307012636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669479) (lf 125358016593996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297300) (lf 134702523793446) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 1153058959936815324)) (node (node (lf 53330676293661) (lf 136350985551916) (lf 53330676293661) (lf 53330676293661)) (node (lf 860289795624386718) (lf 16643981398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321377) (lf 1103503967784779846) (lf 15101321377) (lf 15101321377)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3178857) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8633995059783214399540) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 8634112179761805312100) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772442819) (lf 138004682096744) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828892453732493) (lf 1053958870097805396) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15772000419) (lf 8412670160794827784246) (lf 15772000419) (lf 15772000419)) (node (lf 129206509478091) (lf 1103490769752735756) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 828753600833699860) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136283283) (lf 8633895967397272535068) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 1008911876090413120) (lf 1466419) (lf 1466419)) (node (lf 16175079569) (lf 1130522264061280282) (lf 16175079569) (lf 16175079569)) (node (lf 1859795) (lf 111063023288394) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 8855256905078282829868) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 8634085149367948017748) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1103490772168654896) (lf 122610245066955) (lf 122610245066955)) (lf 3326217))) (node (node (node (lf 872488965) (lf 1116978478555529244) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 1053941275965440052) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042021443) (lf 137998104625160) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 6051198665889813790732) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302663) (lf 1106006) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 8855446061760190873654) (lf 11879686309) (lf 11879686309)) (node (lf 42336164282380) (lf 1103478675661520916) (lf 42336164282380) (lf 42336164282380)) (node (lf 110620845065368920025317422) (lf 8781623039076013375510) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279781031942) (lf 954848888681562140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1103490771094913056) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 8781650087062056714310) (lf 16712130743) (lf 16712130743))) (node (node (lf 990878240020267148) (lf 8265096202707324796972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4161232922) (lf 131955623329876) (lf 4161232922) (lf 4161232922)) (node (lf 14832803997) (lf 138002266783818) (lf 14832803997) (lf 14832803997)) (lf 3211543))) (node (node (node (lf 882795696851353733) (lf 1026919680147488820) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 15369281669) (lf 8634103146174271488052) (lf 15369281669) (lf 15369281669)) (node (lf 15369674949) (lf 16845832200) (lf 15369674949) (lf 15369674949)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187981) (lf 15301640199) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 8633941019886220738618) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 1130494776001740822) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7969849213937586257956) (lf 1974385) (lf 1974385))) (node (node (lf 101165808402580) (lf 8412724189696705167388) (lf 101165808402580) (lf 101165808402580)) (node (lf 30239992635415) (lf 9150566957436944203852) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1103489671851704356) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 14966595743) (lf 8486529189186280128556) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 1080989262411497558) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269275294) (lf 134702925938750) (lf 123160269275294) (lf 123160269275294)) (lf 3260711))) (node (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 15503646887) (lf 102266795671606) (lf 15503646887) (lf 15503646887)) (node (lf 15503843527) (lf 1103464381473275916) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 972878683977744396) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 6715389547731715719196) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 123157785346106) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 1103469879971020826) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 999890383721447462) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 131951865233436) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 9150639015030982262860) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777877) (lf 1103489671985922086) (lf 1777877) (lf 1777877)) (lf 17248952545)) (node (node (lf 87046201075363972919820304) (lf 8043600170231632674868) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584112) (lf 125358956118106) (lf 4362584112) (lf 4362584112)) (node (lf 141302345441441) (lf 1130534361642156102) (lf 141302345441441) (lf 141302345441441)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 954862082821095476) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 128658162139236) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 101166210138120) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (node (lf 15772115107) (lf 9150539923744552026166) (lf 15772115107) (lf 15772115107)) (node (lf 120410416439491) (lf 1103500665357533196) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177901) (lf 828753600967917590) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925125) (lf 8264979100320919928860) (lf 12147925125) (lf 12147925125)) (node (lf 3691405347) (lf 12885606464) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 1130534358689366042) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1071978769453793374) (lf 2040053) (lf 2040053))) (node (node (lf 17594132365324) (lf 9150422824656682041388) (lf 17594132365324) (lf 17594132365324)) (node (lf 136902151184565) (lf 8486529211176512684116) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029675162) (lf 1103500667773452336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 8265123228703135580212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868503918561476612) (lf 137998775795720) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57731273482279) (lf 7010429357724455305228) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1695903) (lf 14630469643) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8855464076158700388406) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480331) (lf 1130507970007253012) (lf 15906480331) (lf 15906480331)) (node (lf 132507192090855) (lf 909828290133966874) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 100615985488019) (lf 9150539909450900865052) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140413874196) (lf 8634031101774372962380) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734747664404) (lf 1103500666699710496) (lf 46734747664404) (lf 46734747664404)) (lf 66528440295513)) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 12550824091) (lf 1035947767908483158) (lf 12550824091) (lf 12550824091)) (node (lf 53332690034775) (lf 138003608961118) (lf 53332690034775) (lf 53332690034775)) (lf 3326231))) (node (node (node (lf 319495) (lf 1116991671687872523) (lf 319495) (lf 319495)) (node (lf 125906229436549) (lf 8855473082258443518004) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 134703462531080) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 8781343810401557757964) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 8265096210403906191418) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1103486372377247766) (lf 6375989319) (lf 6375989319)) (node (lf 7584153648) (lf 882806693175001126) (lf 7584153648) (lf 7584153648))) (node (node (lf 118759605141654) (lf 123155772080156) (lf 118759605141654) (lf 118759605141654)) (node (lf 65424633159703) (lf 8634085144969901506636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1103500666968145956) (lf 1777753) (lf 1777753)) (lf 2056429)) (node (node (lf 12819095703) (lf 125355869110316) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 1080990361923141718) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510329944) (lf 1103500669115629636) (lf 6510329944) (lf 6510329944)) (lf 3211569))) (node (node (node (lf 81000833945388945089052676) (lf 105562176667712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 7822338321638029361206) (lf 12416508069) (lf 12416508069)) (node (lf 1777863) (lf 1103469879031496716) (lf 1777863) (lf 1777863)) (node (lf 7382851658) (lf 7969849200743446724620) (lf 7382851658) (lf 7382851658))) (node (node (lf 46732801122323) (lf 9150359765465805717532) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843407) (lf 1103478676064174106) (lf 1843407) (lf 1843407)) (node (lf 2023669) (lf 101166881767472) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 8043591158634331406380) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925142) (lf 136353133035596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1103500667102363686) (lf 16711950553) (lf 16711950553)) (lf 3162371)) (node (node (lf 123705863954589) (lf 8855256909476329340980) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 136354072559706) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 134703731245130) (lf 6913040483) (lf 6913040483)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 8486457135990288580660) (lf 1368227) (lf 1368227)) (node (lf 15235326147) (lf 128658296356966) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442500) (lf 122058139484168) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 385055) (lf 123154362794070) (lf 385055) (lf 385055)) (node (lf 128655344107682) (lf 1053942375477067830) (lf 128655344107682) (lf 128655344107682)) (node (lf 981897982156300482) (lf 1103512759985618956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8855504637150434525356) (lf 999900282413105174) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 9150593972437638709312) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1130494776672829472) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 8191246185913173721150) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 9150449846254446313516) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581241) (lf 125358553464916) (lf 1581241) (lf 1581241)) (node (lf 15101305051) (lf 138000521297968) (lf 15101305051) (lf 15101305051)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 137999446966280) (lf 13758931139) (lf 13758931139)) (node (lf 61029808365607) (lf 7969660049559096819724) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1140957193) (lf 1117015860944044043) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 9150620988537844842550) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 1103503964429336596) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994831) (lf 828753601639006240) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563860629) (lf 1035913683047989276) (lf 14563860629) (lf 14563860629)) (node (lf 1098979476296319140) (lf 1008918473160179788) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330671253) (lf 1130534359092019232) (lf 121510330671253) (lf 121510330671253)) (lf 8121024600)) (node (node (lf 4228112411) (lf 1116987273641639980) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 1026943867054456918) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 1103489673596534846) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277083))) (node (node (node (lf 1630343) (lf 864791188308672523) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 128654940913716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 134704670638088) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7010510422517748121612) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 15704342535) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 1026922976333447226) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695943) (lf 1130512368188047382) (lf 1695943) (lf 1695943)) (node (lf 141303419363505) (lf 999900283486847014) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 8486529206778466173004) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1103512761596231716) (lf 66526963769429) (lf 66526963769429)) (lf 2105565)) (node (node (lf 1318945) (lf 9150638997438796218412) (lf 1318945) (lf 1318945)) (node (lf 864796144299327662) (lf 1117021358502264918) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321437) (lf 1130534361507938372) (lf 15101321437) (lf 15101321437)) (lf 3162431))) (node (node (node (lf 112710479126669) (lf 12886007872) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 8412634131997808754742) (lf 101166882275492) (lf 101166882275492)) (node (lf 50033081294923) (lf 1103473177566429196) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 8191246158425383026700) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182836931262867980292) (lf 8633886960198017777692) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1974477) (lf 1103486372645683226) (lf 1974477) (lf 1974477)) (node (lf 2007219) (lf 104465953521726) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 98967589650476) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719541) (lf 1080980466318360660) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 134701315325990) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 12953329821) (lf 8412553066105004310580) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744817) (lf 9150612004428334268512) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459523) (lf 1103503968992739416) (lf 7181459523) (lf 7181459523)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p38079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c0eb8fd306f13f460e88fd0a0f71d443a9907aa0fb1d443a9802f0062322c65b907b81c206740c150798e9e33f41c3839313e941de1668ffaa013032c80447a98f52209c3c3507586260eb2839c5170de93d967b28c3aa0e3138c05d505f89ae134c82f4feb81c23faa837c0a91f9141b6189833299233244835c02f00c141a63a8874f09463244253802f00ed419e41187cca0cb1f14831c8230f11418602b904ea0bf35d47c58d72a0bb01540529013025d416e06b80dd20b5414e3a885530ba235f27fdcffb1fa64134829505b9fd633d282cc0b707cd32463a8874f1f16128c25c8c90a0af03240638c3ea0ab1d3c595504d8ea60e7c8265053a05e0b4c7f650518e9e2b12827c03100c141361c683de9fdb1d4c3868701039a3fb41bc83e69ff73f4c7fd4de39aea190c6f1504b904e1e4a7e6cfcd05d1360631c8d80a0931d443a78cf51a16190c7c58d08a08f01140445011a0221f32822c4eb2041410e0da818b014a01dc820c79b104a1e4281fc0cf098a40d6023808c9ff71d4c3a782d3053a40d47fd503d8ea62bd2818c0c7018630ba805c4dd20611e0e26a84d91bc51de63e587d10ef21e0c3c287f7201540ee3cf80a4a06b075c3a9874f05a60a741f382b320691dfe052879b0f3e1de43bf87850fe6402e8058064a0730294231879f206f208c3f9503586c609fa819c4e1204140c63a8874f1fb5403612e80dd201a1f3a817c7550ea61c343808379081e0f7a816c4170aa611a2815c20f054140a61c3827ea04f00941505025a006348a6cfc63b1b3d408e3a8874f09aa13646c8cd951f163642810c7510ba1407e7c58de8a03b34247c58d0aa0370184001812885d70bac052501980ea0b9c3c988270fad405e26e80baa01f403c052501590461ec2809c7b12023208c3cf500f8f4240367be812885d71e8c17587dd8f061f72805c00708c53f4e16b8fd2a01306847e45007904a1eb2800c0611fbb02947e5cfcb0f091efe40e87be9fa71d4c3a78fd285ff1d4c3a782ff05ae3f4e10f82a09b7b1fbc3e042ffa00e35846c2821100ae3f54151875305fe024c04f81b31fa634fc7f98da105a60f9c1f1834907d2400217fcfdd1faa0bfc1588da085ff401c6b08d8504223f5415187530e9e0b4c15080251fd6345c03682ff2012032469f8fed1b790bfe3a982d30e9e0a8401082ff099e3f1c05d81db1c15402615e80570ea602947e7879f07d21dfc1ef87cd06920972803cfdd05663f527f1cfe30f9540160de8128a007066c7f7500185ce3e1412e4fff904a1f2a7fec8270f753f766508fd51ff63fcc69f80c11fa60b3403582a30ea61d443a782af05423584012802900723fac68b818b00ea1e443bc87b91fba0f8c05b81db03ae12947058ced1bfa03742bf81649fbb3f547ee8ffb8eae1d4c3a782b905a63fda17fcfd50eae1d4c3a780a901560f8c17f80cf1ff30ae47fbc21905413fd627385d08fdf20943f74ff3839a1d4c1668ff187fa0f8a7f7c7530ea206027e1c70d0e02016c02e83791f853fb63a981cd07f20f8a7f5c1d31f7d3fa63d9881d0f9d3f9e09480611fcb1eb47f1c8250f093f863e18fdf904e1ea27eec3f71b793f563a9874f1fa93f6e25c84a29fb31e0c3e84fd78fa202943c187a29fa31d4c3a88fd09fab0b4c14e4fd383661d4c3a881b5036e33b468b8fd181ce06127e7c2e71f9b02943ea8fcb904a1e6a7e4c04301113f1e3a8874f09ae134c7e2cdef1f1637f27e1c753015e02c41f34fc1849a3e227dfc7530ea206127ccc4eb0ba10f8638487010ca90f7e1f080b507bd088e38d844b0b5a1502110c22104461c52755c5b11f313aa67558e990c763aa23a2c7170ada1d127dec15f03213ed638e8fb49f770b741f74fb98aba1cf27dbc0d304193ed618d83409f671c5c3b487449f631c5c1c8874a9f5f08740154fab82263eaa7d6c0b90b9d3eae38b831d073a0d027d3c1fd1f4d3ea60ef8fa7822a06aa7d2c5190b093e8e0f383f09f431c6c18e811b06813e7e069840e9f3b1c5c3a2430b8ea60ee4194829a85ef0c2c17b80ba9f3716c403f820503593e66101807f03593e5e16982989f2b0b4414d4f938e3218a43b285409f2314542994f8f877208647c6c2d3053517ae21085ea9f17139421084a49f131c741c9833e9f0f3e1c5b4cb690cbe19945b54b6996e619845b44f8796ca2d8c3318b5e8e9b1dac3a64f858f9620943ea4f8389d63e060ec85c88fbf20943ef4f7f8fea3df640e87b29ef70c7419f4f79816600aa10ec21b043a1c527bbc4ef01753dd60e785c89ee71db43a64f718e5a1d2a404c82510113dbe05380af04193db638b874c9ed702d41064f698e9e1d4c57b4f6781a20c322f5c4e5093d17962f885eb0ecd177e2f285df0ecd3d9662e857f18c53d8638e824d0c61172e20d8f608b8f172c05b85c69ec7073c2f384e10b993d862598f5f89ba127a7aec257048600aa7adc69d0e161bf47acc5b10ecd3d5e24185829eab0b5414e4f53843e0a627a8c4830ced3d3e389870503a2074c1bb4f4d8906161a7a5c64f1e753d2627b850b01752e4638286fd0ed60e442bb874896ff2dfc5c8855b17892dfe2ae855f16fd3d1e392873c9e8b147c290802a9e871cf47a0c6ed06653cfe35286a701493cf618a83bd07553cee10f82d104e53ce62db8f378a32160a79ac2e3054d) (ReplayFast.packedGroup 6 0x1ddc00a8411094a171c6e385d321a1433e054802d005e00d464590cf1b81434612d8d0100da03140d9805300c61e143c4882510461ddc3e2801503da10548688dc0a1a702d43a78753205543460548189031632dc6458043219f1314045507b818a06cc0c3907b03da1f144118789217941ee0ef825b0ea60d241ef812703ba1d4483d50bd818a01a602980688f871d443dd88270f8607b483dc5d30b8d35e61f4875310be0d241ef80c503be096c0d980530eb233d46b6806d01ba0ef46b4907b030e06ac0b1811502961ef43dd8add1af2208c41387b10f8604ac2ac81eca0f7096c67a80a90ea6247c0c4818b03ce32b46408aef008613f4045485f818a096c0d9805310be351467a90ab0f5a20943c2907b1a8242d60198060a0f70314054805300c200b40178c8105660222835c02f20f5351612d81b32186351467c906b216633ca835c0c504b606cc05b80b500a61d3c1088fe720360b144068d170fa242d26a2c1b321863514062805321561eb44128785217a41ac64250c3818a0af47f350bd80a606cc85587b3103a1f3c3d688250f0a031405b80b50e9e3f9c03082c5000a00cc7f590b584c218cc366507b831601d27f5d0b31ac1217e42f875903be096c0d68d4580a606cc7f590ab0f5a20943c280c5036602d40298fe700c20af401990b91a893fae062825b036602d47f382bd217233e242fc75903be096c0d68187018a049c0d9805319ea01b406e90ab0f661ec440e88230f421ef40b1816510be402c6ba485f80da06cc38687010afe35f40ed837d1ada3da41df84850149096e0d980b7016a1d4438687010e9e1d4c7e881d303aa072412d885f218642841be8feb1ada35f468f90851fa60a8415180250052060c25281871aea01bc83d83eb2192359485e90b9103a32043cb8074a0f742147f581eb213a1f1c85a881d195a1e5c83d80751901431e0299000a187096c0ea90c3214235f2861c25b0392074c0d980b7016a014c3a8874f0ea642847f58d6d1a3e417c8428fd305420a8c0128029030612940c38d7500de430c413879300ea320485c8d6507d60afc7e750c38f3a1f0c05283c303d542160178031190241ec656507d80a6420282fc7510e9e417a651c3eb05d9217e12d8fd12142333a12dc1c903aa074c7e881b3016a014c651907d1992336467380c5058642fc12d90c3014a1e7c41187cd210d096e7e881d320fa336416181c919920314651870d0e02096c1be80530eaa103466983eb10be431a83ec1c9210a41f406290571a4541f665181b320fa43361618fe6a10f02d48434fe780a6406c40687d104ba003c0028fe6a10b328c0d980b500a61d3c3a9907d0586433480d880d0fa2421280dc0530f1a1ed480d50cd839202d406280bf18f342e463c50cb89b63f1a808d01104c541f66518fd103a61c34380825b06fa07240ea80530ea241f46958dcd018a01843c5881d217a2a9a864c751154d34c669a8f8b1a6142f63e387b30366014c3a88753025204b406b85b70306061c0f64d1ba166346a651d0bd0392074c7e880530eaa332466c80c50586328c20690bb07d62204863cfd1039233240e98cd907d6075467390bf03663f3c862c2a31fa5413e84b8cec99473f446518c71005e075467390bf03a6336416181c9199203140d98053016a430c8004ca39fa2075467390bf03a6336416181c9199203140d98053016a430c052879b104a1e1483d904f1945430e03590c1a17231c285fc7510e9e134c26b8ce11f16337a85ec1c903a602d402987510e9e1d4c1a8907d1a56031403087850f0e2094413879b0f5a1e4c85e809b057a362c7e990b905420a8c645802500ea061c0c150bd83a6072469580c503aa37340d980530ea21d3c85e8cb701b204ac2a98dc51f16371c03784d3014942f60e981c91a5603140ea8dcd036602dc02987510ea641ec0708c8b030601ac0c380a509a6135c8348dc6a177362c1a88cd29fef40543de4d458e9e1d4c7fb8d44a167086485947f98fce1fe285cc74f0ea60ac414e5041a082029285bc79d014903fe0188053018a062403187a901fd3fae06280bf1a3e3fac64050b581b6036467a8fd1199d42ce3a78753055e0a7a858d06503d542be02980bf00ea018c856d0630f2942ae06e8128a15314642db8584a14f16dc6004bed859a0f8a5afcbed09062d7a852c2b921470b2415050a18e9e1d4c84c509f8aae054284ec053018a06dc0f58129202a1f1284dc5570be5411e06682b7208d426610f82d105413f2e7e58062a12f1b8436450958d421972849c75307ee0f7a848c7a30149423e6808fd119b142367e88cfca0a30c4c19a4f6987d241447b44acf8e9e1d4c8288acea1170e341ba508980ae421e3a78753210b40ac12e50518e9e41441de8b2a8df31be47b450839b8e13546e94fd38e9e1d4c7e9507f83a60f9a83cc39f08113f4e14f829d004a02d47df46f99fa61be483c907ea10300d4032507f8e9e2b141c68cfca0f31be43a783bd16560e7c67e46f987761d3c37c83bd16561d443aa8753073e41e237ccfd107761be283cc40b039207fc0c04feb8392400a37cc6f90e1a1c2438087570e9e2b141bb837d071e09dc1378c290c56307c3908c170cc21cea7e9c6f90e1a1c043a783ad062a0c4c5628a5f07020d047e98feb1fa20dda7e9c70d0e021d4c680907720f2)) (q (ReplayFast.packedGroup 6 0x15fc3c44cad8c6602dc05a80af0e9e1d4c6e282a1005211c2645cc9107d6322c3c44c9180da136c3a88b1b1a4e322e2bf8d9498fb1d5420181d70396103426d825b036602d43a7875319ea34046788cf907d60a84440820f1a4d2ba626d879915d2096c0d980b500a642e463a806b18f300bc8004ae989b61e6420181cb0366014c03680a50f3620943c28ae9078a346a574c4db0f3206cc029806d014a1ecc3cd88250f0a1e4405a874f0ea62ba42bf829d21720a8c8358c9495d31e6420181cb04b602d43ac8751217242cc0d6894d03160f1463e47b3816e02d43a8874f0ea6217a1a5c34b0de91e6620181cb016a031406380bf18f2348a201c3ed00c6096c0d980b500a61d3c3a98cc5199e339c03690d3217e0a84014840319da0b143cc86a9018e02fc8608cd28f3302dc05786330c8611c466f440380c6096c66283ed19ce02dc3a78753016a333c14e90bf21a601b40d980530d9a1b2431984030d520af417e8cd28d533f5c12f4403818e1b8466943ed80c6076466781db19b2073c664870d0e020df405b80b50e9e0fb41f58f690f12334c82790d304b6331403682c3018a06cc05b805308061f4440687a30f1a029424284d919223382201c2c304be18ec67543ed80c6076466790d304b6331403681db19b20b0c0e78cc9018a1c34380837d036602dc05a80530ea21d3c1f6825f0c661aa43668cd319da190c66f8f8b19c21354052879b104a1e4420146a9a1a6096c662806d1992031466c81b300a61d5416e840d159e1f3c67686a91a4d0fb6029806303b2076c66c825b198a333c0e78cc9018a0fb403682c30e1a1c041be81b3016e02d43aa874f0fa21f2c40688250f461f543cc90bb081a0bb456786cf1e7e1b24676479980c61f4440687990807096c0ec8cc500da073c66480c5016a1d3c3a9829d21720a8c8358c7087db01b416181b3016e02d43a8874f0ea6421c3e887cb101a20943d187d5014a0a8414e8029054612941738ce119a6135482743cb83660f2a175c3512199018e17583ed00c60d4416181b3016a42241e5c7cd10461f841e5406384b61ecc68080631a560bac8698127016a32b457483ed00a633f46d284031916374c6a090bb018e1f3a6a0c0b70e9e02d436487531a1f0bf414e4c8b84b6340403690d3024e06cc05a8053058a136c69390bb1a1e097c3e8880d0f46029405f90b91915349e1628053018e02943cd879f104a208c3ea87cd05da097c35190548807096c680806d21a606cc05a80530e9e1d4c20190bb018e0af43e78dd309b63f3c151829c8f9f0af405b80b50e9e1b3436486330d9e097c7c282ec8f6702d4093806304b63fb467887b31a4e0fdc7fd43ed80c6049c12d80b50f9e32b41f68d011fda33c2656c1cf03b634aa1f6c0b5024e018c3e78ae907d20bac05b874f0ea61ecc67e83ed057a0b1465690ba87db434c0298d4104be1f4440687f71a8a371c26983ec9a8b02dc3a8874f1f1612946e284110aa6135c2344d41816e02d43a786330d9a374c687c63b1ba10fb603681b300a61e8c05280c707d933f686981b300a6403405b80b50e9e1d4c15e82c51b1632b66e98cad05391ece1758063024e02dc05a874f0ea63fb41ef83490f660af41628d231a7e3f54656c2fd0d912ba66e68fed1a751f3e1758063024e096c386870107760df45748cad06a20b0c3d9c1b300a642ac3d9881d0f9e421a656cd13039e33c2574c35115d2096c552854d0aa6343c23b8d0895d30eec093825b0b6a07748648ae902be24540fb8ab30b6e2a92574c75314dd0bae031812704b602dc05a87510e1a1c043a7875319ea347c7f681cf06fa35b46be82eb0f1215fc6ba885f894a00a415047898ea21d4c86483bd15d10bae0318d1f039e35f482f80b5024e3fb46b6825b19ea01b40d980b700a61d443a787530f12361436486cf05420a7401482a3094a35d42bf87ad0602359406382bf05d51eb63a88b1a8f13018c68f81cf1afa02d40938fed1ada0b1c82f825b19ea01b40d980b700a61d443a7875305420a7401482a3094a35d42bf8b1b1ad2100c6b280c71f9d018e03187890f5a217c1a490931ad1217e3d6885f00c61e2482d825b19ea02d484e818b217232023d6c06303be049c826902e8f131d543a98d4506920f7c0ef8789209a103a3c4cd450692076c062825b0366014c8498cfd1b6e03748598d49078a1e1441287ad0256154c2a68dab08ee36ca1e2c0532169018e42f80c504b606cc02983c50f12430c6568d011b160374855909d0f5a061c0c5882519161e14031904700663532656c1b3078a1e2406290cc8f130f1412d885f018a02d467a8d6d01ba35e484e8cad19010f160ef812704b6077442f80c5016a1e2467a8d6d1af232041e28cad830e0624656906f0546014c85c82b31aca350415f803305ce01843e1d0630fb10f166bc8c8104b633d442f80c5036602d43a7875303d61f0c3e383c5103a1f6c14e90b905460b9c6b24d7984b633d4036885f018a06cc05a874f0ea6062c0f587c7103a1e5c14e82a3005e01d23e1c0dd00da1f0c0b1478983be03140d980530eaa0d446d28d79030e41ec0f5840d0f8a208c3c48063006609ec6a64d7986a2433a42fc75307d2217c1a483df1af20d4483d90cfa1a6096c68080dd00da077c09381dd018a02dc02987510e9e433c0318785104a) (q (ReplayFast.packedGroup 6 0x105c32190388f0701ec03187510f96133c2e887829a471d4426780630b9a1d3c69184028f07133c3a8874f116a432c70584d909aa1e0c6d748b5899e37a23e5c07b00c61d443e580d5116a37426f7c0d51ba11dfe0c5877e9bd31d3c16790968f97138c3d987cb09be343a3e5c07b0ea21c24380845f0cba1f2c6c0cd851b022fc23e5c07b0ea235840df806d00a61f2c0524ddf8fe2374e41387fc9ba30b2405d4daf8ea21c24380874f1bde19745f88bf3116a1a8c5fa82c91b5d36de0298db3814a1e6c412878500ca00143544daf8e9e1d4c14e8303860602ea687c0b900f61d4438487010e9e1d4c6f7865d17e62fc43518d0f17e936966b68d610af9320631f8c809af319746b0c64317e134ae0529013025533ae3a88d2a8fe702943cd879f104a208c3c287f319d61182695cf631a55356e3a8874f0949355602e82cb0175352631f8ca09a4713f42514c9b80c6408203dcc9b00f50576029815c9937018c81947d189c217423e5c79b104a1e141e28fea8f470d447f34641857e0b0c6b2434b85aa348a0aec6430d5101ee693807b1c161d3c3a8815d1f1637a426c806d214235f416286430f460d2c6e681bf0c811e8e03d815d018e356c1648d9a8c831d3c3a88f8b06aa37a20aec07b02ba031c05f8d9b193618fe16490b882bb01ec6fa815d1b9a01ec7fd80630ea60b346a483e2869701b403180530e9e1d4c85082d31faa35f415083e707c60a8c162820f06920fa412e87d10f96203441287a30faa029417381b51b363fcc69d415da14201ec6be8d271c16135403681bf00a60b1c052858102ba366c1a586d11c0d120639586f486970b1c052879f10461f343a787531f9a0a8c14f820f0d520974320863f069505763ce88270ef61e6c412879100f601b4029874f0ea60b2485c829d0542326c151820f005e325403a848102ba00526a0c50101752ba63a8874f09ba03546a084a480f74284693807b0afa432c0e0806d1aaa0aec16982c915d235b46c586430fc7031c1aa457d85fe374a03dd0a100f50d4e063900080f71f8c3a8874f1aaa02e4252802905761d4c164829f00f6402c642407b8546349c380874f0ea21f8c7c587090cba129420d84a30afa432c0e0806d00a61d4c052879b104a1e146b0900b00f62bdc57a86a315f6140c57785b715c901ee0368053014a1e6c41287910e9e1d4425184a702be0ea403d90691902190c1a94d6180a642046ef4d5b80c61d3c3a980bd0542008480b4d558e9e1d443f18753054200a466cc4dd0949325601780788fc7325415d8d270afe432c0e0806d00a60b4c85082c91b8e35d46ca80c7014a1e8440e87e31aaa0f341e4835107d633646d781411a69355669390cb00da070464a82bb00a615fc1648d95018e42846ba8dfd05a6371c2be83a906a618ec6fc4353814a1e7c41187cd0d52098c10a83530de932562bf8d55018e02fc6ca90b919293556693857f1bfa432c0e0806d00a61d3c3a990a1054235d410c82c51aaa02940198fca9a9b031c26883549a930fdc6db4c85818e02fc6424d45818e135c31e83549a471d3c3a982a100421d5c3a78753053a0a8405d82191a45349e6a280b11a4d35163a787531a4e00841504d41804602ea698c02101620a82693c0630eae1d3c3a982d5053a0a8410c84e30d9202ec3708d23819e0ae268dc7530e9e0b5415080290ea213a42524cfd9c16154c6764ceb800e01923d2c7a501493366673857f19c132463a8874f1f892ba63a8874f1b8a37347c5857f1b8d1e66029812a84b702943cd88250f0a096a3bfc7510afe2532031d0a100c50d56029877e869b0d541a686f48f073e2c6fa44038f0637bc2688dfc87db1e6c052425b800a0192031c25b036602dc05a80530e9e0fb420181d703961e6436486cf15d2018c67a8d1f1ada35f482f806d018a02943cd88250faa32446518d64992302dc3a780b5212e1e62031c0b50e9e1e6420181cb07da014c3a98063192234ec0628d411b360fac81587ce99232ba405b80b50e9e1e6436686330806072c12d81b300a61d443a98c9119e2031466c82a10052083c25286a900de342a66cc7510e9e134c26b901c99232ba405b80b50e9e1e6436686330d92100c0e581b300a61d440368c9121a6336435484d309ae34c266cc0c70dc2348a648c06d00c62ba405b80b50e9e1e6436686330d9206cc02987510e121c043a980c50cb23e2c81586cf0d52097c26987cb104a1b843ea8ca31b29018e57480b7016a1d3c3cc86cd0c66100c0e581d707da018c0d98053211e34ac8698dcd00da031435487510e9e134c26b8dc719173e2c6e24ae9816e1d3c05a87990d92100c0eb875315d20b0c15e8d0f1b152ba605b874f016a1e64364840303ae1d4c6b682bf1a1e35923ccc40303ae1e643d9c7b3058a0b1c6b647b39b0a0b0c6e947998f320fb412d81b3016a014c3a787530f66345c7058fc700da02943cd88250f0a0a8410c90b51ac11ece3cc83ed0f662ba263ed01f1be92ba612d8d1300da06cc05b80b500a61d443a78753054200a410c84a51ab637d401984d520011ece3cc84030396075c3a8875515d2103463e87b31916347c6b68d7519223592656c3eb1635322e8698c8a99230fac2bf8b1a9917136c0d9805300da02943cf88230f9a1d540eb81cb081a1aa412e8643069232b46458c911a6a) (ReplayFast.packedGroup 6 0x576820807880f70bcc05d406585ea02ea031d0a100c63fec03d406380f60194031870d0e021d4c16683e307ce0fdc846837880f7019403187510e9e1d4c03d8d01030a009c1f0807b02ba42846b6415d80ca01ec847815d038a06dc6758dcc82bb057403d8d8b00ca34043a8875300c606140708cb7190a41843c288250f360af40378053014a133c26987ca80f742843a8840300ca018c2be8ff500f515f60ae86410e9e1d442018f8b08fa01942be87fd1a1235cc0638fd119e115f60ae84030e9e1d4403187530afa1e7e0c2802719b115f63208d1b08fa01940298d1719f233d482484d9018e36dc3bc800b04bd100e850840319fa057403280630ea21ecc4538fd10afa070c03d8f9919bd15f60ae8cfd08061ecc4538c851fa233b467e87b302ba100c4538fd10e1a1c041be80650df21e7c64d84d309aa12142be479f9fa601bc3a8875300c6061406b8c851fa2014c052879b0f3e209441187850f62349c57487cd210a01823e6c06f00a602943cf88230f9a1e6c41287d50f220a8c03286f905d23f3c35187890d52098c241800504220d4403c8ccb056631c2574c05319a6344c6b248a780ca018c68b8cf91a16342467a806f09aa229c822807a914f031c03286f900a61d3c3a980a50f361e7c41288230f0a1f344538cc506a2322c12e86a3041e3602453c0c700ca229c06f90611949229e02f806500a60f140308cf3005a00d410c802b08323412201d0a108051f8e1f581ea88070194201807b09c23282201c15d19fa1ecc3f187510ea6018c0c2802515d2174467e87b302ba1f8c7e88c850ea21d4c0318185004a035c574845f0806014c45380a50f3e208c3d88c7d19fa05743d987e31fa2229c3a8875300c6061406b8c8508be100c6878fd3054631d2453c70108be1c2432e806f1bfa33846fa8de30aa6229a63ac45f0e021c2432e805318ea3f3c321903d077a322a687cd952176334c691806f20b92ba63a7875301720a823f1c45f080601943a88d171a1633d4574864300de01943f18cf899fb05746c84cf18f46337a676cd750f463382650c06500c61d442e8807a990b018c06280c7204a321263ecccf20a604aa574c1b900f63d8c67843e199b2371a0aec15d059231f20aed0a115d2057403183e100ca018c3a787531a12017c164829d05f602ea574cc8102ba018c57483e185920f8263ac7510ea6018c0c280d71fa2019403d8ced19fa36141a8905d018a02fc6504ae98e021c2422f865d00ca018c68b8cf501aa190c16488d701750f863ac87510ea6343a0aed0a100ca138405c80630ea21d3c3a9815d07c2137c684415d8172018c574806500f632043d980b900c61d443a7875307c2133c05c80650e9e1d4c68b8cf51a1601bc31f82a118ea083c05f815c9a4f014c6768d851a270d440944ca19a7e400c6504d0f9fde061400f80e10176033406881b099cf1fbc3c24c8189c637a263ec06500c61d443a787531a020f86813818480f7070c0e38ce71fa2344a032c07b00ca031c693875118fa36848508d6507c2367c5f843e19a4e42841f04c7da142019405f8c811a4e3524031807b017a1d4438487010e9e31f46bc8daf00be2fcc05d82f51f8931f603d8d270ea21c2438084df0cba358468742ff9ffa1fc2032c2ff1ff601923e5c5d11b991eb63c487ac80cb019417f807b00c63cfc8658c9b0afa136426a87cb0ea21d3c63e457d8ea21d542be8e0b1ec6103469f8da587d61eb264dd0231b410d2e267834a80cb0bfc7fd80649923138c3644065a14201923ddc0cf011d1e0e029806080cb326c3c1806d00a63cfc3d980a50f3620943c28dc11e7e0bfc03d87550eae01947e38d8480cb326c3c1806d00a63cfc3d98fcb05fe01ec3a887550eae1d3c6d2806517e61a8c3738bf480cb3f2c0368053014a1e6c412878519221eec0324da5814a1e6c41287d50e9e1d4c64586a90692083c3c4829f05460b9a64dc7011e7e1c2422f865d00f61d4464d8da49b030a7c1518fcc993701ec79f87010e12117c32e87511b023cfc3c187b31b8a1c04384845f0cba01ec3a88d6100da3f2c64d8e0b1a8a383a6e2cf3f0f061ecc7e5874f0ea602e41508f85053937066e28473210237023c1c1bf036a33ac3c14f85841e0a8c7c24fcb85fe3cfc8508da100f61d543ab8fc78dce1d443a78bf30e121c047e2cbf50d463f0e32a8bf09e7f0bfc6c8c4e31e7d1ff63a8874f1b211eee0368053014a1e7441387fd0f7601ec016800700060014017848702ca3e1465084a7030e0a8c0484f8580da014c052879f10461f3403d8fcf04ba0d243c44f3f80c60d2a6d5c78500d1348e6cd855319a522d63a88bf48f97411469142ffa1420bfa3c1c1bf0382373217fc0630f061f2c45a82cd05fe432c26a8ae9080641146fa47cb8f961e0c3a982cd00c60f8c1fb8fc31a77035405d47cb8f063fcc69d84e10f9534ee3c18753059a018c1f183f71a76137c6d54d3b89c61e0c17f8753059a018c1f183f71ad2018c3c182cd0ea60f9c1a4806d00a60b143218c8ba02202923e5c1c1036a34ea3c1c07b0ea21d3c3c187cb099e37a48418f3f19151f2e3c180630ea21f2c3e88dcc8f971e0c06a807b00c607043e58de91e7e371402f8dd09e7f15f46b68d798ea21c24380845f1af11f2e3c18d6d00da014c26e84df09c6371c6e287b30afa)))) (q (q (ReplayFast.packedGroup 6 0xeaa0d3c0cf034e131c0454ccf862a0eb2665c553025d33262988100998b0b6c3654cb782563fdc0b24cad874e0f723fec08b0ffa0832652c4df08e1328e2708470994313b405d4c9b85b60f8a64ad007189d322e8318068990b418c3c14c81836a0624018806098fb033c044441d883e107438a4c758f063f946274c7185b60f92634c3110665318e3b48f6c86f7030c01c82a518c50dce1b9870706f5318e035901882bb01ac0ae46a980ae1aa262ec05719153166060904298a701bc6a64827857a35123bcc0590ef1209615f8ca28b83136c2e0482389a640b207fc0db01fd208603590ae903f1d4c7c7463f836e18fa3e6c05f0f991e660db8798903b06dc861481780d63252031c0631ec9019e029806682c701b40b1425d80ae097203cc06b00f10596036816482cf01b40b3446580b21192231c05908c51226037848888c30164230446980b211a2233c05908cd098602b826084cb015c132426380ae098a097c055025d04ae02a812a825b0154096412980aa04a2243c06f090d01de0358076891701bc245477d90461df23d5c8230f550fb641283ec8eef20943bb4815904a205a3fdc8250ff51f9e3f3882090271f9c40a48078fce201a3f6c7e70fd92036406881e901720344094805903a202a3f5c81d10091f1e40e87c68ef7209c3bd47c9904e1faa3c0c8270f9100563c080148efb1df400a477b8ef600523bbc77700290186062805300c1313e06e80552009312e2d78fa6914f06d4453474d8e2e1d32623c7171ee1310e38b8f728c571c6431543438e3a0d0a1a2c71d068930fe02e8f4a84e7017413943b98ea60ee22a1c71b0a85165e3a885968b331d442cc459b8ea2166a2cac7510b2904e602d81388c531c6431446318e3218c2316c7190c5918be38c862e8a931c6c2a445458e3615122a0c71b0a81151e38d85468d131d3c34443418e3a0d021a3c71d068d0cfe38e833e8e8f1c5c3a3474b8e2e1d2a3a4c7170e9116763a8859c98771cb47d94c378e3a3dea619c05d1e7530be0318c6295d3018c62c4ad380c630da567c2db20e1242639486f4916b1a643b34061a1620182453c06d01b606240b148018c1e00aa3fec4c90bc91f9615f80c907d60b9a3e7c1bf00ae0d44855447180be11c23dcd0150fc11ece2f1879d839e173a3c9c80d0fc91be63af84088b031f9c40043e18f364134052434b904a1ee2052c5810696018c0528c5c80eb01ac06182a5007201d2052c06f02b61be47e880630eaa314c6258c37014a0afc02a81c3081a415c61f83eb1fa60a8c1f08fce814b01bc0e48fef0332061c8018fd100c61d446258c37206230bc61982bf00aa070c01b90c500ea1e4c413879d014a134c7b18c628c7f0364094458180c6160431f47ad804e11723d0c1d50af918fe1a5863f0ea21d4c0e48185004a1d3c3a990a28f37018c627463f80c6314c1a58fd10e1a1c041be863e8f130384015463f82b61be47e880630ea2311c62e8c3f186e015c161806f03720d446408c6909aa3f4c859863f0546310c61780c1007205742418aa68eff0c4c37a4671839602ea320c02908b9160613c8c4e869742841a58ae887c312146d2434b8696229a1a6c2d50d990d2e3a8834d1ec60d2a1e5c5810de90d2e1a583e1079637f46ca8d750e121c043aa87570ce10f2e1a583e10f120f2c3208d7d0e121c043aa87570dce19543bf46418e121c043aa87570c811e260318c688ce31b9c32a86711bf1190637386550c811dfe70386718da21ff2320c7510e9e15fc45a8bf30d462fc21e5cd9b0afe36846b287510e121c046cf8fc2869b0d2c1f086410e1a1c043aa840d0efe0d346ba8d951a6a015c1f580c90f3637d40ec837d0f4233821a6c77f016a1d541f0840d06961c34380874f0ea61e242da81d906fa1eb414e83cb069a347c664835114ea3da424187b2869b0a8c386870106fa1eb42c08641037e01b43e783eb01922b3c2428ad30ce22424667834d14e92b4e6c2890980ae3f3a3e7c70d0e020df43d685810ea6359485d8a751ed23d5c3d9ca6f0f5a057c48a808715111e861a88a748f130f84031878918951e6e69a81bf00da1d443a990cb014a2c6c569879b02be20943e081ea8eff0f843a8877f0fa21e263aa83e1081a018c3a88c3f1eca32b212fc05704bd0f2e3ab874f0ea63fe414e434b87c21d5c3a7875305aa0a74150802104320ae41a580cb20e20f843a782d50ea60a841a5820f0c821c3438080b703961b341be8633039e072c0318c471eca30dc02b878904be0d441e5434b87c21d3c16a87530542083c1a5877f00c6311c61f905700ae0fac3e7434b8e9e0b543a9829d05460d2c32081bf00da1dfc0318c47187e415c02b83eb1f9d1dfe0318c4a8eb31e8405243e180c630ec45383e100c631721f0cc810f660f843ac870d0e021dfc1be8c71039e42cc31f81ad00da018c3a8874f188e30dc6348c3f188630bc02b835109aa00e40c580c1121e410c241890898e31c34380877f06fa018c3a88c47186e3d941a88aa68eff0f840e581d900c61d646318c3f0c7e06b43bf8c2e95d3018c61d48a780c6314a1f0c7530e9e0b2415080210f9a0f823fec63b18451f3606a87cb89be02ea3d8c5191ead0f863a9874f05920a8401083e10afb0354201c4e101750f8664087010e1219740318751188e31a462c8f651ac1) (q (ReplayFast.packedGroup 6 0x16c02f805d1e223c1c74f8edf0a9e1d2c39688a50c7a3c52777c0b3015e173a097c2651fd204ba776cf2d1dde3bb431c8ef09e5b3ccc796863b1e5d3cce31e86431e6546f605880af00ba016c1b9872f06f2451c19183e2a3770b7414051b980ba016c18d8378a36f017c02e91b58c0219628d9c727217146c634286870ca53cee0dc8f3a8ef31de412f51af854246b619183b8a35708448d4c2c504bd469e00e802300523d142a251a58d7e182432951a3815a02ac36651a1897a467e20d849ea33b0b04061903aa33715fc0b343cd838e0b1c1e6519988521c528cbc5910bd546560758138a32706b46fc80e103091a062748681085212828c8c3890815463e0af8584a31b01cc0cb518b8ea61d9a8c4c7210e71461e3b98766a30b329423d51838e5e0e3c3a451818ada088a8bfc6f1066d45f62fc861ea2f71bac29a517987063ed28bbc66522eb18848b9c6e90e7545c60e690dca2df1d948b6c1ad0356010c046516b892a13328b4c6010c51459e2fb861ea2cb0c840878344a2c71a8c2fe8672a2c3110c229802aa2bf0e640aa47ad80321eb28aec56b20c1456e28986f4a2b303cc19b5157848a0d1a8aac76d0ae21d228a9c44f08f535e66bc8782a2a315dc621514f84620a9a8a6c7290bfa1bd28a5c2dd054d34060da8d00a2930e7c8a3c76d0e8d45161058152a287082c20751418416102a89fc4310c3d44f62188532a2771a4c3b3513989063ce289bc6b70dcd44d60799124a26715a42a051318e4a1cea897c311066944b607981aea2571354894c6b3101a4242893c5f90c4144962af9022a24703cc19a5121890619e288fc02f1ecb13447b243ad862a0eb21adc72506b5447638e8766875b057c1d64817805e1e0c8568816a23708040d65119877a0fc288bc55f1e8d445628b8534a2273f940945111844a443e1138714a21b173c0548510a2170354288510980ae08443bb510789aa105c3218468a20b0374695510380de134c1f651018586071c81d4233842208ca87fc117068d43f606682b1011943ee0e983b502f943e606890f7839a02ea87ac0d121e7073c05d50f185920abc877c219053143b628b8584a1d7199431250e98bf2188a873c2e307dd43966f18460a1c715fc24350e18c9e09ca86fc1bd01ba058a664c03f1991437616980ba8f5314c43d48782a1b7036406e8e2a8f531ea408050d98992023434b85109a5701546954ff7837a058c7fb812aa1af013401550d58c16434e3988714a1a302b405586c8a19f136431c8462a19b0744865c0e702710f760e983b505a60f72864c3b51f2d431603984b0a187033404650c18b62021c0d84d139a26103a85fc5770e99420e10585a7210542ee28a85590a6942e62fb86f4a16b17dc31050b385f2103a621c3a1188542be0898340a157091419f50a382360e541a0509b8eda1d9a84bc0e102f9424e3878628a11f0b4c1f2508d8b861282844c51d0a81421e3458766a10b033c28850838be6103c689840aa1031da43b3507f80d641ee11882aaa0df1bc4311506b819e0232834c7110c5d41862d0851d0a85417e28e8546a0b7094c1a250578b46021c82ac173035d414e3b883070dcd413e2af873ca09b113c2a450498ede1d9a823c31b0685411622a862ea087199439d50418ab614d281ec6030d1140e6103840aa067168c24a8594a0631694817c1730b2d40b6303802aa05701b40378f7ea04f1bcc1d850258ee20c1c20750238a6a4086375873ca03f1ba430f501d8c0e181401550198a3a1652809c39f080d0c0e1788302a023156c7a3500d83be426a805c7230e79081610281f7017540162ab873ca00704841a24ffb8aae3fe608a85429feb0b8c1544ff381f606527f7c42d095d3fb62ad873c9fd7093419f4fd787760fc27e8c6650e713f3e18983b09f9b086414d4fcb80de01ac2564fc780de3e127e2c393068d3f0e38f873c9f4f01b40358f9983ce064a7c7c4e10a1e02ea7c2c5f90cf13dfe28b85869ef70b4c1da907e9eef015c3fb90371fb240ec005825e9ee701bc26a83ec9ee3168c2cd4f69808e022a691c0d31a453d9620b8de89e97073c06984029e7f01542a988231efe04ba79dc2bf07d60f1a742c0351cfb031c3c14e0f8c121a22705c2bf07d6381e8488793078d37f606184a9007601e26fcc5ab036137d601a8de988c6378e67387829b9b0b3c37084e30d8d371e0e880e702f9371634e84cc998b02b40558cc50c121b226e0c0ed063a05f26d7cc430e9a08326d2c3eb037201826d0c38d0271367e0e183510251366e07081c9033205f26cac17d030203bc2ca48018f0a1e0a308c6111001364627085ce8c8b191432587149b1716bc3b34d85884a108c38a4d81898635d26bec63d00ce35e67f1825e8f9f0d443e78fe904b935d620287669ae716dc0f64d6d86360cfa6b2c05b03ae02ea6b0c7831a9b42b403b4d4987ee0f726a2c6030c5119c602d86709a7f1b8418646e58dca1b8c3b34d358bee188a669c0bf19a5349e2bd81669a47179c1064d1f87a602ea689c2cd03b615f2679c1db19e5343e20984608d731ae405d47e78fce1f4a682c0df02712b3e0eb805b159d3406017818b00c133f62778cc499f30af431d86d10d5d33ce16d8f7699e3146c37a4ced86960592675c34907b933862d6854299bf39f431e8e8499a700bc3c144c78626) (ReplayFast.packedGroup 6 0x245c246847d076e20ce4708833113227f607d86790de20cd248bc48d10b60eda46dc96d01f62eb245dca5f0cf21bc41d88a049173072405d43b78a0a493a0aec15b08fa12e40ae88b911b60edc48b8fcf0cf222ec56b48db88fa27f452286790de20ec245cc48d092222e446188da9173123423e8b8d1172493c7e88851971e254407d8851247708a419c4fd19f0a30025c6c47d24a12bae7c28679171a253c45dc6f1159922e645d8f8511712b3607d8334876f3f3c575415d89720edc0ae48d181f60ce21dbc8d1076d24668b18a5a8c270e241b943b7876e11f40ad924d02b648ec566815b1f0a246407d86131f9e2bc42af8c6fa4c614d2309c15b0eda3a343094acd82b623767e78af691b70a340bd924f0056035412a82b8876f0edc468c4b31193092431843b7851a05ec246849108fa0edc92c8c6e8c273e1459243b789fe0a341db84b30b261234248875108fa1404927805d00be2b3491f86130e3e23247c288d09193232446e88db0abe3f42309c05f00ba1d6c38a86570c252b363ad8acd0c261c543a0c74108f54996124862aa4c71bbc33c526184920ae248ccfcf1231497e2ab8152a4b70e7c1425259911e3e144454e8d83ce0642566c769247e195a0aec15d159a3a3292bcbab24933e145cf4e8d82b6492c5134acd82ba496492a8acc994f14548fc4c8985aa1b9a566c48d24ae49242c985a309221d4427f925b18fe2b3437b8766959b497c56687190ecd2b3691f909902b611f491d8c89194e49745668e8d2481329e92c815b24c22b3492080fb03ce329a930d1110542184c058871501da00aa92fc7170ecd2b369208fcf01f642ec5664e8d81f6079c746525d88ee195a92dc2f920f1496600d8019054202d40be5257815602a4150802502f9495607081249913157c2ac8fcf15c531fe0e4820c82bb12e42d1848d09221d44151817b076e0ed4146876702ba31be927802b01aa091c15c485185f60ae20aec7190dee11f4253801700b60174092837d0966214444c805f00ba0144637815d01f649520aeccbf196a32e46558cbb1862071c01d82c309ae02fc0ae4c6f80ba016c6448c6b18de31fc07d83511055495602e805b104220ac6289253988a0d4461a49179f9e245a928ca411f0a2912927c28902f202ea926d24724973f3c56e524985a643ec0e9801f0175491e50e8f851441491629a92438de60cd2920cfcf123d48fe16a86c8a47b1c944fd523b94be48e633c86f10bf20ec44ff52279e8e27ea90ec55f14c921464278f8510a147d628a914ca32716ac8c9519d8cc2227a8cdc06b2339440602b9100a2d703140f6510d89c2443279fc1c51e7d1f3e16187ce8aab1c8c2aa4079807201e28aac1c1233544ce2d1916aa1b3033c86c4233806608ca87cc2cd21f13fde06e8ff6904b032441245c1838e1702411c059104543862d39132a143169491348838b42220a2e6c1d50b99348e0ea91f487470e8c8aa4d1b8cbe42d268bc2d921c1342e0ed8c709a13073c691463f80aa18fa67ac06d0e9e1d440378d0b1f1634248508cf51a36345c384870124392ba63a887530306009c3a78181016e12940e980a480c702bc02f8ae90ea202cc03185d1185d40f6346903ca46f044c8bc41a78086069a7a9c2d11ea512fe33f84bf056a48d6910922f011948ce0228258a463128c250851d0836151a817c4a3094200a4213902f053d48be00d801d245b0a6c05c84a0a457190c3bc52298dde161a913c1730b31489626e84a0a44701b47e75221815602b414d80290941487e2fe8678a43b190c32e88d8a43704542a3483b9076217290cc20b0be5485e3918738a0ff03cc19c488382e647f241dcfcb10761a64442483b91a641fc41d86910d3a220a41dc8370d1e20ea90ac32306e93f1e1d28f6c90773f1c41d48839f8e220a872c3a50e8d1fce3f98001001a4392909c7110cb14846301868d0c55483e0638778a41b1c4c1bc520b9fca1e0a904c31d0771481e68281589bd313a416a86850d8d1de66f48778a40b01240925203886243a2900c431218915562ad85150aa947fe2d3854296d72e8c2188b6a904300bc410412d9fd204b28fec51d0b2d47ee306802a9f2b087c7ca50cb83a60d8c86545cd89ce17328ebc68f0c1e124c34443698b561dbc8eb422180b60dc41b482210e2a10a401546c5842e09ca361c6c301721b1244fc7210e75222644f88890aba221a44fc55f0ab6227a8fcc3110de946a632191a8842b085437a51f78d6e195a8fac59102fd47ce0db80c91a5547c61a483dca3df02c4053839f061947b60e291eb8aa604aa8f4c2e307e9479e0e182ea9f7f17840a84c85990a1f12569c70f0a8d22762d684552126151a031c5b5016602bc02d8023003e1d445698d5b1f7e154c031889ca3cb0d4440e4079854a01e28f1c69322d147860a681b0a3bf079c2ee51dd8bca055a8edc2310671476602e8280a3af1a5c3b351bb80ba46ea8eac6ed0669474e2f085cea3a3085410986f4a39f18043154c5980da316232dc7712315195e32d87030cad47360068468a3971b9414251c9892a1a222e6c5910b99471e20b8486a20b06f488251c58a2e14ca6f4c013000a37a28e1c311229947063498628a37f00d43c1914788723cce3e487869e5f1cbc1c591469e5b1a6c3b34df5882637d2778c7c305d13bbe1d285791dde))) (q (ReplayFast.packedGroup 6 0x4aee2cb842724494ae62af855b17863e145df52b78b4a05cc2cb8525084e0a342508f79010204440d752b3a5662e5295ac5190de94ace8408b8aa563145c28a8bb4a55f2c6c79c8b16a55b156c49d505788fa415c52549ef9e8e27ba815c89b205622da955c72d0cb94a5628f9294a5533d142a085430836043401552a18e7249ae3918725154949262b7828d055e49ac9508f450b5a150492485429f631cbc7d852a1803a336294ac4f5094949d605b83e4a493106c084802a8f1315042a1841b0f11464e6008bd31e722fba51dc41b0e0128062b88542929315ac2f948518aba3d1a157c51d055d1c062b88540855f15bc1114085810a11f415785b1010e214442f8a3b030a06b4100870112922804924494988fa49d2380d2a10e0211f450080870b62252251dc025004e0a8405c84a48e03217c0438701232628ec84c8f8b25292bde0ff90c090bf02d405b885e8e0328ec7c58bf31fa228046148517213216c494e87010e12197457b52a785a646ce0e983e295ef2bdc60b8c1f17c20c4c8d94fd197e611f47e852a581e641428c9c20123254a8e2af873ea543280448b528fa51e297294acc070abe1cf43908657183d49fe012818490a30abc0428850a453156c2af8bbe90a348a4428927f010e16c423e8949929219e43788a3902b64a52484c311066d214614480870b6249ac23e8bf31212301c1008850a53f1994898485190a206b2914c28d245149ae011926aa53b1c5c3b58766a5370b741fa52998ab62efa94bc55917a14a5689181aea5271bcc199529185fa0ae2428c4dd0a0a2142947cf8514a54a360f980baa51309bc32b528183fa06b293fc28d2452245a91cc16b035948a60439239088e48a4935c0b3094948e626e862908521292914c5b1088e11640158f5b82de04140d7491788fa245a428c16b01750abe04282af08fa21447ad8a011f0a49e451c815f15e53d6e23e8a0112933e145f74851855e21444a4896b15ce2bda4a4c085055e25244284ae782be3f3a4a4cae712922e1c644c0fb20a128ee27482d510bd28e6914867890a302141578851140320cc15080b9094a27fe214927e92330b246444833844e20ca428c47d248e21447c2923913fe28e40af88fc90a3280451d88ff02be3dfa157c4ff10a211f41578baf17564a1c93542af923213fc04282af10a211f494092891eb619dc33c86a30de24a1c5668966a517156c5e1528997ea25bc28b80fb20822f92940c47d185219e44b885f50dde1bc407d9280923311f427f885114be298c48c9287889a45a2942c37725070744073817ea5030cdc29b8229085a18ba93fc41b0c512146157808508fa49fc4289248a4ff297c7ad8baaa4fb13a4364527b8ab6250293ccf8512c149de7c2867912be1ba48275275971e2e1c79c8b7ca4e3199439f5261a3aa1cea157c4dd055d494679c8be4a49f1134464524d83ce065a7e8cc0712133ce45f0474385f249823a0c31112110abe04284ff1fa2129420d8429084e48fc14682891f16426c92682af0e861d0438b87530e2a0c8c1398284a49b1d0c3a087170ea61c54191827305051d0e3a1847aa40f0f6c1bb4fd1810a129420d842909fe48fc38b87531f1611f43b385a90c52426c7e88a5f180e25ac5d5926717c1470e14282af0505426e3968652a1033ce45c15057947e3ce451a4f5b97e6145c9274d3181f6065a638c51524a1057638b9080810b057404248bb8a2a410243bc55f0a710576248848d0b46021c0ae8877035e06b42cb852511760ae410c8049249922ee69880d103e6374243bc15d091a12440b8816d10ed21e6903815690ef021c43b82b91a620bec6e848778432091c926484d8e2e426a0aec0870b4612342488173051a415c0d6859701e603940ef813b0a261c1438787131eb60ee41dd81cd0802057402e805f0402051c1bc8c710cba2134424888f10c2470c446484d909a48ec15c82dd07e621e485d8876909b213485d884a82bb00ac87c8049057102162d1815d0b2e1c3c292808511762eac248847d24e24922935c6770d462e92934c7231f7122ee0ae80852132168c2cb85250e1e1c14246849108fa49a493a88bb247e49c432a8fd19f0a306c8b18c12917712447e888bb24d649327e8c47d0a063f4293ac49108fa49c446e5273843218ba936c723146949ae10c926aa4d305742d185970a26297c93692690ed6493a934d26914bd49c645d8833249949be17c82b8a4db1bf42d187510ecd49ae259862ea4d32f84603896b24cf03ec85d524d854202c40154a0581f64492419c2190c5502162d185970a4a1c4c38787050dfa144c248875108fa0a341dc8767140a02143b5924d092211f49278833005622ec428c85124b2498e2ad900aa4b33e1460e525181f64102927d24f01f625aa927cbe1208230a2042c28d0512123427f923f092211f4042924d9756492445d889900550216246849108fa02147e888bb0056017402f865d0cf217f446b4fd19f0a3f4442890bb01f62582428cf8517a50216470802b010a49344a8885101f602ec1ed912f155949364b580fb249a0f6c6a0524da176492e8978a9ea48303ec8974b8d81f614d2502c5a30b2e0a34292870f092211f442d802b1176245e52f88dd9f0a295245dc459076f0954317415d88fa056c0ae83b71176237492589fd248122ee23e88ba876f) (q (ReplayFast.packedGroup 6 0x27fc66c4085810a1a5c34a924710ee24e443b80850d2a11f446e89191679237634b89b690ef021434a86930d2e11f4923887711ba256c47f88f312c6249a46ec6950d261a5c527897901f6476c07d894090ef11f47c280850d261a5c34a924712c221dc5ab807308fa12b243bc0850d2e1a5492388770d2a24b243bc8dd16ae021434a869310ed499e379833690ef03ec43b4b57810a1a5c34a924711f2499c93c8b5711b949ee2188950a4f349e40425267a4ce02121c5c323079e1cbc1c58f9506e949e634a86971355499e349869713ad492e2bc8c42a48f1d940cb48dd88fa021434988dc9487157c521522f87ea48bc156502d8c6218ac22c902ca45f063c19c5199860e10228c6c55d142d426e0f383f4a12b168c24681730b2e1c3c389881f077218bc16984bd053606b403f802122e140be388881ea01b1cc41bc4fb3845218aa703c6011a6b1cc4933407f80fe4a02637c23111a130563b48b0697330ce419a86f30dda14dc30e873a810b13fc0424b4583be0fd2032c30900c92cde1c49214960f1cbc1c7874695d709bc8454a8384620cca507c2311a6927f62b98fb293a3156c54d4969808a02424b1c231086227444b486230dde17dc29989630aae30ea4e8c6230dde49ec29949bb846231a24d2c53121d1253e2139198928326944e884310a6e14544dd49098452473a43bd1db16cd19de4ff92248b171d1c13c86e6832f283c91792351f2a40bc0b981ad017202dc24b8f790b2e06bc18582250e0a04ec0a381ff06f20f92042c085141e4b2c0cb858b175611f433b877112123e14499467788fa3e1491a8933160e16948178173035a02e40ef83f107760c2a2c5c197010a283c96588770cee3e5495f847d0b1521de23e8085141e4b2c0cb92468cef26c459b92b91731162e7c2921f0cee2e5c3508656832f065c3b889090b16021450792cb1f2a4afc23e8877124e25044ad49098b4a223e0b9918b0dfa165a43bc47d10ee169493c4877a3161bf437b86fb0b2e05cc7c2921f0cee42544ac458b832e021450792cb245e061c0928877111e253c07d875308fa162c527884d0b1a2d944848431249614e2484c9a512122a0a4a7c47d13f92426118890891fb13a405d488f88fa25e495f847d0cee19e47c286a10bea2d1484d8a5290ef1dc47ca92bf08fa223c47e80fb246a3e5495f847d149e2bac2cf858d129e10c48978b6510ee2ab25b2c323079e0ee24a7c735129e408a5b0c73124292bae1f483a723161bf465d8cab197e31ac2cb805909ae01ac0ad83b5032232d489781bb01820b0c7034a4f93a22d8448cc073095923f607d88fc922f08c490148fd8ee23e1433c86ef0a6a155c2af92990b3e4862447c9790cee3e1435086571689065e0428a0f259648d47ca92bf08fa24640cb888f11fa25a45b78c150b4a05cc0d784310b2e03cc289853691fb3e1433c867712be17d42fe86a10b4a05cc48b8c10911f065c0428a0f25963e5447e8aeb149e223a47ed2bf08fa23f447f8aeb8b4a05cc95d49cf81e6144c29a48fd8cee19e47c286a10bea23f45a285a502e6245e32e87050b2d065e0428919141e4b2c23e8917032e2ca47c28b22832f021448b8919141e48bc0c3812525964afc23e928f032e162a48cc76909ba128401489190535162e4ef8b6f257230520cbc18708fa065c2c5859f15d5162e07d875308fa05747c28bff16ca1dbc8068c6e832f11f47c280fb03ce4a5c3b1858b16ca463490f8c6f0aae30ec0cb8073139d46367c28753225e29fc33c83230e5e17d438a4b6593aa46345b2529783ce174c23e8f8501f6061c91a92211f2a1d4c94b8c7f02ba38b44ea807316c94a5e23e8f85257e165c382870f084e4a5c96384a109d21972947d28f12f23e1433b8679168a1a842fa909aa57308c4916c0730555245e0428a0f2596245c07d9023149f11f495c4a0f804a009c916497992f2293c507843100e612ba965d22f13fe12844198f78a593011404552c586224b3295bc6612311499e1378658a4af00740454b57886225ae07d8950928310c4255488f8e7a1bac39f8f430a6618744b044298e462c5a042c941051a02145ab8085051a25044b5875f24ae4b24933888f0851499e23e921f111a10a24b5c085128225ac1468b57a5960bf45ab496b810a25049338a5f256e4b144b54429a2c218a4318842904aa00aa966c22906654b163af87710e324b1495d815b165603ec7468c06a5974b240139224a5931804315862904aa106c7bc84a0a58b1dbc2cf918aa4cf250423e86790bea499292bc52502f6165a921c47d1f092d5e37384dd06992d16527921f149925469218536929f2dbc2af8b56928311f492b8917010a4adc3a9847d129e05742cf92670aae30ec9638f85168a10c492589510ab22502925c55701f64b147d9872f24952d165a2855916ad4b1e963921f179a15645fd52c797f215645e55267a58e3e1493389412582249a933cf8501f6499c5b852c7982e258494bc0fb18dd253e48b8085256e11f44a78f85252e4ae44b48b6f17be03ec21892c58a2a14da95cc50925714a5e7c2896b01f6408c5b79267886214e24a7c917010a4adc23e850924ce253c95c9277a52e2ffa933cc15179a31c44ad494f929e4b0c5ff926717a1253e93b894ea58703ec81152c18a2a44f295fc42109ca128295ec7130771) (ReplayFast.packedGroup 6 0x169497e8598802b005452e8a3d264a28649318a2894bb4c9400a9379144a41bc5098a490a2e29749a48f56a71f3d1c4fb538b8b6a175a9bcc015264a4e2c513855f26f20c8c9135379a64a41bc00a9379144d4e2e992937d9436498c51551d18d2623069a8902f06520cac8b04015a0de00544608bf6a10309a432c50218ab22f9a496d38b21d923066148c0d125a2dda00ac015118242042af90210abe14cc216873d0dda1c845f88601263542069928b8a91834c945c29263176500568379081002a157c4608f4723a22b142418f39154947462af8f47151123062af88c11fef0c8c28b91c5085a14d4079937d02b642a47a68be091830c8c2af8517238a10b429a80f326fa056c8548b4a802b301c9c793910a2e3d340368187074e4e4c2ad8ff711822acc188872506ba0ccc19a91d1007a00529c9cf4715654e4653e8b3f1e8d4e3e1918c070a2e2d742418f4d02b619e4378937aa71b1a4c8e7537b9f1a006c19a80f326f64d4259fc55b167d4e2e2ea83f4a7131a4c3185385873e0562840d389270a4c945d5848321014e269928b3ca70f15745995385a64a2e5200acf570dea3d340e085ff01b600529c1d2931e994e067a389e8802b058c3df8014a6ff3d1c54c53798a2e4de48e2853502b610b4079937da6ce207c7c6862f00364dee3b29376a6f33dfc50a848314bd4dde0d581af019602329bacf7f16ee120c61453738a2e3d3251cc48314714dc639e86eb0a65434e38c860121a54dbe1278630a677181c302933aa6bb111c9ae536da6ce1a64314862b088e086499d535da36e4d74315536b8e4a1c8454853698b621a6400e808308b233629b3c7110c0e3e329b2c3b906524cfa9b1c72114b541be837909502e64c5c6c850958d32425485052d9a68e4b62837c44d20dd4c9e0128527264d4d8601082930175054e8668152a6bf20cc99fd33f26754d7611e933aa6b3402c7a38862a0df4c5499284ff0eea1a649ab85b119b24d6494381ff20de1ccc9ae932700b60e7c0a7819d0c521c447c6535d8b621a6466c935901064c9c99d535b8e4a1c8456053598e1e1c4c293862f02de207a9abc6050c514d5603884b0a6a716bc08a8c4b206a06ba9a8c8331f194d3e51e855d14514d362fe86a30ce94d2e3928738a69316dc519534789ce173a9a2c6590ca609b43645343947e16dc51a534188da195a99fc0b1053541be1c4906ea67b4cd41dc533ba66a00ac99cc16f1f194cde0569034a66b0ca4195802a94e31c943918a7099b33364266533385920a6a998c24f0c593f860808fe103d94cbe376873ca65b166c273932ba62e173a994c45508361282993c7190ea60ca43038714947716bc51d4fa98b5e16dc85485d902b63ea2496c48312594bc62d792f0a64b113c991c5af022a15bc2a44f019e1a3c042548e7097ab2d940ad8f95215248543988bd4a6431cc413786010ca94c4e2ab85488de7144c3799312a63f120c255531d8d260572575c73115d52cde1e78b36a6374b34316502f8c5240bc31853198a261502837cb65079e066c83782c9080d4c5e05a81db06154a1e34c9286a62b1c6434c8b60a4a349445fa5313a246151a8efc72f1f2a477a51dc57114754c460ef83f2a45f0b8c917512d866e0aac038912ca61f03cc986c1df03554c2e298873ea613305c2188b70a60f15e4623504181e64102982c2e321354c0e114862ca6030b8c36a52ff8c0218b297ec5a5032e1a6484a52fba5ca06aa97cc2a506714bde1188622a5eb1c9456252f38aba2f82978c557147545de1189176a5df08c487552d58aae1cfa94ac7230e7549260cc817e96af1a643144085a5b22d5c0424fd193762ab2042c08525b23f4251dc1150a911c062b88c428cb71a5c8c540858cb6021438088dd0b5a1374252842714751c06042851d0b42196c3808a3b24491c06042865b0b4214742598700a3bf0e4490a465ba5b22d5c96c865b11b9475611892d4a0af155c2ec465ba0ae196c52492d9147a11f479c8a328cb7196c04292d923a921de398860d0e29196e042905725b221dc92492950cb610b4874894b8462279a32dc65b0b5a15042ab847d166230348ef894b1e72251290dc5af24354b9e387870525cd3e367c683b8a3ab16b426e85cb094a109c90d5057a3aa4b645ab9056a5db3d1c55d465b8e361a542d6865aa3ab4b6446e808525b216b494a844b23a94bae3918bbc90ef4b6443b52e98e421c8c5ed52e784e219728eac5410a8e155c8c9c0f323a921de23e887723254b5619b92d50c454b96079912ea3ab475439e52e38e422db2970c607048218aa96fc56f0a814b7621690e8a5b70e3452752d9a5b20abc04252d9810a14742d0856f0a824b5e20d9224a5ab10b40798546a5a7155c8ef52d18ade150a967d12f1e8e03cc965c5570a854b1e2d0851d25770134024854696fb15745be5299973e25044db52978e2e1d4c191872f0e2941be837829a968b0b745a2528f8a322e02940c51724f314545dd48778d2621da939c80d0fed491e2fc91f9131141be30392729eb341bc19949ff94be278461489ff180d2d863a98f5896af140c46e4a4f84de2d824ffc55f12f308c47a149638ab62f224adc5b717a525061189126925b3ce45f349278196022248cc6f70df6194a47fc55f1495021604284ff11b923ce38387110ca5237626e84a290ef))))) (q (q (q (ReplayFast.packedGroup 6 0x28641dd8115261a0fca117c2e318d2439c1fa822f078631647fa497f9f561d4c2d8931b261e25fc50483bb23be0ee41878c4b212b08c48964a01822a2802625c9931382271c28c872b23f217e44f04a098ea616c498d871714120c8c397839123be207c50c83d91f2a312c186827c9413282484a8311265e0fc284acac913260b8c11883f303be0ab403881ac941329d458d8b17212a2caa4bfca63141225fc51a931d035e01c47fa531d81e6045485d8a26a6371a540ae41978b4a05cc98887050e263e3400d8f9526ee065c98b85cf211e02b41c8808d06f204ec0d6510f8ea6443c7c65315a4861662987d30f0b4a05cc988871306173e341dc801b00420b4c18581978b4a05cc0cb8598a62316940b9932d20614c3e2bc8fb10b4a05cc9878713211e07cc98b81ad09721662987c1731ee240c4246932aa5274a4c2c252fb8bf219d2928c13d028206aa910c44b264535062788d409943017c65050958bf230ee1888519090128663a98f8d004a286252ecd8508e1286601485272221213621891c48c6b10c48be4397863a0e5c61d430ba0d63d2c0d64015802a05cc9108a5d212a488400a81730b4a286498b830b0c6a423c3898747a68e166a185ca1914ba16943a9884d0eda05cc98b85cf017202b4273830b22de166c1fc87050e8d488600a8173063a41ba1fdc5a502e60f4c1fd83f9231645bc05692210b9e42828e8d10b226b035405c830ca0df207c08983449f8309341cc8c36816302dc288401581621cd400a8fad863a28a61cc90ae816328a46148fad0162297a514ca2917ee02c47d68a3e945328a460680b11f5a292a514ca2920de005418e8fc0a1cb0e54857506fa49628a6058906f089a4c549b48699145213fc3ba4a298c5218c4302933b14524d0c777506fa64a41bc00a8b3111d6279c5d8937502b648248e883bb21ce30aa837c0b1264a41bc7d68a26a0df02c428b8fad142a4d0c7ab4fad863a0e6c7f54ca7849a18b261dc81f067d28a6121933e925b047412b834481630cbc514924b016123861d0902491bf4ddc460c047035d02c652e80b102e628642da93171dde44d431a908f0e0e23043ae8fad0e8e05347ce463582e629742d28a190b6a3bbc89a83230e5e3e349a8801b0eba3eb49bb81470e8d02c60588a5d264a18d461d8ca70c021cb449688e111be2a9c63482290c561d7487248df8c0241bc46f848309563ce4216862d0452458e6348aa491bf2a2458089ab05c64d240ad88dea0df2dd42419250994f30ec31a80b114ba4c9465392fb262241bc28b916318462db44ed8b2715824dcc171815b26ce4d228b1d30f0622458a987d14d22c72b248b18a88a603458431452fba64a4c9c0ad88df20df2fd45f889c716361a8c9804ca78d324da4226935726bd30ee52e8ca70af230ea7fbc2770cb1329e3a98a5d263a16c431a80b1264a305497d815b11be2fc45c58aa7177a17f43948ca691bf42a45a59373170518d60588a5d0e6a4c9430a935d0c6a18cc300892d17562cac4f088df184e2fcc56282e30dae1b549a483f507de19a40ad81e903c60f0c4078f731efd307e29a930f0bb1238652e872d11c124b652e872d0c024c9438c875306464a5c993816f26361d743a391df0a4e0d846c2865891c3180434c936920dd18d69ae932511c22eac59589e1184e307c5f98ac505c61ca428b86d70daa18d48fc48e1a6ba4c94470932702b62eac59589e1184e2dc45f982e3125a3fda470c69926d2113431488e126754d7697d815b17e642a45f05311967a2e2c5d28baf22c7120c8b151f58772452684780a9039a45ba847d08f07712e16229862c8163297499280b107162e546038ab3062245243968bc923ea3012058cb8526ce297499280b11642273497d8c0b05c64d245598323264e0ee49a88a1907764c447d65349862231a41fa83350452077c079862b0eca06aa993c3230e5e3e340149326a5f74d9c34993510c560c3c966502f8d463012058ca5d170a425434c8b8526d240bc9a89135088e0c8c05780b107ca4d9284ad0950b6a3bbc89ac699205e11649b64b8594ba4c940ad8173226a1db498a8c07170a056c97d513582e6056c9929135180e4bec5c2531ba2d2110c29352fb96ba4dcc5f54b85970a2cd47a6851916f144d652e87530d3216c40ae8c0b02e64da434c8b211186273499d8fb31e6941be9ae916894bb4c948378015145229745128a49243a4c6a810c9eb10a2285a52eca5d264a00540b98a290b4a28642da8a27226a289c2af85d89f5b4c5c8b780ad0b9d2976992937d145341bc9928015145230345d89021263528a600a8a29143216d452e817316ca16949928fad0abe176489ac1df226a06aa7d6c5db1532077c97d4a5d802a05cc8378a2916ca4d9c55988c306224dec1998329065608a48b0862c945328a47d68a5ca65f4c3c19a531b82e616942ee85d703be16d40d692350b313eb600a8fad14314bf61f2830a9f5b4c945d885b52042175a52eca29181928f627384a0945300540b993670b4a41bc99287190ea6286451e87750ece29747d683bb145226dc58690e7175d3eb60b993171f5a0c2a52ec5a502e628f459089cd18160b8c1f783bb07ea0c2c0ef80ab22dd28f69b3869323824d4422984430e260ca41958f790942166a514c55f265e408c0799377035e011c98d4a1982e6) (ReplayFast.packedGroup 6 0x26c24b9c1e306463eb48378197832e2a0c2d78fad0bf2078c191830f0e264754872855d1381065e0f1831d06463eb40cb89750aba25ca0cbca8312823eb40f18323063a065c59b92f1244d2a0e6038fad03c60c8c1878a83242a4392603cfad03c60c8c18e8197255644ac8104bd58aae3d1a4a0d25903c7078c4a08c06951b16bc4ff4941a6222f544a081e3151a2f24391904309fe302a8fdc60b23f54c5696e8548a623065c0f18c0c97ab078c5ea8c06a61f08c43104bd583c62f549878faca1031834840530f972a26944e6530d90ee00aa979c51f07f53ea6216931897ab078c5148a4a945f3d144bfc4450a8d078e0f18fad25e63ea20f1cfad1f5215742ab8a2f17aa078c2d7897f0b5e4c8c08a922126a6150c4d1815b0a263d324bfc55704620ce487480f312fd26367a3898c9f5328bc7d6897920162702517cfad14523ea42ae8a2f1f5a3ea45ea8a29261a4bc62ae92f1244210b498f8a0ca61b3eb47d48a29032e4aaa7d4cbd51452078c7d48a3492e73d1c4b952b7870e46663b89198a557157490e8a16a5330eec57552158aba157c4d64bd583c625047d6926917792cde9a789ee93ff08c419c833301e61bc45048546939f299495589e692ff10b42a449418a3a4c421fdc23b04964cfa1c5c23b049600aa18cc73104de182c236865883c73eb40f1838b0abe27fc18c83fb079e25045f992b707122f524a0c3fb16ca056c4bf83fb16ca056c4e78941147e145c9a18584939f3e543308665166e1cc40ff909518450fee1fd855f21ca273c4a0934b13f5273e8728665242a08c44dd9203139d485651f8a63109a2b1627f8a14863327fc1c581e302e62d941dc881f06320fee4f08ac51376297a18cd3110dfa05cc5b28fad0abe0fec8728941063227ea872cf4713250fee0b98b651f5a19941fd8a631d572b2460fc9bb13c90fee7ca912d060e0fec13f49ffa1ca078a1c5c1e31f5a00544db8bab21ca289c94c89bb0cc22a641c58ba48e8b08a47c441e39f5a065c0f187450abe307c4ff92151d56213450a84ff24e2298a96cc47d0b0548564e389a5147d44ae9138f47134a264a60fc745246e157c60f906f9e8e2b1260fc55f0e7e19945958f47139f2a2427f8ac891370f9416d82d70cad1d164db8745144e08c47a188978aba2e0a3a2cb8b20de056c8548b8283c73eb40b9881f03c6157c3a2889713c248544bc8a5e912f3eb40f1855f02e616947c2847d0b36428428985b5183d1d160b983b90b4a423c98b81cd2062273c0d541e382e60ee41dd881f161a226c4db889717561d1454c9215144e08c479a89411f0a0fc41f7866103d2078c16f912b25f51d165d581730b4a0d243a2908e9f5b065c00a8c1d032e3eb44f3438b879e0e24398838aa12b0e7c8124fada12a3eb40cb8a65046207fc6348acb079e0e248a58406a12b065c84a89e6a55726ec5655095832e30a40cb8fad212a29945988bf70462477c5bb8f3509fe30aa84ac19724b242544f352598e264c4284ac197185205cc1dc81971f5a00542d2817314ca425492c831108fa2b2c85083db1b2148561c08c36a3b70c74872512d8ee208ba817c7230e4a2a6a4d2c23123b626947a14eab8abe3d0c8e2861d0e7d261e7a3898693df25e44f74c5989121fec3c84b2b8862480c5958538984f0474125834496e317e424049f59e8e27d25a7c23121d214c419c47ffa5822d3a117c69516c1065e0cb822f002a30020cbc22f032e301a242c759100a16f21c5cf952429065e117819707161ffa0cbc197045e1214546cbeb23be2d723ffcfab0ffd12161178fab090921660129338890b16c43a9931b164212144e647ff939a2acc4dd8a4a890b292c62c8c0a872f26ec54641978b4a05cc1178717002a065c3b6839723161214988869f0e1e1c4c75583b91f1a0f4c1e88f95004202ec24690a109de13ac9558858832f16940b9822f0ea64c440cb871326360ee47c682d300fe1ffc97e9361091a428427784eb25ce216697d902f18151ffe0b985a50e8b4c5c98a448582e64c4438983b907a61c5c3b685a523161d4c96c8745214212142e7422fa49608ba240c31109011df61188d1a890f056c0d54319946a1cac52f85f910ba21642bd81732622144c389851d1f1a289c10785590a663e1437a8431085e10cc18c92fb0efa13543ff84869433156496047458b624c6a242c1ff015a45ba117d30f002a08bc2428bef16ce305c89c8bd2890b08bc98784851f561d1450c930d23be297c61382310ed231a45838ac494331c5c50a8b4b16e226ac11890a918d243a40ad8a89085a0c8c3978a3b14311d167d58485045e4c3c5fa8bf3138e28fc5a88769046231a49018aa717161cbc3a24b2b81e608a41a24485845e4c3c7d58b2b090a44b44d5930d93c244e44e0512d85c644b48ef914f14bd477e2418f84a25b285462cc2311e6912169878fab090a271a595cb01162e2c6c89c8b2a98970e6c3a54485947e08c46348484919f0e943a5422f919e0054987822f02b62f4c8548bee941310b431148cf845e056c98788cf12ff270485489c6919f3eac4678a3f215228d2467c23118d2121485483f31549121655383f38e5e0e442bc874a845f25fc98780151f561d4c2d8931b094e1c5c5928a551836305c4eb88cf17a62fbc17185b70a3216142c18485045e2aec191872f23be)) (q (ReplayFast.packedGroup 6 0x147c2a352658d2618aa92cc111009d491e93f8298a3c3076c1dc476b82e21daa8eac2c90539464e1648298a323013431451838d2644da5efc219053d2eee18e834092eb2eec4ba8bdea293106c015512b88363d7a6adc0d9025502966ad80a4a1cb109c24f49b1815226c2846c11302a941fe16d86cca0e7154c882506f95fa0ef45655049a07a08647d549f58b4a14940b889f5171328f42cd49f58b4a27d42cb84a102e23de24c6c98d24f22e22821c16d0b2d40865b7810d02de03c40a181aa9ff71cc460387149fa300c43c14fad86f203ac38a4fab8d760a627cec62b0e22181430383450217042c0154dc5863e0c840154d1fa6b61cf2603c325180d309e0ec8156980f0c9c0154bb9a2ca0d1418f802a970f22642ac88ae82d305a408281f303512dbe2d78f45005604342a14b4d8b564122595c1b1035e07cc0c24b0795ba41b45134ac582260d1a549c71306e91fce02c87f295071ccc38a40e381c6039438a4a578b5e47842a14a2f83fa4a32514c5b11b8927d62d285949303180c3489264910701f40d6476b8a4a165a2efd2e90e7513ee1e88d1e89e716ac8c344c9808a0232261c0170046017c22e847a87f74a545c1439b8dfa177a185c665175d08be25b876683ef07dc3a980150b560c2c38d87730ece08bc34f82071302143c8b7817309f508be4c08753002a16ac38d87730ece081c2f984c3099228dc2a081ad0a3a13ca0fbc30b03ee08bc00a85ab0e260fec2a19193045e0c8c0fb839b244d08be1fd830b0e3600544fa876f045e1dac44149f583ee1cfc0fb8665169a1cf24f7c73d134b1c9456449a3a19a06aa42cc6610cca295a0fbc30b002a16ac1fd885903ed261e0b9859a83ef0c2c38d801503ee1dbc117876b07f6220e10084fb802a1dbc2d585f3146e13ec2e841f783ee30a418581f707360fec00a85ab14ca252c98a839b03ee29944a5907e8fff1c142a0476b802a14740b98f8d0052220a279c75d09e61ffa0fbc3fb061600542d58753253a1a7c0fb8713098615020fbc0150ed60fec8c1801506161dac2d58753253a0fec34f871b03ee1ffc0b9816b09e526062b58014910716ac441908d0b3525de05580a907c907de00a85ab0ea6423c0fb8a928fff16ac3ff81990be521663898ff887f700542b5830a87370c2c42c831d02420d041c08753002a16ac38d876f0ece0c74090834506820e6c13b83fb0a3e151c20e84190e661b6432b485990b20c2a4bac483169121664ba8977002a0c7409083450b5617bc42c81b1008a08ec04680ab053525de18e8121068a005497991fe92eb005438d85ab0ea61d9c34f8859863a04841a28859002a16ac613897500460fea4bac23b145e0e2a3ffc4c30a910c2e18587ff002a081c84a47ff861625d44e787fe92eb0054447c773040e2382426c39320490c2e3ff830b063a0c8c426830f12ea27d2426c84d06160c8c18e86ff0ffe0054447876f045e268c4bb8f430462261c8e28f47086226024bbd381086226948e28976934b477c4f749a38ea600542d586ff0ede1d9c1178b06911f0c2c191831d0ffe223c4bc8f4724e2263a447d271271d21361858323063a1ffc5c38f4712f227aa185ca290ffe0c2c5d58b6f002a1dbc2d587530e3a1d9c11789a315062fca185ca29111e0c2c4d289c7109a13fc4d549a58ffe28a44478b2b177221344d28ac497731ffc514888f06162cac4bc8a3e965700543b7871d045e2cac5c8c73d0e462d2a447ca29172226dc3ff8979144d0c2e447830a972300543b785ab0ea61c743b3822f13462e2c3b7871d045e17e48908b3c934705cc40f83b913460cfa5c3cf47130528a63ff8a29170e49c43ff4b8794c625e44f24b6f94be25e44f04b4f87160cfa5a6c72317c92cde062878295272cdc0d649cf8e7a1cfc39187250cca2a823ffc7ff1526273a59bc5ab09921d9a4e7c323063a273a583c3230e2600540b990310b8a4bf4055820122dd2a4e00a87070ae529164f1823114c127f65ef92c116dd23861e791908fff27244708bb106161ffc4268b76861700542d581730615268e1c0914891c300542d58753253a1a7c4d1820711c1268e5228173134627f45d58a83a61247124fecb4d17724b045c349a3948a05cc0ad80150b561d4c94e869f1f562a4c5418b07109a268c506823118d227f453c4b07966626b450b8231270527f639789fc95071464522815b002a1dac541884d135628544dd8b0715112a4e5a889c71716245c51f4a839e9a2cf2522c0150b561d4c94e83b91f1a45241138b91252d28de0b59316911f1a5400a876f02e6223c0108f8c911f16ac0b9888f07723e6c2e185c521b92886396857289e713cc2e845738ed615cc7ce49c989fa00524d8c0ad0ba11ffe3ff8bba935f17e48fc498d8a2e4a3a282c6a325f50e5e28284f30175065e2d78542802b065c00a8397180126262fe867492e73d1c54d4941885a11ea1cbcfad032e00540f1d26917a5065e0cb81e3063a0e5c52289c906463f421cbc1e30e260e5c2d78ffb12e50e5e4c689731f5a065c0f1832312820e5c4d7898913861c9428b9246872f2d3c1cb498d9f5a17e40cb81e306460c7418789f114361c944a09073146d25ce7d6819703c60c8c9c9419783c61c4c0cb85af1ff625ca4bac333046226320cbc19703c60c8c18e8fad12e6157c5108a931376) (q (ReplayFast.packedGroup 6 0x508651987170e362e0407d89449727255407d8b92a7a71c6438b871b26772e745d6865f17454bbe0ff93849c9f08a48364bc58cc619949e94bbf8e321c6c5df8b978cc619945cb4bbf8e321c6c5bccb9b127b19845d040ff81fe1c5c5f3493b85ea09ac14240ff81e650842af85310aae1d8c38c875b0e362de45df815902a20e3486681ab127617cc28584fd03b204e400c87ad011631546968d031c9e323441080ff12864bbc49e4bbf8e3250842af871d177e19949148a2d040203ec49e4bbf978a28c410080fb12852de6a10855f2846142438c86fb0dee2efc461893b0cc207cc0fe8bc109f22de499d80baa847157c2ab80f30a1224ec9fbd3f702b205441c690cca8431c6c5c1541f819a06c25bcc6bd265d24ee38d871d127628ac07d8b78a83b1c6c38e8887105a03ec425541b8a9e15346f3541987264662a0bc0e11a45505603e82b89b171c6c6c55413846245d2a08c2490d3618aaa07c5ad08aa1502850c495214147860ea91e0a81b168c2ca4e1580a6015402c8e1486f70fac15f837aa8171d940d653e3a7c60f124acc66512b13f8606c81b71fc150262cf85ab02fd4eb62d793aca80f011483554058096150299fc69b267d500e34c8630a80312e4021906aa7ff03840728596a7fb16bc2a34d6d870235b29fdc6b71c1d4fe616a932ea7ef1d8c0d553f58586098a915c49108552a4e3828a92a28f1a1414d4eb189b248aa72cc035082a12a48a380bf0f0533be16a82a098ef16b42a44c7398ee33bc0c78c7298ef06340c48c769c9f393c0c681891cb1393e727818f1d611f6e16d86c883df07bc3e387daa7e70b5c14053f181ba04aa9f7c0dd02c94fb64d880baa7d7444414c53e989ce467a9f3c1b700c14f968888f96a7c71f0c17353e18c7a1de29efcd6502ad4f762a78560a7b7105c2688462a7b307540be53d78fba20929eac69b0c514f4e5fc8b970abe30429e8c4e5084211c28d5c63b23561f4c4098666a79f3ddc231800d801a4f3600986a8a797106c51e5273a4e61aba9e4c69320a54f1e26d86b486bb015402b835ca78b12547b853c3973e15ac60053c189f6374420453bf82360d1a9dec38706ea0de414283d5060a35929ddc0c71de21e0a9dcc1ff21294ede0268258883f0e6420f53b59b8a00ac08383409ec33d1408d856f0a89107e349824d10663d843158343083e012c083802a86b30d641ae81c302554ece3a885a502b94ec6273849ea4f31c7493c53af8c1219529d6cf450a814eae0fc83d7080d4ea612693a0a74f12742ca52ad85a60f9a498d2ad126141e6183877120f14e96327847aa7470e240ff840686ff0dfc7da53a186fe35b29cfc04d2291421625c9084a73b016c99e80e700554e6e2bf8eb2a41f0af49075399852a0a2400a53978392034c80b5395839205f29c8c1a50ecd3fc60e68ff0a71f06740bf53118062036c0c480c502ca4c443c15383838a15346ad538189ae343a905c2d1017547f6268841708c135862548d609f8717540dd916a9edf039c69147a980621ea2788c1bd02553c162008766999707146654eef8d0a48fa74ac0cf09ba12e4045801d093d2e1e2d091fc8cf719ec2504899817e3d9231fc0c50c7e00c490543a391320e8a452c22905050e8e475857900b60e8c0aa88a391320e944754899915e49a446143a3874622bc44c83a5201623aa44cc8c300be016c2ae88eb1dde051c2a6854b0baa3a521d1c899115e1c04461805b1146157447583a3022a3dbc0ab48a3915e02cc05785cf1e0a228a44cc8af01e6230c85d88989147017c02d8e9f1e22153c7834889a25e218a380c70511121c0450088c3170e3f0a380c7011ede22247e1855700b60e940ab48898e0222247b788c31f8623ac2ae855700b6212c0a888a301e644bc452873110c522267e188eb0e0a155c7fc88889f874e047e188ea9e0b017c02d8f050aa63a729c0c05f00ba1cb446b8579074a3c4c782863d1db94df61148280a6f71c1c1dc5379871a0dca7fcc5af1ff11c06461870124d222ba9bac6850941057e0af90a8a6db16bc08a92d09147017c2ab888908f6113c8ce88a290b719bc363470190b61c0492588ab1126230c1cf90bb00b603cc07d814f03fe20ba380c70111d54da622791c0a6cf155c68f5365873e055a884c731070246e2400c03322122002180c6970ee20c04373536181160ae29afc69b15a618ba9aec69322d3113c8b448bd9112224c2ac88bc9453021c51449878b4a261a500c5af14014d5e34d88c8a08b1a648224079818601e2899c68f22651dae2d2876aa5c31a6c97050898b4242223fec0cf0ff9403e02a900ea1071dcc8414e0b8372382a9a8c1b71ab544160369104a69f2d3400a52f9a5f20fd29a5c2fd26930914143533f8492473a99dc26d0ca94ce6314883322c14cc609c832106814cbe0699070a65b15ac8ff52198ad648628dbc327064a1cc48db8601063245849988c06a65702d405b86c8a64f0ddc13b837ca63b3c442a98f04a63704cc1bc53198e0a1c1c07853178c0a112431453158e221c0c1bb53119ffa1e1a984c1a9219a053a97ec64d0e294bce1c68286a5e3076c1f152ab8e621962810d33520414a3e28e8521030940862d78f45204200aa946c6b70d7a0a82837d06f166149fe015816f26790bc615c82f1054149e618d90d4969b1d4c5a652718892) (ReplayFast.packedGroup 6 0x38dc0e681db1c5a39043cc854d08ee38fa693c1b3016e02d40e881d91c5639042698e3d08421a1415084a5074e349a9f1c09720e638c40d9948f1c6e4f8c72081d905d638a2a47c1db1c824f8e26993d11c7941cea639073228f031c7085073a9a206cc05a8e111c86014ca6794c90f1a39043ee94d31c6e0afc8818e3d20e638a40e58e2d07d61f94a5882a31c8a087c8a35073a9a6390ca648e41291e5344803907327c6391471681c921b647b461f8e3aa9a75344803948f03ae47ac7148e3b20e630fc72251eb8366075c0e981db1c52436c8f58e40a9a31e14a678e10a9630b04a5854cfa98e53360638068a91f3314717948f298d53160e581c92989523e70880330692031c3c18785200e533471a83651c8638a463a93e3291e38aaa66c1d703a65316a628e28a997523471b54c983b2076c0e78e2927c638b2a60c8050fe944162a98466a0e744140e690731c594416882806d1c560724a608e2ca20b384471b82c7298238b40e481cf1c56390426d94c9006638bc13a9105018e38caa64c1cf1c82136c16380550366400406394c7a98638caa60d3e31c8541ce0ed8e4109b6074c715806d0366384406294c120e54f8ea6193e2a98b313c71553e3a98a391470880c51c6e06cc05a8e3305360d2480d87930fba3cec3f283a705463d4a14dce111c6e0fac15f80c5198a38bc01993e30546087c61f8c33053638ec31986851eca38f2a62ce11018a38dca618e330da220943ec8cc520c60f1471754c384f238d2a58c6d105d9441603681b32962431a839d073220a38eaa60c0b7015202bc16382c11c6e38cc8b881d704f2053a882c06d220a431c2a680351c7e11d471c54bf80be4372a5ec6391152119aa4dc1db293552ee32794b989da11c2a5bc0d51c6552cea598633186552d60eb8138a96702547b294b18066529a132ce2f287a46aa097c1c300aa0d44097903b20ba419c0078264825f0024005812e86d706dc0dc8e2906d638da7f1cfe30f0552be71e93d11c7552b61fb8d0aa957076ca54c685287750ec2e84d499a9238d2a53ce3504ee38ba7f4c66f05410046008801302563fa412f47f78fea1fdc7be8fd90256003c12f54a5874e528e0c3817ca93f06e415f83eca8a3527ca2894a1828238d2a4fc1451c6952767f182629bdf0af46f78e32a937138c8e95451826604d4a2850d7883a435aa4cc05d18da31ac1e287831c5e00b410b80350056107471c54978c7a390aa4ac00f04b9524e16a84e90d0a1b32a48c3651c69523e0e48e2ca91b0d8471a46a980ae1e9435485810026122aa45c64309b240dc8338463002646a2a44ce3925af12cc96b46ad8da218ec15e86aca8d718eca358d798002002c6bc54878bce173aa42c0691c211e8e3d18e288fcf1f9c12f4cc584ee38d2340c4d91c8a33cc34085071989520ea4181411c59520e0da90cd1c5552063688e33059a1f320f7c7e507d606e40f7547f80fa06c257acb2715ea0ef45604af395762c941de8af2933326844c983bd133151f63628286a8f72c34590855f166151e64f39215a42a27320f5c0c503d52c2e62483eb18a12486585892101f6281a821c5a5208551de20990ce98232dac6085475834251baa39ce0d1bd6190c6bf5471809a117240bc0bf102d51be0218124a7ef011c38c871b27ed51b60258124a7ef106c9fb46418e321c6c00d8640a8d70b146db4d73837a3df43df87c7025635cc0b2541b99ba379465d941b01ed37b6a35863b0c7a37b2a35cd830c7235c2a34c14b1899519e09880f0a8cb4784042546382f24822a30c72d275f1adc9d7545f80221182a2ec1fb0be5516e076817c95bb2a6456e83bd16192b965728aa5077a2c5a7e3c7691f8d4fa634582c90d761b9a2c4c38b068512ee25d858927d1516611e9210a8af11cc3145455862641b4a29c6190de951460ac8da102a1513e1378284a89b0e0c823544b88e6194aa24c26f050534c60398d30a88f113c97f5445849a4e32a21c5a70ad241323a1c69b0e85510617e8258a87f0bf437352138e0e484aa1ece2f0c3a38e2a1dc5cf2873167c2cd5437831607b2a1ac26f0cb21c441ba42ff90460bfc8aa502d8d3240b2a19c5130dde28249fe53d9848a2b12822c69702b92b4e2d6845515a641127b8c0270a463dc49ec8594a8630a34015817b26790ede34d845b076d50be066808aa85b181c1209044949b50b4512485990b229343318a50a85b10c45094f758b223dd2130c21104c150ae3788332a8531fbc401542782e62d92939d27308cd50960338ce799ce47f2a10c2070be5507610880ff857a097a07bc0f701fd22a6673806681ff03cc2ab8159071a054407f8d3d115206248668d14a7ef12f422e4bd188f624be06784c51ed122a607f8c650062019c3c587c701fe34f463280f30aae05641c681510e364fdc8669421125e34542af81b522d508b62398dda81ef1c5ca0e80ff0e321c745e494250a62157c90e88a9115a2f4407b80fd0c4a187c11685fb0ef61e1c0338c64a84b03fc38b871b170236e41c69131151550762f3941ca8431c5c38e9420a83b507415d82010a1603fc27e942508e63da46328deb193a381426b80bf0fe607040e281c71a2a33a46e78dc707b24332a12c0ff284a14c46ed54258ba603fc2b087eb0f16376c632803f00cd507610081fb283a3d22a11c38d1b71)))) (q (q (ReplayFast.packedGroup 6 0x39c715806d013e40ec0f280b9004e0dbca458e3a86df11c43198db685ef079405c80ab01ce38ac04f801f012607040df8e411c6e33cc16b8e451c2238c417b8eb11c750bde3e794be83cb007c3e785bf017647ac17b8e45003e1f3c2df80bb03ca136c7208f491a82143488641e581ce38ac0da86451c760dbc71e81e50c664f420f2cdd31c62015c0738e2b00da027c00f87cf0b7e02ec05e9091101a1d643df86451c760dbc71e82f71c8a079471b80d7004e31741a483e7074e059c2bd84a50cde1abca408e428c8b0bdc722801f0f9e16fc05d80bd1ba638c40738e2b013e190c26c86b486df0dbc71d82f71c8a135423e801f0f9e16fc05d80bd03ca38dc6e98e3101ce38ac075809f01ae009c23886330d5250ec720436f85ee39146e98e310c861b3217bc0eb01d231b463587d305ee1a0c38a42f78b7e191436586cf0f9e039c0f28e370fa61a1471e801f017602f4715809f01ae0dbc1f383e5074e0fa417b8e3305da1f5c7fe915527c519166358c6d01d203ac3e986851c7a18cc32286cd1c751f4e00f87cf0b7e02ec0f28e3701d603a40138c6d18d641fc36486330c8a38ec3668e3d0a0e1282366c01f0f9e16fc05d80bd1ba638c40738e2b013e134435ad2fd279d1aa602b806d038231743ac83490f7e0f9c1d391548b7f16fc6e98e3101ce38ac07585c11c8a137c27084dd1c7639042ce8e3d0c8615fc70880c51c5a050c71f854b0fa62eda2dfc1e51c6e16fc71a8363290516fe0738e2b1ba638c4267806d0b03027c02b850fa076418ca4241e59ba638c402b80e71c5601b4074809f004a0eec0df81e50b82143c26784ed09de13a43d28e3b1c8238f42c0857f082e16fc245450f83ca17040738e2b037e0eec6e98e3100da03ac074809f004a1f3c6368c6b0a1e18cc3228e3b28d61ad433786851c8238f426b857f0d511ad6a54946a8a1f079407383bb01d200942878e3d0d0a51aa287c02703ca1ad4a5c8e3b0b82039c715806d013e06fc6e98e3100ae007c3e780bb0a1e1e942c084170d9a1f3c337848b0af6174235ac1e50b82039c715806d013e06fc6e98e3100ae009c07480eb003e1f3c05d850f0f4a16041dd80251c82201471e857f28d619bc24584170d69201634284a50942168c2cb450f8a1e390426b86b5a97238ea287c7cf0d96143c2e745c1803e1f3c05e907083cb039c71581bf0776374c71880e9013e035c00f80250f9e391435a80bd0176137c27084dd1c76390471e86430afe17042a58e3f03ca206c9e385bf8cde51aa0f2c4e11c82137471e857f012e1efc40281650b7e07940a18e2c8b83441ca6085c08d6b391435a8d26a79b4f342344d2781ce38ac036809f037e374c7188057294242444068d271c82524431d8e42a923027c9e3866f2921349ea508027194638ec6e98e310c86015c0738e2b00da027c0df903b20c640dc6938e10a943136426a94ae8d6b39146e98e3100ae039c00f87cf29221ad426784db1c823d242e746b58cde18cc7228e2b037e01b404f9091101a1ad2a48c0e7077603a4012946b87720a826e9d4911ba53fa631c8e429ba703ac074802518da31ac1398dd31c76192632486510e29374e6358c6d01d603a401282730c8e391431980e71c5651ac26c80d7004a13742708e3d1c82105c2bf84630fe23ff46e9915509160e9c7f4546b9c22007c3e780bb017a31ac63680eb01d2009413986471c8a136431980e71c5601b404f8355003e1f3c05d92fd836a47ae0698e2c813f00946368c6b057647aca358e45294609cc04f8e2901d203ac323409f85764bf4a358e45004a47aca5182730d7e528471d809f01ae52ac788c7cf23da04ac720854f1e2152ae04a8f7d0f165212a51d1eb298638cc15f94caa94347aca50946b1c89528601394baa8d751ac8f552fda3d64bf4722946b8582531a9fad1551c794bf627182bb004a0a8415d801f23d6009c00c8c6d18d64cd49fa86cd0c8f191c97e53f5804e0e9c8f582bb01ae1f3c075852501de38a42528e2b1c7a1b34319864f1c760bfc2e88e40a7c73904973d4ab0a4a17428f5c01f1c6237be1628e450f9e138c6f751d3838a06ec7149101a94238b243bc32525ce21da86dc1b701ae000c86d94a300c141ce16790708fa71a8422f8656800f1f4c7ff87f90f0a118c00380669e23474c71f412d86a204b49fa4d278f06001c23147cf9c22390c8398e311a4e031471681cb039207347148e2b1c6e0d44a6287cf1efa00143c580669a4f349c8398e3103663c4471d863d279e0b0c71b91eb1f173f940344f119f1638f403790731c6253247208d2708ee38fc034878520c6401c8808e3703ae074c7148e2b0a9a436c7884f8ba0e638c4a648d27036611cc71c8069006a1e143c3878d06961f24405943d1c8a4f8c15e8e330d0a3e2c6e653e3a0e638c402b81b3200201b471581d103a64f8aa1ec2c528d53e2e31984731c7211dc71f92bf1f16129c27e84b5250e534410c943d0cd248a421e54d18af606cc05a82a1074e05e4715859702ce1c4c06e83b903ae38a2a67d1110541523e30486850ca9349ea478e45012e532472084d71c76349c6d554c9a0e638c40d981d903b638a41758e36a91f025c05190731c6206cc26d8e4103b2076c9f1c7a31c6d349e7ff834b200e028c8398e3127c618cc12f8263041e003c6938e2906a2) (q (ReplayFast.packedGroup 6 0x340db8f4b1c5904be1b783551c6203bc71d80571c52027c25282d51c8a190c09783e4894b451c17b436f853639041b7914705ee0bfa1b7c0ef1c76015c714854f1c7e0a6c720801f06de06dc7168f4b01721eca1b7c36f1c6e0b4c25283550b0238c21b7c0ef1c76015c71483551c620d441b7850f1c8a096ca4b809f06aa3174718450f86de0d5471880ef1c76027c3218c5d094b0a6c72081671c56007c3e7806f1c7a139c2c893ec86df0a6c72081671c561f3c05c836f00de38f42c885d086df0d5471880571c52015404f903b20ce0dbc0778e3b013e190c131435585a20d52234c4e71ee90d5614d8e4105fe059c71580ef1c76015c7148055013e007c3e78f4b09c238b40db8e1106aa153c71f85e10b92164471e806f0a1d0d560778e3b013e1fca17fc01f0f9e02f4201429b853638c40778e3b003e1f3c17f8469017a451c7199073059639147f4835488d303bc71d80d700ae38a417f81c50aa6027c458905c85ff0a6c71880571c5207140778e3b0aa6027c1a494c31c6638d48a382771c2238bc01987830f1e30cc86387f90c66473214dc29b1c5a03bc71d84691c8a190c02b8e29013e0bfc0628e1085ff07142a9800c85370bfc71980ef1c7611a472286430592015c71487cf094a0a6c1aa834906a2352471b44a588d2391417f8e3301de38ec02b8e2901ae0e9c25282cd1c6e0d441e687b9199512960778e3b08d2391432180571c5207142a981671c56027c00f93971c7a1fdc411446985fe38cc02b8e29038a03bc71d8553013e035c16785c11a56096e0b38e2b004e0094037825b1c790fde3428cee85ff451c14dc0571c5207140778e3b0aa6027ca4b800c84b713a434282a102f61292006cf77001a11a20b3c0ef1c76015c7148055013e01b40de829b1c62096c71985bf228e18cc0b38e410aa6135c3d287f92799059e1fb8e3704b6007c2df829b00ae056c98c80ef1c76059c2688e3d0d0219620b3c3f71c6e096c71982ff003e1f3c8a386450176015c71481bd00da015404f80d7216e3ff4324834907ce0e9c0b3857b13611926036829b1c62015c71481bd04b638cc8a385bf0c66027c62e43f784b638cc14d8e3100ae38a41a883f684b7096c722801f0f9e0b3c69d864584b6138c72245bf84b6391427180571c521f3c0ad825b1c8a38cc17f85bf06920a6c71883511c6e1924720801f0176451c0de809f00da015432290b71ffa035c3e791a307ce1a141d393f48c93007c05d92e72345191617f825b1c8a03bc71d801f0f9e133c26880bb1c7a1a148d145bf9c660bfc14d8e3100ae38a400f87cf0b7e133c05d80d31c22207471645bf9c66451c2df43f785fe451c14d8e310b7e015c714801f0f9e133c05d80d31c22479471642ff86de096e14d8e3100ae38a412d82ff1c66451c322835107cb0b4c71b42ff8592096e0778e3b053638c432180571c52035c00f87cf07ca096c05e914706aa02ec719835109c2137471b8e351c8238f41fb8cad05fd096e0778e3b09b20a6c71880571c5206f40368055013e42447ec91a904b63842322c0ef1c76136402b8e29037a027c036829b1c62190c62e43e581de38ec26c829b1c62190c02b8e29037a01b404f834918ba0d560778e3b00ae38a406b801f0f9e02f405d84e109ba390479f8e3c853703bc71d80571c52035c00f80250f9e0a6c1aa80bd228e38cc1658d5520e615f413984dd1c8a39041a48e3d1c8618e479f435582b60a6c1f280571c5206f403680ef1c76027c3228e451c86384431c83548c8b01b402b8e29037a027c02a815b05360f943ac8f7d01ae009416c8273069204a21f2c0ef1c76015c00f80250f9e133c26c84d71c8a390416c827301760c9c078852513610a6e0ad805701de0f940ad829b05ae191402b8e29037a03bc71d80d709c652143c290071e21191607780570b820f922dfc0571c5201b40de80d7013e403a14dc15b01de015c714801f0f9e0f9416c85c10b7e133c05d80d3290a035471687851c66401c6278349053516fe02b80ef02b60f9416c85c10c66015c71481bd00da03bc71d809f06aa38421f2d31911e6194c38780f081df015c7148055013e31b463586450c661aa41f28e310c9e391472180ef1c5601b40de85bf21222034a618e330da21aca2dfc64507ca38c4136801f0f9e02f43e540ef81da03bc32443e58b7e0d2402b8e2906a20f9471b8e35036e06f47168e2b07f20f721f2c0571c5216fc1a88e3705a60d243e78e350d5e38cc1fb83e48d5f384435486450c66027c8a38d791b6d1aa602b84770d52034c0a846a9899e007c3e786a9241638c2354c5bf00ae38a400f87cf06a21a0e86e8e368c8b009c652412b9f1604aa2dfc4df0c8a3df43c58e110b7e38cc8a380688c8b015c71487cf0c8a38dc34181b71c5a034ca5f468380ae38a406b81288c8b015c71480d7038604a22dfc2c90f9e1f3212ed4c31c6107961a8825c80af079402b836f85aa391202bc1e500ae0bde1648e3280af0bdc71d80571c62079405c802704da11c217bc0571c62384402980e71c56079416b8e37228e0bdc036809f09b242443ee836f07d644021b7d1472962390a132d43d1c85015e8a3809f0032009402b84d9294238ec31984731c72384472186d11d0a09943c687dd10160ba433382a30c2a38d41cc825880af451c70882f700ae) (ReplayFast.packedGroup 6 0xafc71b821f00d202643c28c951c5502661da90fb219206142d2947e80af000400880a71bdd00b600082bf1c6e0b0472282bd1c62523461f40018022034c0008e2d005a38ec09794a71c22004405e83c50f1a1f7404b8e3300ae00040168e3b002202f461f8e451c861b44a58882507d225dc71b4057800202841308e29002202f4708834900ae3f9c71840578022384406980d505d638b2016c2611c52004426b80d300ae3902004c31d0689000617b80008007034c0084001813e07ac7188001012e38cc1308e29002202f47088053200200b400180350066403c71c8e2f06920d52000c2611c52004405e80ab1c2200343e78c6d18d601bc03680990002002471e8e2b0f06087c1da90fb0f0a432484c8185200e1a442c6812928fe3c1467541eb813e09847148011017a3844029826307d20a6c3c2878b05561f1c71681b703d60fb403681948537004405e8e110f060bdc000829a85570fe471a4263813e0984714801104c60aac14d42f78022098471482ab836e47aa14dc011017a384402983ed1b55098e1308e29002202f4708806d013238ac8f88fe6813f09847148011017a384471b81c3013e531c00880bd1c2209847148e370386027c13182611c5238dc0e18e1100a6004405e829b07da1e141558e3905ee00b40198e2f06ab085c00880ab014e384400682730c6600ac8a484191c7a314c71d42f784c238a471b81c31c22014c00880bd05364002155ce11006a0aaa14dce3704c238a4000800b053638bc15587851ffe07946628e308557004405e87831c210a6e0088e3723d638440368e2b0002098471481c3002202f400687cf07d636941e281870f0a05f43ef83a70791098e1318e3684cb178c2344263802252dc131806d1c5600241a482611c52070c0088e11001a1f3c0698e2d07d604a484e87b5030e1e4c17b42638692098471481c3002202f4708805307da40ec3e0901504c238a40e18011017a3844029800d0f9e034c06a8e2d1c66313c1f58e0b1c5652940f5409781aa0042011c55d0abe2c0a008c0231c76017c3e784df00220b5405d40119c8a098c00880971c620af4708829b1c862064368863b0d65098e0118e3b00be004404b8e31057a38448a387cf099e0984132868284c300343e78262804700343e782610142008c131d451027109867088011228e025c71882bd292e1de2011c011012e38c415e8e11228e1f3c71480230c66098472284e30ef2135c720948700ad09867088011012e38c415e91471d61008e00880971c620af4708914700a6008c722864309b223646d940239c52004404b8e31057a38443e78e430c7a23649078c53104e38f4720805727f237a4342802309fe28f204bc2d100ba1f3c80b8e3d04c2025c71d426180ba1f3c3e5409780ba1f3c04b84031c8109762538488812f017472180111c221f3c05d84e31c8a18e416091d318a500467198e4304ba00443e7863b0c7a391471d82cf19410046708809700b6017402f8e29002238c471d826304c2219c1a88e371c6a09ec717821100661e0c3c287ef1ffe0aac12f8e45014652b48828e4084c3025c708805d1c62016c008834904c238bc13d8e3484c7384404b805f00ba38c402d80112426098c1a4873106f209ec717826184c200cc7f142639c6a025c1aa805f00ba195c7088e3b00b638a4a568e4109ae098c88243559c220174718805b002238dc1618264812f09741aa8e450f9e37441628e110f9e02e426780970ef21f3471d40979c22025c00843558f9e03ba17fc2c120750bde0be83a71e750bae1b583491c66451c00687cf291a38dc1f582eb1c6a0d941b3835f1c52526486d911285d70dac1a49147001a0e9c1918f3b0fc21e4c831901b29320dc471442ab9ffe1fbc8d48013219d0a6e8a38c8a84cb38a40e187a282cf180c3174097818a4402008d1471c661f3c25287cd1c7603147168e290022153c71f814d1c69004671491471c661f3c25287cd1c76025c049809502ce39042be805d1c6218f400887f708c5059e71491471c661f3c25287cd1c76025c1318167220a017431e8e3084c71fd43fc8f7d0f1e47b4001806682cf1f3c05e91471c6641cc72287cd017638ec26e90cf082e38f2097c4731c723844029805f0f9e38c46f7812f1c7a059c72280ef1c660a14742878504c638dc13293f91c5909968a3800d0f9e06e46d087a284c71f3c02f80ef1c66451c26f82db265e02ec6a08f491c5a143412d910d1c81096e0dd910282cf04bc71e805f1c6237bc70884731c72137c3e784d502ce02ec3e680bd01a60a141328e2d037206dc0da8e371c52432c71541679c8638c431d84d51c221f3c05594bf1c6e0b247198285228e3a14132878503863ffc71482630692520a097c05f1c6237bc70884731c7204bc722816705ee390c70882dd228e3a1436882810f1a08a43ee82ab05d1059e2398e39006a390c26f805f0f9e02ec3e68d41017a38cc95f87830cde1e1440a86ac825f017c3e782d51a821a1495f40ef81aa41ca04fc2eb1c61015e26787cf0b9e049c7df400d804e03bc71d81671c56003426784d709a2390471e8591093e13f42e6400d82ce38ac02b8e29013e035c00f87cf053639041b7812f001a391412d84ef0176034c3d08e2d23e638ca006c0ef1c760d5471886430536390409782ff06de015c714809f003e))) (q (ReplayFast.packedGroup 6 0x16c70985531c3522f61978529211a408c45e91251186016c8de48bd90fe4234811832f0a52016c00f88ab02ae05547f881df28ea061c10088bd1c3a39bc97c8820a37b46f40ab50238aae408c45585752176230a7ebcfd706e5472609093fd238f1c4c1a051bd84023fc2846d1bd238e02bc053805b0af242346d051c7a17e0e8a8d1c44f1a893abe2a98eae9d4b3c7475248838406220a460c04b1181462e391872510c545562b78cf2a2771d948a34827873e209a679c11b072a33cc851c05b02a933ce8518713072a44ec67951478d120b549f5509581720f9a7b0c1df212933ce67993b508823d8289dc31f2145227634c889c889b11345ab51298b5e1522889d3431495439634c91ce9ca701ac0378e528b1f163c27390e4a20f3d3c87b87a2a20b15a4880c5a70a913c7e7a285469e3b3c7c2a9854d1e393c7e78f854f1e4943ee23688f2a1b73ddc2a2432da1b60cb287bc7510e2a438e29290e2a1e708042d581aaa1c7148c01550db884e49e2865c1cd041930261ca84068997132c7b44be396fe30245f185591759427605680a90b9d42462749374a10f05ec842c52501e1420e2a68e288767074c1d9945a9de3031c7788e849fc73f8c48f507f8d161b9a83bca350ab6289a4eccc251856197c60e49d593b2278c32f89d4a0e7072c09c507180622cda834c4d720cf343c01a88a89bbf3cfc6ef91fc9d47152c2a68ea2a0cb1c1c3888654994b15bc652505d8ad64a948ff50398ade0d9a818c3bb1f45255e4ab855f1271406612482fd271224bc15c5015804e00740924ff1802e007c7f8500fa5d61cea800c6c11c1d3f9e7f387c49fe304940aa4fe98472091c0154fe7a02a38a27f1cfe3124531b66368bb0999f03148f341c3877a333a096c1c302593f8e1de89149fb71c4419393009fb309249c44fbf8e0e1bfc3868713299d3ebe0be859a9f5b03b40c14f8b8e562b2a7bbc109023200aa715c1b51c5532962d08ca49917034c6454d3b91fa34ea7bac1b526211f5e01a87d683cb0b0c0f24f7189223dc24fac02513e907de30a81f69e7f13448e34cf38ade33ca63bc77318ed32b63b98cac9e771a74927401181aa00424bfc5ad12fd3cce1cc93d8977f2efc9e94f2d859a3fc2788c4dd21093bbe2748eee9c8b152c9c04e4380ba482a720c389275538fe2d0901881970684065477983321de26a2c68d1a8938f634593fa9c770c9c7d642f18d2e0bc271cc72d0ca938de2b5908293eb00644fa4a57822a295a71ac5af255138ce0638f649c633d4c1424e2fa8fa0a12716c0491f5d38ae06094369c5306f49f84e1183f2101a705d01520ce52546cf4def80b607447a44de383a643726e9c3ff0ecd36de16a86851f9936ce382920c9b5f071c8944dab823e04348fd4da19b5e21e26bcc55b1f2135262b7904c9a7f1a5c6c54d3b802a1a745b04c6b8aba485a180cc6b060134ae38c913a9a4f14749b64d138af23f1a679c11908a2151265bc601236a194c16c8cb699d74654682854286f71dcc689837a999711042a04cc58ad63fe265bc4ef0d91121e0798486995b16aca1045778aee0e943a64ca5a1124b5c80c4ca18d3a462a64ac7191e5906060e981809917138c04f4c7985b20a1263bc5a7243131b607d81908d47309461586a318510e0e0358053017e31e2196c383276a045c7da42ad80e60ab2074c0e9065931ae2719199204a034c04f4c538c0611348e04bb98d122e1616a86ca960716b42a049b185ae09ca4d1c5f7227d23f63478b6090cf044c0ac4827841220320b3c68d02cd208e29586f4903750ac310481981421952406c305081d1b7e0db81ec8db71b7c36d8766864b1c44193832522c24702402c44d280505f60be818303aa16523fbc4d70baa152c23094290ac11fce30e80671e6610ea3ebcfc320ca2cda3e9c0db0f511f3e26990e28f9706b402181aa8f83012402281ae8f7f378c8fe47b980a60af480045898732169c08d85430e26147c29085888f6b0c6c93c930c8f4b4074129835e8f4703840bf477981c207240bf40cb81961b36021808a870b0e147da436f84a61d941b7906906891ae629285231eb91ad63b78648814b1c746e280a50e291ace2e290428d5f1a3c8e446ad80520a6414f82d523ad1aa61cc8ac48d071a5c12392908d031a2c9fd85eb236119263a790868c8b4ce4419901d22c24dba2e0c1350646481a2dfc6bb0d7116063008b8486870c6c1c181170685143e024815489ab09146b644bd80ba0b6447e44a589ba3f6a234c4e721e5100e3ae840887cb16dc5f2437b8ee640e21b8c65f0da50dbe224845b0a7e2ee21b5c75320ee0f8a1b3c44b18ed0d7e34d862e86ab0e649a542ff86224b3490842f781ba32da175c55b25810aae2d7854308f24ff214dc9a3029d098e818898723c24d1a130c70517920984398939284c3156c9b68b9484a3076c2e741eb84a2048c1a2412f8d1e1a7400a41298ebe1d7463e84cc817b07249238bbb01c24922051c7531b150286388870306e9027e16d90f6813303849c7409781920bfa02bc18f06f500b63af81b080230b3c69f400d897248d2001c4bd2069000602b8e312986000c1a480571c62384400080a3002202f471982c1005a391471d8c33296618cc3268e3d1bea46c4a44400380ae38c41308e291c22000c0008011017a00343e780971c66) (q (ReplayFast.packedGroup 6 0x407e398826f289e195417983050d7e407c1eb80baa03f0a141b98305026a02ea80ec24b0685405e1c593a0979749a45e5501392ba2e6c5028a50a0231d942a05003885a43127fdc39f06f532b61cf8cac91130e7c4444ff18d6e414a7f4c20b20253f9604385b1035932b63b9914290a716a4429437b840e0dec6564fdb8d7e1b0405d4fd7a4d61cf27cec6bf234a13947074f8fa2220a7a7bbc15b0761212669f871b0b5e21222c4c56b0b113dae21680f326253d7608d944c9e970bbc17d80ba9e9302ac7b54f458b5e41842a1852116553c9e00d82989e4716dc2ed423f847e219278fc15902aa07cc09c4f1d859e31e203dc30500f50336066808e802f005c78f48b9802e22e2753c017220d3a7600b90f69d37005c871432d802e0cb2737c01721b538b600b8e2c9c6f005c7f44e35802e3dda70ec0171fb536ae00b8daa9917005c6454de3802e378a1bdc01706f50c0600b830080cb005c0324589802e16221b7c01706dd0c9600b83248d73005c35c47a5802e1e92234c01708d1386e00b91fa814b005c05247b5802e1ed22dfc0170b7d384e00b90169ba3005c86b4dc5802e4e7a077c01701dd027e00b809e9b2b005ca184d81802e3fea6a0c017203901ee00b807a99e7005c9d64ca1802e4fe2603c017265d2dbe00b9396883f005c20f4b4f802e4f025a2c0172769191600b8644945f005c93f48fd802e28ba475c0171f39239600b902091af005c8a444fb802e13ea46ac01716dd232e00b8dc4872f005c1cb48c9802e301a463c0171a810e2e00b838a9187005c99a48bd802e4cf2457c01720591e2600b87889157005c71a48a5802e4582451c01722e1224e00b8dd09123005c87a488d802e4372445c01721f1222600b8e368607005c1814205802e0812443c0171f1d21fe00b8f4a8f43005c3d0457d802e15f2435c0171eb902ee00b80ba90d3005c7a4402b802e00aa432c0171e89218e18e83992155214e34e911c909f20ac5a290c0907b328447e89c8905f36542cc481b82b63f3a308c2311035130e29883348983407c39d43f580e206a21d1d173227d0e8627785ce872b005c87193a70055042e38a80af802e1842031c10700bf005c5a7405d802e08ec1c5860f21ed016e348876680a311145814021802e0474085401780a2005c1d0908d002d007e2098436802f005c427805105f220f41cf805d050608a48a54017909e014402d83a3003e005c38e839519e6055c028806300be11ec26184c11b01005e00f884f00a2017400b802105f20e7c12c8282803f0e8c057805100b6007c00b839f26ca428c0ff83f5024902be028805d072a02ba1d1c84f074601441ca855700ba0a0c417910923164012417c82f2312235a417c24d00a20c1c4318853105e218e330866511a921861ca88558ee64502429c051060e093446543a38aea0e8a427c05100ba496a425c12120061c4c2a148498c920052420c71323fd20b62d0905e905315ec24f47018d36362a2dcc24520050e76126921086a73c9c774863d1e45029e090912880a301441c680a681673c7475340a7814e08a42dc835300a20e641ce80b306a616e4053870100a20e941cc822900be15bc23d842d105231a442a482998d2214c875884e8e0301441cc8229073a0fd602f8700873b31a442440a78b720d4c028805d00b6007c00b80a7016620a41fa8399050247bc34d88c9089e0e74092909f1e8d1c062b7915287eb20a405985b906a601441d287011122222c449866507e91c060288399074a016c2b7815101e620b48988700905b03cc02f847b0a7e14ec4168853259e2392416d12f105920be33188c6905b2154332884e873b016c00f8017112615e41ce812502a120a60ef887f00ba4a6c14043f5a262224a053c0a70167142441440a7814e46ec2dc805101660e9444940b380b615bc08a815103be0fd443f40a78b720d4c05980a700b620bc416872511221cec332866311164cfc446482f80a247bc8ec482d8ade0454910815104021442415c0870d3a0ae2414c8a300a116e60288399115e0d4c2dc83a300a20e9402d85750402054407992630e0344bc42a45b986a616e441680510732490442545b98b7240441a945bb81261e0a2dcc3530b7220bc0288399248221521e1cfe51c510d4e1e1857500a2017c1a9882b10c616e4435850910d211ec94a866510ca0e64227884118e221822dcc3a500a10d4e431805106a60f0c2ba805b0402054408a88610a2a41021e1c863118601441d2926910d50d4e1d2886a81fb044c5dd40af849a0a0a028c05101fa0d4c46180af24d2221a057c0af014e016c2b790a302ae0454106435390fe017402d857502ae077c7eb8353078616e42ba90a301e622222dcc5752146046c42543c386a60144443435380b615d40ab820100be34241e1835326390f0e02f805b1d363a742a58e9e86a7017c2a7854d1a123c1a07ed08d11d5014684688eb00a2230c2ba90a301e622ec45740519c3a157c02880fd23721c7c82740fda016212a028c05b065e22f40798e1b0e0205542ab805126b2017402d8379061e0d4a028c87f117a016c079814f03be01747eb887f211a22f470d805b01e6230c0a781550aae077c2ec88ab1c2616ec2dc80fd00a221aa1a9c8a506650146414805107e20fd41e183529c3b462c8274e1b81e615d48514e1380be) (ReplayFast.packedGroup 6 0x241c49989bb11e1260e4778b9f11de13fc1668983137626da4c1c983257229da48bc229120b0e7c14348ef91de13fc1668905122e3d1c2ad8a2c922f245c27f88ef14be480c50a491791de41dc48b490f873e243a48bca550c3a4dc2487c307050d24164f489f305d627b2477d21709fe0b344778c69242e23e4118896091df2414485890f122e23ba90bd24101f60b34961855b17322a6a907c99304622aea906c73d0e461c9454e45078d32141a80cc311229a144c967462d885a08a43164ba18d2e4062502cba1140a300a905c39f23e546968d29060a40f0e7c43c51c58ad604548e291288d53093435451ffa4d22a828fdc2cd13dd47ce2d7811523e307fc14d495b92b62fba8f7c17528cd476699583e6a38b080481f8df8a2e33d0c1149170a36f10b497f4b8d81f6499c5c65171a5fe10b49b850dd8b3e3eba86dc2cd1fad421606988b8a0833d1c55b4fed9c3619527cfc1490296102a7c9c0ad06192d5e2238b5685f70bec1434e1d808a01240d84bc191fa06c25dbc28706c20a0244ec699113928c62278bc088333e7c5db8540861308a47cf42cd88320c24166844f1a8a46dc5184bc18ad243847cf8bb78a3e14848654a31889e15bc8c286050a3e3e4a316c62d0c621c3c30286070eca38d42a344199462436c8ec8663059a28c4908824d0832296a518c41906120b348f791f11462198c8b88a1e946345c4511493f9af228c220cc93f23b2198c1668bb708322e925dbc93f23b2198c8f78ba4927f47648f890db25d20b346a2842d242208a434688330cc6191470e8bb70aae42142ad88d117820e3409990dd127d2ede7f68133238a14e45db80f301f6410449f51f1a3b2198c8f792e91fda2f6a8f7c309059a46de990873104de46d427687db236e422a86dc2cd08333514908824f0d1a20cc3a787190e6209bc8da84750832232486d51d986122ebc184926317c9473674d8594a2e309346b64a05940a2592865c24f212708f4015501187aa0dca65bd2ff08f2473c3b2875d25fe48442f98473196d3e7e31686310e1e4042720c0ab01721442607d10b1f3e1442184c50906112cfe71a932c9603006422d8c0f262e1c64314870f0e121c0c5804931821a4ff2184c309059a1a4c322802726ba113c865918486130c2416690930d2619141c68133020a432c0aa43438abe2cfa184c2cd0d261914849834306120e341148133004e39048c2815502ae10b407981df22e224c444b51718bba14e45ca4e41a126432a184c2cd1c820e3434986450266424c31593150612432e2ab91cc9c834f248b88e40a1270b3434987310c0209bca2b91b4961f113c2b79092960b04d41ed837295af0e241eb813506e528ae56a855d15ad225e44b8b949263157c2ad893111a228aa011c023161e156c582441f81c605521a1c31b083d095e12b8342a1274c5c314870f0c0e39ba607c6310c56116c6a048af88aa424ca07489d8c62111c4574309850e055c18490ca8a0f4c5c22a889d0c52181c71a44f58a0e13d405d49a199160542166c2cd0a1226825afcb5f181d42162ae855f16f526868ec89a118013ee62b79061210a42224d0d1d913421c847dc8bd2a3d7110446a51d98cc226864d091d8a3cb3a6c2ce51d997b649a460251d397b615748e6d2e90e7946f68308b870b424ffc6e3939502ad46ee1e792b69c830c1c72083891276301c20351b98ee2100c37351a58a3a16848c5cfaf01c2166a8c4c96113ae01cc5b35173808e06c28b8c3d707aa450a8b0d32d0a8e16842e3423f83d608fa8a9c56f0caa195c387860d0c1611cc737514b8ade114423d5149888210aa6d5c70f1b560aaa2aac45f0aa9450e27c850d017545062ca87630e2944961ec83db01751e261ba837907b23592091cfbb0f11043e091810ea22316b4222d1110a8615042228e34a22316b428f88651c6a115c2a450f78c1a43da884c5cf220f07542cd50f78e1e182c71a85429f7750142a14f2d8eca1d7c3734b019c5a151a4d0c2cd160214244d04b01870e0c1ca2749a19f760b3487b838d04de0c6449d944f05060b7417e830904523cb449189a1055a13fc5804fbb859a43dc1dd838d1f7543e651a9269149543de1c6826f0e62422ca1a837320ca13b409a8065289d3eee7dd944e9e5b1cc479685c1002a02ec3458f9c9e5b3cb41f1813506f2053c08888c89033076c05d42cd903219941668c238cc2308a87ac665184543ae0708182a03f0c8c1e7928516c90b36398826f06320e34193944f05060b3471b901f21c70354186501f8e620e34137944f203e1c4405093bd07ae11bc0779288948f291c9348a30963b2c749348b12a1bb08040ab50db871a0c9c1418dd10056435e6c2847aa183183c344410f821e00aa40ccc1b0cc620646094fe9870e082c2ba8157026a21a41ea82f31fd1428e1c38305080d427e1e7840aa11b167c2f985c510d1206640c905f0e6209bc1c3832704160c6480f85750e1e1c2437d82831c5a05623dac73104de0e34193871d203a1ed2842c4411c69206682f831904de1cc41c68327289e0a0c71b82cd0a160c32166c731059a0b3c40c4327864e4c6a82fc1e31801414e13892aaa08305c4842502d822a15bc977501f8712513c179826f203e1b22527c3cf070e293a811c55d179d408618d837f202e037c1bc46c98e621954955846f0d91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29aa737c7051c6a09a491f91529137013c86d85571b56002423d84510882226c32b932b01de0a0411c8e3710ca0424996489b9b56436c2ab847b08a2013c2d3884984d216e2027c0091c82324486d85571b560b34424889b08de11b4239910b0a2202a406980cf10f2013c8a982810e0a08e4737489ba132195a424cdab0012443465288dd1c82324486d8557059a2124237846d08e6144405480d3019e21e4027906522a6423c38287a30a89013e13482771cde38d40278864909311ec32b914b088209a401582cd0212212444d939d1f6e3ee26d5d33f16fb002486d8b7d175e19945cf4ccb859a2a543328a8e96fb0b342ad9077154a49044a3491f96fe199458342ab889e4e22004c00905fa0aac5be82cd123e1a0c645823910ca4db248fc2ab123e13e41a64931857a4eea48fc00909fe0aac28682fd16fa1a5c1668f2d1916247c12385b8909315bc43285450882230c8f7802a8fff195c92e865508e61ffa339c45100921522155c4ff055516e64328930855700242dc82fd16fa0b34339868316da49ac11c88650556043471b8441200a33ca339c5b9001214345be8673048e4b2411c8865109124c6968856f199638d2424c2fd12623cb484c865724ba11cc2a0467385fa2db22dcc0090a1a0bf45be86970ce6091418e81eb057216e4045467380121d4c27c850d0a122df433986831b56212460b86dd051a2394432846d088210ac47994648ce72df400486970a1a0bf448f8673048e13e478f88a3051235948a181db010a3ee6432856f02a2042471a8e1b08da452278fc24710ca05d471b8e1b08da11042158fb911b919ce17e869705720a0404586cd2296193c3394daf8cc22bd268fd11511762ef250fc16f0055287650f86611482157c50e4c8b98660a025bed0db0a12225a4b1c55f16f9225e44b855f12c5305e14480ba8d0702043414b6da1320a02580c17923c927860bc89830b321c4c8f0498382f2166a498c2fd0d2e0ae411c928c923f006c11c936082eb009c00c88bd051205d405d46eb95ca156c56e4193810a166207ac73d0dd61c94390936b150244f455a40098a1200240c988ef09fe1c64349934f01ea0b3439a850d0c8a4ee400c8105011a347c2ab892328f629d41f881df02a2039c0d448ef8d2616bc9b4844f16021c3c4988d408327142407a850d158200244c185af002a247c2ab84ff11de064c3308c17203229520c9c19313b523be09088ee930703d448f8509191517f61cc811326110f2e95f92d708f5064e60989bb14b50026284800913d200242868983102203d45608983001213fc166935b13c219848c48c17164a30044b08a550bfa40640f383110b42064c5f783cb243d278607a8ac1001213fc6098b6d13c2296a560c2cd1576198456049e98d262c3a004c0f5059a27a448f89571246322c34986451066002444b855f2482292a004c32b0011322e5218661160f48a45cf4a43974a157c6024009849a3e340708008943f290c50f4a779556157c5484a6f8656421a4f4c2cd0e6a260c48f8957124629dca3d498381ea0b341cf86c4923f0b3407a8d1e8d8b0c1c14382850d8a0b6416b91b887670ecc0e982dfa12e0d0207ac2df01ea4c8c9b684510e0a2194239908091df44a481a8f4490db04848e483410e6f114422088ca87cf04542b7936d0a423c7a08ed0350361008608e824b0476008216fc50901ea0f9c16f938d0452093439b82cd002a247c5838c6911fd0b7e07a83e705be260c0ef88ef002a0b344d5886d07e1260e2ab88678732219a491cab30abe2a6248fcab3209e2a621f3c2cd07ce478c216937126fd0f9e27f82cd07cd047619f8347023a232a1f3c73d1e8e1bac1f38aba80430084465834090db29d443648efa77203d21f3ca89227a2a621acc3070ee2466420781cd07ce09b414242df81ea005416682df0e6a3d1ca3c9077112e26ec91442df93f629bc907906c81eb03d4a22835905be03d41668923122a3cf4477891e85bf142407a82df11df0e644c142df85be0d6447780f485bf27a41ac86330d9e0b3416f8f4714ef29d47d18f3d15dd29d61de8add13e7157c57742df859a27cc16f886d1f462aca436cadd0abe2aca16fc73d0dda4bd44378abb10da264c5378ab305be0b841d581e70bb24bec26d8dae93e70b3484d8ab293d30d6407a82cd135623be1cc88ee90230e6440849ab94ea1c94011c0230e79260e18e8c371776203c40f80e10d7a09b49a0838a91df1434408c11b0ade05640aa81cb0419203e7e68c368ce715bc79685430a9243dc382944a86b303d4426839328320734183828504da450a07ac2cd01ea4d741ac85ff93f61c941aed0770e790d6607a938d04520b341ac8c6912290d6607a938d04524d746348229059a234454c40f581ea142487c422b93e249a44f640f99e5a1be4645840e81eb03d44c18961137623e207ac98311de13fc18886330d9e26ac3338811101e3d1c19a90070aae03cc07a80f90666418428483590456275a1acc31106661c941ae8c01182e234c5b38bef24d21dec24183590bfe46ac33949ab937626ac4f0c9bb06223d1c19a855701e641844f091df138d245e18889170665260e1668abb059a264c16688ef04620ce419980f30de2188c216910512672acc9348aa4920f2aa49348a9a91e315bc84448ef91de289c47782cd1306) (ReplayFast.packedGroup 6 0x25cc436404f90da4c94587835d009d2576166873d201648f48b88a8a90db03d400482cd0cca2aea2c4c55d153503d6392873d12ba21b4027932308a24db4432870f0e0a10b407a92211a4e162400486630cca27145fc82690caa1a844d949c58aba2f345a0931f176926ce5fd8b531ea22fa2436c95d023645542b785890732457c20c886d03963eda2c4c95d059a15a42d38589009e0454100893c92bb03d40048665173e3d1c07a80090ab619945e94943873e47c2480c8fd0bf92046305846d087e148c91544198732056207ac0f5102245a43b2844f083103d607a8942904f07fc984814f011a4334413875f26ed20464b9804f1022113c2d7841997aa1062408c0090cc603d45218f4686bb15bc08d8765209903d64b9804f14620b344b280f30e4a44bc1ae400980120b3407a897b12022574408872501ea00244d9936d0a26291c1888f47151e1bd430c83329203257440880f500120e64436890092bb204499289b2902303d4027895d0ade046c8aa83991022034c0ac4331968a009402f40f580120b344e280f5152a498c55040f5859a002407a804f138a27444fb8115220a10b422884410661274607a804f059a00244e28aa1059a27449318a9493a30454a2149c58aea0b3407a804f040216ac4d98115127926ce0048baf00123d1c2ad8be492cb16ac1008575127b05440ac90cd24a103d62ba82cd01ea044c10085ab035643348af40f592e6162427e85550012259416680f524c624f45e24973849a25cc1cc833e934f308c60d497ba3fe2aba4b9c711063e0c844528ca6856f0adc8614965979e19845eb4555809e24d42aa490d82ae36aca5a4555809e259448685750cca0b344308b9f0cca0e64166855513a2156c5888f3d15be0c744318c37103e26e486691e903be055a2aac55512e524364b28575059a013c430890c80c70e640318bba90c30e64105886110f2075c9b2490d873200244868bc5134e332c5d38b091e7a25ec56c49a787320024166855b15422f745898f3d15c225ee5dd8c37020e08a41c590e908da2502486c009059a25ec486855591763e44079842d02aa11ec093855492f73d1c5504965809e287449ac601073224d46538feb0886232a4aec00916fe28124acc24b022e3f124a9c39905f24d2247fc8ff0cc62562198c9a515862adc2fc90e90462263c1988a6b12a60a3459f4953851a2192198c0f30662456c9964939885a25aa49ac24f0b0124367a38cca9203247c7a348ff92ca19844ae48af85c60ab2379c6f311fe286a379c55f231917fe4f8855f13d50c261668ab70cc22af2027c6f3009e4a1c34c82cd06124d9c45743098de6013c4028229001213f494382cd0612198c52d8c69121a2a4453b8b8c861308a45318309126a254c88b8910861331a45578a950abe2e32027c0090de6013c2ff844f12020c2452f89391462444a49cca15146a1ec451f490194620b344808aad24d22a7a480c2cd154a2acc5449139154d17fe227851d194a438488643099e8e0c442ab83090665013e02782cd0bfd013e4808663009e1bcc4bd89a7128e498c49c49a786222b346348229136e2cf45d291b7218925ee1668915059a2a946388a989287225c7a34901859a00244bd8a631e8e240449a855b128525ee4fb8a95122203ec45d8aa0920349045d746f3859a1bcc3328b7d12022aec52a8f470aae2ff2480c6f30cca29545be89010b4e13dc379866500120b3455d92cf225e14740799105085a11cc78f8b5e92031bcc33282cd15763d1c7378c008e87082c9c246f392021d0c00484fd0b5a112c16689a51592298c166897b062231a4379945292f72a3c82049018012298c004804f0e860b345648f47225e31a42ab80f320c22404216861d220a2a3a480c901137627744d3931f138924065b189d312b91d0e004804f0e8613f45e547439b2a1d0c4bd8a1114a224045114743862231a43a182310c3a23d44b589b29b2b0b3455b82cd131e332c48892011509274e86289d297fb4b941b34a4181e64412480d20112011d0e5cd8acd12b9013e3a1804f122f0be46564743809e245c9ab892f0e85245e6ca866517fa013c1668e6f05f2290448b89069cdf15745e94d9597fa0024605855d17c9300e557855d15412ff65028665059a3d1c4834bcb8012247c5024a8fa0462ff24e8c9d1151d2f165cd855b179d287600482cd123e281433292ec940b00248fd404f809e2f2c27e8a05089615bc111851f2309281679d82cd26b61cd4004873d143a2f1450286611cdd2f2e7dc8bcb089e4d5a5e5c04f1f722f2c2b483cb180610b422884411b2a2d7e00487351f0e2d7c2554d958b4e15a428e8e3f20c250e42e280e1231621a471b8d9505de4fca601c569230a147c8704b5f80123f3487a8b5e9797436c0048fcd180619945e58bf898072f5c2ae8c029f9b19843318c1a9f73013c1668b7d04924d5c2168fb919160b740048fcd059a2bd43318be51af22b72802c0330c7222627dccfb909ee142c5be9357009e4b844528249059a05d464583bb05ba3f3600483ef164e198c584926316253ee602782cd26b6225c39e4e6fa0262ff26d5c15901be055a027cdab001239bc0274f1f8e0a1c3c9a24e6f89e215bc81c82230a3e39ba44dc70521022192027c04f09ee00246d5889b08da11cc8708e6f220929ae19a90510622)) (q (ReplayFast.packedGroup 6 0x2fb405c846b1682138c47940bd92b20e4c38e86c510c6476c0318c37177600a4013860f0c920f441e78b65052a0f4c05e849d28c6231c24c813b17ba1d7c886839489330a541e7909f21461d743af80bb0d1213bc1ca40bd817a4a0c0ab43d3829204fc5eb840687a31b14031860f004e00a44ac83930932310c33e9155099e126462186c51f820e4c61b806323b6218c18e874f0e3a279448683d307a20ff44638e2f04522e24328842d11fe256ca3c48ff960e247c312481196b2157c59c44cf8932310c36280630c1e009c01489590726133c33ecac3093a1ccc408910d072a2c043b2887919421a22267c49918860e4c3628bbb186e08a403180271f82476c431874f22aa1c742e389e5121a52d41e983d1041240241fe877909f6133c2358e15118e16cc782867d11fe2d5c7438e2715be334a4f2c31d07720a5486680bd02ad269e4d386630cca304a24cc3930d8a2eec61b822900c63f048ed886312b2155c0a485790932103c604875d0ebe0f4c1e88e2f004e00a4463828515c242741ca88ff13af279c4adcb77245a25c247fd26b0e720f9447f866513ae25849168b6691ff175c60543e587ca19943b6cbd3214e2fba24cc57922aa1b147e083931776155c61b822900c6476c431895905ba0bcc182827509321d743478f9f07a613ec235876d11fe30ac4ec86d691ff2e9c7c388ff245a276c33189e492a7256c1f2476d9fb6195a24cc2dd0c1e00a43a7871d0eda0f4c27d8dd30932231c34485b30d7e1ccc561476d8c1e009c014831d0e9e1c741dc876d0e662b0c4a7817f016e2ee23b6c60f08da195c34282ef085a2eec0798539143626da324c771060e03e432446c58d8a35b41c984d521e238c2362c95907261db479986c886b30e4c1ac86c48edb254c3b6839322ae38c24a9c76d072643c41a3476d92b20cc4014839312a609143b690f11f2e10223b6c953067609144ac8331004e00a43a783930e3a1d743b690f1171a106c24e894f0932060c2e387330ca23e5c5f6495392a62564198802923262f3a5fccbf717ce30344b8815f15f92fb60a4813f1812077403d4aad8e221c1c236865324262ab413a840897d3127486e4bdd88122f5e13a8372875b2bec4b78bf5075a2b225e7c393050d2f2e6148b771762480c60e4bb596ae1a8c7984bb384761c7480b8dd121ad2e9e9748738971b183c34482d521dd191e32382848e8f1d1c2cb4b8988da107423d4651850a194423d4b7d8aae3f5a4d1cb73183230844d18bac96c710c45d64b5f8cbe1994612495b96be2d8c32f895a96c72fc42db8bda96bf301432f8c0087c311b49e884250e660f8438a4b57981a2fdc2db8be696a70ae434894ce96830cfc141831f04e52cfe06e812a92cb467c5dc48cb82264bba07cc77101f1043e4b2841b1196043a59ed1c70a892cd62d684cc962715fc5d94b0f89260cc2584cb090c7618f47854b099db218e47714ae19fb609b4707849901752b7e8318eb91ce23a7c78b8ef5037a466a569c2d505311f0e7da8ad285db031c17687c30f052b4e9988154959b24342054ac38e3a0c7474e4abd8c16195c93e842a955f1cc48454aad85b64762406c0c503e10226804880d01110f961f28c0a821f043c1a04aa58a6a14545f343e587ca2fd254fc0b920b12a6e0ed909504a12a560698510952308143e54a438a3a290c20d859a951f435470d8d8093eb45ec39c42f193ea022c178482390461ce253bc22922e929ae9ad873a94d310b4258401795a61154a168255002d0b7e6e082de86070c0ca0a80ba94a32e7c2ad8bd286df4e1c59a42538bf2187c7d486f483d70dbc12981eb20b649c422d88ca948714745c48b86943b1c8c1ae4a1b986e08a41534a05823e04346a049f581563efa3d2c24d0d3618ac38887a491d70b2c13947a5925a23aa0f5d1650f4a0d7c38881ea93e34d6c39c486d817e21b2031c31d00c520f62d8883c93db1c8c7c549eb8b4a4152425c5af109527762d18f7093a7009c4fa49d18c0a2d5a4e2c06d1ca525fe28f897e8fe700cc3f947b9818e1ee24d9c0dd1ae524d626c94bc90db00ec6b0484d806a1efa415c0331b491ed6064949e83df03240f747459faa4f92162c2c51d61196e3b7865a8d93044c02742ef88561c1432c42a190560bbc15043d5809611721bfc20503550dae1b584d50ba10dae49a836a86f30c34143436b87aa1744398831b04de0e041bc836b06fe04ec426436b86d617421acc39906b10f56004886d07321ed4398831b04de0dd41bc89b306fe45541ea813f1e262f1413780090e8a1b224d9c36b0f6b21b44d2835c86d70c6c398838104de0dd41bc81d706d6197661b8bed04f90dae1c08fb504760c6c398826f06ea0de40eb836b064e407491b871d0f6a0e2c70d8ea708463e3464d865c92cb092c025834692bb043c1c5834690db00242e88381289e0b7436b482789c64d123a2c5f50e221d1431043318732232c19845d180121556935873a86bb002439d40f585f20a1a027c9430b62209a004c2cd0012198c07a804f06ba2a449318a9c86bb0d74436804f0aaa0b3449a85ab04024a1c07a8575267e259407981050c8a1d742f9850b09ee45bc0ad81d50ba205cc4ae88bb13da3f3c534495d93d63f3c533435d809e002433180f5059a0d7453b920c86bb0b3402780f510da0d74491895c86bb) (q (ReplayFast.packedGroup 6 0x127434482fb177202dc27782df0b390bee34886890d7e0bec28842cb8a722b72048c2cb0a12024219fc5d120de0e4a19dd0e9099d0b2e16584fd01210b2e4b98091217e0cfc1658c1d0e8e44c455d42cb812242fc05e833f15e60b2c2e88392859702441d680bd07a60cfc38e85750a160b2c11d833b068203cc08385330c121d3c5cf84190ca210b49588536867f0eac04883ad217e0cfc11483468a670cc474d802717d10d1e3a383468a572de45d643478c4a188485a86e90de22dac39c852b0c910cfe1d58347067d14ae29584310a6642e45b59131150114ce9718b6b0e522a1a24cd06f15ea2b749ad85f71046459a1d5c53307a6024405e83ab188e174428582cb04520cc4236847b085a43a461443ad8ad612621d5c0910a66311c1e980bd0e3a142c165823b075602442998499017a142c165833b0682041c079823b0452311c304874f0e3a1064328842d0c4a188c377853715ba2ec433283ac8ca3464c32844198e2a2e24293433b867610640fd87c285970a1c165828287570eac1984649a2622a6224cc11b093114ce2ba8091817a045c04843d3849643fa1a3c31f021d045e98385791f8e192443c80d31b41043e14388eb05050246048823b053e043c1a38090821f02f4048824d021e045c2e8906f07a60e4a267c9fd17510f4e6068be716ee28645d8439395e22ae418a8392822f02444b4824b047602f41ef811720de0f4c5a280270c1e14cc1f2ce4105310f4e38e8b45004e0eac0c18b570b8e1f6c75e8e790292209a08bc091049608ec5a287490122092c11d80270c1e14cc38e810f012208ec126824b017a0f7c4b484cf022e0f4c58383e4822f183c013849d1d363ebc3b2811687a702441268749017a0f7c4b484cf04522044236847b085a0f4c31248118e8e29aa3a4c0bd07be02444b484cf021e092c126823b0e3a155c5a283e5a4d61d3c39c83ab0b660f4c3728e3087a7171c1d683e50cca462473c43ab8c1e009c3a7849d1d360f4c39983aa899f043c048824d049608ec11480bd1fc62df45a28999004e183c26785338766235c210847a899f2bcc2678af50da642d2267c46d08f610b486286250c46199437788110a662ce21e9c027093a3a6c7d7876507a50d1e125823b161e0c843078b4486431a3c08bcad30d110246048833f063e0a0c14382f504e60d1c08b86e121f62d12048c091067e0c7c14f4091905e02f4837810f099e0cfc38887070e1a1c4c1a38117020e0f7c19087490122171c5ab8f251cf251e45bb807312e120be08780bd12e6133c19f87110e0e0c3c3868713068e045c08380f30ba20c843a480911f5a20bc4208923123e44c2420c3df1d9e3aec73b8e230072019c3c2900723124dfc45d8539222a38a4218835b14f520be05e8fd7124629d4a3d44cf867e0d1c079810f0aae0c3c7eb80bd20de2a9426748279d8e062c4b847498e3a0eac24e8330875744ec7d7439387562bc2190c71d161e1a3c8a3410f817a0f7c08d93bf068208ec38987070642043c3a4906f12ba25fc1c989691f5a1f6e5ab85c71d7a3a4c73c818d12e11d262b885430ebe1d221c9c97f0b420e4c7d784972461043e08d93bf047617442b783410e221c1c38687130e3a150c59e8765021e451a3a3c9a713b11b4e5798daf20dd1b2605786b715051b1617e828685970b2c1864649816a0db471744cf87562b6a24cc84106810f4e800829887671a2c7d586888727009c2d0849d1f5d0db605a80a9061905fe0bf908e86b34a0429a40bd817a3fa405e857510c102f61c980bd06b2218c031802906bb4ccc7ca828486b30e4c1ac93a91ada3ed418d8f2f020e0f4c3a8835d076612641b689d889330d6491b89591ada08ec1c98fb5020e0f4c26780bd07663cbc1ae91550ea20c6c9d4836d0d461262267c9dd0055126636989a287a70e4c1ac8fb5020e3cbc18d8d6d0b8e0d745ab8c2f07a60db6183902506da46621e9c3591e5e0d745ab85c7017a0e4c1d986c30d463c5a1d9c3930e6209bc18c902086bb0d6405e915506d60b341ae436d850a05241b68bb286bb4ba4267435987a60d6405e89730766310c1ae8c2b0d462764369435da6b60d721e9c95906620ecc46583d313ba00a474d802706b202f41c983d1068244341e58faf0b3a1d7c6cd8acc87a70d641d98c4322aa25cc4ac8331017a0f4c11484990c9219f66158c29183a2d7c8934649801249ac267c8970e711266236836b08f630a496e8c1c87a702f41ac895906620ecc7c483d1188645544b983d3001227621e9c3d317c6225c35186d287a7171c36189f117690f46388870708da209c87d43b392b20cc4014835907260f4474d83d3048a12644ee84cf15360ecc54f85970ebe303a267c3590af202f41e982450932256419883d10aae3f5c61580291d36009c1c984cf0d46192416e86d48c93302437c8e11272a1d1a267c2450932256419880291d360d641c9846d0c16133c1a0870721f62ab4909934521a24cac25e84ef0ebe20ba267c1491f3e101c3af82f304ea462c20d8abc87a72564198802907a23a6c1ac80bd07260d1c7c48ac507a627740a48f9f080e1d7c8c5849722150f462bc855707a2091424c8fd717f112664ac83930d910f462e3835912b20cc401480bd07263e241e883d3953e1f6c87d89b105050f461c98ac5068e43ac7c489590662) (ReplayFast.packedGroup 6 0xe0426a8d6d004208ec1ae402180420d046b6824b073a1a3c0318b0f0c1e475c083c4e317710176a318289118d0086010805d01e313fc1ce405d86d60174078834100ba13541c083d1053d03c6114824d0cf901761ce80bd068213541c0805d020e11ac356838b072501761a0838109aa0e74823823b01e21254190870300b903c61a08381208e0e7418d84d508d61ab41c5813301e10e761ce8021873248dc010439d87320eac1b58399073a0c748558c370452275a1d5c23300410e761cc8021073a08ce3978232873b0e741b58499075608a41268bca873b0e6401083f3084603cc24c8399004213541ce836b075608a420e893b21dd107620e8c1c87570e646b6802087270eac1c944998236108a235c26704d60a62211c3991f6a008220ec41d182217dc2118620884b2d8c5b9442398223e1c32f8b62883b188c37785f70a6e2e8a20cc45110590f9690885d083031cc413793ae81e336cc078818106e50f868d992f10b2d0ece166873a86d70d041cc83b306d61d3c13787310e3a182471d831b06ea40340eb83e106320e2a1f0c31b06ea02f432e43d397c2156c5d543d184ce475413f43b386820eb616685de875709ac164827e8727438c13f405d892a08ec190901d06361c7402e8e9b02661d1498a4359956e198c55a435593e628aa1a3c04700710d061cc8020855301cc154433f81aa0a6a19dc57118c50cc60bb80f085bf106c259845c854305dc2cb429b85920c32122c8652659044e613887881fb3a6c2cb40399656023405481848043008401c85ab0226080414d4021807203f4010411782e61694291849d0b35024605c9274804300e401080910072045c15082df048a0bf484c827e85bf00e40488117054200a414f42a18a1a0074013802923ae1a2c3078689093a0a84855824505fa0a2c87d827304fd0a8604691931e5a0b7a08bc091022e475c01c80290d5a091415042fb8c7618e4772411780723ccc01483e4812300e4010803901220bec01484251a2e045c198802919dd0cc61d9824505fa09fa08bc091007202f4799846d022d0bee2108020812300e404882fb066210fc010433194521ab401042fb8072008401483f685bf044c5954091812200e416f90ae85eb2bbc59083bd156507ce05580ad0d95024605e80391e66024443381f3002231e46034091817a00e485787111e66024418f82fb076617443548713158a08a42ab856f067e0bd4216833a85f700e48578f33017a045c7a9921285eb10ac01042ef8c160bba178c2cf0619045e78e86cb1f2638ba048c039215e3ccc010801d09d202f4048811720d6004428685fd050a07cc25e411789d2390436540919e66484c136906b120100e617884fd0072018c17a82f110c602f404891d7101e02d417d4091812200e418e84ed022e05fe8f085ce822f00e4031809108460bd4178940d017a00e4431806301221c741e9831d004e1d4c6c2864b09da11dc211817f016a203c3658fc70d91024604884fd05e1024617a82f10072018c0148863063a0f4c05e82fb016a478458081170122203a17dc027063a05fc2d185230b2a173c05c84ef23ae203a08bc03905ea0bc40318863016a203c30781170e0a10fc21541178072018c43180bd016a203c3078fa1063a2eec2ab80f30ea61c7438a8513022e3f5c29a8bb085eb0bc401c8063004e218c18e83d3017a2c3c248880f016a05fa178c03900c60c7438e82f5217e0bec17a8575007230dc7e08863063a1d4c38e850905e2207c34f90cd23b90bc61e98039186e0bd485f82f10e6615d4031802710c60c7405e871d00ba02440bf42f180720bd42ba806310c60c743a980bd0e3a182c5c4847b0836142c27b833104da1934434880f05e20242198c65700220a1217ac03910c602f408b803900c60c7438e82f505f7108c1f042f585f600e40318863063a1d4c38e82f508f6106c20e8733066238f47ca865685eb0bec01c806310c60c743a9871d068230cc3998285129e0bd440786e10dc643021a0c0391776155c17d8fa101e630dc03180270052218c18e83d30c160cc432b865304ea09b48a184790e0a3cb440791e108560e5423e92b31a3e0d62198c6b70d7a203a17dc03905f630cc43180bd1c82438c14242fb8072018c30580270052218c18e875307a602f438e82fb0a463904886880f072a12743b286890022191a17dc03900c602f4013831d02fe02c605480b085e3148c34482950eca260c05d409193ca07344864039812242ac388941100710b7e38382338af2312a01cc09100724c1c855831f048a043a01cc23309fa024412286c501220914855831f0072043a165c42108d62ee201cc0bd012242ac12293bf22ae03cc119857507a60cc416583df0c660a1c87d846d285e3bbc7358e191d963be477d803911310b2e1878af305961b4c24c42cba0de11b423d842d0dd60b2a119c09106aa0f4c04882df0d3a0cc4855831f048a0a8c05e83df065e10fc17885d119de41bc87d86a31da23c6c712804104650bc621f87110e262c3c215846b08da2ee216fc091048a42ac18f82a3017a0f7c1e9832f05be1744178906f05f61a8c3618ed11c4a00cc119c0670f0e1e041198c331dd10bee048824505be42ac18f83d305e20f4419842df8122091436283d301221a441988245277e42ac388870d0e2602f43ba911d0b66)))) (q (q (ReplayFast.packedGroup 6 0x1b265bf89ce8c4345fc31046c582de04140d542cb88da0b2a085c86502151afe62f8821192d17fe24a8986874316c424a86af214227841d044d585f20e7c26a4487a0a2121c83a4539852e28ba115c0210455111673386431d010eae79086431dcd0e762d6856f088908ae2aa83ab073a174411585390522199460f45398aaa19941d58a62845715541d58665073a174411589110a720a444c745398cca18541188c6f0e521b14665439d875614e42aa839d0cca17fc59746ad8cca2bea2ffcf3d15f514e62aa866515920eae27f8428845727dc284822a873b0e743328429075613fc6058be50aba27ba1d5c4fd08510e7601083ab0bfe44c429c86ad073914e629c86ad922e0eaca0989b71326490447c4661885a13021cec91512460e7454c45ff885216b43864539a26217fc39f442980421ab436484290cca1b8c7a385390dd62d6229cc0730d5a1afc36484290cc21b8c39c85391e8d1bae2ae8b468d931afc3568073045210a4332850918d22a1235fca150d5b1afc35686c900e608a48ba86651e861bac39cc2290ba238f47a1855718d20ccc19c86f101e6188c216892320c2469c7af46c980e608a48ce8c690d911ab603986bf0a1208a48ba86c50d591afe35f84290cca142453147299e861bae6348c02885329dc039c02100e61ca41f2842924d23002369c78700cd01ce1f2842900e60b3494a8bd280e710a403983e50da61bac3948c710a121ce43a185d10ba61cd49e18b9f0e8e169c304850b225e4b3c07987050a92114412282690502195414782f08e8744c439cc42907ca2aea394c3e508522f4a375c3e508522952369c42907ca25822c7c2cd24c110a601084290b1e2d749348b4a8b1f10a436985a70b1e0b34375870d8e7e13047b592608dd70b3494a8a0c8da70084214858f059a130436986eb24c203ec39d872316651bae505926314191b4e47d892526164982214c0210da6163c37584288ddf18246c046eb859a1304930842d01e61bac39d873f0e46155c2a485450b4e1c4c5e492e9128e40c457546eb859a130421883fa8da7163c166867da4da1cea214c0730b1e0b34214873a8b1f163c36980210ba219f433286eb0dde1c3439489bb0e721d0c14886651f460ef457d4743a4d226f239cc66511ea0a4479e891a8e531994605470d8cca25ea377c0730cca2c72375c665148d1b4e2c786d315122d744288b4a8dc729f49348a788da719f433080730ba2163c1f286bf0dc61bac33085d1137631a430e86d31c7a11f425546d38ba21cd4602896713b63e8c14886d28dd701cc392873d225e155c0798b271c7a11f444b8b2120c24aba371c58f12651b26555926915391afe01090f88cfb163c89889328cbb38f48c2458f8a12008433e858f0cca28443328a8512521afc59c85a7134a197235fcc71168d163e2c7867d804219f433289a50d5a169c35f865d0cca2b22362c339066603cc3788a0922091afe3328a628d5b19943568baf086225bc9208d7915411af630c8c688d5b288c218893e8cfb0084260842d0cfa44140799261075519f626084310c91197618892cf0a26514c634458fa2622a2229bc68b226d08862fb930e80e708841f2807320bd0d66166835880e701cc00486610cca163c07a82cd07ca197429b8eaa8cbb198456089bb13b501ce32e82210d5a03d433e890f00420e7c482828305ba033413786bd2262264c03989148d7b1b5c53146ad96ba15745a5467d8cba19f42ae889f17b51a7e0108a348cfb088444f8c0486030e7c180465d8e7e0b34332890f13dd163e0108a6314b614de3458ff0883b31ac51a40f5873e03d2110c6632742082c3b988e107ca0e1c32e85370e3631dc2b5874302ae1e6c6d58119026a10742c7822105051976331891704161dcc4708387274215d43a181570f3636ac09a865d0e3631dc08c841d0a16163c709822105e640a232ec2cd0cba41dc39f466384160e7c3b9857515991976a099261136e03ec47c4073846201cc72d46518b4e252207ec5a501f919362d08a4285870d44161433b874a0cea028c51f00a1013e1cf804e86ff16ac1bf464b8ea24502161c2c31c15191e7bd940a8a6f258452a82cd173e29441ce43e587ca14dc312c38d2891182e46b91cc8bfb020492c45b386ca0a1a2cec11122e514e65a1855d16a914de1c085de8a6716840bd8a4289ab07fc20744cf8e1e28149fe4499824a0562211c5af0032047c595441d8ad631dc8d287d087c70a5c47243d18b5e0d7c502935e875748f439d439d81f627d21ccc1d501750e4e0ac907302a90e2e24a81070d5d0e06908800886d7167c2cb432d886226e2085c74f021500e61968b2b008a00e21aec0b709410d1e57f8b2909062c621a0caed15b61564571432d8f824dda15bc045056d0c0e34b8302864f26d44df8559139508ee11d8b5a8497092c54b4321a4ee2e7218ec70f0d11092e1258aa286370c6c5518727157d0c6e394872b17b10bbe9458b8e849b2ffc4af81e71645092e2ac8ab0847715645a4423392aa24dc2ac8944817b16dc2c1405f9a8a0022010c71d004202f43a9831d06820e04398826f201a3ed46b680df0476374402f832d1b0a0bba078cb2b068e237a05ec021017a0e641a0831b0e6209bc8068aaf203a0c9c09a83e31c360b6c32a4021804208cc1a040638ada3ec2010c0f10682) (q (ReplayFast.packedGroup 6 0x293c0108295052e0a445b283cf05ba0a8417a8373019a0dbc941861304ea484419240cd9e1a03347388b771e021b2c239903d1e2e3c1c9db8f151c3e4014766437386460a541b942f585420c8c14a82f506e747842be42f5859a0e1c78a42a1949e0a841d682f486df08241c38a4f23760dba17acb6503be16d4104802102b63cbc5ab8e3f05e90dbe2d182550bfd0cc6428897c85eb25c46368a64854316d41048387149e46ec14a83cf08161d743af82550d961a2212ac70f0e06165480f4209870e293c8dd829116ca0f3c79783a707d219fc3438eef04aa1dcc2e6820905420bd420282c705ba00841a49211064a0b340398f191dfe3b14710838b038e0f3406292830f26406c750432594ca30748a789e6858f0d2477e8f171d9a3b0c0dc82c7078e1f848318e1f00662cda17acb65070e0a541e78b6f080d0a861e793a316ca05ac14a83051c25082612a875f052e0a445b2820902de371415084051c3a35141d042a184120f3c9d1420996ca09543b985cd070e293c14a8291079e3cbc150840703be227c9e882091172126c3a483830aae0b345ab85d885430e1c5b283cf04ea0dcc5829283093601ea12ac387052a2d941e78b6f0815080e10180ba848300b4932423b823e2192119c073043708a40eecf410e7505de3b486e6826f152c2a98eac81db0e941b740e984aa090401540e792ae08ca052c6930cee3514908841b09ba467c17a80a501d203b46e280e727fe03843af937b02ed04c611d8b3a81cf1c14192850d0262450c1648e4301cd04c609b833081cf1c1428680e72632165c09b85bf1e59039e073937881db1a4ca2c867681d33514908804d0e32180c19282191d39029626e86930cee180c9088d45233e106c0268131014a03b46a29211009a180c07440a58d720292074c1dd118603a20eec719047a3a72074c21b01d105de84890f10dcd03b634986771a8a04c49088603009a106c3a7871901da038c84940ed8d2619dc6a282f509ba467c09886032422013420d874f0e3208f46e28e9b01da165c3af90910dce29bc87841318a1a1a4c33b8d45242213748cf82f50e0a0a8411e847323ee1c1423c84dd233e37140bb85970ebe4fa48a1813103ba4c64399814718c505de0bb914327d21da439942a184ea085c6198dc523061d7c1508e4288af3bac2a68e98843b135c47b40ed8e2a08740768dc485eb0bd46c8876f27d2221a17ac4dd1a8a467c2c880b51a8a4844026841b0c0622f4a0890ee844747043028603244905a602c806f09a240ea082c10500120b343048e3d0d6e05a49d78653043e108411186e30d01088e28e84930dd600ac1ca8475021a45820b4c71f020a088c39e4105820a1744398816881e316bc83081972252148407841818ea61d120b4c1050ba209bc0c086550cc205a408285d10e1609bc2d7871b0db60bd414043afa4c2297a14ec01505390bd62e88261845201120b4c5af02d106062d7870f0cc205a696a8540820b060495085570d6e38f408281688447155c00482cd1c7a1b8c0b4c1691156087c9d7870526d905a62d7811f1f7641843828680820b16bc22b801b004a087c7f68705044501161669174805b13fc016403996ae15543b6402d8a1200b49cc803909f223f201cc02d273204141d08049008a06a40b59142805b04141d08045009243c47a98915005a00e40a68284807343c47a98285122a1d7c08283a10092006401c87c1003a01345ef865d08f61da4963815b0ede1dc4022802d03be0e340b4891f075e098417a491f87620c545654261912e17720b4cf5315fa4f44a47826106aa1772082c7190d2604143b78b4d1229041610c891b1a8a2294a038105273205a48a141058432246c6a288a5122a41243af81050b95246e00a8bde922b086414c90f117be1aec83f43a18432008412c439b87360e822ffc68f07150e6e3a8868f0bfe0e6c8504911873e42ca480c2290c451c26384941091f708c447d48ff9f660a9a47dc02113f123e62b88a010e0a1d2a47bc0c7057a4f8247ad0070fde154c26b945f23d908be25a822e81673a8c05946cb89c61b2a207c75f081d0e0e77f8ef71c423c2478a8e73057e135c0e3838291d7009400c825891c33b6426b8ede91ab15042248e34913b4b8401582551139232e34d8607048218ba1dbc70f076e219245dc74f0d1a13ca0b3c42d0452059a235c46b20220a6245acc291312309244fc045124d22663918a2c90cf16c445a48638a2603cc99648619e9e4a3a428c9b501f623da2ecc5d9181915262d7811f11824ff2249c11f08a24ff2215c68f0596124c2154419823e106222bc05111aa115c08f85489083298432f8a588f8709bca278ad7060e0c14179807b0f8611bc6489288905f292490e8a2485e32ddc2188bb083e707cc17848278ebe102a3e1c6090f85208e146802a902331f459a436f8ae2311a1a1c34306dd203e11886208fb7012412c47c38e6209bc7ed86548e934a0c9b2877902a91d161918a8e8e870c347b3941e8ddf1d3c3774739851e0e52394c5a70b711c36991936d08a20a3c432405b8e9e016a211c08108451bae8f58cf2820b00640b8810526ed1b8e27f84fd0dc51b268568cd2874317fc38783a085df258c17743958b4a1dac1ca4555845615542ba8ffa8aab08ac9dc85550cca08ac90586c88dc708ac2aa86652442) (ReplayFast.packedGroup 6 0x12a476d8e131c2e1f5c76f8591030a0a5446e405d8aae01742a68edf014a00b20a4c2011d7d029609385e702ad017601d8187014a1fd43cb805d00ee3b6425384a91db617ac2bd81491d6606f417b4149830e465c0cc8edf1d7e1f5c70b40a5830e00b42e98f7d0f8e38a436f8eb303323afa02ec41308ca11848fe863309b23b6ca498ee2805b029476b805d0292061c01684a7097239741e1c03b034f385c0d1ccd3017e3532016c05d029200b475f81a309ba121c2888d691ace472a016cee100ba13742438511034e39740a48187014a3b5c1e18ed90826385c66988210f0a0a8c3f790cf1dc61b8476982a5005a3b221e1c1df030e11dc2f58edd1c2e16943eb8edf232e06b2111c6f3105d069e367805d09ba029476b8d671ad2010c0d3940121b20a8c3b386e50dba3b4c77182c11de2385a0a4c05d090e052425c86cc8293385c72e805d09ba029424383c3004a006401380e11d660a0c01082850292144411194408293334c3c3904b017e029476b803b094e205c03b82a30316096475f9287029246121e1c435050604a6010920480bb0174094813f827e3b72094c0a51dae385c01a83cd02523974243805d1c2e029476b8edb082a1e143c587fb0f8e0f0c0ec81cb03a23b7c75f8eb31f861f3c0c384a70d990f0e0948e5d086a01741e180a50aae11ec26f81291cba385c76b818703423afc3eb85cf1dbd0f0e06f802128dd04a677080a51c2e3b5c76d8415017e12a440b91bf0546185430e8ec900920e8202ece971db6029476b8ee102523b7402e80430092397470b8ec90c3a3962094c0a51dae11dc70b8ed909a2419c23b8ed900aa154c0948ede84bb138401a8ed900aa121c06281b727ce41f46fa878516120d2c1f6949b05763b5405d83bf03aa437c759412989c211dc76c84d1014a3b5c70b80351dc210540378487079a1e143f787fb27b618cc584949b1daa052475f87b51da63734370866f04ba144202ece970aae01742a68edf09c21e740ab405d8aae3a5c76d80a51dae10d42438e1708f600d426f83c3079a1e148038e291d6649540ab81c90ef2366c63f8b4f0ee213ec288805d02510f360338e168787029476b8035030e21b472e81a1033a3afc75983c3166d029621a804b08f211cc76e8e171db20f3474b854f014a3b6c21e91fd1cba1fd44978f7d033a158a052ce171db23b7474b854f0a7a3b8424392d70836137422e8511014a19140e68156879b012c21a8487079a12cc20d84dd0a22117405282d31ac90f3609d8ebf08e63b6470b84791dba3b6c1e681d10d02061c29d86768d0307444978e5d087a152c33bcd911dbd0f3676d843502763afc2398ed91c2e11e476e8eb3079a24bc72e843d0316152c0738edf07e6044a1e6c13b1d7e11cc76c8edb1c2e11e476e8187079a14ee2a5853b1f85198627780ba8cbb04ec74b46138d9a39722ffd06320f914f626284b31cba10f476d453b9b7a47f221ac53b1dae14f476d8415086a14a424381150d9a397401d84a9086e1fb43c78cd31c2d14f629e856f1db914f621a853b0aae42242f5855708f514ee21a84870a7a14ec2398edd1db2110477085ff0b964b5c26e85110c26191432e9043170e05e48de465d8366385c1508eb3039e076475f8e97018a2cfa322c6cf0cde3b6424380bb0b7e0aec7718b0909b249ca309c54f0a960f3474b45ff9c2e10d42398ed90a7a3b7429f853b0a523b6c2ff8edf0b8e441c6c845ff882e152c3fb843d1d7e032c72e43cd879a3b7a2b1ce291d6510f66738cd2886b129c21a81490bfe3afa21ac1150b5a129c29484871ace35a476e844b1dae2c0c84487050e1e1c4c278843514ba385c3ff80350ac604ec7c18acf1d7e3b7c54985d5166e1e1c3c587c90fd610f411585668ac7385c01a8edd1d2e36cc0ab8f630ef23b7c759854d1c521ebc3db87c9100e158c21e44359dba112c76b908909e22c0c08a84a70a523b6420986131d2e36cc2a786451dbe23d43f48803086a158e11585628c8b3d8c0ab461382763afc3fb8f811dbd17fe294853d1c2e3b5c062803508ee1e0c76c87870f92007a15bc2b7050517667ba8eb28b47062c2bd87a31d6513b66918eb2890f0354142446b837606e476f949b1da9118e6618cc10ecd101e38c8866875b021c8998407092a1d44357828f0e1e1c4437d870305164f141d68dd116a5116640d81ae888f09241f2440782e214949e244058caa1964276923e88071a4415c80810e710f360ec8d908107020c22c84cc878f144c2cd898c875b16c43d08594871726041c580870b621a6c12492e1113a3d6c852438b888e18149ea438383720fb21b9c28d052e27221b7c3f103be121a1b0c71911750c9695281aa85eb41bc3718af2858f244c07d8a96816702cc75242a18b224ec212ac4e1103108f61b08c32800f2104529400589b2190c00391a90026001445484628413031485890bc8267028400a40cd93021a341c380a12422191411e813308d502861e7838710aa2d9406694271e5e46ec1048387149e0a541e783a707d2095420584070eba0a842ef83e9074e3cbc1e78b65052a46ec527838704120334a138255080e102c3ae80a085430b34050c6cb0f421a24050827516ae0b1a12ac1ff019b46ec52782950d960e1c1e780cd080e100c37c8209052a1a2443f8254819b3cbc8dd8209070e))) (q (ReplayFast.packedGroup 6 0x4a600f8e8f039607442ec8ebe805b16d476e801f1d1e385c018802d02521e0c3c287ef200e20549c18e9702924b5c2398ed911c23b842a584670d0a2c220a4c4dd090e144476e801f1dae391476c92bf02b219bc36784870ce20aec35d8ee309b61ac2094c4dd003e3a3c01884871ace35a425384b9096a12dc72e878303461e140c3818f031a1f7c8038ebf1d664e0c45c8c7f1d2e0aec1f48f051b8e3b541d381c7079100b627e85d309ba16d476e801f1d1e385c01884870f061e143c587ef200e20243f593831d2e04a476b85311c8a159c76c92bf0bd610849e8857b1dc2182416690cd1d6600b47ba8fdb03f63afa094c5d31dba385c2e5857b0b6a007c7478031090e3b842398ed911c2152c49a85bd1dc6071c5678ed4824f11cc76c40e5803e3a3c0c680db0f0a0d2c0728164824b007c7478eb3031a385c05f803100a6036c03684871dae1f4c76e84dd08ee17b42888ed90826334c77087850fde0d2c3bb90cf041e0394771816502c61b742bd83a711ba4fa414c40e5890e07040df8edf1daa139c45140df9c2e037c76c84dd003e3a3c24380c5024a1e143c587ef0f8e03940c3818f1cba022c74a87bb003a16442508edf11ea3a5c1488dc681cb137424384791dae049c2888ee128ee3b8c370846b01ca3b4c70980550291049e2e985e103da06ec76f4125803e41c474740df803e3a3c70b8031018a321476c8e17018a007c74780311d6606d40c4847d03da11e43c18f751dae1e148318f390fde401c04b8e291a1e3a5c0ec88e08193007c74781891dba037c70b4097890e137404b88931da5025e00f8e8f01b606d43de81650af6121c70980e51dc603240f681251dba025c23b8ed8812f06d4036805909b2025a092c5d309ba17542e48ede81cb0b3c16d8ed300aa3b5206fc01f1d1e03143e98ed70b9615ec7ba40a58af6172a02ec1df003e497a02ac0c90fc500b61b584710e0a195200fc1251dae007c70b80350799007e3c387c9003e3b640928ed7014a0174016848709fa142470b86cd1dc21d3401a8e5d00aa1044210846d1db612a45b4843880ab015474b80df1ace35a407287130e0e38b414140e5803e3b6470b848700ba00b427e86cd1cba02fc029878b0f8e1e1426f80551d2e174c09d8ebf1c563acc9418dc71bde0aec0938edf01ca096c2c98eda824f433465187310f11039602a8e97005a37bc06f81d1281201746e39283014a13f42ca8295079501560928ed7014a3b7402e802d0ba6121c02a80e11d66385c01a83cd0f0a1e2c80387c721063b7c27e85e70d9a3afc7158e5c80ab049c02a80a502ad015601680550bce3b7a02ac0551d66029476e802d0ba6153484187b71efa201c3c585610a52385c02e802d090e35a46698e5d0be23f24366885328dd015602a80a51dba039476f854d038a04a402e87791c2e00b4105857b0392007c76c85d3090e359c6b484df0be222e415d81830ffa179472e806b19a602fc3c29103090a3b6c26d8421045e19ec7714183857600b42e980431cba01ac05f848509b60b547714129814a049c0ab40e5824e02940ab85e7005900ee01a8b36803f04940528edd00ba00b42e9803b0a52169c2a080e5003e3a5c2a793dd10061fbc80388f523fa38a476f84ed1db5007e016803b024a029484485291dae01742e9848702764a0c75f8eb31c2e00d406287830f0e1e2c3e487c7003e38ac2538612807700ec27e802c8077029476e81251dae017424386cd1cba04a476d84a900763a5c70b886d19a610f43c2854b0ff604ec76f8f3f1d7e07642d1403b82523b6c268848700ba1b3472e81251dae12a401d8413014a3b7401685d30a9e343c6ef87f10fea15ec3e48f7d0fd610e471485651d6608ac07087a3160a060a094c48700ba1b3472e845f014a3b7401685d3037a3a5c2a7812911c2179c75f82f7282e3aca17bcfe71c5506f60528edd024a3b5c02e8e1719a61e143f78e451dbe3dbc17b412980ba029476e81251dae00b42e9854f1a1e1fd47be87eb1c521594759807301c204a20a4c1d31da904960528edd00ba00b42e9848708e63b6402c892f1cba01ac0928edb09a2385c66980bf087a1e143c5854b0a9e1f1c76f8e9709c2179c0ec8ebf022638ac75990970176449415d83831da904960528e17083612cc96b805d125e39742398ed900963b7466987850f16401c3e387eb029214a422e9211024a037c0708e971d66153c714412590d604920a4c0a51dba017401685d327ba158474b854b01be04ec76f8d231d6638ac75f413f925e3972052c575005901760528ed700ba39740d08ebf033a3acc0da802d030e174c70b80c50785029602e8e5d03423afc0ce8eb3036a061c0168e170ba603140f687c520c602941e28ec8814b0acc81f405d827e3acc0528ebf1c2e017476b802d029211e476e4149817e061c2e9848719a61e2c3e381ed1f8606e476f8ed509c2378a09fc0a51d7e385c01685d31c561f148318cd2814b017476b8187005a0664759865d037a179c2f68edf1dba420c3d78ffd27de15ec2bf85cb1db50176016805d0182052202ec02d00ba3b7409f8e97030e174c70b85ed1d7e029436f413f80ba04fa1e1c1ed014b17fc3e2405d80ba3a5c0528e1705ef3acc01685d319a61e2c3e38e2b02763afa052c05d1d2e037c0c3848703a2066475f83c3094e) (q (ReplayFast.packedGroup 6 0x86a165c021059e0f9411482ca859f15740108009030608a41674183a072060c2ab8073002a44a4228828d0dd508ce00481dc8307008400481830466157481c807304520b2c167c1dd14be449c51642cb801235243b2873b03ba45a49b14233830600840048a4b059e08ca0c1c38d0aae3fe44308183225210b42d781ab03be0b2c1dd82cf26a60bdc290851f01d20f9217bc00905ee0c242ae84c117990c26004929517850bde004917d143a0fc458842cf8aae0d9a165c5571ff2147c2908861225216bc460802b04ce2a4a0c1c5af0712060a10dc21b07c90b1e0108a62857708a431242b78042292a150c5af0bb6175c0ef8557036244a40388a6885330c243328358852b14ac5cb933a851741b4577426587121f0a130c719030a4d3a12ec3110dea1af4898425b892a00dc81941a78d6e069a02ac1b900a9020e2d880828483183482940df8e42037a044d35b0635010e0218088845f4e3465b420b8c1e0b2a0e0c72518d208a40e041ed943e3e320e0c3810e7506f6349883304923f6449790a4836b254421693030671069e396876928c21a2c2c541a58ebe1d0a0d1c231245d06163018240830707fc43081aa802f16b400b4165888a3a2a0b1d2f92499036e06d89908293180c9b4405f889e017a09fd1250ba104a619e9204824f154c8334125a32218aa072c2c713f1037e3938be681b723ec55c40c9966230340f3897081831dd46c540a5958e197c55c409780e60984214409582b60eec8d640938e1e189c2a3408b8b62021c22c401d8052007412c400790b2001a02cc249070100b62d485ab00e5007e0498097003e3a3c70b80310da6007c74780951dba14c470b802d1db610540188ee10fe63b2402c8ebf090e1f247ef8437094e12a472e92c9030e066c0458cc8812b11dc049ce17003e3a3c0188093005a3b6ca128ed88127016475f809303963b640528edd0a963b7c6c88ed9014a3b742a580951dbd029602c8ebf0286024a04ac0590bce3afa049ce971db200b476d801f1d1e385c0188095012647f204ace971db2154c2a78edf1dba016475f85e3039e364201fc03f1a1e024e3fa87f91efa1e3c2dd8d5a80b300b476d806f014a3b5c02c84d30376024c70b80a50576007c76b805903be121c04a8ed909be02ec064814e812b007c747803f012a1e0c3c282bb005a3b6c269845f1bea23d43198e9701823b4c06d86e10d95036e5848ee0819300b476d81d1273604a2060c487057e0b0476a8acf1dc5029605280c11d6603240e88e17005a3b6c02c84d30376007c747848700a600c406287830f0a1e2c3f787fb04b61f1c15d81ed0176138c26f8ee31db2105c8fe93db0b6e1aac24540c980b2007c7478e971c2e00c406287830f0a23d409340c180b200b476d801f1d1e15fc7ba8e16814b007c7478187031e04fa04bc4731dad024e70b8053018a3f7401d405980b2077c00f81588117036c759405d904a1ed43ea40599dbe11e40168edb08ee3b64268805900de007c74784871dae138470b8ee1018a37d483e8b090f0a11ac1f682bb017607540ec8eb31d2e062412e4037a212171a016c02d08ee022c72e805d1d7e007c747818f006e3b5c01f802d01be129c0d3408b8972022a047c6851ea9022e02e8ebf005a11dc06f405d803e3a3c01b8ed7007e00b42438d671ad2022c72e84dd097217b423b85111db23b8402e80b501263b8c0479476812712e426e86dd0db216fc9c892570941023e4548e1680bb00b426e84771db200dc76b801f1d1e121c2348b6f0ce23b7c4708eb31d2e154c06d805d23d9022e00f80371d1e022c759818d1c2e3b5c01f81a31042129c1518124811700dc76b802d003e3a3c0a18e9701b2099476f808b1db223848f6855300b9022e23b802c80bb1edc3fc8d0e806f11e4016c05d1dbe00dc72e847d029200b202ec0371cba12e4273801f1d1e029475980db006e397476e848701823b5c02e808f011a061c00e8e1719921f4c24f87a7012615ec676405d803e3a3c27380a51d66121c02e801d093e28f470b857b1eea032475f405d81823b5c273801f1d1e029475980db006e397476e84870116061c66487a70696017475f81a501ca128c2bd816501261ea470b405d803e3a3c76e80a51d66036c66487ab012e076402e40e5803e121c0d580c9851611a2060c4e7014a00dc72e801f090e359c81a84bb27963da40d5805b039e17a42e740a5806e397423e84871ace35a426e84b9014a3b7c060858d0192061c04587bb1c2e00b400e80c7018a12847698ebf0d2235d42f28c7e819303042c6801f20c235a424380371cba029476f84b909ba3b7423e8e8f0192022c3dd892f2592385c016801d1dae01cc06384a10a6224dc7698691253a411488540c9890e00dc72e80a51dbe11f40cd8ebf1c2e031401640c1890e00dc72e80a51dbe12e426e8edd003e3a3c74a91a10bd6127c0cd8ed71db2104475f85310fed029625c859103aa0a842528027003a0614148808c806f3b7400f8e8f00e200dc0528ebf0182063c0c18edf01923acc2c885cb1dae14c40728e971fc2174c2e640e59ede37e42e640c9814a032475f40978f8a025a052cedd003e3a3c70b80bf19a6058c759818d0fa603940528ed682c711f40b18edf0bce17320c1c47d02c7385c05f802c829312e470b80c7056e3b4a016c02d1db5) (ReplayFast.packedGroup 6 0x2d5c7768c248007000c047886f00de000c0368291107e01ac4dd81c111a5023e1d987231161021e347848f09c61a22036c02100da021c4218845062a0ec2043d22310e901be001801b8012086c39f400d859a0772001c003116e01b403785870a3222c2001c06b010e0d544408fa7118a0cbc006800306d620ec00d4087800620d2035c02110b9006e2cf929c801b0d9c1aa887d000620c4036806b032a3e9c07988bf22ba22547f9825c801715a4375400391da0d542bb83a5001622dc00680030016171c00d806d00d622c42db8e711d7206740cd8152803701b40378358801b15c4005902a8007002c0438003002a1d4c38b872f0646006c047800d129e0262006c06f00d60444001809b076a008441d800d2732220404387530e2e01bc0cf819b0ece05740d2838f1df63b041f58ef2813701b4037809d011e1c5c00183230ea61cbc4a7801b0016021c00a80998d0e149c94b408f8006021c036806f00d600640b783911d6e026c726401b810e000c00a829706461cbc38b801b11ca009c085401b8036011c51d401b800616bc006939900de01ac0d881af071e2dbc736400d8006002c006838f00da01bc0358eb71cda05ac04c400d810e000c00a829706461cbc00587530e2e253c343929701c608ec293400b8042000c0438015073622040058fcb106d002e41d93b300d60032001c01b071e023c00d800300da01bc0358e6d1d6e06741c2800a811f006c3978003010e01bc035808f077602ac1c78e6d03363d4c760837507d608948c98ef2815701b4037809c811f01b4037808f013b0e4475b408fa54e01bc1c88efa803721d4440806d038621ba005c8712446211a001c08700061734440883f001601ac60a800d9fea239a005c87511020f7c43783bd00da0e9475a40038016021c38b806b1fa63d4c04792a7001a0a741a280b502e2164c7c7872f0e5a04e49e888d900060e5400d809d1cbe190c73a409d910221d41de886e803739ec7418e470aa62b92001c087053a0a7c11383450b4a02ac48d8fd300de12fc0ce800302ba0c7c31783811f0a0f8a006c087001a1a1c0478f531c723d4c9e88164801b021c00d400b810e023c0438f5300da01ac005829d12360a7c05582271c7223649e880d5013a190c0068e4881ab0a7c113806d00d6395c25f80030c5e0f3204ec29f044e01b4037806b1ca212fc001862f0791006e788809b0ed24fa4793400b8cfe021c7a9806d00d6002c8c982c901aa006c18681a711b20e0c04dc4b920d5002e337800b02ee3c42005c00b013a026c036806b1c92395c72a8e4b19f218ec3f34087856e021c1e142b7875e0e2c14883cc82230e3c7364087810e169415b817313d60a444e281ad051a0a241d689d311fa044424b8f78875b16940b981ad091a23f215bc3af0716021c1e9816d079a0eb416a84e3194203bc14780bb213a0ada1f1c06d10e63f3c52f43d3938a12541e6c06f0793234c7c288e2878722dc036806f0b0e409c43a4087810e0ebe037806b095a22121cace651d12190c73f434590be1e7a18fcbdf053e0c7c1a243839c92395c31d8e54870301ac41c887b1fea23321b5cae919e90d9e459806d00de161c28c88ac86b3228428c858686ab492c476416591b201ac0b283591cc2524c31c8e6882cb23641aa806b292605921acc06b0c7618f43428e8286ab01bc0358cdf1cc509760108856822f148428e851f051e0a44211802a8047155408b89ab0aaa045c2e8822b012e008c386899c804749a42aa811714e21744115809713361c3401141178ba208ac04b8355022e0d9c1b54117845617441aa8381022e025c1ca838306b2270c28c80210e4a09745254395a4d20e0e1ac809713810e061aa85d10456025c1b383810e1a26521c0c36706aa174411580971e7a0dae386898486cf025c93489cd06b30d542e8870d04550d56371835506862e421aac35505d649a45ca435586b20d5456a8a8b077a00842638a1686ab0d64218835526e23cf4491435588620d549b8435986b210c42e88291012e48549b843598ba2025c5ca9269052226b215bc5a5080638741ca41058cca0b1a04bc0970dc60b34a098021083a292a04bc097233a0adc08291d2822f106408b83e2820b0adc1ac802124d20414a09867c820b04143328be4856f46741ac8c05020a302c3329413056d0d66010889712f243e2022c04504550cf64958aff03ce2d6a18dd2fb18510c263b88d3e85ef32c4659876685df073c33042cf93da2f9a165c51d0fa1095e27d83b8848b138c5c242438c8e0ae2119d471230908be21f842a8437174410d81830012287411783e50452077451a811b04ae090c122422f8436060c2ab800917c22f4c8be9127085a08a48808f5d01e6498451a421b943a008410d800907a641dc5288b8322fa14c4930421b8042086c1178073045200240ee9076845f13f40c1421b8d5241dc0c1800904021cec0ee871f25d208a41174183830608cc58380210e6a086c11142338ba2060c17780210e6a088c004912722fa287439d926104521c84298862516f5060e2e880210012060c07983af030603cc01080090466449c114873b24c218949b142338466060c079802100121cec93088988467060c079802100120f94114823303ba28d2119c55d0672292a0c1c2330452060a119c021059608cc525421b8012))))) (q (q (q (ReplayFast.packedGroup 6 0x36ec1608035050a36e410b86d11d0a4eec3c282a30fde48cc3ed947705ee36a426f84771b620b44298829517362eb4a278bc10455070601c82850e321c7410b81c1056648ca0e0c2d9042e070477781fb04e618cc01c8d87189a36a46d680351c6507ee21687630ec2133438c871704de36e46438dad09523e1a0e0c039050a0b6432786ca833b369c2628c8682f300d40198d4e826b2c1c19040ef8ec61d6c3b08c651a7a32746dc88210296063c23140438312345201cc039017202dc3e6804301de1744004942281df00e405b80ad01721bec3b080ee808700e405b80ad01721bec3b0804301df03bc17d406596ae3812021c03909ba00e4270803909ee02dc05c87630dfa165438b914301de24645ab86a31c1100e601c80430a16142414d8065008615d43b1875b1e9607eca2e84fd03b207540ab827b00e6070487e81ac80cb010c2ba85090a1600e416e87630dfe1d6c38b80651e9607eca2e81d923c2055c1c6906f07de2cc2032c36d1125010e01c80431e96019419f404380721d8c37b86ff0e2e1bf405a8043071a170409a8db906ee0b340ed83e116ae36d2021c0a9016a00e43b186fd008609e413d8179111635940ed81d30b2e01ec0ed81d307761c6438b8d3919ca31847028d7b1ab2344406290bd0066084406e87850f0e1e3463a819d200e0d2c3c0880b069e0d5c714851b046a008c1ef8237074e229c19a41798e321c6c11d8179041108d6a2982351646439c33642098e321bfc38b82cf041207640e791e103aa41bc6288d2919ae33fc6b58d4b018a42f406e80330f0a067460e8c75200e17ec1a78cf11c51082637f87171b9631846bd8d5920de00cc10883b900ce43343c28ce51ffe07920bcc71b05ba1d8c38b871d0dfa16d403d8597208605e4104906f07de2c3414f8b1e84131744819807280f71c6438b8112808702a405a80390ec61c6438b86fd0086073444888b90b2e044c09340438072010c03d41278e321bfc38b8da31b6a47841a1411396ae008c3b6407b9b7231346928da3018a42f43c2900700f607640ea8113029e335467d855708ee11e407991e71c5236a46d3801f0aa2104c13a8d470a6a1fca03dcda30e321bfc38b8db500f607441dc834280f7055c66a847711ea36a2021c0a9016a35940ed890d08ee11e46268cd51b6a36a46d384d7024d00e63ad839f008601ec0fc840b07ae198c01c404385e602dc434839f016e36e418282f3060e1d8c38c86fd0086384c2be859512a636d2021c0b708de03bc48c4039873e0c1417c82f307d21d8c3ad86fd00f606cc0fc840b04a235940e9814f0b2e00e469c8c611a22082468081870086326201cc7190e2e00e21a1d06f00462bca18fc7170e362ec218ac0d104190c0e38b87190e8d0bee709868881c7169c07142b782e6147415b42e786260cd47e7906d01e6056c114934d184a473c97f87650d32237a164c021027f0a4409f42b78c9a486a061c0c3054a0b9a03fc5b100fd08ee011902f04750a7e58a8921217508ce00e823282630d0c098429d95e208c45014271a4661f6c000425d9b56126211dcb070e7908962a58eae816702cc5ed822506a506f603581bc827f01ac17e824916d901ae09f806b0d3647847ec82fd04920a2415c84e1060624ba09fc711282101aea088ba100d618149708683145d01ae27c87110c021c0c38780850ea6142438c834d14ba08ec3af87690b2a04fc03583d9228501ae2e8806a827f0d3405483db027e01ae619806a847718041a6869b287d089e0d78022844b0bec1d5417783720afc02a87c702ed07761c6837683970a341db41af87661c8c34f82cd07661c8c3908bdb035e2f4c15d917483871cfc8d1821a838300b40e084fd00e507062ce85fc835f00341f241a78986187a02ecc01012e2732006c2290019000e001805c834b000c3dc419f8006431a0cec00310010656001877a82ef000c3ac4167800642da0b2c00307d905760018c5c81ab03546d8411189de0942075c6010e321cc408880eb0c521d5c1378e3b236a11b486540eb8c0234d439881110f36110c22988c921a6180438c847501d6432a088c6010e321cc493292ff239e160490884430eae3604703847501d62294138840481d703ac20f410b831226ca071c3b711aa150a047c09104a1016602c8bf702162a9c0478021147e044446783a50e0a3db43af92e50a85023e0108a3f00b22fdc0888c431636042c55383111716038c5f7808f144214242b984fd17e21c0c5de8515229a2fcc3468d4509ee2592047c05917ee2e2c0108a3f02162a9c5f58bbd217603cc6348229011d044602c857917ed042e02c83f317ed0166088805917de403c166805f154e2e2c0858f4680b301644e38097282619940ae4059a01e0b3402c8bef0cca008c0aec50917e9042e2ad8bbc81c7042c5fb80e316a20bac5de40e381c62fac37182cd2545038e28180e282a70b3437140e38042042c5fb8bf50cca14a451f80e3282645d44e382290982498421880f3109e2d42085c10b0223008451f410b9a262fd41f98aa7225e03cc1d28579011e311c1148d1b17e1038e5c5894d147e03ec5fb858f0455035607b8cb08157072c650409d81a2224a04dc6cf0c661adc004866a81330b4c45193de811f0e942bc930707260094087408b89c20e62037c16712a101b6079808a80d7) (q (ReplayFast.packedGroup 6 0x1c6438b871b057e06e41f58da503e22c3406181870ba6157c020824d067a186c89f40419b7e32346d287e5030e0a8c3dd401382f231540208c40800f11cc000803918ca36746ae8dcf1bd6031c019800510fe179c7208783094e13143c38c9d209601e2002cc65006600e46ce82bf0ec61c643ad871b0ec234f40dc800509a237dc9fb841b096632741ea805708c5001663280391b3a031c0cf40018df61bdc38b8761015600040268473033a09dc32c8005184a001c2718bb9000211cc05582770e2e1bdc37d8659000a309436180079bda51ca002c0ab000209dc37b86fb009a11cc32c819d000a00242ef40058df61d840838688800302ac38c86fb0dee1bfc38b871b0ec2001400080f300860eec024839f071a001c00480130532332c32c86551f3a1b0423b805507720bd45728af305d62a22009c005000e0024055838d073e012402183bb000203cc38c86fb0dee1bfc5ea847b09be004c32a86c100aa0ee4579802306fe08aa02ad0cd210a0542009c0090ec211ec1059184800f02ac1c680490086000400287190df61bdc38b871d00aa11dc0a2814d0cb2001c5df8c2501f60294009925280ab0c7c002847b09be02ac1c6839f0092010c00080f304521c6438b871d00aa035c61280a518d2001a052c7190e2e029206bc3bb0df61bdc37f87170caa41bc1dc82d5219a23f40a8405580aa0e3411487170e361c740728c691205015638b871d01f62992024c2770155010e0558277000200140558049028a01540218bbf071a035c8c280272969035e6df85311b91010e0a0814500721d8c37d86f70caa0e348669251008636246df8dc91a5233fc06381890fa5010e86687190e2e1c6c38e81d7296a0b6c56788eb10d2033c151804318e6039a02ac141028a1d8c38c86fb0dee1c5c38d8c55187a314462f836303ae14c414a8655219a0b6c9288c3910d2062407340498002001402480f30072358c6b78c45199a35aca6687850fde01545df85311aee11dc6b888f528ee35ec67e8d8280ab1bec37b80fe8093000407980050df61bdc02a8cd701fe00e466882bd186a00c466b8717009211dc66e863d1afa30940fd821306b501560008005015600e438c86f70dfe1c5c38e80d706fa36246288dbf299a1e148038103000e2efc2988dc908ee053402a80890e7a3092081c0f30df61bdc32c865508ee37240a882d52706034c1778dca81af000407986fb0dee035c07fc6590caa11dc4d040d78606001202ac63d0c6e315c6ea8d2f0a5e1d0431f404981e611ec0a884df01a6228a009c039002633446908ccf1ac5004e06394cd0f161f1c02a8cc723ce3472000c00500021c5c38c871d2476001a000c005015600e43b187190df61bdc3ad87170e36082426f847708da09dc32a8001027a051c0098c491b2e33446908d63018a479c6c480490be603fc6cc40138156001410484df08ee11b413b8001028e04f437d86f70caa18cc3b187190eb61c5c38d801318be30d461e80d7009217cc63080ff97c604d42ea854d0cca2f1a06bcc3d188a30d401c86f70dfe1d6c38b871b06fa31442068b0b06a204b4586855b14e5012616d81db10d20442009c0ab0412137c23b846d04ee00040a380490c6608a4a6687850f163ffc3e3801305460864159802b01c2010c38b871d0e360ce483b8a64808734dc35f8c9703163432009c0c7028e04f402487190e2e1c6c38e88eb071a0964094820f030e03fc6bb8ccd1a3a1b7c2e98223026a008c897824a80031bec37b86550c6600e43b187190e2e1c6c3b0871d186232bc65c8cab1d0a00d415e81fb0f0a1e1c1a48fff20961f2412f820f00260b54000923304e236dc5e08cbd099a37f4254886d1cb210dc1158c6f1499000601c8caf05460acc00088171bfa129c8488cbc800b02ac01c87630eb61d840028477045a31946ce8e01006a010c2318e7d0f0a0e7c8038fff01ae00e46ce813d19d209dc6bf81471a7a20741a480c723ce373c0db82bd00a6040c71483dd1a29040e2a693d11c0a37dc6858f731c19035e01c8d9d027a33a413b8d7f028e34f440e8349018e479c6e782bd0df61bdc319865504be003c3cc839f0a9a342c7024043800a319401c8d9d018e08b401a84771c0202ac11487190e3a14c43c187850f0e3ffc7ef8043003a09dc8c28d7f0c660af40fd825f001e31a40814043800a319411680350072367406387830f0e412c05582a300864f446fb8dfd05663272021c03908ee380407b822d0a6203cc6328d9d018e00d426f863308da035c3d4804319d205442a68e050bce1e72021c0391b3a07040a090cd008634f206bc0d71c6d001605587630eb61d84632847b0296118c002814519d100166f58209000a09dc6bf4005807236740638fd10f0a23d4702900701b200146cf8e0d19fa373a104c6fb0dee3fda0e0c1410e360d241c4836506c607ec5868d6b07d634720cec7190e360b7a055c1c10e321c746268da7009a082410b8db9276e11cc6d48479033a18cc31c8dbb1bd236c41518c4d0072361c063871b0e3a36b41598c87005e1efc2a78cd5104202ac0c3825c833b369c2398da90072361c38c871b033a51c420d8dad27b61fe4108c78f2999067601c8d87018e369c259819d223e36b2104c039050907ee15e949d1cf907060e080390ec61c643ad87170e361d8438e8d87189a) (ReplayFast.packedGroup 6 0x343495883eb190214d2003c049000a0004239804105a2001c018802f1be100c601c8d971aae1d849fb84b325ae019415c8c9700e60392017c049000e317c01c8d970002355c0198e7d0f0a1fbc2398de50082001420b8e33219e18cc0218e02800f11cc02082d10072001c02380570c8200bc03c80c51a4221fc0558d98805f0004017847300922f440c380cf00ae1904023800700820b4401880331cfa01ec3c587c7009a01d46f3941b1f8634bc01c8141050d01d6270808b06fe1442026c187019e0684697882b1f86370c12a8de68063031c0c380cf00a611cc1688d5109a201ec0188ca903423464a6681770f16352c3e382551f863562017c0570c82011c003800108e60104168804d00f201d46a88c7b005e01ea03ac76100720ae438c871b0f5a190416887170e3a00cc73e8787209601ec64782a500ea061ca368073066232ea03dc039017e38ca03cc00100820b4401c8d8f1a8600cc3df8f650a9e18cc66885b304e5015e023800700020014239804105a200e438c87170e36129c27e84f1098a231c02681b300ae363c6a180331eca2f8c32f813480af013402b8d5118f61344017819f1c661efc16082bf0c66152c6af8d4b19fa356202bc0331cfa1e143c387fb209601e46478e3309a2105c31986390912216c64f4047800e000401c8047094e12cc2628d531b26015c6494047800e0004002847300820b4402480390e321c6c03d80cf17a24fdc02381871bc2354c6c9845d006639f420887850f161fbc3e390cf1bf6138c28880bb0ba608140d9916b1a6501ee38c871b0f5a001c000847300820b4438e807b28da01cc06b92d7000200e402086f725e646c461940e58e321bdc38b82a52362275206bc76100720ae438b871b0e3a354c6c98c93197a0a94198407b809a00e40c380651aa6364c64983c5215a01d2032c7630e321c6c20d819d07aa0192003c00100820b443b187190e36001c62d841b27ee12cc0ce83d500f601964608b6f0361001e03280391892012423980070ec61d6c06b80cf17a240fc28880bb030e0a8c2e98205187a17cc0f781db18a1035e032864108e6315c0008c41007231240208c2d00f6061c03a8795206e4f6c05fc63325e609ca03dcc410072312461682a50ec20ae438c871b0f5a1c5c38e946d00e60cc4618406588e6315c20b84d10092001c0008c41007231240208005094e131461680790f2a1e4481b87fb219e4f6c2448c670c6619bc16c86c68093001400086fb0dee1bfc37e847708f2004c020804900ca010c3198eef0c9602fc2ba807a8187310430e8c5480f71c5c03d82cd16ad02fe01c8c611bce36647198df2814b1cac4df4065800211dc02086f70df6194c030c03925e630ca024c4770082000401c85e100920a1c16886f70df6194c11e86f70df6194c37f876100c23e543448f530b9a0ee2030c0390df61d8415c80cf1e22087c619808b0d1246ba024c5e100820b6427087630dfa3244886825b0b8d010e16c86ca808300040244005808231940008479002600e46ce8d5d1cfa1e143f780c708ee37ac0028043293638341628d7f05ae21fc12a80cf01de0a9464e404388ee37ac23c8ddb0826381426b84610aa633a40a28db880831bec37b86ff0e2e1d8437e804109ba138c27084f70c961a24700821b00c901067008c65000a000402080391b3a357406380330f061e143c390071ffe412ca0e8d7f05ae357401c8d9d0ec2087c02180d3019e34f415c8c9d219201d40c58d14808709546b28de31c0a33a48418d1480830004319800500722edc645400798ae317c37d86f70dfe1c5c3b086fd09ba138c27084f109ee316c3448c610c96060c2a58974800b31940038005000200e4143814d007236746e780330aae1d8c3ad87170e361d8438e840d1a7a06e41f5814b00c2118c0c3873f1241001e0008d5c800b00046ae8c65008237ac0198007008218cc01c86fb0dee02946ce8dcf0cb2246406382bf000a0b643c1804301a61e1470287ef08d24f6c6fb40a5808211ea021c1c7017d01060038001007231946ce8d5d1b9e3804063803308e608b43c1878b0f1a1f1c3ee8041120a0a04021826d274a34f443f80a48083357401980391b3a031c3c1878d0fba1e2c3f587c70f0e412c6e787630eb61d842e984fd0186010423185310ace01cc0c38da500ea1f4c69e8c9d03363452020c0410bce04ec702854d19d1010601980391b3a373c3ad80408187357401980391b3a373c3b1875b0ec203dc23180c30196010620680411a79030e6ae80391b3a1c6438d8761057232741528079065a26b2003c0070002091405240bf89ae067a055c039018e01346c780cb0a9603dc65740a5807231946ce8d5d1b9e381470680c700660afc0e384db033d015e3648078809b00e406380bf1905012601c8280800f13842da80010072001c0098ddb18ca36746ae8dcf018e0afc02480d310fe179c28884a70f061e143c390630ff6412c3e48079193a3c446fb8415086e013423b8deb02d2213479f81bf1f49013601c87630eb61d84700853108c606847a481470811012601c8d9d18ca00046ae80c7000e004c69e87830f1a1f7414080391b3a373c1f582bf0dfe1f9406182a3193a0b447a980cf01160ee2021c0c70e321c5c38d871d03720fac3f28da503e22c340c3855f049a08c45034041818e))) (q (ReplayFast.packedGroup 6 0x1c6c38e82330501001e00181d9000b00042848d908007000c009805300021b3c01c875b0ec21434002847708f21b9c0038d991bb2379c702803508263a143c287870f1a401c3ee880b013600bc672814b029a32fc69c80d90c7e20949a881950692372c3958551041e0c5c16d8273042a35ea017c0391b322b3c6e58825028634e2003c0390ec21d6c373847908ee1b3c0a2814b029a00bc0638007299a1e2c3c687dd1016026c0188cdd197634bc4128dc305b6450c0e9810b1a0d00c6a66878d0fba1e1410e88f5199a331c412823d19ad001e3b1875b0ec237ac6ed8ce9000e118a017c0391b1a363c6688caf000f135c2a9803e800b000401c875b0ec21b9c00080070062142438d87170e3204d401784ff0006004c01c847b071a008c019912b16ae36646f38e051b9637cc06382bf09a24f840028d7b013630ca019c00300021bf437b800708f60e3427f86410e321c6c3d684f90ec61bec37f875b0b2e192c30583cb00964fa402a4031805e001c0098053007237fc6cb8dc91bca031c15f81c709ae05943c294cc805f001c4a08007000213e4286801300721d6c3b086e7159e027c16d914303a600c46718dff1a6e379401790bc8063001c23d800109fe1d8c38c871b0f5a142438b871d02620544a369355035900be47a8784800f000c009800100721d6c3b084730dce001c01782db0062336c6ec8d8d1bae07142a680c7228604ac0e980dd1a0500c627f85090e321c5c38d80311c0200cc702403180721d843ad86e705b61bf427c84ff0a1214343b1809f228606cc0e985970bd600c46cc8cd11b2e348467b8d930a9a1754589403189fe1d8c37e85970bd600d401c87610eb61b9c74287850f1a401c405809b0062338c6ff8df11a1a134c62781a5069230fc6bb40318e36142427f87630e321c5c38e8135044604c42188617071a008c0448a97078e47e2017c00708e6000427f85090006004c38c87170e3600bc0188cd71b7e37242a68135026210c41c68023170100c6003800100721d843ad86e708e6000c009803119b6363406391e7071a30fc6b740318002004c2398007005e13fc28487190e2e1c6c0188e01006733a42a68135026210c45c140318002004c2398007005e13fc28480390e321c5c38d803119a2365c2a68135026210c45c082cd004500c60098035000211cc01781c70eb61bf401c87610dce13fc28486cf0ec61c6438d871d018e0afc7428ef1033e1e3415184d31016026c11993d11aa6165430e876c805f1c6c28484ff0d9e00e438c87171b3237fc6ec8dcb057e04d4778809705e1001e00080390ec21d6c37384730a1a000c00986cf159e001c6cc8dd91b963a143c687dd104a050469c400780021b3c00980030a1a142401c87610eb61b9c003802f028234a2017c0010d9e004c001850d0a1200e43b0875b0dce001c01780030062050469e40318026000401c87610eb61b9c001803102823482018c035038e031c15f8e85033e1e34269880b013605049e88d32805f11cc0a08d2c800f11cc01c80c5000e363456780691b7e4f5c3c640078072001c6cb8e85159e1e349eb8dc8800f00e438d871d0baa00ec3eb8b9514961e2c07d87c7000e04f465783eb159e32d2001c01300021b3c01c875b0ec200bc6c38db500623494286850909fe000c6d885d5006611cc6d386e700761e3456787dd104a368a019c71d14961c6c5ca8db11b6a1c6438b8da90a9604d409880f724f5000e28680391b0e014c367875b0ec211dc3738da909ae2b3c0018da28063000401781431b62034c6da87630eb61c5c38d876109f204ec17b80d50a9619c46d484731b4e36e49f4853100122ec2017cdb519aa00bc2a685531b6211dc6d4402f8026000437d86f70dfe1d6c38e86fd005e155c27c815702aa143427f80cb190e334c3c29007210633ec3bc8d9b1172192c9f48084805f004c6d8847708f236a48348da6802731840098c35005e317c2a680f71862000438c87170e36142409a8c4d028e30f42ea8bc7071a008a017cc61002630d40e2847708f2315c62a855309ae343c3fa8f7d1ab651a46184013989a31843b1875b0e3605140a0813d18be30f42f98c310baa03dc5ca854b0a62315c2398c54800f06ec406400590260842000c0390e321c5c38d8001000a012400380131892317c0618281005e4e9463386d1178a3062017c0010072001400380131892030c14087190e2e00cc60c86d10086319a009c049000a001c0008013007200bc6cb8d431b1a1874033878d10160a04030847b0ec61c6437d875b0e2e1c6c3b08633274a11b41368669026a21a400484fd28ba1a242e293b0805f000401c8281005e00040038013018e00143c1878d1016012423d87190df61d6c38b871b0ec200c431993a500821b446af8ddd0c3a19a409a800909fa1a2403985eb05a2080484640418c661bec38d87610dfa19ac3338b7f04da09bc00486e3045621a434486b30bd500c60008060805f00040038013018e00143c1878d101601246ab8dd70c3a00bc6f880410062011c3688de91c05011e38c8717183200ce1668c32806318cc9d286670da2380a017c0010092355c00280071bae187400980c70f061e1c3e4847b09be00e472c8415192e10e421d80cf094e144401782d1050100be3b1875b0176517438c887f04aa022c2e28d371b92) (q (ReplayFast.packedGroup 6 0x4ab2006c049001a0f941148f4300590036024808b07ca08a42ad802d001a458a045c02d009206bc1f292c5153101161c38044809306bc0048abb0e4a294439e401983fe0e7c0a7804f12860064024402d835e03540109226804700840048a54801731a45164009835e022c00580090ba2045c115400b835e002406d802300e6022c2e88493051e002a011c0090472091c045802d035e002e005802281af20b402c40c5818a0c22065c51d04c5022e06d8009035e1744011822b0e9e022c06b80cb0cca2dd206bc1af0ba2002414881af01ae03641d1822b00121744011874f0116199408289a520a25154296873c81b306bc11580090ba2008c3a7808b06160fea06bc1af045600242e880230e9e022c06b8a67253e2b6206bc431098206bc11580090ba2008c3a7808b0d59025e17e92f2810b165402c4045879e2152019cb8700b100b61148044801300cc00d8009005a025c2d58085004226dc5139177175d025e04b89b6805b471411340098066035c004802d044d002601082270402036400482cd0cca02145318575173203cc49e40db835e1b8a06cc5290197008430a81af0195035e06b815314ed035e010822914ee00241668665004616ac042820114c6501c19c80f31bf10356010907681971cfc39d86490dd21bb43928abb034e27ea063c64d105903163aa84d481871dcc1038910814f0484053884b032e03c439b823e80c30c8c3a981cb21a5014e0298bb100c203cc07d8af712e101863a980611762303485d8be680c31a742d48060817f24bc036c7650571016e03690508003000402d40ab80020602052c0010ddd027e000865a813700042794099800220f2045c00106d102260008d3a810b000435a407b800221da03cc001269d01d60008b4c80d300048874067800244b2032c00116c10186000918680ab00043b3404d809a15b48c087050e960e94026c4fd244201541578059009a112c2d6856f2072046c2a080f30a26018434c869d0d1e006c033806500d20ce406d82310c3212044df40698c42203c03480a501b501a6310880f01b6277c188825280cf294c4af8ae715e1018602684fd0896488481c811900c2204423e85ad0ade150428982af00b2141c089858280cb292c4818a0302be28ca030c5ad08960e74465856f0a82144c81c811b00aa013414785d1059e30a460e85f90dea015e532831315f9015691084fd00aa1a3c00d804d00aa1a3c34c844b0b5a15bc81c811b0a82144c60e8a6517ce30a45b88aca80ab0abc02a8b570b5a112c15780590ade40e408c839d0a820a3428992d910210156225804d004617446a2800f120d01468928f96809b112c99180510b5a112c026838d0ade40e408c91110a821404133828f15262044247809880a316b4225804d071a15bc99188f12072042488880510a0233641338fc9056238dc13e404d80c606bc34c8c1d035e018c81c80f30d3a01344a5805380422992026c02106722992024d4b5104d011e63b81d90ad60e7c8a240439e1204dc78a404182d623f47f2403f80021a54629838b269d00ee0fa9238807344bc43189ae806b24e49ab4033835e08aa018c1e70bb500be1c380ea802708ac592400f869208ac4b0800f004229545e98c71173e4b9481c400f869208ac0398229004231a452a400780422952002c603099e1814303845b03d9000e0ba882280031bfc002802f07720004284800309c2003c01c86f70eb636443ce81d9081a0df4009800718a100be00180010a1200e43ad876102221b9a002c00303aa0012007c0010a1a00e43ad8761005e003c25e86e6801f00bc00780390002142400186ff0eb61d848f081db039e3144206801304ce0fdc373402f8002142400184e10ec61bf401b400f801e001e00085090006138400385b500721bfc3ad8d910b8e05fc3ce825103b207542bd840d0026370c66b8d2919fe00bc7ba8dc9196a052c093402f8e361c6438b871d0a9e03dc09a8223004641441a040138e321c5c1a1400f8002143400184e100721bdc37f875b0ec209ac373802f017607640ee40078072003c624800309d60004367875b0ec21b9c2868007005e30d46288013188a0b0c3ec8825187a073c6504013801e319400184eb000200e43ad87610a1a1b9c017800708e61c6437b86ff0e2e0b6443f8c3d081a30fc5859327059a030c591400f800613ac00086cf00721d6c3b080070a1a11cc373802f001e36fc6c68cdb018e479c0348d6f0f1a0b643ee887f104a34b2007c0070072004c668800309d6000428687610eb61b9c0178d89006a019c3c290071ffe00c46b18d9f001e0792018c039000e334400087610eb61b9c286800305b2022c67b8c3f0692313a009c035000613ac000850d00721d843ad86e7005e031c0098782805f0b6c40c40138f1a1f743c29007018e001c23b801300620004367802f05d100c600080390ec21d6c37382d90a1a001c00182bf19ae30fc0458349189e33fa017c00100721d843ad86e705b2143400184eb054602ec00186ff23c23d4a009c7dd006a000401c87610eb61b9c284850d00061b3c37b86ff0e2e0df40098d7f1ad60afc41282ed1de234741f482a3005d004e01a80010d9e24c4063801319d2479c6e740138002202c01c87610eb61b9c04d8012805f073c68485bf002a002483740138546000427f80390e32) (ReplayFast.packedGroup 6 0x134885844f0882114423c81b5000610b404b81bf0a860134886808b00660384091847d009a008413482811c6e4db405f4097809a2a5404b801b014a040c02680b1240e4db40648f22812f0134036d31f0211012e00184df09c6195c137806d0006137c2718657009614fc424406d88f2000c26f84e30cae138405b80c700424334019919509ba02b422781b5085a33ac7fc8ce10eca132c707801b012e050443c827704f201b20a0c01b0bf2083448080f4818f000c26f84e30cae02dc056847902a205542288269073e1bac10640bf80c612ac0a0408b837e021201bc44f009a022c001845108e6226c01081b509f21104284842d017e06fc01b92d7109247da05fc8291c7a006c04bc5f90c464c7c0a0408b88a211e400182fd01160a0413486eb017e16e2045c00308a2113c0da82390b720bf43af8f2d0a6e1a840d240639eb204f406390c5011500b60df815b03ad000e0318003089e1d1a001c063033e000c010800b0602004c216844f141e06d2001c02100c6002c0cf81dd085a000c47781b508f211442fb802d25ee004a016c0210059000e031811100420774005819f085a032406a81b7036a114422084f90a1a025c07f8a0f2232004c083806b0005025e02681090bee431431180130452025a0dbc0d5004210b422a81b702124314009402d8dd60a3c01641b7930206da01bc0370109018e0ee833b00c6013423c80b11c82310c1d288f910f20c5471741e380ba06fc2a141dd8a12113c2bb874683b7040c2db8104824f3e4409340598b2e01620ecc59900b1075e2cd805883ab126c02c416d82da01620e9c49d00b1073e24880588397170c02c41c78b8a01620bdc17b00b105ce0b98058838b148c02c41c38a4a01620e0c5a500b106fe2d08058837b167c02c41bb8ea20162041c699010506e6307822e81831a6c47780c08343490407f419396be1b5a04ace8d012a3e8a0c1c0f322f105e6010800a826f060c09b81791d5104de31c813683070894754854d1e5505e622b854d0c763ca2073c3130622039a09dc13b1876050a0a0c13d046205020a7c0f726e6042207ec333001501ae17e802109fe0a4400d806b036a17e41da82d30a120c0407e801b077619d433c86a11e5a143412a819300b2060c24181a107e103f63418291003601ac0da85f9051a0ed40a781db01fa01640b8d1210211053e1699142827f1e9409f407389fe15bc0b885a10a3a42247dd84410a66208a018c14f006201ca0b8c179020a01640dc801a805b13fc01640c582e2016202dc05b001500b601681bb018a05d400584c7020d06ee08482b7020a006c02c81790f61032e00d9139056e0162016c00b003606dc0da85f90196015c0838109066a03cc8908fcf005a0162065c01b020a0c8c065805902f206e628c8f57021106de47781bc81c71dd42b5828d01c5058e0f38162800f001c5c941b5800e3072029c00700a5015e00380568367001c14e41af800e0b9a0d3c007059d0696003831a8343001c19e40c9800e03220cfc0071849067600388b4832f001c1784195800e29120c5c00711b506260038a4c8307001c1a34181800e10920bcc00716ad05de00386a282eb001c8374169800e24820b2c00711d1054e0038ae2829f001c5e3414d800e28ca0a5c00715a1051e0038b1e828b001c5964143800e2a1a0a0c007135104f60038a128277001c5a44135800e2bfa098c00716e504b600389548257001c4b64129800e281a093c007144904760038a968237001c4f14119800e272a089c007133d04460038b308217001c6154109800e2dda083c00715f904160038be68207001c60640ff800e2b2a07bc007176103c6003899681df001c57c40e7800e29b2072c00715b50376003899081b7001c56340d9800e247206ac00712e1031e003897c8117001c4814073800e2512027c0071225008e0038bac8037001c614400f83ce0c4419a80f31e4601649699060801b001c010800b05f2004c0078c1d046200345d8839f00360dec4688970803715d40064013800e279a007c007060e2ec400786a30c0200840da800a801b001c1838bb10042002c351800d0c0206d4007c007060e1a8c35093210042002c17c830501e603ec4b881ff001e093c027400fa39e4bfc3b2869902390036003802105f20c1c0058bb10d46003407980fb12e20e7c3e18018801b001c60e82f9248a0c9c118839f0f860cdc188824a8017001c5324009876a4a9a003c01b000e022c0394007800e142400540078452006c0048023001e06bc5548589000d002e011800d009a06bc00d80730452031c0058009001e004c4858ab7131622bc53f40c78036022c03982490012031c00781af120d031e00d808b00e6091c11c87290019022e026800c80bf1dac02c405d8a3a0162016c15b018d006e00d800d0e1a008c016800903c60172016d1c50019008e016800c80170034005802300be111c8d18a310029017e011800d0012111c02683e52346113c02f8969073e15bc7818e730796388472c8f0e804706bc004808b001a0134039822901aa008c6348906800f00247a1800681ab2224006408ba05a0032024c88f0265002e0d78663001a002c016c05f0385002e016805d001a01340048021073e47cc0398907045249a4005402d835e003402682f9073e0f9c0398239048e16e420786f903f2)))) (q (q (ReplayFast.packedGroup 6 0x1c44002402980421d4c014809b0b5e0024477806902b601540ed9293149601b40a64029801223bc03e81111e6a042a004c07d036a01d4004802900aa008402880770206047ca1981db023e16bc2c2815b0f9623040ef9057225101de05f81b480a3008403e81b500a201dc311807b846205e203bc6f10145014601480f70042014405781b5031210c403b81348053008402080af00ea0054345807d036a00a40ed8027020a0eec28c858502b60ee418780a28053010403a801500a201f40da8081001608c40cb8f588013010403a8015001214e41dd80af00fe1a2c03e80278216439c0884009816e010403a801500fe02bc04480510052009c004808110ca076c05581051f4a056c8fa4009816e0224057804100ea01fc028831900120ee40ad807b02e5002604889770012228c8b740b7861e008403e81b50147002c11880fc80ff0104057807500aa005404481db00fe028c3ba8e3d08fa3cdc082407f804201fa044c0750082005401080890d1602ec05b807f815e06d4005807f022102ee0128029015902de0da807d0016219454640898082008403a8015016e0a5c04440b780ea014405781b500fa1dd405180ba811301040578021033e01f40da87650186219404480b713fe298a061c021008206d40cf85f700a2030c0ca81810c45030e057819f036a01f45af8221016e04a205dc19f0176346c05fc231001502ee5318181141d02de1718192815f01d4020813301fe06d403e89bb015e010403a8133241502be0288075036a0084111814d0312049a028c075009a04bc02840758042002c0da807d046201d40468f59067210b4520819680eb01f40da807501fe26ec0bc40758646008403a8753013601f40da800b0222042c30889bb21ce1d1c94c80fe815b0a5c01540a5a42206d204cc05d19890236020868f1391021e1dc815b147205ca03fc07701ed01f6020801280ef0104009807700fa0eec033407d80fa26ec04c875d00ee0eec03380fe80fb08c4634814308623d6203bc23118d203fc118806707e20ce40ef80f3076a0fd483d40678646015402081870772056c03381b504623d648a790ed067210c4219842f05c214c47bf907b03ee134c03b866f18b1019e032804104c2042a032c2e3229e06d4032819f269a006c30188fe80cb242479a40518b6201f4028806700d10146020807d02f200840098041002a01943ba8185036a0a5c11880fd13760c3c07f83b900fe13c4028407d82b6015403dc0f703b643b202ac17300a901a60208069015a07fc3e5916d0082005436280af010d01a69cc80c30f9606b40678041002a023412b87130372230a02ac7530382015405d807b00d20a5c052807d0e26070c1dc802b05a62a4203ec1c1014a0a5c02c85e90f961b140154069808201f438787110e0601a203ec0bb0382010405b81d70e26207c0208f950e0a01d4315840500f902de05d807b0ea6070402a8041016e016451b85e9035a1f2c91a8f9b039e223445e40b7817601ec0208713038a3e341b984a080f71d4c04d80750382010405b81cb00b202fc387871303aa1394274908f103e3e3403d862b00f902ee0e08041002a4e6405d81d5017e075c277831c817707040208015014a0a5c05d87cb145e00ac128805e817702ec3ce80be8177070406980bb08d2073495e8058818707d410140a5838a074c0eb4089822605143be8128810316bc0b9805d03ae0a5c2a481d311c901b60ad90a902e5014e2fc8f85090604ea020c04100a605cc0b5803b036a0a4400d85f900da05c2029c041007606d40298291003617e4052817080fb06d40bb81a480db0a241cb4053808216ac88d80410b56020403e80530396071c60b405380be01640e28822808300ec0da804102120a4400d85f92242014c01d81b502e60704036405380a6070404487750ea6015406180410212040c08280cb03ae0164273879d056a06b2065c03b036a144c02e80f70ab244f2044c0530382030c020808901961c4c0e281c30772208c3e087cb07f20ff414340cb83820a2414881d700b24afc93e84e711e605fa063c105034e4ad2061c29102e6056c02081090206006c061814e8113014c0e08173033e00ec0da806d02160a440bb837080db01ac1dc82910e26006c92181d680a7014c148801a80a701b40848041811201043ba804d00a501b63378103094e01b4061c0cb020901b607b851703b63d5a01dc06d027e00ec3a981730382031c64a8775038e072c2f481ad00fa305a01dc75300da05cc0e080c716ca325401d84e703ae1c4c0e281c3077203a4411840107fe0204121403b818e030c0e081730512220c05d82570f3a00ec389871106560ca43e582b303ae235c1af406da6ae0a4400d838b085a01b2076d1cf033d031e0e08173017e017c02c870f084e1a6c41180e9118218ba05fc17303820762020c28909ea02dc02040a584023f92031c15b00c5011e00580130462011a031d37302e500de8a8803700c6008404bc00b01f6035201bc03701ed018e7f480f30b56250a023c2a7002500de63b80f3265a011c1654011802203b4001401188a2113c04b81b508e6000c01b804d085a00840528729048209a432b866300224df403140a5a38a00da04bc003006e11cc010800b0b4e1ca4120889b051a4b44025c0e7224500de23984510006226c08280370096) (q (ReplayFast.packedGroup 6 0x468c026801f0212042c082800b0046067c0da85f701be346c114829124de041c038877f095a3f3c289851908fa00b200fc7470016007c0da40238002468c0da80210d161a440058747003f1844009401980ba022a007c02b02f6014a006c1bf00ba019a000c00102f1001e19b8229003d000600680d5020a03dc00080fb2176040a000c001122e000400c8045065e000401b8019067208a4003800f0d9e03c40d99211005e009a00cc6630001001e1898019066a00340008037000d0066006832f007100360068041020e003400082f9098e3f3c1dd815b03fe10343af8324801b0004011801906c232b416e800d0daa003a00cc023003208a4908800f00020e7c14382dd001a1b5200cc023002a003c3678001073e006407580cd004f05dc0ce4023810a003c0da8d1b033e002400082650033039c8ac8018801f009c007802302f208a403e402782160004180802302f246ec03b804e804700049dc810a801f042c48780018052009c1638023000200a4013818b20a2003c077402380520004013802302560b1c01f818b065e25ac89792450092234421680db0aae06d4114838d25fe05dc3618e91202a461201fc03f036a012601480270002046c0958c6f004500fe0008027005204ac01188d10002009c014818b00de008a013c111000203dc013817901aa32240834027800203540138109004200a4007803f036a011e00581a3002500fe01080f7100a08a4468800a804f03dc014800101aa009c0838c8902f1009e088800f00260b8c1544001805200fc036805b022203dc08480010026009c00d90e70776011c0838323010d011e08880010026006c17180210016011c0d781b4804f00fc0248107004e41b491b800a804f016c0368029007e03dc0848001002601840bc4001804e005c08380210016015c8369051045203cc031801b00021dd47bb90f280c7018c0da933f00fd018e30a86350c4a1d1a02dc021001601d402d860300c61a3c7d9906c80b7016c0da808320da018a02dc02100b6018a03ac02100c6016c010806d0026002c03c811100ea3cd203cc07f0035018e031810680db00a40854063811a001201fc03f000a023400a8179004e03dc0848079040203cc031403f822205d40838179004e0dba014c509005203dc0828f910ab2040a014c021007e00a4089801702522c3427f8089026900a601f8021025210b403680270052052c040906c80db008401f8b0d02d22c5c85d8509028d00fe07b8179007e009c014806d09fe0424044c697085a10c40da86311c9e041a036c021007e01b40138029011214241454089885a08a49c48085836a020e118801280db004c2e98015085a01b4040c22904624e240da406d80ae0cca01fc03f01ee14242168013004201b4005808101a901b60108a4b025a046463788d1036a08a49c4403f81ee005c010800b010601b401f90bb02a501b6010800b20a200840364083802e0084005808300da4142041c50915dd00a63a9802900121d74695408181f6058a03ed06d007e0ce2033c06700a501ce0ad847d03ad00f67ef905120da00f42948187020205847e7406b81e615bc0f1403581e600d2030c2290462029201ac03501e601740df81e30a8e155c21684b10956063c23e812d2716021201ac5dd1e4600d200ac0490082005202cc1d10392055a029c1d7147a016201cc10501ee01b485d403580ba06fc965401f81ea005e0078017006a0a44039801e806b06f404f401f8042040c03081110082035404a818300d9005e00784ff002e056c148801b1472042200bc2910036003c0358017036a48248d6800b09fe014a007c291003e069c01a801b01fe008408280410222035400b81b5001600e40078102803f005c02081b502220354085801b06924bec9a681770d4a1a9c13792db07760fbc1f882e503c2057400f4035806a0084030401f871a007a01ac10b002e006c0da80350a0a067a01ac04101aa008400580f70576234200bc179006a14a41648016806b010406a803501ed018603e80f6802f03dc010800b0522042c00d832f002e018403fd34d033d005e03e80410016035407b80ff06220414148801b00f231a40798229002e042403f80c70a32120c2fa8f4d06be06347f7407f8ea606fc0718c9480fb010400581a101a901e689780fe80ef44bc197806c809f013c08e807709fe050a03bc0dd1ec234c203ac229046243940da406d812e03da034c31101fd019e070817d06ba425a031c0490036018c0d540658a2602f402e4055866a03cc1504051824207aa024c0090d1a001201fc0d901f60392013c5ab004e00fc08185d70ab2041201fc5af01ed009e2d581db038100160028029004e002407f802105fe002a002c029004e015400280f70a2e002400d80ff0042002c6348311045245340764029808209840044027864600a41dc83bb00fa2d9401340298042056c00280f70082002403e803f0052061405080270776002c0338110807f012401f89d1001101260b7815b0646001407b80550012180c6a0892d00523dfc23e8082807f05bc0b5815b000a03dc02a804100121d4c0288407007e01243ba8f7f08fa020c0158293072d01460b7800900a20494056405182b60084014c04100f21d4c00a809b0036015400280f70a2e01f47a68135027a01940984005801200a411480410c56) (ReplayFast.packedGroup 5 0x41c2b785410a8a06fc0798fbc800b0084003811100460024002850900020054084801301aa042c1718026800b00140118015003200040df805d00124da40a482ab0c0e181404992bb001e003200cc0150026040c06a93050215005600480152422001400d816d0046000400f802b022a00040df80d703624cdc00c402b800a0004003800900ba23bc00f801b02da00540cc819b01ae295c0fe801901720de200cc00900024ca42e78018803f00040028098803700140118001037e017401981d72796486a00ac001000a017400480150892486a00ac001000a06fc02e80230036078c00a80c500be075c27387b303521324996909c803700040868015a1960022002c023000a14240ed801f00020024477850900610016011801302160b8c00a80090002041408491e903be006c00280d5004f0ab431690c480370024000875d0d1a006c3d885b50ca2076a00fc5190002002428481db02123d5c0a4801a802b004c0048001020e0054284810503b623bc28c918f01a9005608380090002002c8368229288e01840134009802a040c00480d5000e0004082801f0026005c083815f037e017496f8001000e007c0098017020e002406a8015020604140af80c9005601ac0c8402b805a008c084800901aa00540818007003e004c00b8107000204140af81bf00ba10b401580c907e206341d4833502f100ae7cc8073095d007e15180090046007a00ac509001203540038001002a004c00b8021020e002c014c02b15ce017200ac009054600a2004c001005e040c2b4800900ba3fe2004c0090002008c01781030042015c005810702120cd483680f3002a4cb48828117085a4c7c00d402f805e0004082856f022a3c8c0f1402f8012001c0178175020e00b41df83c100460424000810502ca07a42b7811526da48dc0f18065001600f423f8166805f00240838023000215bc05384c7001500a6014802d800e0442015d05d000100a601080d5036a011c085401f81aa004c084922d002b004c03d81b4800f000444481050002005400381070206057c81680d4802b0004003801f0042002c2b7804b03c5001e000804d000e0a44014400780360084014800b003e0414081810900d2001c0ed87b0800f00540008035000d00a60118015003e00a40008109002603541cf9003016215bc23d887909be2a5200fc265003d00a6183801f000215bc1cf8905050a03e43398848803f007c18080130052007c4f480008053007c9dc8021036a00a4005810925720352014c4ff003f007c0134023809a000200fc001234606d4010801f060213e4286800b002608c4836810709f641e200fc0210002))) (q (ReplayFast.packedGroup 4 0x4e5d28011975e197c5cf400b801a1c1400a875f00460004014804d25a21504058910d08e634140088042800b008c00280191866470a002c023000a007c01688a2800b004c00687070046001c00c8029000a0ee461990cd0392006c13f800b0139006e28783a08027008c00c8029006230cc14240058046006c003801900520084013802f001603446aa879d000a004c238801d0505001601080050271009e011800700420a1c47590730042001c2878259042e0a12003c0190052008c006801b0e0650442268e41000e38ba009c0130166009c01581371dd9001e00391d08067001c0474031800e07ca017c00706d900b600380908057001c5724001a17e0002014cc630001009e0038af4804b001c56e40239f62000200fc00712ed006e3a680008033311c00040178af2000200acf6d0001004e00383de801f001c186400d8e960002005c007226900261d28000800f492c0004005804a23ac0874001801a040c0108009000a001c00b80d5020e002c014800080130034002800900760e2c084810702060004004800500a2002c01d8e4f20a20f440798709085a1c0425880711e8a17bc6fc400d800a002400380010ba60034028803b0716042406081050016015c0dd85b700a900362e980050012001c000844f1196005c06a80c9076e) (q (ReplayFast.packedGroup 2 0x2d400185290046001400c802102b201648c28e2f202a3f940074003801a1c1400a875f000e006401480111e26000c005801280072e0c00185408023008c0008005005200445c1804d016221e2008c00d0e0e008c0008005000e0064014800b172a006c5d280111e2a1384019817f004a3bfa00dc5d51d8a) (ReplayFast.packedGroup 1 0x12005c0018529002a1d7c0118001000a00a4010887902b201646d580b1000e13140d6946c800f00a400080b10152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38079 : (runProg 6 (evenMask 217) (s38079,get4 s38079 0) p38079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h76 h84 h85 h94 h100 h104 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38079 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),Z5336,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1642,(R (R Z5842 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u121 Z2535 121),(R Z6694 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z290,(R (R Z4467 u63 63) u127 127),Z290,Z290⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5459,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1876,Z6052,Z1876,Z1876⟩,⟨Z2757,(R Z7020 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R Z462 u12 12),Z4949,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1223,(R (R Z5607 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6260,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u121 Z2954 121),(R Z7745 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z649 u69 69),Z5211,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1422 84),(R Z5759 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2313,(R Z6444 u116 116),Z2313,Z2313⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5378,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4595 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5478 u107 107),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1920 u69 69),Z6100,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2825,(R (R Z7255 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z485,Z4989,Z485,Z485⟩,⟨(R u121 Z1271 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6306,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),(R Z7780 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,(R (R Z5246 u63 63) u127 127),Z689,Z689⟩,⟨(R u84 Z1438 84),Z5780,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2380 126),Z6532,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,Z5397,Z897,Z897⟩,⟨(R u100 Z1740 100),(R Z5974 u68 68),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2631,Z6898,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4669 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1961 104),(R Z6162 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2864,(R Z7447 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z578 76),(R Z5025 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1337 u94 94),(R Z5719 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2183,Z6352,Z2183,Z2183⟩,Z3103⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1556,(R Z5797 u107 107),Z1556,Z1556⟩,⟨(R Z2427 u63 63),Z6572,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4330,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z941 u20 20),Z5415,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1787 u36 36),(R Z6018 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2668,Z6964,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4718 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R Z5556 u107 107),Z1196,Z1196⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6212,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2914 104),(R (R Z7595 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z618,(R (R Z5046 u63 63) u127 127),Z618,Z618⟩,⟨Z1372,Z5739,Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u36 36),Z6400,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3204 126)⟩,⟨⟨Z761,(R (R Z5309 u63 63) u127 127),Z761,Z761⟩,⟨(R Z1602 u127 127),(R (R (R Z5813 u63 63) u107 107) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u104 Z2485 104),Z6630,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z801 76),(R (R Z5351 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1654 u94 94),Z5850,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2544 121),Z6706,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4562,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1051 85),(R (R Z5463 u63 63) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1894,Z6066,Z1894,Z1894⟩,⟨Z2766,Z7035,Z2766,Z2766⟩⟩,⟨⟨(R u76 Z470 76),Z4958,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1227 84),Z5614,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6268,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 Z2958 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z653,Z5215,Z653,Z653⟩,⟨(R u76 Z1426 76),Z5766,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2323,Z6498,Z2323,Z2323⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3967,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5382 u107 107),Z864,Z864⟩,⟨(R u65 Z1704 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z6884,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4613 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),Z5488,(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨Z2837,(R Z7276 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R Z514 u12 12),Z5009,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1279 121),Z5648,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z7828 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),Z5266,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1459,Z5784,Z1459,Z1459⟩,⟨(R u126 Z2388 126),(R Z6542 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z5401,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,(R Z5986 u68 68),Z1746,Z1746⟩,⟨Z2655,Z6919,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z342 7),Z4678,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5507 u63 63) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u104 Z1966 104),Z6176,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2875 u127 127),(R Z7491 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z585 76),Z5032,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1341,(R Z5723 u107 107),Z1341,Z1341⟩,⟨Z2188,(R Z6364 u28 28),Z2188,Z2188⟩,Z3120⟩,⟨⟨(R u71 Z733 71),Z5294,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2449 u107 107),Z6586,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3489⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4358,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z5422 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z6028 u68 68),Z1791,Z1791⟩,⟨(R (R Z2690 u20 20) u36 36),Z6970,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4729 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R (R Z5565 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6226 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7604,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z626,Z5052,Z626,Z626⟩,⟨Z1381,Z5744,Z1381,Z1381⟩,⟨(R u100 Z2279 100),(R Z6412 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3301 126)⟩,⟨⟨Z778,Z5316,Z778,Z778⟩,⟨Z1606,Z5817,Z1606,Z1606⟩,⟨Z2490,Z6644,Z2490,Z2490⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6713 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4578,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1058 85),Z5468,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1902,Z6076,Z1902,Z1902⟩,⟨(R u126 Z2807 126),(R Z7136 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4963,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R Z5619 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2080 104),Z6282,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2962 121),(R Z7763 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5220,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1430 76),Z5771,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2336,Z6508,Z2336,Z2336⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z5387 u107 107),Z882,Z882⟩,⟨Z1729,(R Z5958 u68 68),Z1729,Z1729⟩,⟨(R Z2612 u116 116),Z6888,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1105 85),Z5492,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6130 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2849 u63 63),Z7299,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z520 76),Z5014,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1296,(R (R Z5652 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2151,Z6324,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7850,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z704 u94 94),Z5273,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R Z5788 u63 63) u127 127),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2394 126),(R Z6554 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3425⟩⟩,⟨⟨⟨Z88,Z4298,Z88,Z88⟩,⟨Z907,Z5405,Z907,Z907⟩,⟨(R u100 Z1753 100),(R Z5994 u68 68),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2659,Z6925,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4690 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5519,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u7 Z1990 7),Z6190,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,Z7538,Z2885,Z2885⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5038,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1358,(R (R Z5731 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z742 71),Z5299,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,(R Z5805 u107 107),Z1581,Z1581⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6596 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨Z247,Z4371,Z247,Z247⟩,⟨Z958,(R Z5434 u107 107),Z958,Z958⟩,⟨(R Z1817 u107 107),Z6036,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,(R Z6998 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z436,Z4927,Z436,Z436⟩,⟨Z1212,Z5575,Z1212,Z1212⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6236,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u57 Z2946 57),Z7631,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R (R Z5056 u63 63) u127 127),Z632,Z632⟩,⟨Z1387,(R (R Z5749 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u76 Z2284 76),Z6422,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z783 u12 12),Z5320,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5831 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2500 104),Z6658,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z843 65) 85),Z5374,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u65 Z1689 65),Z5860,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2564,(R (R Z6839 u28 28) u68 68),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4586 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5472 u63 63) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1909,Z6090,Z1909,Z1909⟩,⟨(R u126 Z2815 126),Z7220,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4973,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1251 57),Z5630,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z679,(R (R Z5234 u63 63) u127 127),Z679,Z679⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5775,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2345,Z6522,Z2345,Z2345⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z5391,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u36 36),(R Z5966 u68 68),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2619,Z6893,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5497,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1954 104),Z6138,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2854,(R Z7359 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5020 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5714,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6338,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z713 7),(R Z5279 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u94 94),(R Z5792 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2406,(R (R Z6562 u28 28) u116 116),Z2406,Z2406⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4309 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z5410,Z915,Z915⟩,⟨Z1757,(R Z6004 u68 68),Z1757,Z1757⟩,⟨(R Z2663 u116 116),Z6938,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4707 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5548,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z6200,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2907 104),(R Z7590 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5042,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5735,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2243,Z6390,Z2243,Z2243⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z749 71),Z5305,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,(R Z5809 u107 107),Z1590,Z1590⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6618,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3547⟩⟩,⟨⟨⟨Z270,Z4442,Z270,Z270⟩,⟨(R u84 Z1001 84),(R Z5455 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6044,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z7006,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z457,(R (R Z4936 u63 63) u127 127),Z457,Z457⟩,⟨(R u84 Z1219 84),Z5584,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6252,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u121 Z2950 121),(R Z7734 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z641,Z5204,Z641,Z641⟩,⟨Z1391,(R Z5754 u107 107),Z1391,Z1391⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6436,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3318⟩,⟨⟨(R u76 Z790 76),Z5325,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1638,Z5838,Z1638,Z1638⟩,⟨(R u57 Z2512 57),(R Z6668 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z5338,Z798,Z798⟩,⟨Z1649,Z5844,Z1649,Z1649⟩,⟨(R u121 Z2538 121),Z6698,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z291,Z4539,Z291,Z291⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5460,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨(R u85 Z2758 85),Z7021,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R Z464 u12 12),Z4950,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1224,(R Z5608 u107 107),Z1224,Z1224⟩,⟨(R u104 Z2070 104),Z6262,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2955 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z650 u69 69),Z5212,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u76 Z1423 76),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6446,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5379,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6852 u68 68),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4598 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5479 u107 107),Z1076,Z1076⟩,⟨(R Z1921 u69 69),Z6104,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2826,Z7258,Z2826,Z2826⟩⟩,⟨⟨Z486,(R (R Z4990 u63 63) u127 127),Z486,Z486⟩,⟨(R u121 Z1274 121),Z5641,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6308,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z7781,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z691,(R Z5259 u107 107),Z691,Z691⟩,⟨(R u76 Z1439 76),Z5781,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2382 126),(R Z6534 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4255,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,Z5398,Z899,Z899⟩,⟨(R u100 Z1741 100),(R Z5976 u68 68),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2632,(R Z6899 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4670 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5503,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1962 104),(R Z6164 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2872 u127 127),(R Z7450 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5026 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1338,(R Z5720 u107 107),Z1338,Z1338⟩,⟨Z2185,Z6358,Z2185,Z2185⟩,Z3116⟩,⟨⟨(R u7 Z722 7),Z5285,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,(R Z5798 u107 107),Z1558,Z1558⟩,⟨Z2429,Z6574,Z2429,Z2429⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4334 u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z942 u20 20),(R (R Z5416 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1788 u36 36),(R Z6020 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,Z6965,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4719 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R Z5557 u107 107),Z1197,Z1197⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6218,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2920 104),(R Z7596 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z620,Z5047,Z620,Z620⟩,⟨Z1373,Z5740,Z1373,Z1373⟩,⟨(R (R Z2266 u12 12) u36 36),Z6406,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u126 Z3205 126)⟩,⟨⟨Z768,Z5310,Z768,Z768⟩,⟨(R Z1603 u127 127),(R Z5814 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2487,Z6632,Z2487,Z2487⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),Z5363,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1655 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2547 121),Z6708,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4566,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1053 85),(R Z5464 u107 107),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨(R u126 Z2800 126),(R Z7036 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z472,Z4960,Z472,Z472⟩,⟨Z1228,Z5615,Z1228,Z1228⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6272,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 Z2959 121),(R Z7753 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z654,Z5216,Z654,Z654⟩,⟨Z1427,(R (R Z5767 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2326,Z6500,Z2326,Z2326⟩,Z3355⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4062,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z869,(R Z5383 u107 107),Z869,Z869⟩,⟨Z1706,(R (R Z5872 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2608 u116 116),Z6885,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4614 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5489,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6118,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2838,Z7277,Z2838,Z2838⟩⟩,⟨⟨(R Z515 u12 12),Z5010,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5649 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6316,Z2138,Z2138⟩,⟨(R u57 Z3034 57),Z7829,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5267 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R Z5785 u63 63) u127 127),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2390 126),(R Z6544 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4278 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z5402 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1749 100),(R Z5988 u68 68),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2656,Z6921,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z4682,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1968,Z6180,Z1968,Z1968⟩,⟨(R Z2876 u127 127),(R Z7522 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z588 76),Z5034,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1352,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1352,Z1352⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,(R Z3121 u116 116)⟩,⟨⟨(R u71 Z736 71),Z5296,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R Z5802 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6590,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z5428,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1792 100),Z6030,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6992 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4730 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,Z5568,Z1206,Z1206⟩,⟨(R u71 Z2021 71),(R Z6228 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z7614,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z628,(R (R Z5053 u63 63) u127 127),Z628,Z628⟩,⟨Z1384,Z5745,Z1384,Z1384⟩,⟨(R u76 Z2281 76),Z6414,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z779 u12 12),Z5317,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,(R (R Z5822 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u104 Z2495 104),(R Z6646 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z5371,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),(R (R Z5856 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R (R Z6754 u28 28) u68 68),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 Z1060 85),Z5469,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1903,Z6078,Z1903,Z1903⟩,⟨(R u126 Z2809 126),Z7142,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4964,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),(R Z5622 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5221 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),Z5772,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,Z6510,Z2339,Z2339⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4118 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z5388 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1732,(R Z5960 u68 68),Z1732,Z1732⟩,⟨Z2613,Z6890,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z4643,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1108 85),(R (R Z5493 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u104 Z1951 104),(R Z6132 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2850 u63 63),(R Z7322 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z522 76),Z5015,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5708 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6326,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7852 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z705,Z5274,Z705,Z705⟩,⟨Z1485,(R Z5789 u107 107),Z1485,Z1485⟩,⟨Z2396,(R Z6556 u28 28),Z2396,Z2396⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4302,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,Z5406,Z908,Z908⟩,⟨(R u100 Z1754 100),(R Z5996 u68 68),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2660 u116 116),Z6926,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4691 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5520 u63 63) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7578 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z595 76),Z5039,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1359,Z5732,Z1359,Z1359⟩,⟨Z2207,Z6378,Z2207,Z2207⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z745 71),Z5300,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1582,Z1582⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3506⟩⟩,⟨⟨⟨Z267,Z4407,Z267,Z267⟩,⟨Z969,Z5441,Z969,Z969⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6038,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6999 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,Z4933,Z440,Z440⟩,⟨(R u84 Z1213 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2058 104),Z6240,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2947 57),(R Z7691 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z5193,Z635,Z635⟩,⟨Z1388,Z5750,Z1388,Z1388⟩,⟨(R u100 Z2285 100),Z6424,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z785 76),Z5321,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5834 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2503,Z6662,Z2503,Z2503⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z5375,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,(R (R Z6841 u28 28) u68 68),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4587 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5475 u107 107),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1911,Z6092,Z1911,Z1911⟩,⟨(R u126 Z2816 126),(R Z7250 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4976,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1265 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),Z6296,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7775,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z680,(R Z5238 u107 107),Z680,Z680⟩,⟨(R u84 Z1435 84),Z5776,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2346,Z6524,Z2346,Z2346⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4239,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),Z5393,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1736 u36 36),(R Z5968 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2620,Z6894,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4658,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1129,(R (R Z5498 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1955,Z6142,Z1955,Z1955⟩,⟨Z2855,Z7366,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z573 76),(R Z5022 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1322,Z5715,Z1322,Z1322⟩,⟨Z2171,Z6340,Z2171,Z2171⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z714 7),(R Z5281 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,(R Z5794 u107 107),Z1553,Z1553⟩,⟨Z2408,(R Z6566 u28 28),Z2408,Z2408⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4310 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R (R Z5411 u63 63) u127 127),Z917,Z917⟩,⟨Z1758,(R Z6006 u68 68),Z1758,Z1758⟩,⟨(R Z2664 u116 116),(R Z6957 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4710,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z6202,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,(R Z7591 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z599,Z5043,Z599,Z599⟩,⟨(R (R Z1364 u28 28) u155 155),Z5736,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2245,Z6392,Z2245,Z2245⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z751 71),(R (R Z5306 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1591,Z1591⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6622 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3548⟩⟩,⟨⟨⟨Z271,Z4447,Z271,Z271⟩,⟨(R u84 Z1007 84),Z5456,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6046,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨Z2748,Z7008,Z2748,Z2748⟩⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R u84 Z1220 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2064 104),(R Z6254 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2951 121),(R Z7735 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,Z5205,Z644,Z644⟩,⟨Z1392,(R Z5756 u107 107),Z1392,Z1392⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,Z3319⟩,⟨⟨(R u76 Z791 76),(R (R Z5326 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1639,Z5839,Z1639,Z1639⟩,⟨(R u57 Z2515 57),Z6670,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R (R Z5339 u63 63) u127 127),Z799,Z799⟩,⟨Z1652,(R (R Z5846 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u121 Z2541 121),(R Z6702 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,(R (R Z4551 u63 63) u127 127),Z292,Z292⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5461,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1885,Z6060,Z1885,Z1885⟩,⟨(R u85 Z2761 85),(R Z7025 u116 116),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u76 Z467 76),Z4955,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1225 84),Z5610,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2071 104),Z6264,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2956 121),(R Z7750 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z651 u69 69),(R Z5213 u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1424,Z5761,Z1424,Z1424⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6448,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z854 65) 85),Z5380,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u65 Z1701 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6855 u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4602 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1088,Z1088⟩,⟨(R Z1923 u69 69),Z6108,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2828,Z7261,Z2828,Z2828⟩⟩,⟨⟨Z491,Z5002,Z491,Z491⟩,⟨(R u121 Z1276 121),(R (R Z5642 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z6310 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7791,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,Z5264,Z693,Z693⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5782 u63 63) u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2384 126),(R Z6536 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4259,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5399,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,(R Z5978 u68 68),Z1743,Z1743⟩,⟨Z2651,Z6900,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4671 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1963 104),Z6172,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2873 u127 127),(R (R Z7451 u28 28) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5027 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1339 u94 94),(R Z5721 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2186,Z6360,Z2186,Z2186⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z723 7),Z5289,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5799 u107 107),Z1564,Z1564⟩,⟨Z2431,Z6576,Z2431,Z2431⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4346,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z943,(R (R Z5417 u63 63) u127 127),Z943,Z943⟩,⟨(R Z1789 u36 36),(R (R Z6022 u68 68) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2677,Z6968,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z422 65),Z4722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1202,Z1202⟩,⟨(R u71 Z2016 71),Z6222,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u104 Z2924 104),Z7598,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z621,Z5048,Z621,Z621⟩,⟨Z1375,Z5741,Z1375,Z1375⟩,⟨(R (R Z2267 u12 12) u36 36),Z6408,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z773,(R (R Z5311 u63 63) u127 127),Z773,Z773⟩,⟨(R Z1604 u127 127),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u104 Z2488 104),Z6638,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R Z5364 u107 107),Z808,Z808⟩,⟨(R Z1656 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6710 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4570,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1054 85),Z5466,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1899,Z6070,Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z7078,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z473,Z4961,Z473,Z473⟩,⟨Z1232,(R (R Z5616 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6278,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z2960 121),(R Z7756 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z657,Z5218,Z657,Z657⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5768,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2330,Z6502,Z2330,Z2330⟩,Z3357⟩⟩,⟨⟨⟨Z35,(R Z4086 u107 107),Z35,Z35⟩,⟨Z873,(R Z5384 u107 107),Z873,Z873⟩,⟨Z1712,(R Z5954 u68 68),Z1712,Z1712⟩,⟨(R Z2610 u116 116),Z6886,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4615 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5490,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6120,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2847 u63 63),(R Z7288 u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5011 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1282,Z5650,Z1282,Z1282⟩,⟨Z2140,Z6318,Z2140,Z2140⟩,⟨(R u121 Z3046 121),(R Z7830 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z5268 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5786,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),(R Z6546 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4286,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),Z5403,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1750 100),(R (R Z5990 u28 28) u68 68),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2657,(R Z6922 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),Z4683,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5512 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R Z2877 u127 127),(R Z7528 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5035 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1353,Z5728,Z1353,Z1353⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,(R Z3123 u116 116)⟩,⟨⟨(R u71 Z739 71),(R (R Z5297 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),(R Z5803 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2451 u127 127),Z6592,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4365 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),Z5429,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1794 100),Z6032,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6995 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4731 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5570,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),Z6232,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7615,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,Z5054,Z629,Z629⟩,⟨Z1385,(R (R Z5746 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u100 Z2282 100),Z6416,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z780 u12 12),(R Z5318 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5823,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u104 Z2498 104),Z6650,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R (R Z5372 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),Z5858,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6757 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z4583,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u85 Z1064 85),Z5470,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1905,Z6080,Z1905,Z1905⟩,⟨(R u126 Z2812 126),Z7195,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4965 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),(R Z5623 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z6286 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5226 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1432 76),(R (R Z5773 u63 63) u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2342,Z6512,Z2342,Z2342⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4119 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5389 u63 63) u107 107) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1733 u36 36),(R Z5962 u68 68),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2614,(R Z6891 u28 28),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4646 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1112 85),Z5494,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u104 Z1952 104),Z6134,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2851 u63 63),(R Z7353 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z525 76),Z5018,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5710,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6328,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3071⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u85 Z1487 85),(R Z5790 u107 107),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2401,(R Z6558 u28 28),Z2401,Z2401⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R (R Z5407 u63 63) u127 127),Z909,Z909⟩,⟨Z1755,(R Z5998 u68 68),Z1755,Z1755⟩,⟨(R Z2661 u116 116),(R Z6930 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4698,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5542 u107 107),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7588 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5040,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1360,Z5733,Z1360,Z1360⟩,⟨(R Z2213 u171 171),Z6380,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,(R Z5807 u107 107),Z1584,Z1584⟩,⟨Z2461,Z6602,Z2461,Z2461⟩,Z3545⟩⟩,⟨⟨⟨Z268,(R (R Z4419 u63 63) u127 127),Z268,Z268⟩,⟨(R u84 Z997 84),(R (R Z5442 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1846 100),Z6040,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z7002,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z446,Z4934,Z446,Z446⟩,⟨(R u84 Z1215 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2059 104),Z6244,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7694 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z637,(R Z5199 u107 107),Z637,Z637⟩,⟨Z1389,(R (R Z5751 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6428,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R Z3315 u127 127)⟩,⟨⟨Z787,Z5323,Z787,Z787⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5836 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z5376,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R (R Z6844 u28 28) u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z310 7),(R Z4590 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5476 u107 107),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1914,(R Z6094 u116 116),Z1914,Z1914⟩,⟨(R u126 Z2818 126),(R Z7253 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z483,Z4977,Z483,Z483⟩,⟨(R u121 Z1268 121),Z5635,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7778,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,Z5240,Z683,Z683⟩,⟨(R u76 Z1436 76),Z5777,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2347,(R Z6526 u116 116),Z2347,Z2347⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z5395,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1738 u36 36),(R Z5970 u68 68),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5500,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨Z2858,Z7367,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z575 76),(R Z5023 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1328,(R (R Z5716 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2177,(R Z6342 u116 116),Z2177,Z2177⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z716 7),(R Z5282 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨Z2423,(R Z6568 u28 28),Z2423,Z2423⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4311 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z5413,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1763,(R Z6008 u68 68),Z1763,Z1763⟩,⟨Z2665,(R Z6961 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z4714,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5550 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6206,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u104 Z2912 104),(R Z7593 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z606,Z5044,Z606,Z606⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5737 u63 63) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2248,(R Z6394 u116 116),Z2248,Z2248⟩,(R u126 Z3201 126)⟩,⟨⟨Z754,Z5307,Z754,Z754⟩,⟨Z1600,(R Z5811 u107 107),Z1600,Z1600⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6626,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3550⟩⟩,⟨⟨⟨Z287,Z4463,Z287,Z287⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5457,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1871,Z6048,Z1871,Z1871⟩,⟨(R u85 Z2749 85),Z7016,(R u85 Z2749 85),(R u85 Z2749 85)⟩⟩,⟨⟨Z460,Z4946,Z460,Z460⟩,⟨(R u84 Z1221 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6256 u28 28),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z2952 121),(R Z7738 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z646 u69 69),Z5206,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1393,(R Z5757 u107 107),Z1393,Z1393⟩,⟨Z2308,Z6440,Z2308,Z2308⟩,Z3321⟩,⟨⟨(R u76 Z795 76),Z5333,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1640,Z5840,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,Z5350,Z800,Z800⟩,⟨(R Z1653 u94 94),(R (R Z5849 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6704 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,(R Z4554 u107 107),Z293,Z293⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5462,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨(R u85 Z2764 85),Z7031,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u76 Z469 76),Z4956,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1226 84),Z5611,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2072 104),Z6266,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2957 121),(R Z7751 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,Z5214,Z652,Z652⟩,⟨(R u84 Z1425 84),Z5764,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6494 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5381 u63 63) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u65 Z1703 65),(R (R Z5870 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z6878 u68 68),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),(R Z4603 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R Z5487 u63 63) u127 127),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨Z2829,Z7262,Z2829,Z2829⟩⟩,⟨⟨Z493,Z5008,Z493,Z493⟩,⟨(R u121 Z1277 121),(R (R Z5646 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u107 107),(R Z6312 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),(R Z7796 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z696,Z5265,Z696,Z696⟩,⟨Z1447,Z5783,Z1447,Z1447⟩,⟨(R u126 Z2386 126),(R Z6538 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z5400,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,(R Z5980 u68 68),Z1744,Z1744⟩,⟨Z2652,Z6916,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z4674,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1965 104),Z6174,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2874,Z7458,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1340 u94 94),(R Z5722 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2187,(R Z6362 u28 28),Z2187,Z2187⟩,(R Z3119 u116 116)⟩,⟨⟨(R u7 Z725 7),(R (R Z5291 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5800 u107 107),Z1574,Z1574⟩,⟨(R (R Z2448 u107 107) u127 127),Z6580,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4350,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z945 84),Z5421,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1790 u36 36),(R Z6026 u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6969 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4727 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5562,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),Z6224,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2926 u116 116),(R Z7603 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z625,(R (R Z5050 u63 63) u127 127),Z625,Z625⟩,⟨Z1376,(R (R Z5742 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6410 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z774,(R (R Z5312 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1605 u127 127),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u104 Z2489 104),Z6642,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5369,Z811,Z811⟩,⟨(R Z1658 u94 94),Z5853,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2550 121),(R Z6712 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4574,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1056 85),Z5467,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1900,Z6074,Z1900,Z1900⟩,⟨(R u126 Z2806 126),(R Z7097 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z476,Z4962,Z476,Z476⟩,⟨Z1235,(R Z5618 u107 107),Z1235,Z1235⟩,⟨(R u104 Z2076 104),Z6280,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2961 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z5219,Z663,Z663⟩,⟨(R u84 Z1429 84),Z5770,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,Z6506,Z2332,Z2332⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,(R Z5386 u107 107),Z881,Z881⟩,⟨Z1720,(R Z5956 u68 68),Z1720,Z1720⟩,⟨Z2611,Z6887,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1103 85),Z5491,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6126,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2848,Z7289,Z2848,Z2848⟩⟩,⟨⟨Z519,(R Z5012 u107 107),Z519,Z519⟩,⟨Z1288,(R (R Z5651 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨(R u121 Z3048 121),Z7831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z703 u94 94),Z5270,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R Z5787 u63 63) u127 127),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),(R Z6548 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3424⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4290,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z906 84),Z5404,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1752 100),(R (R Z5992 u28 28) u68 68),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2658,Z6924,Z2658,Z2658⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4689 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1165 71),Z5517,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨Z2878,Z7535,Z2878,Z2878⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5036,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1355,Z5730,Z1355,Z1355⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z740 71),Z5298,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R Z5804 u107 107),Z1580,Z1580⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6594 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5430 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1797 100),Z6034,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2719,(R Z6997 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),Z4922,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),Z6234,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z7630 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R (R Z5055 u63 63) u127 127),Z631,Z631⟩,⟨Z1386,Z5748,Z1386,Z1386⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6418,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3304 126)⟩,⟨⟨Z782,Z5319,Z782,Z782⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5827 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2499,Z6652,Z2499,Z2499⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5373 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5859 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,(R (R Z6808 u28 28) u68 68),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4585 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u85 Z1067 85),Z5471,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1908,Z6086,Z1908,Z1908⟩,⟨(R u126 Z2813 126),(R Z7217 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4972,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1250 57),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),Z6292,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5233,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1433,Z5774,Z1433,Z1433⟩,⟨Z2344,Z6518,Z2344,Z2344⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),Z5390,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1734 u36 36),(R Z5964 u68 68),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2617,Z6892,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4647 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5496,Z1114,Z1114⟩,⟨(R u104 Z1953 104),Z6136,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2852,(R Z7356 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z531,Z5019,Z531,Z531⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5713,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6334,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3079⟩,⟨⟨(R u7 Z710 7),(R (R Z5276 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u85 Z1490 85),(R Z5791 u107 107),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2402,(R Z6560 u28 28),Z2402,Z2402⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4307,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z5409,Z910,Z910⟩,⟨Z1756,(R Z6002 u68 68),Z1756,Z1756⟩,⟨(R Z2662 u116 116),Z6931,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4706 u63 63) u127 127),Z387,Z387⟩,⟨(R u71 Z1172 71),Z5544,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z6198,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7589 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5041 u63 63) u127 127),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1361,Z5734,Z1361,Z1361⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z748 71),(R (R Z5302 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R Z5808 u107 107),Z1585,Z1585⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6614,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3546⟩⟩,⟨⟨⟨Z269,(R Z4434 u107 107),Z269,Z269⟩,⟨(R u84 Z998 84),Z5454,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6042,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z7005,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z450,Z4935,Z450,Z450⟩,⟨Z1217,(R (R Z5583 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6250,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u121 Z2949 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z638,Z5200,Z638,Z638⟩,⟨Z1390,(R (R Z5752 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u76 Z2287 76),Z6434,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3317⟩,⟨⟨Z788,Z5324,Z788,Z788⟩,⟨Z1637,(R (R Z5837 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z6666 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z849 65) 85),Z5377,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u65 Z1695 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6845 u28 28) u68 68),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4594 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5477 u107 107),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1919 u69 69),Z6098,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2821,(R Z7254 u28 28),Z2821,Z2821⟩⟩,⟨⟨Z484,(R (R Z4978 u63 63) u127 127),Z484,Z484⟩,⟨(R u121 Z1270 121),Z5636,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6300,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7779,Z3018,Z3018⟩⟩,⟨⟨Z687,Z5245,Z687,Z687⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5778 u63 63) u127 127),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2377 126),(R Z6528 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4251 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z895,(R (R Z5396 u63 63) u127 127),Z895,Z895⟩,⟨(R u100 Z1739 100),(R Z5972 u68 68),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2626,Z6897,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z335 7),Z4667,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5501,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,Z6158,Z1960,Z1960⟩,⟨Z2863,(R Z7413 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z576 76),(R Z5024 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1336 u94 94),(R Z5718 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2180,Z6348,Z2180,Z2180⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z719 7),(R Z5283 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,(R Z5796 u107 107),Z1555,Z1555⟩,⟨(R Z2425 u63 63),Z6570,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5414 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,(R Z6014 u68 68),Z1765,Z1765⟩,⟨Z2667,Z6962,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4717 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R Z5553 u107 107),Z1184,Z1184⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6208,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2913,(R Z7594 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨Z1369,Z5738,Z1369,Z1369⟩,⟨Z2254,Z6398,Z2254,Z2254⟩,(R u126 Z3202 126)⟩,⟨⟨Z758,Z5308,Z758,Z758⟩,⟨(R Z1601 u127 127),(R Z5812 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u104 Z2482 104),Z6628,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3606⟩⟩,⟨⟨⟨Z288,(R (R Z4466 u63 63) u127 127),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),Z5458,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,⟨(R u85 Z2755 85),Z7019,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R Z461 u12 12),Z4948,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6258,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z2953 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5207 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1421,(R Z5758 u107 107),Z1421,Z1421⟩,⟨Z2310,(R Z6442 u116 116),Z2310,Z2310⟩,Z3322⟩,⟨⟨(R u76 Z796 76),Z5334,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1641,Z5841,Z1641,Z1641⟩,⟨(R u57 Z2524 57),Z6690,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38079 ok38079)
