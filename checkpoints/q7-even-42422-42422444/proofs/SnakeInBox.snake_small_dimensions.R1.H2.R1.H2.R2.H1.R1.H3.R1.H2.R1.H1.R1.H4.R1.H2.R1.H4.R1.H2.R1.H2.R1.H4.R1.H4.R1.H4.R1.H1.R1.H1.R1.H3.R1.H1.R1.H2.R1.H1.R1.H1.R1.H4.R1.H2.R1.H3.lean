import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34743 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (node (lf 864779649745649808) (lf 8412697168098940895260) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362584112) (lf 8486529204579442917448) (lf 4362584112) (lf 4362584112)) (node (lf 51683154083914) (lf 7674728322658879438870) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 352267) (lf 900805696441352220) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 7527091336166825705524) (lf 1450121) (lf 1450121)) (node (lf 8412670170696942895236) (lf 8855473108646722584676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 531481387455791142) (lf 7453367401470543560740) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 11879456909) (lf 1116994970222805003) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 7527136373262611120182) (lf 12819226791) (lf 12819226791)) (node (lf 120410416439491) (lf 1103490771497566246) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192090855) (lf 1071964475802632260) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738707987) (lf 126450683002891) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 9150620990736868098106) (lf 135802505322647) (lf 135802505322647)) (node (lf 7583965201) (lf 7453367386077380771848) (lf 7583965201) (lf 7583965201)) (lf 2040055))) (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 8486313016404165951532) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027619828400288) (lf 9150611993433217990732) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6376054815) (lf 891813891624452122) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787525) (lf 837764098019508268) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204227498147) (lf 7822284277342989189172) (lf 129204227498147) (lf 129204227498147)) (node (lf 113812943986883) (lf 1103486371437723656) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175112393) (lf 972878685722574886) (lf 16175112393) (lf 16175112393))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8855355989767643299894) (lf 11879686289) (lf 11879686289)) (node (lf 42336164282380) (lf 134704134553680) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129856716849) (lf 7674755366246876266558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618172539877081226) (lf 1117018061242564708) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 954868679890862144) (lf 12953526453) (lf 12953526453)) (node (lf 5839167571) (lf 8781325796003048243212) (lf 5839167571) (lf 5839167571)) (lf 2105581))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 9150449846254446313516) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 828755800662294560) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 954862086109429812) (lf 385055) (lf 385055)) (node (lf 26391299309604) (lf 8412634130898297126964) (lf 26391299309604) (lf 26391299309604)) (node (lf 48933703852041) (lf 1103469879702585366) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245347) (lf 972878685991010346) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14295474309) (lf 1080973871060746312) (lf 14295474309) (lf 14295474309)) (node (lf 3691405347) (lf 9150611981338590085174) (lf 3691405347) (lf 3691405347)) (node (lf 1062963875027648652) (lf 1103503968053215306) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16174948529)) (node (node (lf 6375612447) (lf 7379508363183486566428) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 8634103152771341254720) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311307530437) (lf 855785093665898508) (lf 119311307530437) (lf 119311307530437)) (lf 140753462083774))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111478853827) (lf 1117018059967332438) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 7969930276531855818784) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 954863185889493046) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8412697181293080428596) (lf 3288719403) (lf 3288719403)) (node (lf 119311039013001) (lf 1103500666699710496) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726061) (lf 7453340386469849055280) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563942551) (lf 116557561380948) (lf 14563942551) (lf 14563942551)) (node (lf 3557179428) (lf 9150485882748046737466) (lf 3557179428) (lf 3557179428)) (node (lf 13893198023) (lf 7453223270889304653832) (lf 13893198023) (lf 13893198023)) (lf 2023603)) (node (node (lf 1318945) (lf 7822320292945868685340) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 8412670170690432434248) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 5973401673) (lf 7674566193072293806102) (lf 5973401673) (lf 5973401673)) (lf 3326211)))) (node (node (node (node (lf 286731) (lf 3277079) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 8855464061865049227292) (lf 3422855203) (lf 3422855203)) (node (lf 106115691389105) (lf 8634112164368642523208) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066955) (lf 7969930271034297679894) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1400971) (lf 85771235803164) (lf 1400971) (lf 1400971)) (node (lf 32438747504683) (lf 8412535051706494795828) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435608825923) (lf 9150666049822886068324) (lf 43435608825923) (lf 43435608825923)) (node (lf 15503777959) (lf 8191264186018032074788) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940553) (lf 918839882200645643) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 7527172402059630149686) (lf 1450033) (lf 1450033)) (node (lf 8043708269824413548682) (lf 134702523826218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 999907981276201030) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590957989897410068490) (lf 136347495612423) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 7822320312737077985344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178595529) (lf 7674737322161552801800) (lf 132505178595529) (lf 132505178595529)) (lf 2023607))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 7379517379178834346028) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6644342851) (lf 9150666036628746534988) (lf 6644342851) (lf 6644342851)) (node (lf 14967070879) (lf 7453340374375221149722) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049477) (lf 94567060389932) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 8486367063997741006900) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035941177416278150) (lf 1103496267042521096) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16712081609) (lf 7453367402570055188518) (lf 16712081609) (lf 16712081609))) (node (node (lf 1482899) (lf 954873081225707592) (lf 1482899) (lf 1482899)) (node (lf 132503030833297) (lf 8486457137089800208438) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724082829) (lf 1103489673596534846) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583957040) (lf 7969885260326791331908) (lf 7583957040) (lf 7583957040))) (node (node (lf 17594132414476) (lf 1117019160485757030) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711622837) (lf 8634031095177303195712) (lf 16711622837) (lf 16711622837)) (node (lf 14698586323) (lf 7453178237092054122508) (lf 14698586323) (lf 14698586323)) (lf 17249001695))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8043681230626878980140) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 8634112170965712289876) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913024035) (lf 891813892027105312) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187979) (lf 1035926879402246196) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8043735278220454035508) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 1103486372377247766) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 7969849217236121141290) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237015) (lf 954875280517398604) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 9150666024534118629430) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 1103512765488545886) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 4228112407) (lf 8633886960198017777692) (lf 4228112407) (lf 4228112407)) (node (lf 104466155454634) (lf 9150639008433912496192) (lf 104466155454634) (lf 104466155454634)) (node (lf 1098997070630109380) (lf 936849886958714892) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105537))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 1116987273641639980) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182403) (lf 1117021358502264918) (lf 125908377182403) (lf 125908377182403)) (node (lf 55531914428452) (lf 828755800930730020) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1140957193) (lf 1026920779659116598) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9150566944242804670516) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 134702523777060) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 7969885249331675054128) (lf 15906676941) (lf 15906676941))) (node (node (lf 1515681) (lf 1035944471588290644) (lf 1515681) (lf 1515681)) (node (lf 1098979476296319140) (lf 8486457139288823463994) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16040714439) (lf 7453277314084833198088) (lf 16040714439) (lf 16040714439)) (lf 1108019663920054450)) (node (node (lf 35736342732817) (lf 8633977032190565351452) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575607) (lf 9150539933640156676168) (lf 12953575607) (lf 12953575607)) (node (lf 8120901717) (lf 828755799991205910) (lf 8120901717) (lf 8120901717)) (lf 3260681)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 9150639012831959007304) (lf 141300197744817) (lf 141300197744817)) (node (lf 122060489244874) (lf 828752501724708890) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 42334217707533) (lf 1080949681536499740) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831861283) (lf 7084387492795500675124) (lf 58827831861283) (lf 58827831861283)) (node (lf 56630687899719) (lf 9150666053121420951658) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023753) (lf 7453250308979743342630) (lf 15504023753) (lf 15504023753))) (node (node (lf 7674638256168252833928) (lf 1026926277217255488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 8412616117599299239990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8634058124478159274122) (lf 1103489672657010736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 999910180299456586) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120407060603027) (lf 1053962168901124186) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8486403099391829803072) (lf 12416639157) (lf 12416639157)) (node (lf 132505178546321) (lf 8191264170624869285896) (lf 132505178546321) (lf 132505178546321)) (lf 991350))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 1053958868151484500) (lf 14161584323) (lf 14161584323)) (node (lf 6376005665) (lf 7674755346455666966554) (lf 6376005665) (lf 6376005665))) (node (node (lf 6346382602072256233604) (lf 1035922481624170540) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 7822320306140008218676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964805) (lf 1103469879031496716) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664420122824) (lf 7674755353052736733222) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14295670931) (lf 109960491614280) (lf 14295670931) (lf 14295670931)) (node (lf 132504104607889) (lf 1026920777310191670) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724033677) (lf 1103512763341062206) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 8191327255104513048646) (lf 16175194321) (lf 16175194321))) (node (node (lf 88521223397517) (lf 1117021359777448042) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 1026926274868330560) (lf 16711688377) (lf 16711688377)) (node (lf 14698569875) (lf 7453223273088327909388) (lf 14698569875) (lf 14698569875)) (lf 17248805055))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 8855337969871575646252) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530236715013) (lf 9150639019429028773972) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369789635) (lf 999900283084193824) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 1080962874132037643) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 8855392017465150701620) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270279) (lf 1103486372645683226) (lf 14564270279) (lf 14564270279)) (node (lf 1071986469458690250) (lf 7453376411968333201450) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10256777031044682629126) (lf 1035940071326973963) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 7527172404258653405242) (lf 12282388627) (lf 12282388627)) (node (lf 7449731147) (lf 7453160220494521352200) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 12819112095) (lf 8633895967397272535068) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 8043699260418551283784) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 47834326425623) (lf 7453340366678639755276) (lf 47834326425623) (lf 47834326425623)) (lf 3162371))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 12416589989) (lf 9150611975841031946284) (lf 12416589989) (lf 12416589989)) (node (lf 125907571875973) (lf 8855464095949909688410) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 891813892295540772) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9150611980239078457396) (lf 7449468967) (lf 7449468967)) (node (lf 99739700883462732043010058) (lf 1103496268921569316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 891817192172601406) (lf 1957999) (lf 1957999))) (node (node (lf 12416458889) (lf 1053958870366240852) (lf 12416458889) (lf 12416458889)) (node (lf 65424633159703) (lf 1053944574500323386) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436465225) (lf 891813890416492552) (lf 5436465225) (lf 5436465225)) (lf 2007221)) (node (node (lf 10625612834976808796176) (lf 954848888681562140) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325111) (lf 1053952271081717832) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 882806692101259286) (lf 14564368585) (lf 14564368585)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 7084360466799689891884) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 1080976068271849548) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1826911) (lf 828755800259641370) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 1116978478823964700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8633913994989921583156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687948871) (lf 1103472077786349576) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999689) (lf 882806693175001126) (lf 16711999689) (lf 16711999689))) (node (node (lf 1269907) (lf 1080969472745799744) (lf 1269907) (lf 1269907)) (node (lf 132503030849709) (lf 9150485880549023481910) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336231399437) (lf 134702926594110) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1071971072872398928) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 1035953265466703883) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526455) (lf 7822338327135587500096) (lf 12953526455) (lf 12953526455)) (node (lf 1080978823360118928) (lf 5682272791614206427148) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17249018073))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 7822284272944942678060) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 8486484175180238897236) (lf 15235342531) (lf 15235342531)) (node (lf 6308888608) (lf 7453223284083444187168) (lf 6308888608) (lf 6308888608))) (node (node (lf 7527046286980775231620) (lf 1116987273641295879) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 8486403092794760036404) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 1103486371706159116) (lf 48933166964745) (lf 48933166964745)) (node (lf 60480320978986) (lf 7453277332776530870314) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1482885) (lf 1026930675263766600) (lf 1482885) (lf 1482885)) (node (lf 3959857203) (lf 8634058111277509328950) (lf 3959857203) (lf 3959857203)) (node (lf 936861435992506508) (lf 1103500669249847366) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175177937)) (node (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 32439015923739) (lf 8634058116775067467840) (lf 32439015923739) (lf 32439015923739)) (node (lf 48384216547396) (lf 7453250294686092181516) (lf 48384216547396) (lf 48384216547396)) (lf 16040845503))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 8043735273822407524396) (lf 15503515811) (lf 15503515811)) (node (lf 55531042021381) (lf 1117012562409111638) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 7969885240535582031904) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 1116991672963498036) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 1035926877187522612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564270277) (lf 134702523744288) (lf 14564270277) (lf 14564270277)) (node (lf 1071985919098699946) (lf 936849889374634032) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1319063) (lf 1080976070084001868) (lf 1319063) (lf 1319063)) (node (lf 1482805) (lf 8412616119798322495546) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 7305631303900850290696) (lf 14027448523) (lf 14027448523)) (lf 2007251)) (node (node (lf 14966579355) (lf 9150422815860589019164) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 8855355999663247949896) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777753) (lf 828747003898052630) (lf 1777753) (lf 1777753)) (lf 3227907))) (node (node (node (lf 1646729) (lf 136348770959367) (lf 1646729) (lf 1646729)) (node (lf 1515685) (lf 9150638997438796218412) (lf 1515685) (lf 1515685)) (node (lf 125908377182341) (lf 9150621008329054142554) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 999900283352629284) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 1026922976333217803) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 9150639001836842729524) (lf 16040468655) (lf 16040468655)) (node (lf 129206509478091) (lf 1103478676869480486) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 891820490707484740) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1269787) (lf 1117009265149542484) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 9150566947541339553850) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843418185) (lf 999900281473581064) (lf 62127843418185) (lf 62127843418185)) (lf 8121147447)) (node (node (lf 10805813393) (lf 8855392004271011168284) (lf 10805813393) (lf 10805813393)) (node (lf 12819292319) (lf 8486484168583169130568) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 999900282413105174) (lf 1794139) (lf 1794139)) (lf 3326221))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 4362584096) (lf 8634103157169387765832) (lf 4362584096) (lf 4362584096)) (node (lf 51683154083866) (lf 7453376400973216923670) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 614411) (lf 900805692213133323) (lf 614411) (lf 614411)) (node (lf 1515657) (lf 7822239241346715402292) (lf 1515657) (lf 1515657)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 7453376408669798318116) (lf 15504007367) (lf 15504007367))) (node (node (lf 14026940557) (lf 1116994971498381370) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 129206509461699) (lf 1103496269055787046) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194347) (lf 909835988728627270) (lf 16175194347) (lf 16175194347))) (node (node (lf 85231410240267290920763402) (lf 126453166162006) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 9150639005135377612858) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 101553901283135817486237712) (lf 7674728314962298044424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130791))) (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8633886968994110799916) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 8634112166567665778764) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 909828290133966874) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 95118293082253) (lf 900814492534374444) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 864790090273521716) (lf 129205167038635) (lf 129205167038635)) (node (lf 927851487757353094) (lf 1103489669972656136) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1974501) (lf 999900283486847014) (lf 1974501) (lf 1974501))) (node (node (lf 12013756563) (lf 918844284206678088) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 9150503894947532996662) (lf 16174686381) (lf 16174686381)) (node (lf 43985633050636) (lf 134704671424600) (lf 43985633050636) (lf 43985633050636)) (node (lf 7584202832) (lf 8191264200311683235902) (lf 7584202832) (lf 7584202832))) (node (node (lf 1286173) (lf 1053968763756265483) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8043735284817523802176) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 6125012663782550487052) (lf 6107603027) (lf 6107603027)) (lf 2007277))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 7527172396562072010796) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336097181763) (lf 8634103163766457532500) (lf 42336097181763) (lf 42336097181763)) (node (lf 6778806339) (lf 7453250305681208459296) (lf 6778806339) (lf 6778806339))) (node (node (lf 647199) (lf 98965106901044) (lf 647199) (lf 647199)) (node (lf 26391299309580) (lf 8486421107193269551156) (lf 26391299309580) (lf 26391299309580)) (node (lf 396360752573235208) (lf 1103472078725873686) (lf 396360752573235208) (lf 396360752573235208)) (node (lf 131407546245323) (lf 999900283755282474) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14295670941) (lf 1117002667811340360) (lf 14295670941) (lf 14295670941)) (node (lf 3691405331) (lf 9150620988537844842550) (lf 3691405331) (lf 3691405331)) (node (lf 1695823) (lf 1103500669920936016) (lf 1695823) (lf 1695823)) (lf 141303419117745)) (node (node (lf 2080595991) (lf 7822230220953321111580) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 8855464081656258527296) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368595) (lf 882806691430170636) (lf 14564368595) (lf 14564368595)) (lf 135255903944894))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 981879282807259180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571876035) (lf 1053968763756265558) (lf 125907571876035) (lf 125907571876035)) (node (lf 55531981545509) (lf 8781587015776552484896) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 100064618528822) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 14027399305) (lf 1103503965234642976) (lf 14027399305) (lf 14027399305)) (node (lf 16175177957) (lf 7969849220534656024624) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563860617) (lf 981901276328181844) (lf 14563860617) (lf 14563860617)) (node (lf 434212) (lf 9150503897146556252218) (lf 434212) (lf 434212)) (node (lf 14966972619) (lf 828753600028393480) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 35736342749213) (lf 900805693153017884) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405495) (lf 8486457146985404858440) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120901719) (lf 7453223278585886048278) (lf 8120901719) (lf 8120901719)) (lf 3178761)))) (node (node (node (node (lf 548875) (lf 3293463) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 9150611967044938924060) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 8855473093253559795784) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245066907) (lf 828750302701420570) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1663115) (lf 1026906486007955484) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 8633895980591412068404) (lf 32438613270563) (lf 32438613270563)) (node (lf 47833655337027) (lf 8855491124144743727206) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 7969930278730879074340) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 7822320307239519846454) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634004080183119200394) (lf 1103500667370799146) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 1071965575314260038) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008792731) (lf 136348502523990) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 900825484362317888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 7969885227341442498568) (lf 132505178579145) (lf 132505178579145)) (lf 16577781943))) (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 7527091331768779194412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 981901273039814740) (lf 5033746499) (lf 5033746499)) (node (lf 122610177917086) (lf 7674701303260138422298) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 112710479093893) (lf 94567328825388) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 8633941016587685855284) (lf 129205167022243) (lf 129205167022243)) (node (lf 1035941177349128326) (lf 1103500665089097736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040049) (lf 7969876236634862157862) (lf 2040049) (lf 2040049))) (node (node (lf 1745043) (lf 954873077803057163) (lf 1745043) (lf 1745043)) (node (lf 12953460881) (lf 8634031089679745056822) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 1103490773108179006) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 7969930296323065118788) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946370060) (lf 1117019159478976523) (lf 1946370060) (lf 1946370060)) (node (lf 16711622837) (lf 8855392024062220468288) (lf 16711622837) (lf 16711622837)) (node (lf 14295916739) (lf 7453205258689818394636) (lf 14295916739) (lf 14295916739)) (lf 17249001663))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 8412616112101741101100) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 8855473099850629562452) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459523) (lf 909828290536620064) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187975) (lf 1053941277911760948) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8412670159695316156468) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013063) (lf 1103492969447112726) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411962027) (lf 7305793452179133595690) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47832446984211) (lf 112159514869836) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 7379562422871689527354) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 7453115184498247565320) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 6375596055) (lf 8855247889082935050268) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454618) (lf 9150666030031676768320) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232775721031) (lf 972878683977744396) (lf 52232775721031) (lf 52232775721031)) (lf 17249018097))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450151) (lf 8486484153190006341676) (lf 1450151) (lf 1450151)) (node (lf 117111747322053) (lf 1117024657037197398) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778552356) (lf 7453250307880231714852) (lf 6778552356) (lf 6778552356))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8486529193584326639668) (lf 4228243499) (lf 4228243499)) (node (lf 50033081294923) (lf 1103486373316771876) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 7674755358550294872112) (lf 15906676909) (lf 15906676909))) (node (node (lf 1777825) (lf 1035944469373550603) (lf 1777825) (lf 1777825)) (node (lf 1499191) (lf 8634031091878768312378) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (lf 2040053)) (node (node (lf 2214830097) (lf 8855337961075482624028) (lf 2214830097) (lf 2214830097)) (node (lf 12953575599) (lf 981894675970048072) (lf 12953575599) (lf 12953575599)) (node (lf 8120901705) (lf 7453250300183650320406) (lf 8120901705) (lf 8120901705)) (lf 3293449)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 9150638988642703196188) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 9150666034429723279432) (lf 141300197744801) (lf 141300197744801)) (node (lf 122060489244826) (lf 7453223280784909303834) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 42333143932933) (lf 1116978477548142599) (lf 42333143932933) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 7379535397975390371892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834057990211) (lf 1103458883646619656) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892581) (lf 828759099599880230) (lf 1892581) (lf 1892581))) (node (node (lf 1204243) (lf 1026926274868150283) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8486403093894271664182) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1679437) (lf 1103490772168654896) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 1071967774337515594) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073885339) (lf 1080983766665396314) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 8633977051981774651456) (lf 12416639157) (lf 12416639157)) (node (lf 1080978823360118984) (lf 8781559980984648679432) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8121139288))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 7379535393577343860780) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 1080980466318360660) (lf 15235326147) (lf 15235326147)) (node (lf 5973352481) (lf 7969903251635556663322) (lf 5973352481) (lf 5973352481))) (node (node (lf 7526974222789667537028) (lf 1053936877918584843) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 900818887292551220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 40136939708425) (lf 1103472078054785036) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7969903258232626429990) (lf 1925227) (lf 1925227))) (node (node (lf 1286277) (lf 981894678989979720) (lf 1286277) (lf 1286277)) (node (lf 8855301943827497320592) (lf 1035927976699150390) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130306155323533) (lf 1103490773510832196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194289) (lf 8781623065464292442182) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537361549) (lf 1117024658043895920) (lf 10537361549) (lf 10537361549)) (node (lf 2039993) (lf 1053947873035206720) (lf 2039993) (lf 2039993)) (node (lf 981901281160872082) (lf 828753600296828940) (lf 981901281160872082) (lf 981901281160872082)) (lf 16577847519))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 9150485875051465343020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 9150666041026793046100) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7453340377673756033056) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302667) (lf 1116991671687872519) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 9150539922645040398388) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512009) (lf 1103472079396962336) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458690218) (lf 882806693846089776) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10256777044239291965446) (lf 1053954470104891403) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 7822320309438543102010) (lf 12550824099) (lf 12550824099)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (lf 64877763379250)) (node (node (lf 14966595743) (lf 9150404801462079504412) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 8412634141893413404744) (lf 1564735) (lf 1564735)) (node (lf 52232641372183) (lf 7453367388276404027404) (lf 52232641372183) (lf 52232641372183)) (lf 3187075))) (node (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 11879620745) (lf 8634112148975479734316) (lf 11879620745) (lf 11879620745)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 909828290805055524) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473609) (lf 900822189384204346) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 8634112153373526245428) (lf 7449600047) (lf 7449600047)) (node (lf 99740291179273090748661770) (lf 1103500666968145956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 909831590682116158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563942537) (lf 1080980467862077524) (lf 14563942537) (lf 14563942537)) (node (lf 531458844581576742) (lf 1080966172667199546) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 62127843434569) (lf 909828288926007304) (lf 62127843434569) (lf 62127843434569)) (lf 2023543)) (node (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 12819325103) (lf 1080973869248593992) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 891813891356016662) (lf 16711885013) (lf 16711885013)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 7379508371979579588652) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231119024) (lf 1117004865827684428) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376087639) (lf 7453250302382673575962) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 9150422829054728552500) (lf 102816082665643) (lf 102816082665643)) (node (lf 98530627489893313900199942) (lf 1103473177297993736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040039) (lf 891813892429758502) (lf 2040039) (lf 2040039))) (node (node (lf 1466515) (lf 1116998268757737479) (lf 1466515) (lf 1466515)) (node (lf 12953460911) (lf 7822338321638029361206) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 134703329247300) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1071975470918910040) (lf 16040911023) (lf 16040911023))) (node (node (lf 6862900449933387776138) (lf 1053967664244621323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515703) (lf 8412634137495366893632) (lf 1515703) (lf 1515703)) (node (lf 1080978823360086160) (lf 6124994649384040972300) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16711884985))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 8043645201829859950636) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 8634058127770183745620) (lf 14161633475) (lf 14161633475)) (node (lf 5906235424) (lf 828753601639006240) (lf 5906235424) (lf 5906235424))) (node (node (lf 253969) (lf 1116987274916986924) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8633977045384704884788) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852101) (lf 1103489670241091596) (lf 48933703852101) (lf 48933703852101)) (node (lf 60480320782378) (lf 891813892698193962) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1745029) (lf 1026930672914726923) (lf 1745029) (lf 1745029)) (node (lf 3557187619) (lf 9150566945342316298294) (lf 3557187619) (lf 3557187619)) (node (lf 8707800064226900869260) (lf 1103512763877933126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177905)) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 34088820293674) (lf 8855419045659984740416) (lf 34088820293674) (lf 34088820293674)) (node (lf 5906276434) (lf 7674611223571009454092) (lf 5906276434) (lf 5906276434)) (lf 140753999085790))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 8486457131592242069548) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 1035953265466703958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 7674755349754201849888) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433735) (lf 837769595577647158) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 1053941275965440052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 1103486373048336416) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177963) (lf 972878686393663536) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237129) (lf 1117004867103031372) (lf 1237129) (lf 1237129)) (node (lf 3557179428) (lf 8486403096093294919738) (lf 3557179428) (lf 3557179428)) (node (lf 14027448519) (lf 7453205256490795139080) (lf 14027448519) (lf 14027448519)) (lf 2007219)) (node (node (lf 12819095703) (lf 8486367050803601473564) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 9150503904843137646664) (lf 34638576148527) (lf 34638576148527)) (node (lf 5973401685) (lf 7453178242589612261398) (lf 5973401685) (lf 5973401685)) (lf 3252619))) (node (node (node (lf 1138699) (lf 774704907143184412) (lf 1138699) (lf 1138699)) (node (lf 1351817) (lf 9150666019036560490540) (lf 1351817) (lf 1351817)) (node (lf 8412670172896167502018) (lf 9150639022727563657306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 1071957877390688292) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 1080966174479351866) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 9150666023434607001652) (lf 11745452199) (lf 11745452199)) (node (lf 120410282221763) (lf 134702523793446) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 909834889216999492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738724379) (lf 119856096297046) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 8486529196882861523002) (lf 105015642841239) (lf 105015642841239)) (node (lf 7583965261) (lf 1071957875511640072) (lf 7583965261) (lf 7583965261)) (lf 7986798679)) (node (node (lf 12953329821) (lf 9150539909450900865052) (lf 12953329821) (lf 12953329821)) (node (lf 7084410014100092207262) (lf 8634058121173113978952) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909905995) (lf 1071957876451164182) (lf 52232909905995) (lf 52232909905995)) (lf 3162383))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 8486529180390187106332) (lf 2617548835) (lf 2617548835)) (node (lf 35738289045536) (lf 8855464086054305038408) (lf 35738289045536) (lf 35738289045536)) (node (lf 51683154018330) (lf 7674737329858134196246) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 1155211) (lf 954848891969896476) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 819754093999734836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167501956) (lf 8855491123045232099428) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911047) (lf 7674755351953225105444) (lf 16040911047) (lf 16040911047))) (node (node (lf 10805715081) (lf 900825487650652224) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8412580088802280210486) (lf 16040583343) (lf 16040583343)) (node (lf 129207314800843) (lf 1103500667102363686) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 936857586492899398) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85232590831888008332066826) (lf 128652189450326) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 9150666026733141884986) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858317001) (lf 7969876220142187741192) (lf 114912858317001) (lf 114912858317001)) (lf 16712130743))) (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 9150395803058917769260) (lf 55528894275589) (lf 55528894275589)) (node (lf 4765294659) (lf 9150621000632472748108) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938719) (lf 936849887898239002) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 112710479126669) (lf 918828887084204043) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 8043645206227906461748) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486430125394151096454) (lf 1103490769484300296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040037) (lf 1071957877524906022) (lf 2040037) (lf 2040037))) (node (node (lf 14161240211) (lf 918844284475113544) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 954863182332723254) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082885) (lf 134705074077790) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584202800) (lf 7453376426261984362564) (lf 7584202800) (lf 7584202800))) (node (node (lf 18143888236557) (lf 1080990363466727526) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 8412670166292385923136) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107619411) (lf 828747003226963980) (lf 6107619411) (lf 6107619411)) (lf 17181868268))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 7822320301741961707564) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530236715075) (lf 8855464092651374805076) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 7674611234566125731872) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 981883680853491723) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 9150503893848021368884) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912455614661) (lf 1103478675795738646) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245291) (lf 1071957877793341482) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14295670917) (lf 1117002668079775816) (lf 14295670917) (lf 14295670917)) (node (lf 12282405043) (lf 8855491097756464660534) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 1103503968992739416) (lf 5436465227) (lf 5436465227)) (lf 9445818464107209818288)) (node (node (lf 4228112411) (lf 8412526031313100505116) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 9150611986836148224064) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295916741) (lf 891813890684928012) (lf 14295916741) (lf 14295916741)) (lf 2105593))) (node (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 1035922479141011500) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289283) (lf 1080990361923141718) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778798148) (lf 828753601907441700) (lf 6778798148) (lf 6778798148))) (node (node (lf 7600842271574581133446) (lf 100064886964278) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 8634058110177997701172) (lf 4228259887) (lf 4228259887)) (node (lf 14564270217) (lf 1103473179177041956) (lf 14564270217) (lf 14564270217)) (node (lf 16175177933) (lf 7453367408067613327408) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139159) (lf 1026937272333533268) (lf 14564139159) (lf 14564139159)) (node (lf 12148170917) (lf 954865381355978810) (lf 12148170917) (lf 12148170917)) (node (lf 16040714443) (lf 7453232278088559411208) (lf 16040714443) (lf 16040714443)) (lf 1859763)) (node (node (lf 2214846493) (lf 8412616103305648078876) (lf 2214846493) (lf 2214846493)) (node (lf 12953575611) (lf 8634031099575349706824) (lf 12953575611) (lf 12953575611)) (node (lf 66526426882121) (lf 828753600967917590) (lf 66526426882121) (lf 66526426882121)) (lf 3211529)))) (node (node (node (node (lf 286739) (lf 3326231) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8634112140179386712092) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744825) (lf 9150620998433449492552) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610245001371) (lf 7453205266386399789082) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 1053928083772227612) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8855256909476329340980) (lf 58827831877675) (lf 58827831877675)) (node (lf 47834058006599) (lf 9150639029324633423974) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128805) (lf 828755801064947750) (lf 16175128805) (lf 16175128805))) (node (node (lf 14027071633) (lf 105562176667712) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 900819986804178998) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478226456714) (lf 134702523875376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194287) (lf 936859785516154954) (lf 16175194287) (lf 16175194287))) (node (node (lf 120407194837147) (lf 136347495612427) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 8043681241621995257920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912724066449) (lf 7674755336560062316552) (lf 114912724066449) (lf 114912724066449)) (lf 2039929))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608644) (lf 7822239236948668891180) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13356277955) (lf 1026937269984608340) (lf 13356277955) (lf 13356277955)) (node (lf 6376071249) (lf 7453367395972985421850) (lf 6376071249) (lf 6376071249))) (node (node (lf 112711552835717) (lf 981879286095626284) (lf 112711552835717) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 9150449850652492824628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 1103503963624030216) (lf 1646665) (lf 1646665)) (node (lf 1974473) (lf 7453376409769309945894) (lf 1974473) (lf 1974473))) (node (node (lf 12147990675) (lf 954873081494143048) (lf 12147990675) (lf 12147990675)) (node (lf 16174817457) (lf 8855392018564662329398) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871693) (lf 1103492972131467326) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 7674755370644922777670) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2147721228) (lf 1117019160754192486) (lf 2147721228) (lf 2147721228)) (node (lf 1581241) (lf 9150539929242110165056) (lf 1581241) (lf 1581241)) (node (lf 14295916691) (lf 7674566187574735667212) (lf 14295916691) (lf 14295916691)) (lf 17248936159))) (node (node (node (lf 1351813) (lf 3227975) (lf 1351813) (lf 1351813)) (node (lf 10846928735012479320070) (lf 8486403088396713525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 936849888300892192) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 1053941275965161483) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8486457135990288580660) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 1103500666028621846) (lf 14027399367) (lf 14027399367)) (node (lf 131407411765419) (lf 7674728333653995716650) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 47832447049751) (lf 1026932874287022156) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 8633941019886220738618) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 7674476113383164837896) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 6375858207) (lf 9150395794262824747036) (lf 6375858207) (lf 6375858207)) (node (lf 104466155389082) (lf 7822338331533634011208) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232775720983) (lf 999900281742016524) (lf 52232775720983) (lf 52232775720983)) (lf 17249018049))) (node (node (node (lf 1188989884648439812) (lf 3285391) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1515687) (lf 9150566939844758159404) (lf 1515687) (lf 1515687)) (node (lf 125907840344261) (lf 8486529214475047567450) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676963) (lf 828759099465662500) (lf 15906676963) (lf 15906676963))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8634103146174271488052) (lf 7449468971) (lf 7449468971)) (node (lf 50032947060803) (lf 1103489671851704356) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 7969930285327948841008) (lf 15906480301) (lf 15906480301))) (node (node (lf 1777801) (lf 1035944471856726100) (lf 1777801) (lf 1777801)) (node (lf 30239992635415) (lf 8855392020763685584954) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 855785093397463048) (lf 1712209) (lf 1712209)) (lf 2007269)) (node (node (lf 4362346525) (lf 9150485866255372320796) (lf 4362346525) (lf 4362346525)) (node (lf 12953575583) (lf 1026930672914841672) (lf 12953575583) (lf 12953575583)) (node (lf 12691900403601495457864) (lf 828759098526138390) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 9150666010240467468316) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695665) (lf 9150539935839179931724) (lf 141300197695665) (lf 141300197695665)) (node (lf 122060489179290) (lf 828753601236353050) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 42334217674757) (lf 1116978478555529244) (lf 42334217674757) (lf 42334217674757)) (node (lf 90068884478223274941366282) (lf 7822257255745224917044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151012419) (lf 1103464381204840456) (lf 56630151012419) (lf 56630151012419)) (node (lf 16712081639) (lf 7453277330577507614758) (lf 16712081639) (lf 16712081639))) (node (node (lf 1812127763) (lf 1035933476472012864) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 8633977046484216512566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388921925) (lf 1103496269726875696) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 972891881070067792) (lf 16040943823) (lf 16040943823))) (node (node (lf 120407194820755) (lf 1117012562409111563) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 8855337980866691924032) (lf 136901614297269) (lf 136901614297269)) (node (lf 941365585509941392) (lf 7969930263337716285448) (lf 941365585509941392) (lf 941365585509941392)) (lf 991320))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 9150422824656682041388) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1117009263874195540) (lf 13624729795) (lf 13624729795)) (node (lf 6308954192) (lf 8191264180520473935898) (lf 6308954192) (lf 6308954192))) (node (node (lf 7527046280383705464964) (lf 1080958476085461003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 8043681235024925491252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852103) (lf 1103473177566429196) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 7969930279830390702118) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1482909) (lf 981894679258415176) (lf 1482909) (lf 1482909)) (node (lf 1466419) (lf 1080963973643943990) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1103500669115629636) (lf 130305886822541) (lf 130305886822541)) (lf 141303419363505)) (node (node (lf 10805813389) (lf 1117024658312331376) (lf 10805813389) (lf 10805813389)) (node (lf 1531963) (lf 1116998268757917760) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (lf 16577847487))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 9150503889449974857772) (lf 11745419427) (lf 11745419427)) (node (lf 46734412128261) (lf 1026940568519524438) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772475619) (lf 7453376406470775062560) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433739) (lf 1116991672695062580) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 981883680853770292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399365) (lf 1103473178908606496) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458493610) (lf 891813893100847152) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12282159251) (lf 1080976069815566412) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 900822185827434554) (lf 12550824083) (lf 12550824083)) (node (lf 7449731143) (lf 7453178234893030866952) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 10671579287) (lf 8412553052910864777244) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 8486421118188385828936) (lf 35738356244535) (lf 35738356244535)) (node (lf 65426780905495) (lf 7674728317161321299980) (lf 65426780905495) (lf 65426780905495)) (lf 3195139))) (node (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 1450149) (lf 9150620983040286703660) (lf 1450149) (lf 1450149)) (node (lf 117111747289221) (lf 8634112174264247173210) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 936849888569327652) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957257) (lf 918836583665713163) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 9150620987438333214772) (lf 11879702699) (lf 11879702699)) (node (lf 113813212455107) (lf 1103503965503078436) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929871) (lf 936853188446388286) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14564139169) (lf 1117009264881107028) (lf 14564139169) (lf 14564139169)) (node (lf 531458844581576726) (lf 1116994970223034426) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 7583965263) (lf 936849886690279432) (lf 7583965263) (lf 7583965263)) (lf 8121147495)) (node (node (lf 106113677910173) (lf 8486457122796149047324) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1117002666804428872) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 909828289865531414) (lf 16711885001) (lf 16711885001)) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 7822230229749414133804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231119008) (lf 8634058123372137234508) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6376087631) (lf 7453277323980437848090) (lf 6376087631) (lf 6376087631))) (node (node (lf 81000834017446539126980612) (lf 819749699241558060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 7379562419573154644020) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217785703672605851654) (lf 1103478674856214536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 909828290939273254) (lf 1892553) (lf 1892553))) (node (node (lf 1728659) (lf 1116998269764829248) (lf 1728659) (lf 1728659)) (node (lf 16174686383) (lf 8412634131997808754742) (lf 16174686383) (lf 16174686383)) (node (lf 43985633099844) (lf 134703463465030) (lf 43985633099844) (lf 43985633099844)) (node (lf 8855513644349823500462) (lf 7453367415764194721854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043492070650799079562) (lf 1080989262411497483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 8633995066380284166208) (lf 16711622839) (lf 16711622839)) (node (lf 1080978823225868432) (lf 7305586270103599759372) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9445854497302812229816))) (node (node (node (lf 4630618117) (lf 3211583) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 8412580083304722071596) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 8855419056655101018196) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7453232291282698944544) (lf 1859683) (lf 1859683))) (node (node (lf 385041) (lf 900818890580885556) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8855337974269622157364) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1103490769752735756) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830449360938) (lf 909828291207708714) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1745077) (lf 1035937874518523976) (lf 1745077) (lf 1745077)) (node (lf 3557187603) (lf 8486529194683838267446) (lf 3557187603) (lf 3557187603)) (node (lf 1062963875027697804) (lf 1103496271471706186) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507057660081)) (node (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293658) (lf 9150566950839874437184) (lf 34088820293658) (lf 34088820293658)) (node (lf 5704925252) (lf 828759097855049740) (lf 5704925252) (lf 5704925252)) (lf 140753999085758))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 8634031084182186917932) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 1053967664244621398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442787) (lf 8191264183819008819232) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695879) (lf 900819985864507399) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 1080962874132316212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13490495625) (lf 1103490771094913056) (lf 13490495625) (lf 13490495625)) (node (lf 15906726117) (lf 999900284157935664) (lf 15906726117) (lf 15906726117))) (node (node (lf 1515671) (lf 116557292945492) (lf 1515671) (lf 1515671)) (node (lf 3557179428) (lf 8633977048683239768122) (lf 3557179428) (lf 3557179428)) (node (lf 14966989007) (lf 7674566185375712411656) (lf 14966989007) (lf 14966989007)) (lf 2023651)) (node (node (lf 14966579351) (lf 9150449837458353291292) (lf 14966579351) (lf 14966579351)) (node (lf 34638576148511) (lf 954873077937373256) (lf 34638576148511) (lf 34638576148511)) (node (lf 48934106603593) (lf 828750302432985110) (lf 48934106603593) (lf 48934106603593)) (lf 3293443))) (node (node (node (lf 106507) (lf 810733704162213916) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 7084369478396991160372) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 9150666044325327929434) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 531485236082262086) (lf 7453340379872779288612) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 9731940489) (lf 1116994970222804999) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 9150422830154240180278) (lf 12819226795) (lf 12819226795)) (node (lf 129206375243971) (lf 1103486373450989606) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833871) (lf 936856486981271620) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 32437673615379) (lf 125353386082390) (lf 32437673615379) (lf 32437673615379)) (node (lf 100617327796375) (lf 8855464078357723643962) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843418129) (lf 7453340364479616499720) (lf 62127843418129) (lf 62127843418129)) (lf 7986798647)) (node (node (lf 106113677893777) (lf 1026906483659030556) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 8855419050058031251528) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 7453340372176197894166) (lf 52232909840411) (lf 52232909840411)) (lf 3211535))))) (node (node (node (node (node (lf 155659) (lf 3227927) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8634103132980131954716) (lf 2885984291) (lf 2885984291)) (node (lf 4362469408) (lf 9150611991234194735176) (lf 4362469408) (lf 4362469408)) (node (lf 50033282596890) (lf 7969903249436533407766) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 1269899) (lf 954848892238331932) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9150639028225121796196) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7969903257133114802212) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456905) (lf 900825483422728203) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 9150449851752004452406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129207314768067) (lf 1103512761730449446) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 972886383511928902) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85232590957989897477251082) (lf 131950455947350) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925142) (lf 7527172407557188288576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178595533) (lf 7453376393276635529224) (lf 132505178595533) (lf 132505178595533)) (lf 2023655))) (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 7084369473998944649260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033730115) (lf 9150639015030982262860) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 999900282681540634) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 918828891312324652) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 8412580087702768582708) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035937878814244998) (lf 1103492968507588616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876169) (lf 7453340380972290916390) (lf 1876169) (lf 1876169))) (node (node (lf 1286291) (lf 954873077803057159) (lf 1286291) (lf 1286291)) (node (lf 132504104607917) (lf 8412670160794827784246) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323595) (lf 134706147819630) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129789599792) (lf 7674737355146901635140) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 2147721242) (lf 1080990361923141643) (lf 2147721242) (lf 2147721242)) (node (lf 1515701) (lf 8486457142587358347328) (lf 1515701) (lf 1515701)) (node (lf 5839151171) (lf 7010456379322219577356) (lf 5839151171) (lf 5839151171)) (lf 17249001711))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 900814489246040108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505150531) (lf 9150611997831264501844) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913024067) (lf 7453277327278972731424) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 954862082821095476) (lf 26391299260428) (lf 26391299260428)) (node (lf 119310502125765) (lf 134702523662358) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900137643) (lf 7453340383171314171946) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 954862087519223940) (lf 954875280248963148) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12550840499) (lf 9150639002936354357302) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 1103512765085892696) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 6375596059) (lf 8486313007608072929308) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 9150620994035402981440) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368581) (lf 909828289194442764) (lf 14564368581) (lf 14564368581)) (lf 2105585))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368229) (lf 1080958476085805100) (lf 1368229) (lf 1368229)) (node (lf 125907840311491) (lf 1117019159478976598) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778798116) (lf 7453232293481722200100) (lf 6778798116) (lf 6778798116))) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 7969930299079227113608) (lf 1103478676735262756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177901) (lf 7453376415266868084784) (lf 16175177901) (lf 16175177901))) (node (node (lf 1319049) (lf 1026937272601968724) (lf 1319049) (lf 1319049)) (node (lf 12416622757) (lf 8412670162993851039802) (lf 12416622757) (lf 12416622757)) (node (lf 14966972615) (lf 7453250292487068925960) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 4362346527) (lf 8486403079600620503068) (lf 4362346527) (lf 4362346527)) (node (lf 106115691372703) (lf 8855392028460266979400) (lf 106115691372703) (lf 106115691372703)) (node (lf 5973385289) (lf 7453232285785140805654) (lf 5973385289) (lf 5973385289)) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8855473069064303984668) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 8855491107652069310536) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410684874907) (lf 7674566195271317061658) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 24740957921293) (lf 1053928084040663068) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827831894059) (lf 9150404814656219037748) (lf 58827831894059) (lf 58827831894059)) (node (lf 56630151028807) (lf 9150666050922397696102) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999717) (lf 7231889380094826070054) (lf 16711999717) (lf 16711999717))) (node (node (lf 14027202705) (lf 981890281211904064) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 8043681236124437119030) (lf 62126769446929) (lf 62126769446929)) (node (lf 8634058123378647646346) (lf 1103486374122078256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943847) (lf 972888582535184458) (lf 16040943847) (lf 16040943847))) (node (node (lf 102814874558611) (lf 136348770959446) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 8412616123096857378880) (lf 106115288719541) (lf 106115288719541)) (node (lf 132505178579089) (lf 7969903241739952013320) (lf 132505178579089) (lf 132505178579089)) (lf 8121139288))) (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 8412535047308448284716) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 1035944469373567060) (lf 13624713411) (lf 13624713411)) (node (lf 6376071201) (lf 7674728324857902694426) (lf 6376071201) (lf 6376071201))) (node (node (lf 112711552966797) (lf 1026915279751708683) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 7527172400960118521908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 1103512759717183496) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040009) (lf 7969885243834116915238) (lf 2040009) (lf 2040009))) (node (node (lf 14295474323) (lf 109960223178824) (lf 14295474323) (lf 14295474323)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323589) (lf 1103500668712976446) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248952559) (lf 7969930297422576746566) (lf 17248952559) (lf 17248952559))) (node (node (lf 10805813403) (lf 1080992560946429963) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 981890277923536960) (lf 16711688377) (lf 16711688377)) (node (lf 14698569923) (lf 828752500785184780) (lf 14698569923) (lf 14698569923)) (lf 17248936127))) (node (node (node (lf 1613957) (lf 3260743) (lf 1613957) (lf 1613957)) (node (lf 10847144907794593103878) (lf 8633977040986658373676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 8855491114249139077204) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 972878685319921696) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 1080962875676033076) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8634031088580233429044) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 134702523695130) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207851638955) (lf 8781532978078582079530) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256632915856606773254) (lf 1026932871938015243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 9150449853951027707962) (lf 12282388643) (lf 12282388643)) (node (lf 6375989323) (lf 828744803935240200) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 10805829787) (lf 7379517370382741323804) (lf 10805829787) (lf 10805829787)) (node (lf 102816283967642) (lf 918844280918343752) (lf 102816283967642) (lf 102816283967642)) (node (lf 48934106488855) (lf 1071957875780075532) (lf 48934106488855) (lf 48934106488855)) (lf 17248952513))) (node (node (node (lf 1188989885118226438) (lf 3309935) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1368201) (lf 8486529189186280128556) (lf 1368201) (lf 1368201)) (node (lf 112713432342661) (lf 8634103167064992415834) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789637) (lf 7453277329477995986980) (lf 15369789637) (lf 15369789637))) (node (node (lf 5435957261) (lf 1116992771199516683) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 8855464075059188760628) (lf 4228243495) (lf 4228243495)) (node (lf 58829979623499) (lf 1103490771363348516) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855504637150434525356) (lf 8781623053369664536624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1777849) (lf 1053958870097805396) (lf 1777849) (lf 1777849)) (node (lf 34638307581975) (lf 9150539925943575281722) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436465229) (lf 882806691161735176) (lf 5436465229) (lf 5436465229)) (lf 2007253)) (node (node (lf 4362346513) (lf 9150503880653881835548) (lf 4362346513) (lf 4362346513)) (node (lf 105015911309487) (lf 1035937872303800392) (lf 105015911309487) (lf 105015911309487)) (node (lf 136903762026697) (lf 7453277321781414592534) (lf 136903762026697) (lf 136903762026697)) (lf 3178765)))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 6715425585324827770924) (lf 15235080355) (lf 15235080355)) (node (lf 141300197630113) (lf 1053954470104973388) (lf 141300197630113) (lf 141300197630113)) (node (lf 120410617757850) (lf 7453232287984164061210) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 42334217805837) (lf 1116978477548142603) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 8412553066105004310580) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630687883331) (lf 1103469878763061256) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974503) (lf 855785095410728998) (lf 1974503) (lf 1974503))) (node (node (lf 1237139) (lf 1053947874981527616) (lf 1237139) (lf 1237139)) (node (lf 11879702701) (lf 8855337975369133785142) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921869) (lf 1103500667773452336) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 999913478834339920) (lf 16040943791) (lf 16040943791))) (node (node (lf 120409073901723) (lf 1117012563684425818) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 9150485886046581620800) (lf 12953526455) (lf 12953526455)) (node (lf 8855378520966094717072) (lf 8191327221019652587528) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16712130777))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 7379562415175108132908) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 8412697198885266473044) (lf 14161600707) (lf 14161600707)) (node (lf 6308954144) (lf 8781559990880253329434) (lf 6308954144) (lf 6308954144))) (node (node (lf 7527046286980976582794) (lf 1080958477897957420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 8412616116499787612212) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 134702523580428) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320979018) (lf 828759099868315690) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1745053) (lf 1026930672914726919) (lf 1745053) (lf 1745053)) (node (lf 3691421747) (lf 1116992771199778870) (lf 3691421747) (lf 3691421747)) (node (lf 1062963875027697860) (lf 1103512763743715396) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507191877809)) (node (node (lf 87971467575436) (lf 7379472334386467536924) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576050203) (lf 8412697187890150195264) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972369477) (lf 828755799320117260) (lf 48933972369477) (lf 48933972369477)) (lf 16577716415))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 954857684774584364) (lf 12282290339) (lf 12282290339)) (node (lf 55530505150469) (lf 1080983764853276758) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007363) (lf 7674737335355692335136) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 1116991671687872523) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 1026919677798563892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 1103478676466827296) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062978719843958954) (lf 909828291610361904) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 819742003734659206) (lf 1080976068271767563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 8043681238323460374586) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449862223) (lf 828750301493461000) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 12819095707) (lf 8633913981795782049820) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 8633995070778330677320) (lf 35738356244527) (lf 35738356244527)) (node (lf 4353854988144777773126) (lf 7453376395475658784780) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3219847))) (node (node (node (lf 13490069641) (lf 9060401163) (lf 13490069641) (lf 13490069641)) (node (lf 12416491657) (lf 8855491092258906521644) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311429) (lf 8855473103149164445786) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 972878685588357156) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 981886979388424203) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 8855491096656953032756) (lf 12819243183) (lf 12819243183)) (node (lf 120410416455883) (lf 1103512761596231716) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 1071961177267748926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878685320429704) (lf 1117009263874179083) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015777091735) (lf 8634058113476532584506) (lf 105015777091735) (lf 105015777091735)) (node (lf 5436448841) (lf 972878683709308936) (lf 5436448841) (lf 5436448841)) (lf 8121147479)) (node (node (lf 12953329823) (lf 8634031075386093895708) (lf 12953329823) (lf 12953329823)) (node (lf 12819292335) (lf 8412697192288196706376) (lf 12819292335) (lf 12819292335)) (node (lf 136354006204616) (lf 936849887629803542) (lf 136354006204616) (lf 136354006204616)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8412526040109193527340) (lf 1351717) (lf 1351717)) (node (lf 1153027620231053472) (lf 9150566957436944203852) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6376054863) (lf 7674638252865355120666) (lf 6376054863) (lf 6376054863))) (node (node (lf 81000834017453136398098442) (lf 819749699509993516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 7527136372163099492404) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821735768159698950) (lf 134702523547656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081637) (lf 936849888703545382) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403111059) (lf 1116998268757737483) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 8486421108292781178934) (lf 12953460909) (lf 12953460909)) (node (lf 43985633099788) (lf 134703731900490) (lf 43985633099788) (lf 43985633099788)) (node (lf 1974385) (lf 7453376422963449479230) (lf 1974385) (lf 1974385))) (node (node (lf 8043618172539944263818) (lf 1117018060974129252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 9150503900445091135552) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 7453160222693544607756) (lf 1728595) (lf 1728595)) (lf 2105589))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 8633941012189639344172) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 9150566961834990714964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 7674593220167616217120) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 918833285130780683) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 9150485879449511854132) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 1103500665357533196) (lf 48933166948361) (lf 48933166948361)) (node (lf 495454789460115498) (lf 936849888971980842) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 12147990661) (lf 1053952273028038728) (lf 12147990661) (lf 12147990661)) (node (lf 3959873587) (lf 8855464076158700388406) (lf 3959873587) (lf 3959873587)) (node (lf 1062962225558880396) (lf 1103500669518282826) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952529)) (node (node (lf 4228128799) (lf 6715425576528734748700) (lf 4228128799) (lf 4228128799)) (node (lf 32438948806682) (lf 8486529200181396406336) (lf 32438948806682) (lf 32438948806682)) (node (lf 5906276420) (lf 7453277316283856453644) (lf 5906276420) (lf 5906276420)) (lf 140753998954686))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 8855392013067104190508) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342723) (lf 1080989262411497558) (lf 112713432342723) (lf 112713432342723)) (node (lf 8634112179769926238370) (lf 8781559994178788212768) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433759) (lf 954863185621057590) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 1116991671688151092) (lf 1433647) (lf 1433647)) (node (lf 14564335817) (lf 1103492970118201376) (lf 14564335817) (lf 14564335817)) (node (lf 15906726093) (lf 1071957878195994672) (lf 15906726093) (lf 15906726093))) (node (node (lf 1777815) (lf 116554004594699) (lf 1777815) (lf 1777815)) (node (lf 434226) (lf 8855337977568157040698) (lf 434226) (lf 434226)) (node (lf 16040730831) (lf 7969714090555602108424) (lf 16040730831) (lf 16040730831)) (lf 2023635)) (node (node (lf 14966841503) (lf 7527172387765978988572) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 8043735289215570313288) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426882133) (lf 7453205264187376533526) (lf 66526426882133) (lf 66526426882133)) (lf 3318163))) (node (node (node (lf 221195) (lf 819740903416971292) (lf 221195) (lf 221195)) (node (lf 1515697) (lf 7379517383576880857140) (lf 1515697) (lf 1515697)) (node (lf 8412634141899923931268) (lf 8634112179761805312100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 531485236082262054) (lf 7969849213937586257956) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 10805715085) (lf 1116994971229945914) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 7379562420672666271798) (lf 16040452267) (lf 16040452267)) (node (lf 129207314784459) (lf 1103489671985922086) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143666798638) (lf 972885284000301124) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50031738740763) (lf 125353654517846) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 7583965257) (lf 7305793433487435923464) (lf 7583965257) (lf 7583965257)) (lf 7986667575)) (node (node (lf 12953329809) (lf 1116978477548617756) (lf 12953329809) (lf 12953329809)) (node (lf 35738356162593) (lf 9150566955237920948296) (lf 35738356162593) (lf 35738356162593)) (node (lf 50033349713947) (lf 7453367393773962166294) (lf 50033349713947) (lf 50033349713947)) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p34743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c1f0c82d10ea20f41f04253838a01fc02c82ef0c4635a475c8def1b7e0edc105811501d200d414c882f105a21c443a87d910461ff40098253018e125621184950cf2150c85ecee72177018c255462385de016403f862321670edc1058299105e21c44118fde8c470bbc0e28489a16637aa221c623018d01ae7538ee11c523b1c6be8dfd1ba20164171807f041603cc0e18115006a0aec14a9011105e20b4419867910e221d443387d90fce1ff441b87f7002601ac0638313013a110c24490b98ae642de78e8f1f1ec63c82810ce171c3a36a470d805905de01f415d9020a16b411414c50b39ace03cc7f750b18dc20b62857c703215b1f1c3e05045a08a2052855c07f00b20bbc1b78def1aa237ac6cf80f3076e082c01a8299105e21c43f38066a1533a741b78df490b720fc42d50a78b1614da407c873101d209e03e80ed057e00ec04c47dd80261f7441350a5810e076484b50a3823200c2850c3390ea53d660448f58a13f159c345509d80b2093a400c801018d426e087855b01c942662d08752a12f043c84ac55d01c9424e7ff809ca1230c6c072508f863a0392846c4b721171c842c1508987fe07c2843c8250fc542161cd8384a107191435c50818006019a83fc2e91fbd41f6425885790ea215a83dc08905ea0392286c08b0a1941e619480e4a00b031c80281508a23022c288507786de3fba83ac77f0ea541ce01a809ca0e34094417506d8a8a0154215906ca0df0154836c4b7093941ae2c780e48ff7031c3fd88730fc601aa834c05502a1419e1dc8752a0cb1fec0634fe39fc6093a82ec05520b9418e8128838894710b4251506181e2417e02a806ea0bb00dc033505b81e20b8c7f7505980aa3f6a807c3ff06293fbe02a880b10ce209c126800d00063fba405c0550fd6202c8075057a00e204a3edc013018e1f6c3ea505590ce20ca424c0891091414e071859a908b21c44225051841a0b62429c83f10a53ffe7ff80c6a09f1ff4063504da04e07c2825c05501d202640349049a04a1fca0a7c115029d411e2d2861b0c050a4e0408292a08b21b441850439066219c3fb5041810a040416790228fbb219c3ee503f883605a420f48039006031a7c7c33906bd20ae4158f8f062140f619c83bea043082c8108fdea0770e5c20d503984ca0e1281bc275083540d62108ffd81fe3ff2819c339077940c62af80e4903f03f440f4fd7819a034c7eb502f86720d72816c873105540ae0ef80e4a007020406390031fbd40a64388822a04f205c812c8710fcd402e416900b06251fc643a87f0a0470124058501181020164105901120430a54410901f90ea20b2801d0031045407602c9010a03706ec0d280c701363ffe3fd88730fdd26e607682bf0625207e042804101611f7e4dc89c7044628123e9c81f104e1f4c3ef87e310a23ffa80cc7ff018d3ffe7ff806aa02f031c24e87ff109b21c44265015903e4042809c82710ce2142808c20b049d400608a9000a01f019c000814ea01b1fc4805c875106d4026045855901c9400680080c6a00f21c44035005900e400e43887fea00320047c1814e90771f7c41d4fff800a12727fec085036a3f5a7fdc87310091f5e02b87d69ff3015c01b80f11fb7019c0638fdb0fc53fde43688149fd73fac40f4ff58386053a7f9c873103d3fc643a88109093083415a482590e621223edc8750ff9067e043819e8faf045406387fd0ffe1f5c3ed8811100e061430d81509013202443688249fdf053c0338fed900a3fae43987e29fc302247f04f7781163dda7f4c7df104d3f9e32086b69fcb03e40f84fe3904e031c3ef88029fc30bf415841a1810e06827efc20b0499068608f81a09fbb0c4406388351fb721cc3fd4fd984ea10827ebc04701613f562b685369fa7021c0d04fd18eea1e427e7c7c70e121ef27e6c76f08d6172210bc215042e1da27e5c57f0c693f260ff832b08410d6e10f835a9f8f02942a04fc58eea1e3a7e1c17b034d3f0618484008f27178c3c94fbf821a08027dec5a10b753eee3bd84910bad3ee67bd80309f6f16943014fb583da100a799c5e109223cca7d9c7cd0ed60ebc3ce4fb18b1e1d127d7c7810f793eb61e583cd06a60aba7d5c72b0f493ea6015802d0cbd3e9e10d82ff055d3e960fe80a5036d3e8e17e82ac9f430bec1574f9f8dd211cc29b459d8dbe13fc29b45938b2603442ce4f9d8bba3e6e2d085b89f330f2c1e78089041a0bf41574f978ace3dba7cac3e507953d9621a8f649f27022c2b084350a213e463b883a106d13e3e43988349f1b0334068862a9f1707743154f898f921e927c3c06309453e164278f8390da20227c0c4a50d071a0c34387689eff0d1c1b44f7d81ae03740184f7b841e08443b44f7980c615842514f778ac614427bac56b01c93dce08e85b29ee315747b7c1d30c553db63b587810f393dae2ae859a9ed3037c1004f678f021e1c3584f65811615842844f638ab6018c262842d09493d7e2ad8f5e9ec3156c26784a29ebf133c2cd4f5d8eb21e927adc4ef0c013d6617f82b09eaf084c1564f558eb23d4e37687a49ea313bc3034f4f824a06727a6c5e30bd230ca7a5c7790f253d262d585ad00613d1e3c98f458e960d727a1c30d0e513d0619f83d507753cfe10982fb04c53cf630d8f3b8b4a180279cc5e30bd62e2a79bcbb50bc22e5a79ac30d0581) (ReplayFast.packedGroup 6 0x36ac15d8ff89d673acc0b38fdf82d235ca759ceb31ab53de6170900b05293ace1418e4a9d6310b426484809d5b1b7c3d24ea99b221ee46c94e67906620244164e3d860a03926b2c67509010a5e1da83fd07f501be7ef8e3d01ee01ac0378d65052e36d415d81a5006a379e04c88159ef21fca14bc2971d39202e2ba831489470b840408311094620e40018f78852f03dc17083d3008e05746f3816f1d660a5c15c8814852f06ec80d880b1cce0a5c3f1902120be00e425684c109723aa47588ead0cea14c4216847e852f04547fd902d10e20a5c3bf83b906e5408e216848086cf04540dd87e3101e0d9c0c2501b840e00dc7bf50158076081c809c09920860a52808c5530b96126a807d07100d13fe620184a29feb10cc21887689fc7071c430480b901620b482a8f83052a1fa400190209fbf05a474e4fa78e42152c2c14fa38f8a3db27d0c33706b93e0607982e1006e0ae41038f7f852a20bc7bcd02520413d86113881d105d3d7e08685949eaf15e428e4e6b8b46112c2dc438b84f239aa1c1c3830ec20e2a7a7c2511e7f404c24e47d7838e1f5a251c2e109453ce603e90929e6f01647f14f2381d6406a78ec0631f013b8607d908c8fa7016c3e94ec7837a3fe20a7c2eb029d3a9e172900e9c5301f482548759e723cda439c063213521c60de906890df06f482d486d8a8e41ba434c07d20e5219e174901080db0154036406980aa01a20c1c07f0305093602c824c813b01f404e429581020a520c2c07f0309127602d849c813301f404c44f3810613ca24dc05b0935127e02d849e830f01fc0c3425180b209420a8c05702a1054e02b815289e3020c278409b80fa026a04fc07d013d21962bd851c8533020414c429781020a5a3ecc8710fb12076438881c90c321cc83247d190e61f4242ac87310d1211e4398854907f20fc4324843907e218241ec83f108d20de433886e903321b440c47d590ea1f5240dc87510851f8643a881a80271f8400947d98fb2004a3eac7d500251f463e8801280cf03c402a80669067016483f482d822a015c7fa482b81123e9a411c0891f4120460448fa2900f018c7b0480582123d7a3ffc10d1ed5142604585088173021405c40b5810a02d2285c08b0a15143e045850e84c7018413142b581120ad2156c08905590abe04482ae8563022415847fd81123d5a159c0890565129603184a482af017c0ab40b3810a02ca058c085016102de04280b68cef1db433b45c98ede17221b4c77106d11e763b5879c8fcf021c7a7419d810e06720cdc0870335129e03184a68953018c25446238ee23dfa2b8c4351ef112ae0308f3e87bf0c14818406b80d60f7c0ae8ef2894720ac14a44898efa1d4a221c6e90f49019e826806687bf01ac1ef815d1dad0f7e03583df02ba3af21f0c65b00610f7e03583df07c2110c0ae8e228887082c04082e5038a0edc14c882d10ea20f40ae84891c950f860ae8e9c87bf056403542538dda0b5a127c2e501ee0ffc188414f810207141db90b5030501ae035814f05063bca0a7c14f1c3a3a5475c8def00fe07141db82ef04160dbc1f08298829f01bc0a782831d7906263768536829f0b940a78ddb06de082c04080591fbe208c438882f052a0ae470982771c45053e105808105ca0edc14c882f10e2208c02c82e51fbe0a0c85440c7838a01641b7814e80df0a0c74e406b80d606247538ee11c523b1c6be8dfd1de6094c0e180f3041601fc1718059049e011c0e180f3041601fc1718059036a394c1b3905d00ce01bc0638e7d007212b408180a51e3a3c8425b8f1f085a19d423f4367822a070c3f18873100a3cf483440c781e601bc2568367052a20b443a87fd106e031c18985430ae21c7c2cd8f2086cf03cc03380391e3a01bc04282b7016a14c47908631096e3c8c78f80630ace0f7a129c1c301e6082c03f82e300b2094c0d1824f849e404414a8679105e20b443888750fce1ff441b806700de031c1898039091e42e2127c0f304160b8c02c8085056e0ae473e8049016202e406580d102060d9c790824f10e21ffc06385471e3e110c02c83df09561f8c33c88732029110e017802d048e3e7c0a343df80ce01bc01c84ad09463c72127c0590fce208c037824f095a12dc33c84a91e3d094e08a81c300fe01640c28813102221c443a87e7100e208c3fe806700de41a412780c70072123433c8571216d062603582531d2a3a446b28e171bce0b9404083b7038a045441990a90c4606240c184431c7a0ffc811882d10ea20f41ef502381020b9414c8207102b09e473344438346015404082e501fe20544178871100e110c79d8150888703cc02a82e508852056040808505320a5c10382b72046399a221c82f105a21c443a88070ffa110c0a8462381e601541db808105ca204c40a887110da1f9c4188622a04301540334833838a03cc02a83b705ca053c40288730fc60154040880b10ce20cc311d0810531094e177825321520dbc6ed8def1bd601fc0e283b704160a644168875107a05a46ef848987fe0f7a129c2ef04a6355470e8ddb01e607247f7425385de016403f90b3038a0bbc2448eb880d701ac12990a90c463a547488d651c2e36d41728081076e03cc01a82bb052e20cc43387f7013206940b48e3c8c470dbc8558dda84a701ac810806b00fe07141298e951d2236d417283b70576)) (q (ReplayFast.packedGroup 6 0x5c46e384a300de05c403582771ae606ec1b382d2892b378c6ff8e0309a6381a169cdf505a6040c24a8f0c85a7076c7c08e731a3e011c07b808105c6016424a8f0d05a602c405a81a30a623bec01c806720420ff43f188612102150c1828f13092e15542cd84cd1e050b4e68f820b01020b8c02c82b705a60a547bc8867203e413c37c900a892b18cc0af8f0e86cf011c7c081bb01ee39cc1b380cf019a040c78686331e1e1254810905f007212dc77d8f0309a719d42e38eb0892b03dc04082e300b2202a1b3c047037603dc24a8f25056e02c405a81a30a620d9c7438efa892b03dc7868f2d056e02c40d183670c62408482f8f11007212b425b8efb1e0610b41c5c5671f0d09de13b8001094601bc0b8806b02da0e2c02080fd037603dc04082e300b23c3c24a82b7103e02d40d1862f1e22134c80c8801200e3fdc0a88f3d03091256105808105c6016414a8f7910ce20bc80f9007209e054437c85cd1e261ee4788427782e20e2c0b8806f094609dc15b804101fa02d417184950376082c08a9045077201ac07b808100b2399c1b8816d1e1e18bc78884d320323cdc80387d902a2191c2d3875289a7077c68f80fd00ba02142a180e5060a3c4c2a5907f1e191256251806f02e2068c40f82b704ee0e2e0ad8df484ef016407b808103760b8c1058295203e413c2a1882f200e04540a887d90926108c781880709a63e1a0b8c38b02e23a5470e8eb91b7e01fc0b48e47037603ac13b8d69006a057424a8dee84ef36fc74a82e91c3a391c0d280eb1ace09dc7374d67857a4052437c03501d2404a0b8c38b00d601bc171817101ee21bc70d8da904160aec14a882f204a0a0c721486f9ace3acc6dc8035034a06ec07b806720421f8c407815d1bd604544378f4103053ace171820b1d6600d47064eb39f0209e46d84e178ab6430224cc20b00b240843f18ffb1fe621843e88871203a150c211849920e5359e70b82831acd3a4628d809a9c2f385c141815d1aa1385e10582e300b20a0c08a807f01ee352c15d81a510620a52706c0f7034a0aec809417180de0b8c1c58e171c3636a4706820b057603b414a882f204a05c4721cd551c6700d48104e17894605a4721406f9c2e01bc748438b80d60a0c1c58e951c3a3ae46b481691c8e38cc7598eea9da3156c7c34eb381e206ec03f82e904160f4c75990210fc63fcc8168833203a0a6419f877d06ea01fc24ac11509293ace08182e90416016401980391dca14c405a82b7052a219c417901f0cf240948278f6320be123c773449585d2082c02c90210fc63fcc43087d1092a4072719c0f1037638cc0ae8dee9c67045403f8e33006e09e47374e3385d2082c02c90210fc63fcc43087d1203a150c2a384230cf242f26edc55b0b29125e39f87390f490e2e1418ddb1d22386c6b382e300fe03cc0ae8deb038604540b48e4307160164102905d006e3b1c3f187e50faa150c7fd8ff30846054484e84970cf242ec7684e2d86720eea169c2d30f49376e71981032136082c170828300d60f4c85c80f71d663554023815d1bb621bc0de836d1e4a0adc05a85311c5a00e481087e3205a0ef414c4eb39c6642e484d8eb302ba011c0dd81031f023c9415b80b1016a068c29890b31f0203dc855803906ce4082855c2791d013c9607b8103041601641708081052a219c7bc882f203e19e438f9025209e408482f8543007212b424785970a6212a47924e8780724082206c40d0f4938ce1418e33216e3552719ce3301fe42ac07380cd019e426c02c82e1010201ac75981bb1f0205bc8628e8710171f8c3f58861210220ec1fe880a9d0f417c26082791d0d43167c082791d09430e84087e2a18310b47c350bf805e11fa855c4a31c1938ce85c90ab1c6205bc3198e32a15742e484d8eb3008e05740b78f2d056e02c40d182791f0203dc6f18e851d0e0d9c260905e9e5b06ec07b820b00b20b84040829510ce42ac417901f0cf24094827905f0a86123c25684a91e5942e625181691c1942de7c082791c2542d619f83bca16709e46f150ab85c2020414a8f79105e407c812904f0ae6417a84dc06f1c2d134e07b82e101020a5480f904f1e1a151c2698f029d67128c75980fd020636340b786331b1d3aa62a4854b1d513ace035806f0946057402380f70376082c02c82e101020a0c6538d51022a05bc6c786331b1a3acc401901920aa401c14a8151056e173405a8d9120ff14cc3d887a49d6705746a88115194e011c83f82b7016a14cc3d287af0f623aca83fc20b05c2219c14a8f79105e1be48038d9302a2173483f4e3d8a8615242a3854b1b22361c6c981df00c638f282bc61f0c3a054482b8184906306ec418901f1fee413c0c285430bf218746c8909383be18aa41bc8370dfd41fe3dc8d90a0b70dac1bb8e671aa13fe682d83fa9d6736442ab8d92894701bc105808100d60f4c75980f3094641fc7fc508da04200d46e3508184163fcc816824d05320dac1da83faa0ff128c75980f300de082c17081691b8e3dfe15d80351efd41ce33c90bb1bad128e2518eb31c963e0413c8e38a08b060c822829889473acc251806aa0e33dec123506f80d23fac4195069885a1292251c1d101e63ff40da82b709460ff4832c0ff04013e9e07984c11f4d416e18287baa09b109424e504b8dfe364a821c0e307f5402e3d78f129ff3) (ReplayFast.packedGroup 6 0x2ee1b780c710120932006c00d017603a403580bd04fe371a05ec00d017603c403580bd04fa103c0e881b520c902f600680bb01e236e405e806b04fa082c7fe82b7052a20bc814883302b205a48548ef284fb09fc72542718ab6129205dc06b017609f20bec55d09c2166a05dc00d1b7201ac6be80bb0502352c0758fdf1ab502ee1408d73008e05746a881691ab603e46c6811505ee10241388d61041602ec05e80e720b6399c1b6817d208a0ed41fd80e103be364416990072052054480e85cd0ba619e46c78d87099612a20bec1a31c1a02cc15b8531052a3604417803f103a05f2169c0bf017a039c417886b052a0adc199871f0e6e412a167c2811ae50a6620a87a4838b1c2c3dd417d834602c415b835f044d00360068d691d7905267f5824c81870d141b4400d9b7201ac1b8800d018605246d4803505d2082c81087e3205a15ba0a4c0c31c46040417b82e9081209c4709905d02921f8c0dc908082930bdc174808100b2406c82e82b70fc60ccc43090810852077c71a40c38292071c0dd82e90416020402c80c3038a36ac72e803520421f8c7f9902d203a0a6433c817d0fa21ee42118e5f0cf60d9c72a41c5818609fc0a481b905ee0ba420781c4818709fc0a481c3038e06e417b82e9010a0ddc061840f21021f8c810905f006600e4251805f059e201c24a82d2859f3a246a082ce894739cc66582ce892b040404282f7096e130424a8d5504ea3a242b38e8285a73a1469e82ce8187040404281c70376030c0dc82f705d2377c72e805f1aaa0b4c40385671cbe396c72a867b096e1f4c80e4377837606e417b82e920ba1f8c840840f1c950dd60d281f082930dd41bb814889331524430414982920f4c1848dc71c961004251437786ea052417b82e9081e07440e2d0810fc642320a4c20b05d2052414c83b505ee10241bb87d704e2082c1748149052a1264040805910621f8c430908103be07146f188011d1112661748081006e0af46cf8dab022a1262418d05d204200d46d847d786ee102417b82e903a242041fd82710fc60dac82e8e671bc50dd61ba82e900b202043eb87e310c2082c8168295056e0a641da87e910323fcc419836b04fe392c17b80850202150c6aa80470162068c0f883fd06660fec0ef87c71061355602f81db01c920c60238fd7016a068c37287a519963504400c11520ad1f5e82e827f04ea39ca1bac2f705d2103c0e890c320ba09fc73981b520810036006837500d515be14a82bd1c2609c4711437584fe388a006c3711b7201ac006810102160dd46e88e53034a0ba46b38e7d04e23bca249c035097a146c247c069076f412404d43759c360ba410583b702920a620e2cdb1034a38e2006c3711b7201ac0e2800d02b2386a006c06b1b720dc40e282e90416020402c800d02920a641db8dd1006a40843f187e510c21fc42a181591ca6069404d85130ade3c843a0859882930ba40408059105e407c8129029209e408482f901d0a8600e401a84ad091e19e46e990691bad00360358db906e207140068ef3001a05241ba880087731b7c36b437585d2082c82e87e31fe640b4419901d05321df41dc8374801b0ba4105808100b20edc0068299034620bc80f9041204a40a4827905d2042417c80e8543007212b424786791d0241a474141c585d2082c0e28dfd076e003414c81a3105e409482e90211bc600d43eb41c585d207147f7836f1de60454249880184e239f2249c2e91fde0dbc105808100b200dc82e87e31ff63fcc43087d102a240742a18423092619e485d8f1e8faf41046cf43719b7201ac6aa837104f9169e38a87ba8853155c2a48e370e6e38c21b8c371019a041c080810b021e352c6ad8d8d034a38740dd82f705d2082c0408059022a41141da842907f60dac4168f831d522002214c4091ae50dc61408e1d1ae60ba41b88d4b02d2356c0d28d6704e235821b8c409022a070c17b82e90416020402c8e331ab60dc482283b510620a5415b833320b60fec0ef8d910fae155c2a48d930e6e36321b8c085022a070c174820b010201640d18e0d20820adc6b08295008e20bc80f80b3200e413c41681511c7a0dc41b68d8d0a62360401f87d90b4e10a43a94e339c66068c0e8820086ef076c17b840906ee0fea723c6db1c871c0c36a4ddf8376070c6ef4e3383a2103c17b82e90416070c08a9045076a0fec1b58e669aab01ac6be827d9aaa09f47114d7d80d636e4174820b050235f20e2c1c5038637f26becd7d076e0a644179007018e38766a8815d1ae5386e0e281bb1ca538360d18e07808e02c239ec7430e7a1e92701c0e91c6537fe07185949b7f1b943d2414f83be0fea006c00d0fc640840008003029d00361db82eb101e40b46df800d05310b3e20782f70202012416780b5066637be3728deb8f8e1e926dfc3b7038a060a6dcce9d1ad309fc035486f869a0f3a405c6e705b5201e17b81df212d1fde0ef82d28df3195436b4647884a126a0b8c70501c901ae0b8806b1dad135e08b815687bf076c02f83de80d705c40358ebc89a73fd424044a3806a069403343678ace42ea169c3051ee909de2b384a8813f193c36b406f8db61b5a035c1711c4601bc10582e300d60aec14a90550fee03b4040805902e2128c0dd81a51c1a200c437809f007a150c289856f1df635cc786810909ae1652035c1711c46))) (q (q (ReplayFast.packedGroup 6 0x1e043e683ad0f3a17cc1d680d701a6223c31580870916221c453896290f705ec713448ba18e0eb4447887b0d5e1f3406b80d30c56238406b80d30c56186c49a87bb0de2122c4c989718afe1c8a245c9490116021401480170e3e1a7c39584810a76122a4a4c0d70192239e398859a91c302146e680891d860aec15e8edd04ea39e2456c0d5004e1a6c131487b81ae034c315808710f622b4453c17b0c36389a447c7cd075a022c04390e30f021e742ec86150c32123447088a7111e23962bd863491c31f343ce848d01ae032404580850052005c04486af0b2a11f475c8887129224b404b85771b763754146844d12e112360458085091a137c26c8538891b035c064808b010a00a400b848d090214e429f88b78e72166a246c0d70192022c04286e90d3e4332245c48b0d562562245c0d70192021403d8029002e02240438f870b2a11f424586ab1281122e22585771c5e38047668f271baa070c08a805705120a2c245848d012a02443ed488f8d5622da43fc87f11ce438c4708eb911c921fe0428087111e21fa878c59508fa15dc2258efca1df01e40bb4e438db6390a876c4530cc943ae34b826293230a342778ebc90fb1b8c3d2408f810a021c487808f10fa2642874c4ef1e7921f67c7813d10f926466cc899092e325c404f89669323264486288869b330214043890e93230214043887f90fe243e0fd81b6913f07840db408fa1d2023c47090e311ce223e0bd904711c9023e874808f1e960f6e2f18960811f0cfc871808f077a05ec7a585e312f5023e8718779011e05ec1ed408fa1c61de404783db8f2625ea047c3d321c6431c1d6889f21d2023c06b80d501a6022c0428089004e021c823862b0f921efc3ae87870dae098c36f8d99012e252a047c08f067e1de40d183db21c6243c4c8888f208e2612487c33f01ae034c1468641216e0efc35c83d302f61bc448790958c561f021edc08b010e25c41468641077e1d4c0bd859f0c2e258a047c7790116021403d8089010e1e3c2f1808f130a027c4bf408f867e0a3485b8e191bd236dc75e83dd07b6023c0d290950a8a153c31c50e98bd23d2c2f4878f0eee239244fc89f0ef21e3c2f188aaa1af1dbc23587a50f9e166a46dc8db1b4f1de43c84da3866e0d7a276c223205d13ae27584ed0fb536666cc8da306de369a447d0d7111d439e2f48db8a1cb13bc35b50e38116021c86f50e189de1af286fc5a90c2d43762d28f50a1b71f243df50d98dce0b62867c33f219d435e0bd89909c87022c0448e42a1ab190433350d3846e0b6a868c7710f49433e0bd83bca19b166c29e490f87aa1f2448750cb806a01a48248868a1930f5420150c7804a034c0ab50c58bd23d2a861c5e9217b168c2dd50b98e061d1285bc28d077542ce3cf90ab8432086c3b450a98f3e0d4c3b4821b079d426e04082e11005425e02c82050fa1425608a8f74a11b0814113508183ae0f140cd507f821641e60e880e4a0e7042c834c1d301c941962b484a8a0b70834156505783a20bdc20783faa097113c33550458b46180a80fc6410cd140767d280e5010e0f3a4a6d01d1246113c4a6501d88a6112c49c501b861a100280ac4950935216e36c86df0a11004e42d8012a0270ae4149500b8d6a13ca802c1c3022a060a7f7c2f707f53f7e2d18f5a9f4b022417e80e49f031b7c3694f7f82463f4a7bcc7d50fc93dd602b90049ec701440184f2d840e0af41494f258cae3c863c587689e3f0c943768f13814e0b62788c2e1040e0ae414a4ef38e420c52775c1d5023e055a72ec5611cb93b9e0eb83c505fa0fea772c785072a1e7276bc0970a453ae62d085db0b753ace31f87529d5318fc3334e95863e1082744c23706d13a1e3c88b809d0b1f343d24e838232066a740c5a91f9939f62d485c89cdf1b6c3d24e5f8206166272ec435094939563e587a49ca701f4040848584460b1223dc47b003a1212725c30d1c7b15fc3944e39820602d271bc7650ced38d61d9879c9c671d3c3324e31868e0f3a711c5e90f1d387623986769c370a8c1e74e138bbe16ea706c64f0da137f627f86109bc711042e44ddf8326184a6ebc07f010621aa6e9c7cf065a10826e8c7cf0f4936e62dd89ab8e921e3a4c0c6530ca200c24a8c9510f8a26ac4c08db18eee1e4a6d5c5e90b7536a62d486109b3f0c6483c4d938f7636463aa87a49b1f1c340724d8d8ed61e926c3c6f10d7525ae15186d292a325443d2876f0ed625ac4d589811b0317a46bec7770f1d34f63b787a4934f0a8c1e449a3864e1d124a8c9511a7a269a4ccc20d055d25466b489510dbe1ba44d18d67133135a6041807d1aa1359e0418081199535863b9878e9ab70c7c20d4d518af6147a6a5c7b70795350603f807d035307b40d44d3d8106020437186db1332268c665c6410d7921ae2d1860680130164428884d1fd24064004909c9067020c2a888609063021407f80e490133e940728085036d200621684c71f0d1f5e0e9810d212915be32a86d089c300e425984a3893a1256843806888730104059443783aa047c0cd44298dda14fa20ac60b0fcd102609183470335019e1ff81bf00cd0f8607982e904163dfa04fc6dd013d0dde0cd819f024a18421b8c7e300d10db601b806885a719741f0427d8bf218aa063c2f7066502f63c487ba80d710e421b8768801b01ac006827f1d79) (ReplayFast.packedGroup 6 0x17da48ccebb05763b5240ac815013522460b4911d098205bc6cb84ad0afe15dc3398063097a3ca44aa8e591a7243c4011801512e612044d981370f4a1f1c3e4889103da24624b9c06300c2448c33784730f8e1ea43d689730d16261a4aac023002a2554351847ea24b1d443a585d6a2471db43d286e90dc625524d9c6e51365448627f86d0a23b43c488e911f8bd617844c5511d8ce60174031816f1b15446e37680af0a8119ce2bf90f1096a19cc4d9c7951365431e10290c68ce71f1c25784b7096a01743398d8502de35ba87dc0dd004643ea88cc42b09e144562d185b88ce7008c00a84ad0ce61a8c2404673895a19cc69e5111844619aa339c023002a1b94339847ea1f71b9436d850aa1e343c4885879b222a17cc256806300ba008c00a91111ae243ec8865111895a01740118015096e12bc8885117a21a35c248cc57f1231445688586af0be624a475c892e9ef33de403444a38022000c2515113866e2382879c03900d2269622e881b0fc90c9e1938420930f26948798986a22343ec6b7510f8d56261a886c4b7097a3be2798c6eb0f49365e031805d1b2e12dc798424ba0ba1f8c1258860a2170ecc7d144e1884a1382878c3b321e144268318312a20f206c22d50f1a1e23e8a45bc0dd019622da882c0cb01ba440e24b859aa203005401086e90dda091a87fc3e5083d43f6030805f07e20d341c650f98dd6090c71bce3706d143de030805f068a0e22878c7c50f0217d42f983b321e2037406c862b0196008c00a90f70d56166c87c90fb8d4a120287cc05d1aea018c78280dd01b63bf425989290d361a9449e894d0cf6167438e8f18a1ef037406580611d3e1aac2cd50f58ef63aca879c5a11f7543c63dd8f1721d7037406588e6a1b7018402f83e90705435e3f4884f096e126c002806880130b8c00450c785c63cda3e9c7d321393f3e3b1876704393db615a8f01869a0f2a76ec4250962126a4fec5e313f93b3e1028ecb85e24272747c5450a2a13c422d884510b112967be84a49cf315a42524e738caa1b620e2c7c7038938ce295842f0a1138be3c487bc9c230b9c07690189c03182c7e94dd581fe06c40584dbb887a1da26dbc0cb019210bc02780309b4b18347b24993809a19da364c5650d9210f4285499182f6180a4c2c09703591c26384897b8f0e1eea4b1c785073b0e743ce4961889e252e320866492931e241f490da926b113433249318cce23ee3a3879091e707447d248db836e011c05a48ad89fe14fa450c63f0cc9221e719835e90ff1bcc43cc6450d6d11c637680af05b1118e231847100611be602580b88d1f022c04486f88cdb0c24392453b9e0235ec2598f0a89d7358c74c84b31d35122e10f866685130a24047428b810a0224375824305b50a260428089063e08dc16a40958f9a17cc3ce408f811e025446d89028287186431c4095811e0eb435588a111f6035c06486af11e6166c2bf80850112372475f82bb057a3b6413a8e7481230eb43e68f6c811f21fc19f808f075a022c044848b117614ec87189970cda256c048899113610246047848b075a21fc19f853b0cda256c8718997117621e4045808500f6005c0448027010e027c4d0868f1132050c46c8247044638446d78e731cd205fc0c0809501220a2414584ea8d1f256c0428087012e05ec6d2466d81ae032404580850cda26c436f853f21ae14f2336c8bb051a438c4cb876f216e0efc1e987c902f622643d2841b02861ba418488d9134217ee11182c08a77023c24588bb10fe0cfc1d689790bf6221c34788ad13620a3485b83d30f9223844d687870f7a1bc435c864113421ba44da80d7019214ec348859a8a77022c04280890a7619b4236857f128923863be86450ea522b604580890dbe1b5c31e86550ea61df44d6468f811e122c2fd808b010a1b9429e86e50b161a3a455c3d3114f1e1c7e7489f8ee622261e987bc910f022c043859f0b46185c4cb468f917603540458089004e1cc436a89b1051a43ac4a2897901ae00a400b80890d2e1a8c4d684a5134212042278ecf1d9619ec74745fb811e122c1d680d7019217ec34786ad0b3121ee15f8db68d1f0eb4047848b117617ec34786ad13691a3e4ad8979011600a400b80890af619b44d8809f1342120c2298efc8cdb0a3475f45fb92b625e406b80c90052005c8788944891717ec245866d010a021c44f86368cdb1f341d685d91ed9122e2fd848b075a19b4871868f111119b62458889091619b2347c0d701a6021c4bd862b10f519b61d687cd010a00a400b8781115625843ce86af126212344a58097089611f46e145fb8116021c30c861509160eb43c085fb0cda25ec3e688ad0f3a022c0438089001a17f42f980851b4a18640148017115622244c286af012e027c4a584810dbe1eec4a4853a8cdb25ec4558089010e0a34444817b1c3117ee1d687cd09161e0430c876b10fe022c04487a50cda221c347809f0f761c3c2fd488f8af21c8a2fdc33f12f6260c4bf85fb0efa3aca443c72b0f751a3e3e6876b0f4a0eb406b80c9011602143ce86af0d4a1bbc2cd848d0b8e14e2336c76b0f4a22b406b80d501160224043800d0d661e043dd879d0e561c74336868f091a1bba360c08b010e1852245cd99091519b63b5808b010a009401385ef0f4a25242e185c702861cac29c83570ed21b0433686ee8917)) (q (ReplayFast.packedGroup 6 0xefc54b50b381164204859916ca2e31af43208af0a2df2a647a08a8aa2db22bc3e187870f121dcc8b38031053e45a43c7916b95362be456f8a8f22c62bd28b4c5e90bb62b7a8b3ce2311a9459667086311a8942ce8408aa30de20a1c04584e90f4e42cc01886bb11952a8e3d287550f7d2a462f385e9157d29f65558a9115462aa453e9163867e1684470516183da18ea8aec1dd02ad435e07a90d6891b438c2464e8f884e3a3a708c07d1c21456622688a09de703ec77940bb85de02ea770c54b1dc144de37091368a7700ec29d400980b20022846c03721193a460778e90a0ff0bdc83f449381de124a753c0f71d4d38a601a8e28a28315148a04fbf83b2443a193c7cf064d02561d880949f5f074c7df486981d221a2706c7c922b126761a383c8916b1b74706412583b20492384c7c70e1110560ec841490571b2c41548af8f8a3eba3fec2fb0ff9226e4528d690169121624286db115e1b744ce889b0dc222d4111915ca2bf0124123515d80fa020416288b49ca71434285802f0876377c1594d698036007415780e30a1526be3d087bb0f821d7c1e28612894719ec251499b8e9a181a4abc1930c29254e0c988f98c261d9c1e748b380fe020481e48a5819e0344157802f0a151216457889b00fa020445289af11661b8c242899a914b226c45788f91149253e2b5891385fe039247cc08301021a5c4a888bf8c8a1af2452c8a511f2144c377808301021af432288be9213159c40048f98dd61b9c6b3899c916726bc37388b291a3088c49848af915e226a466c7610791231e0c99148915f35a4452c7a1010601f404088af0dba1bac37186e912a6255c45286bb10fe1af437889510e9e1e1c3de82c307a60c3448490b7118d22be46687a100fa02044a786ed0dca1b7c457899d13360b0c186891300fe020c04086bb10fe1af437889510e9e1e1c3de83bf07ca23e2466ce5311a21b8437688cc91a3229436f88d091eb0d341c248d19ace22ca466cd6712a5231e1f288f49137226c46348bf8d26254244dc08300fa147c8ae88d1113615ec45f489b9136457446887210106020436f86bb1199231e45f86e90dbe231a44dc89b11a2457636d86e3118f23346b388c69137226c466915d12a2359c34988c6a2bb226c466808310fd226e03e80810dc20b0c44d515b87ca1ef28acc3e91c5d216e42d86d2a2af1d9c1c45155868e0f2a8a9c103016d454615c824e8fa7159417f86cd0e39128e25187d2a29f01340a3514d88a6407a611cea90cce19046114e01989a114c6124de7806a379a092c1251c01452e10282ef049910e607e8438a29316a4309514783b23a0a8a2c6590061450e3e78744a283109c28a84f09cf31a1473c48238426208a6f3c0e91bcd44fe85587690d9e0ad205ec0bd07f544f636f865b09fa1b4289dc5db0bc62eb289bc2a305ad44ce0fd87c9083944be02580b0a25b17a42f1895ca2530cdc3a94ecb8cf63b2a40ec7f3103a08aa887c60d033944163b790eb8ed617da84dc73f0b3541563e387ba9eeb0a4c82a909a9b6b01f40418db49da716cc3b44df18396174c0a84d978d4a17da4b9c5d90f29251e186840690ef07246cb46738f8a1e92125c1e30621082e35182468013020410587d4800f21dc0b780dd019612b4003859b0012017464f8496800f0024003806300ba092c6b88d6f095e35d2029c4ad128d0026029887702de002425680631a3a4412029c053097a002443b806302de3c1229dc2bf0139014e004800710ee018c0b78ef8801312dc25986730aa6001c43b84ad01ba032c031806100ba014c6f881cb0ba6092c4b98e990b3643ac3a0853b1da619ec07980091ee937c602f816f1be138162e3847c800f092c0034891840a0932125c16f10ed054e1468f40800f001c25691292209001e43b85c700ba21dc33984ad00c2017c0298e050aa6443c6ba8df71d3e072c2e9889102d639d4726803701e240843f188251ff6054c4388007001e092c24f510f8ce6381402e8877096e05ac3188d569c0b21dc33980631e0a05ac3188e4890ef19cc89b910f225a21dc702816922653816702805d096a05a489e4e0580c601746c4862d1b1521de896806300be21dc89784c11c0a17341d985eb131544be0318f2f02d218c472c487780c2017c25c84b71d6a382443b8eeca21f44ec25680dd0196018c2cd910f225e34e424b512f895a443c06e80cb0b3612cc897849690ef154c02981cb0ba621dc7bac0f305c621847ba87e300024082887c5e1221d44ee339806300ba44ec6b891411aed44ee339913f02d244ec8a0c5cb221d44ee031805d227544fe256805d19564412887c4ad01ba032c2cd871f0bd6443c4c5513d8c5e357289dc62f1ab144de13f912d095a037406587410b3544b6031912d226e12e489cc4b71e2944de783913589823c12899c05d1abe18c46ca513184460d8a897d1291a6944b6031805d1ae235dc25a8d74a2571b9c3d25129804600543b7876d0901251e4a68947089a259287ec78921fa3e3c47f51278bb235f2891ce4d096e392288fc76d088544763a5835ea0ef22540f6891c9e4701fc7914d9785de41da6b2c6970b3519ce33990f1223e18d24d9c0351fb5261e2f5879492e73c144aac4b31df9224601180151ac90026004800b093d19ce25690f100c6017433988911ae213048868f070b8e) (q (ReplayFast.packedGroup 6 0x1bcc5bd4413811613ec27b80af082623040db86130b62237c16e820d009a465a46fc8df021607cc83d48c1882613dc27d8191031a2302486c4d702ed230605788c1121a0b72460c08b1181243646f832120f5237e01080db056923061068239232d1e4e3e491848d7f1dac7424413815e13dc27d808b03260a7c0db8613023a07840ac859f0ebe1d8c3b38f5507960f4c20986bf00c2018c0b483890f5e1a2c3c988c112de237c88989688f271e4c48882dd0612101475c890c8f273ae446146bf806241fc89f4195832a275c30987590ebe1d8c2d887931bd613dc27d8287011613a435f91a7233e1f148d288cf232e083433b846d1f0e1a4c2fb82870fa61f0c1e98b651c5a2da45b68f3316a5467e8cf91a796d630c48d387c51b6231428d3c6130ebe0a1c3df83d31c591afe10984f709f60a1c04584e9159e2b4448588cf232e083433b846d1f0e361c3458acd0de61afa6c3c28709d2361a8d2cccb234a36c462351a5999630b25b2ce2d16c91afe35f8acca303124433e49d7832a46044eb51a3841a19da8c0c7930c2616c43b1875f0b3e0a1c27491a3233e1f148c08ccb0d761bc43e183d31c5a36ac5bf51a3a33e1f1427486130ec616c414391812343332c5788d8115ad467e27486130ebe0a1c6c387baa33b113c7ce49d7832a1e4c4eb86128d331a2c34c8f86a32f0ad48b3c0db0061275e8b3875f0eb2275c3e28b4d9d72439c63449d79f120a1c3df83d3169a3ed44eb4b4d9c5a2d324ebce2d13ad464e33b84410b71459e3ac8adb0bb61e943e28d7d15f129f634987d28f27184c2d887670ec61d642cf83cb0f4a29f414f82870f252a262f385db17e111be23785408f270fc43e287c907a613ec04584e922ce460c6658a890f26233c01888df225a3d2a3c9cccb0d7a30b43a38792951325d45448c46a30727dc7da8ba8a2cf0fc43e287c909d2459c8bf9181919e051a8bfcccb1b5645ce6d18b40a2cf0f4c6d5916597923ed45094a7d8c261d643d2876707960a7c2d8876309f60a1c53e4a89919e00c253ec7c507e2022c27491651996459c01888cf12162bc453e8a88a2cf235446088c30eee459a8b2cacf16cf2be45458a7da2d23d2a467c477111b091433b47cb84fe0b721c6c74f06bd0bee23b8540832b065427b808b05f6223429287cb22fe45cc467838c922f078431d48cf919e166c34887d30f861d74465c23b0ced1afe32286be877f17a47e2438d8f96022c27b917f22e622342748179050e2d9c10984370ada05e4143838d077e05e41438ccb0f8a40f45bf88858bd246542dd43bf82f229f41df89170bd2458481e87c916990efe0bc8a7d0f9a46348c1438da2da2a641df8335067e2a2c3c4838c8f97223427b84fb01161f2c44288cb0196166c467c743232522f600388bc910b0a7c0cc88850062043c12282dc91971f2c1e2888d0a4a13dc04584e90b16163434888850fa6232c4678911843e0d8a467c6770eba1f0a465c8c9119621fc46747cb853e066444684f709f60a1c04584e90f96465c8c047cb853e066444684f709f6022c3e589110b36032c8b2519b8bce46662f48c069223223427b808b0b1a2214445c01522f51f2e2b684f7050e022c27487cf0b16163c3e5888522ee222c8b08910a30322148b2d165006145be227901e96cf242c8b78ccb207a2d9a446c88d230245ea8cac74d0d79464e11d82dc922f40f45c1488d8a8213dc27d82870116066414f888d2332466c8ca488d922e1dcc14f81990a8205e427d808b111a11b423b80312326001c440918d1209464e3e691770f9a001c3c78942911b150427b84fb0116464c14f81990a8205e427d8287011613a423780310f9224448c6888b9116332c446519b88ee00c40038928a333022c274846d08de00c48cbc96f1996259248bc54109ee13ec48b919508ee45ea8cac08b2327120400a805113aa22128c8c1ed231f15fc31d518d83da069a48bc79f078e183c3b4829f0a8213ec236869d0cbd24464888ccb122d462e2f08c30a2eb17ac31d42fba2ea13dc6c882faa313179c2ed8b8aa30f179c2ed8ab285f745fc04591730f7d084e10982fb056946163e087bf0f0e1f4a8c1d03d1699460600d8019056a037c0cd517f819e033415a802b033545f63c087bea2f704640a3517983da2f2a8bbc5e70bd2176c5fa4f338de63cca8bac3c515454596087913f84720b724eac32105b9065627b84fb0a5602b40538194910b0a6c0cb80e4832b022c8b982cd011a183c0ca888522ca1db433b87650eba275489f516582f20a1c27491650f9245d466589f303522e928b2c08b22e62a8a671d1650c5a18cc671517593ee06a45d4517385fa42040eb801f01c945be81e8b6a92172b2c6658ace910b05e4143808b09d2066414f803112de221466589650eda19dc3d2864d12d225743bd916f0352242a8b7c7cd12ea44b43c74195859a183c0ca876d0cee1d943ae916f227e0bf44ea516f8cee19343ae83c50d461f4c3e149d585fe1f0a0cac08d13aa06528b5c5bb21671d441af4a7da07a275a4eac179050e13a453e81ab207a275c66589d494fb05e4143808b09d20a6c0cb80e514fa06ac665888a94fb06ac44641958c1e0a1c27490b30056007c0cc81951f4a0ad417f87c10f9222bc3e187870f1245a453e916b22de1af47a58641151145b635e874f0c82) (ReplayFast.packedGroup 6 0x114c2dc51b38ece0f2a445c1930c2623e42d8843b053e142c0998f7c817b02f44a9888aa36310f44654b6984760b5a465c42f1195233646687be91172da444551af866e16943a951ad8de23f9a543cf4b150d222e05e888b079e1d6c6f5488b911606740168e850a2146a61e481d703393c4e35685f6911713dc05e808b16d21f1c20983f30f4a1d64309888b1b3e3c4c07251a18e621eea8c9c5250ab217242d585a90a21461634586b0a14715642cd4fcd8f061a2a7c9c1ed177139563cc87a49c2714442ac85409bc71dbc6f54c3b8116172421790a296e71dbc7c44b718bb2378a4e5c5e31e9524162f58f4a91831f148be4885800e250a35dc007120906562f88fcc817b06544608885017a2dcc61d89cb04263e4c14384e91caa46b461f8c531c262dc435d4c3b89d230ea8b8c02b005a0ad4071851094fb037c0708a7ca2db0ce487a4b73a1ce272c72a82131f260a1c274916d16e6384c5b891710d771aec3798f3d18cd45c62d18e55015e08ec35382dd18260bd42f382b50436464a709ce130d761af466586f30c7a2a5c6414b7398fa2dcc5b886bb0de631e28b6ce5516f713a463d8f3d18d12dae3aa8f8895af45c457c40bd832a221405e48df80563f4a442c8c1032a0a1c27488df110a46b456b88851f260a1c2748b7b16d62b84709887f0d7a18f43a3874f0c822d046418787152e1f0c12483d306e5384e6658c88910b221470987910ef22dac5708b2a9d0f11b488d4e13a1ce22126d5c58d01c9361e2b6872895af0a7c56b890b8046242a442c88516f62dac570918296fb178c6164b778bb631825b9cccb18e52b5e56b911b0ab2144421e88ca96d70a6c057808b0aca1f4c2888787004610ec21e842f22362d341e383c50ed21e7c8c24b4d836e0434572c1f301c927de220894a93af07e40db490b81ba1442442c90b0eda1e9414384e916f61f1c4eb91a10eda1e943e389f721862212570c3f116992b5e045846708ee049c01849f795f61aec3798ad6910b221457449d7959e2be42f486931f8a2bca4e2c10d036d242e14384e9121613a414389d7199627142d18b7b1b562bc24ebc4e9050e27142d18b7b1b562be24e2cae519962b824d1c7c90f7523060ca89d7138a02f44d189f71396084c7c9828709d239544608b6b16e22dcc35d86bd0de61d1c3c88a1096e728547e88a0e96d72dac4cd86bb0d7a05ec379863d0e8e2a5c7434b6b952a2e145b685a31c262dca460cccb16d6266c35d86bd0de618f454b88c102f628125b5cc45141246bc5be4ae38b42315a4fbc9cb04263e4c14384e91caa27dc5718b6b235a30fa5b5c3390d7a18f43a691a895c746b45bc49f7999631c435d86bd0de618f454b8c6c934706544eb89c51346395457189f6969b1e243e149f7969a27da571ce55050e2a545b58b830b462b8c2dd4b718f0e19343454ae38bbe2dc24d1c19513ae268c4e24a998bb216ea54ac17b2079268e7c78b76817b272c3e390ad05fa0ad4017851101c2161c4d180bc9397159417f8a7c938b275c0ca828709d2271454a8ac913862b3c0bd899b93361af24e2c19513ae271472a86a304263e4c14384e915322b8c8b689cb0d761af46c386f30c7a2a5c4e3516d850e22148d78a9a95c70a1c2748ae70d761af46c386f30c7a2b8c54bc7870d15271614384e912162a64665916d152e2b840bd89c495332a6457289c9235f05ec4354e558f021f148be87bb05fa159453ec2b5005e14424ebc8df032a395453e89d6a35b23ec35e4c338d22304a59cc38703aa047c0ce4a7d94fa0a1c2748b3918661aec379869318723cf46174c3389d230f479e8c32a3571d442dd4b3989d20a1c53e8b390d7a18f43a6874f23530d842de91a5843e110433b517f821a166a59cca7d050e13a459c917f23432b4435d86f30d262b328bfc4e9050e221259cc6bd0c8a2b5e3498af494fb13a461d917f0f26468456b8b3914fa1d848b283ca96730fc48618b38a3431e4c63d8bc903da31a42ed8bb98c3618da53eca7d0f852a8e1f891828f270f943c949d79caa237c0ca829f05360a1c27489d70f922a8c5dc91a519961af43a685bb232b3ae42f48c6097732ee461dcc3b1e7a30c25dccbb922ff439c5094f6da23a1e425dccbb922fe168c7b685bb0bd2460e6d18b46a2ff2ce47b6c3f11eda45960bc918c967331ec8628b3897732f2456bd0c317712a8e274890b234227ce2748ad693af0a1c274918507a60f948b289d71546332c7da89f293af275c8b2918507e20a1c274919522fd275e4eb9165a30a0f941e99183230a0f941e991650aca14448d3c02d003a051a8b2c7bb0ee6388c8b2519f83da06b28cbc5a3227f18fc889c337091139560ca8b7b8ed61e043e287bb0aca144421d843d16f5237e72a88de9eab178c2f58bdc9e671e040e24e558aca161c1918e549d0b07143e38d909cab1f1c3a248df8646237a5bdc7811d09237e0ca88df1caa0b345bd8511085e008c2a0858f11e63cca742c76907821efa5bdc2cd0a22008c14d808b1d0a2dea799c3cb0eb6125a4ebc4e913ad3a162c7827b022139560ca851100460b74045829b014e2dee0728b6987ea104a4ebc28713ad2d960f6863695af2b9479e8ada95472ea46658ba493af332c4b7cae11e7a2b5a4b4c76b1ca9237e1e284138f8e2a8a0cac4130329230666586bb16fa))))) (q (q (q (ReplayFast.packedGroup 6 0x87250cc9e50bd629724fec5a9032a1b9454f89fd09d22c724fecb8f0bd63f143848bbe938f024c4638953137e28644fe8a5d0bb2271a4fec9fd14bb1e3c7a387750e121f7a50cc95309d2024c2d4861302f2286452e8fe70de22bcc2ec87c71ac21eea52ecb9b14ba28f250cca9f0125271e2d48af2937f024c4638a19137e1c244e349bfa3c226fc3e391c69433254c04985a90c2613a450c86e5153e2a9c58ecfe70de2364a579c9f70b912a7e2d491650c2528660bc918d153e286452ec09703552206003819511010fbe1a683ef0791281e3738de292a71b9c6f18092877f178c61840938d560efc04987c70e12471c4a940938d56024a290ca5d055d024e3518521077e024c3848af309d22cac3788a0695e71f1c8e3850d038a1dcc3c88c3f188e2cbc61a8641235d0f461a683d09517169461a4521877e2b4c3848fd115990efe35186ab01261c243e391c70a422a2c1df8af3191a2d1c8cb8c7a95e714843848e230eea1ddc63143bf8e12321c1df8c7e95172be457991e115152aa62d185a118b1148635187c70a421b946c68b1d0a421f1c8e384e916561bc45544b1d81262c7427491ad0a422cae3728d92963b13a44b74521812613a4286850f01c60714799802f0ec21dcc58e86e7055e0f3c0bc8b2b1c4621ac2904b2ba32a21ac3c78c72963b024c742850c8a43307c2908a6c9587114c2278bd6958331bc60e8c7522b22fea52ec653234528be8d8850e93b7113c2dc49d1937a46fc50549c3a37e29024ddc0510901233612f89da88270cd41e440bd833a00ac157409389d202f43d087a30dce1b8c37280930e12471c20988cd12a7312459591e118a1233638488cd12a647a462349538e12478a466cacd150647845694093817a1b9437186e70f461e8427487090826254c04988cd142626be7e88a0c919b439c6138c87138629e2049c0bd0dce1b944a987a10f46104c04988cd0dca1b8c27490e7141614844f7495392a6394c2b289ae919b1c2437384e921ce26f453a8953050e22fa452c6e521f61b9c3d0808b0f8223342b2870d114a0392209c78122fa3ccc3dd850b0d9210ec30983c30ed1024e0d180bd0f42471c37286e30dce13a404989bb082644c458e49bba38e28bc665828711f223340bc83e5231a26ea049c7a10e121b9437189d1012614845618ac0942f0f944664093876a024c8ef49d18e121b8c37387a113a2285c51249d18dce1c248ee4413812e472c0d5817911f235a40a340bd8d461f1c4e88413238e02f452e8d930de21c242748a06944f065c1fa86130ebe1efa503cfe710f231024e8c4131b261bc438484e9159e21e456644138d46104a4ddcda3144d104e3e3913b238e02f42099183139226ec5038f6113a1460e6c986f10f8e44ec27487091fce21e45024413817a104c27491f90f8e471c3559182a3f3364c37887c7238e25a4554cfe71551364e3e38d929553439c8b944138e12104c57986ab1fa22be2510c6ad1575104e3e3870909d2104c3c68a178f021eec3788fe723bd104e20987c7238e1c242748aa91442285a56bc6ad157d28868738af115ea2b5c0f68ea90572101a50bca251442478450b4fc187a63f028fbc32d083547d62f18ac6a3e713dc0c989530c261d8c3b38f99079619dc17e852b055e06dc4eb802111e547c63c583888c1f183c3b449d7814a275a8f7c08d0359450e1969142a11f0cbc84751ed84be42128f5c7810f75297652e8b2b1ec2310a8f4cfe70de21eec3c08b2f1ec229828f3c22306b9478e8f191e59fce1bc43dd87730f21478e6208b2723c31df43c84a2f9b4628ba8efcaeb15e219143c087bb0de21ada560cac515821e048d687ba81272b0c0498fd115d52b0e7e88ac2a3bb3f4451051bf844643527b0c2231f4114862298ccb0a420af48a64dbb887636ea796c1790c25024e66584531fce0bb4290914d012e024c1038f611e5944ee0c98b678f4a1d6430949db8f1623d2162c0970589270e22980970a41222e02480b2817b1aac4ed80bd111646fc3e38709119a104c1e989c315a627ec5b38bac9387270c89d8b6713ea1dd43c791d58bc627c289dcba70eea44ea8e9c33706b5270e5508fb5138544ee3c7913b17412d9e0f691dd080e0cd418491d306b92a8e19182d693b746fc3e388cd238e276c5518b66a3a30c2416b4aa3a1ce2a8a4edc0bd1116104c38491d523a227741df89daa3a302f48df888b0f8e23348ea83d30e12477c8e891e1141647644f751e188020c2416b821f0bd23d1a8e8d1d1139947568df80bd23a92aa655683bf1551475620984e923be439c8ea51df86462da28eec1ed079e0f240bc83d303521014046830905b1476e22991c2a3ab476c5e291d5173d476e0f6918d035a05e404683cd05b20f4c8eb51d588a614848ea901ea3b3190487651d7861210128eac21f011a0b6a8e9c21f05ad47467e889c6a37f1a8c8df51cf87a610028e6c5590aca1d128e5c5b10332184a8e4c4e919952c766d18b1c88270f9420951c58ec23e528dfc28709d21f1c8e389690e1247148df8ccb239231447e88c48a393332c8c1d0e7230546fe38491c5239246fc62151c9917e368c59e51c595ae47146658fd115e5471e1f887890f7d471657688bf15d5470e85985bca383114c2df51bf990e46f66c08c5ca3773ae463051b98aee14728dbc5a1236b) (ReplayFast.packedGroup 6 0x2a045628ad315f615ec8b4889a950304dc2908193035e1a8c43c8c6f150617a45468c3315012a0e54189cb158d30ce2bd889a945b0f948b34879835e14840c981370d4621e46378a2d186645dc2bd889b0bb6368c59b489b832618ec31a81e10c3206dc47c889b0c2945de6d18b22986732446148b4918d60cdc2ed85a111c216e4647844b186539ae2b1850a90f304dc3538f5510f136362258f9c951b3d2c5464b218ada2c7e30c8634950f1bc43dd4293840e1f6441782928a431a9c29049058c321efa290c1af120a04dc3d48521158a2afc5698e6b15d1148648281af026e14843d48b1f150e2a047358f4b14fd2a067a58a80963f241409b85210f523d2c54149058a4206bc4824a2b875a44ca482c90514562c7c5ff8c1f0bce112c2df4b1f826e2c067aa90bc945717a451590c31e9617a4587844b135616e2515c5e91e9628ac5848fc5163e1e1c3468b210afe3d0c31a8b010c3237aa482c137120a28b66d18b2e920b241451685eb1637369c5854a2d9e962c2c51685771f8a18d459486190f0e1a346f58b2d1e862c0a482cb1b120a2f32290c1af22ee04dc6c68c6f188205e42908619208a307c5ff85770bce18d2290d1c715c21e8417f85209b1b30fc6288c1509de31bc6c68c408a43148415791df803600bc23e5177826e3ff67aa8794933713bc4cd4f218eda19347904fc788ce19da7d6c5a311c10bee37480ab05f52a46374801d015611dc70949938bce2c623d4c7a9157e179c56947a9952217ac55846e38bd62e220d7d11f0dd206bc0c986e30f620f2c1e687670eca0d5404486170f5211dc4c946e38dd247cc4ab41afa23e1ba409b81af0882119c23684771eaa1b8c3e490cd22ee46c48ef8fad0ee61e243d583cb02f206cc7e385bf1ff93f1e7aa8fc70a7a15b42df835f066e2cb45818f4314594336042808b0192035c86651779eaa4006003892f1afa250a7fecac9208e2b1a7e3cf5509d23f1c435878f1f3631627e3c78f1f8d3d568bb8f5524013f1e61f904718693eb601585b320012d368d883c89217021c0138a18836304347e341af8d4e1b8c37481370bee06bc065890a835f1b8c37481370d5247ec014802d0ca219dc13c827b035e2d340bb8ffd03f206c48f28540969b3bac0ab80df1f5906be016802907e60fd40ab8177035e3ff429f854109ea2d328fdd11f0dd2384c8fd808501561d843d591fd0791480e26f8176a3f71ba470991fb010a02ac80091dea40330d42f08be8836314fc29b81b10b36038c7d6490b81ba242c2cd8536a3ff194c1198676a3fb148406d82a523bd47ee3b187670b6619dc0c78f98a3f315ec2bf8aaea3db178c5594c7f8f020f946f588af0ad618ac0698c7ea3d7158c2b287dea3d3191437986b8950b1de43bb8a84a3cb13d42cd51e387960f3404491b0a3c3021c04483cca3bf46c4018818f1431477630c8636a38b13bc43251b186a60d5401846a9869a0fc43c486a9079146be3a786b8a2cf0f341e580890ec2459a8d6d1c51bd5468e1f2841ca32f186c7ad4e139c2614fa8cac53f0206166a63fc1d918fd459e3e483e51f5a0f34854c2ff0f791ea60c9911f09f61ea43d890a922ce3eb28c1c43f006144763d087bca1f7038c315482b879220ac3b44deb8f920f943df46e38eda1b8c6f550018eda0d4c32987689e8f015c8004f338bc218da742c2750ced394e2bd87229bc71bcc3914d938f1647b26c6c179050e266a209c41306b935a62cf85c898ff037c0ef8fac8a1f1e141a683c91046143a63ac2231e6931be1a683f1079531761438c41869a0fc41e44c3b8bb218d260bc6f10e492e76186895296f70f4c7804ac18af6025c28f4a2f861a1c9a50bc30d0e4927ce18689d18af61ca24e3c2231d5126fe2bd9160935f0afc1b1488184ce23d23efc7c523d51e4e3c987c9142d1aa64119084832b06bc0ce40938d52065404989f28d53024c4e3819509d222043ef86a916f5220644086e70126271c51748818126271c0ca86a30fbe2202354c6950d522b0479e8c1718ba318c8ac8bf0910314343e38f33238e27423efc9c7137e024e35580930fbe16a4309819711011f7e04988c7032a271c3b787c7225616a43098179135e309c50987df179126be38489af0b52184c0bc8b9c8fbf1f7c53c4b9da31a06ac5ce8097147d2746643896f94f23d845a341958d560652287c39f11e906564b78195138e143c5748ac521d22b7a287c195138e143c28687c7238e07143b0896f005e024c3b784e90f4a1b9c3718a1902f227445cd86071e7a1d448f38a68983b3d8459d4b9b96763d845364b2b8f162c7632c876893a331cc79e8c6092df27440ca84e90f8e1a8c8f2896e953f208c1e44a5d88ea150250cc3cf079627f617e82ae93a306544e389bf8126143c217843b137d271e04989c38ede37ba4dfc5c90bb221e24a9c1ed080d22963b283c8832b024c2d48613032e0654440c76f1ba20f944524879a23a1e3a0cac6a30126231c4a985a90c260654440887913a22a7c4e148798126231c4a985a90c2606542748a71137e1b943848d9319061bc443c49bf978a282c0bc87df184122060bc89cd231a2ab23efc097035109661cd88cc832b254c04989bf138e27f404988c70b52184c0ca84e91102286452e8ccb1fa2176414385c9088211d480f8c3b043e1f7c1a982590cb2)) (q (ReplayFast.packedGroup 6 0x25ae370896aa4f744b42ed89748fbb08143ee914aa1af151c86b4ef385ce3bca8d1c7c92345495e36d9256a2fb02bc21448cf8dda233a70ec6e91c3914ee076853a915b1b7c45650158f8a45f279fc67b1e7e3b2a438c4bd007201a2000d0d7096e3e0c438800f000240524d7c9af080d0c961f2841f064a28b28bec7810f760c148be52798f0e1c6c3de52778de21c8a93ac04f08f949ce0869030a4e31ef417f8fad079a048c0ce526f861a10126c7c70b1b1d49b627b8610a4d7106c934c2f920e5499e1f683eb01c9499636987fd0d15498e042808b0a7d4986043808b0c2d153e2a785fd223105560aa8388a4bf03f405a4ec984ae08724c9cec913254976018818f23c50c6616d82dd06320ad2792c3451e49496e14682c0a4b311cc2a052578e021b4a75bc08701120f3a43dceb710f639a246fc8df0559492e045924a91f3077c1e54191832223e292ac2f50561494e17a82f90da5494617a82aca3fb03348fe4e91807a3a42927c1d71fa54936146903ca49710bc0185249a47e2892923c43b0a113b262f58ec8a48b13ec29b5123a246355a920c5b103224904921ce6b0c2d490630886130a1606447be4ee3831a184a764cb0b0bd22c6273fcee31cfe0ae4764523f95360a3457c523d8dae1c1c156412d825a00c291dc5e9148948e61a4834b006148ce1a79232a46f294c2f38a60a46b07740bb523386a200c2918c55d0b2948be0978030a45b02bc29e4de79aee379c6e5522b8ece0e124c9c993165d1b8e2f486e2a4531ee40ee8382a44f046c08e876895cb07e457252258af21ca2911c577244923e62d886129197193c37082a30da6232c0c988f90f720f32465d2231195489622585e71e55488e37082a3015e08ec16d522181460b6290fc7b50ed1232e151864f0dc21b5c36985651196142290ec5e917ca179461845278a4e1e92451c0071145486e0c98616a4171bc490b520794ea088c57a501f843e407a900c537016947de21684a695c7168c57151bd8742374a8ddc9cb06d142a622990a8a097088c82551818de646028a2ca7b04462bea894c3f503160f2a854c44f17b5429e229844f17a14266320912897372e6c1e44a8b8b462a2a83ac6f3167d3eb61f990a90791180e0fd86029eeb195c8a24d818dca11ac8534b2b965600c26b4c193079531fe2208d68985b0e5c598c7cf23ed2c9e2f185e914ad2a1e30c8a86835f04dc0d74a7787e21e2447a49cb846208f401846a98c3213a43004603875a374a287c6e50a8106be28781af0d52272c2f48b27237a17a453b83f10f1231bc6208179050e36043c787470e92180c62a4a778bd229da593c19318de29de7a58d7d1661272e4e58c371b4e2c9c637817914ed272e0c98c6f185a272c593450f8d52143c0d78c47035e143c8dd46038c062b1c35c4b9b850e485a59fd0d50e4a0ae490b4ac78c321bc43e1496f85c23dd2485c2870de21ae2354cac721ce2b1c09a850f121625bc35485db15cf44c453446a98a1e25bc35490bd173525be75c8ade92172b1c09a850f032631bc63f896f0a1e04d45638c7f032631bc320890b044629a45738a309217143c0c98c6f158e45347d08b2311e223b44858767167e185a63fc19318de2a3c56f916915f21dfc2d086410b721d4c229833512162b12563c50f026a31fc3ca85e3158e30c48df8a569217064c4854c7f986a298456982231f5a05e40c98c7e9f5b31bc7d08b2e98ff411c61f4a9f8aba18aa47ac34d153e23d25a2c7c522fa275c3154b3f89f604cc8d84b2d866e41d2573c3370efe4262553c5e71f9529de8238c2c947b186c2eb4a1f8bb646da50ec57b0c7514b630d86008a1f31fc90387c50ed61e94372850f0f0206bc35781350a5a287450f8a3d167e3214638833707661e7434d85f319023eb46224a3d8f021f1451e822314ee29441d9879d0be6258452f4a3d9f422d1458b8137203e113c5964a1f835e1dac28792070f8a1e9435781350a5a287450f8a3d24322b9c5254a3d971e2f042bf87230de61a6c5df4a1f943e28f45538ae78afe1e043e287230de21f7c30c86350bb238d2553ca49149e28a419b8137148a168c470869b149928f61868e3d237e482a50fd131026e28f250ec6e5143a2b9c5778abd026e48245684a1d954e486450f813714392a9e09b8aa68a5b1f143b587a50326485448587672402185c6ef83cd011614b430c862907e606dc87881f901c928fe30d8634947b28fc51e8a3894470d743a78666943f288c50d8961143d4866186901b07a6305e60b88ae947b28dc4b08a3ca4030d4c1e09200954f2a745558aa712c22a8290bc6410d71275e3e288af0ad645f2485d215121628641e783cb00420bf41fa89d701c9485631384f70c29484e2b1862a9b5716146d55211805e16ca907c3f3115e0bfc4ce50df8326437a906c4ef0a39482e58a8a4f1ec22aea904c5e7089e4452903c1af0f8a1dac35586ef8dde1e9263fca2d032631fa902c3370b4a41d2900c8af05fe0aba8fec0e10b2906be09a81aea3f71bc430c87dea3e7038c17f9094a3cb08fc1d38622a12b1f2484a5177861a28bc20086f107a622ba7eac4e91fa9459e2bd857717cd30ce30c83d311812a3630d88e4950715ec3934a81866a0d6a44dc4ef10fd21e63798a168a1f0fc428745218b3e185a0d7c6a5026e06bc29086a310f2) (q (ReplayFast.packedGroup 6 0x4f1e04280ab24b94f1627c93c38dbe15ba5d0c5e30bd22e829e0c4cb277f1a148324fab8e5e3eaa9dec2b706254e7625b939c9fd700dc7f5504d85ce40621bec547095e413210ac21506fa098a9ddc64f0ced4ee67f987e320b94eae08687310abe4eaa9cbc42d272d40c60879030a76f184c28853b58f661da2365c7b50d961da29d9c7bb0eba1b429d8c54b05e6406224ec5550cf61272818c2f920614ebe0788068a75b12bc323514b86de452a39bc7370b3542ae85582b4a757137c2cd531781ea1fea42dc60910b64c5a9d4c1db02ad4e9e2a2842709e54e961828e790ad200a40724feb9fd601a29d1c1bf05ca21829d0c08105d640629cfc4cd1da109361268feb20bd3d8e7fa8f62a7334e6433d88511fd23b3a9cec0f500d14e6e2b19316a73319ec2128555093d4e5e2648e7891b71b9446d53958f8e03946c781c50aba1d126cac7890f8e0fc43de870311e936166ca8d85096e3caa6cac4af096636529c9c33f216d4e4607881f0a71f32741ff8ca0a71b38046415349a692350a9c5c01b01654e260da93868907014424150cb81d2432a9c3c047028d4cbe025876d0ede4cba9b9c04f028d4cbe217932ea58b14549625321a6e60b6a7fbc1c31f063fdc0a8861b030902ee10280ba8937012c990400f801e126a9c2c3cf03ae0f229c1d2470a124d9c3b453818ed20f0436b537f8246066a9bec01b26f700bc24050e58c8a4392926c17b24994de6045808900dd0f6e2f483daa6ef1ba49bb50d3810a0224869537788e6498a405c0850112202a9b9c017004e4dca9bac61912914dce1918246a6e3176c472536f80523e1a144ce31051139ce04580891ce54366042808921b14db637490cd08da498a48cc9191b894da61d6936881ab0f9418f808e81a70354069808f07f521be044808710dd4dae2e38480a6d3021404491e1011e0c7c6ad87a105b138c604480871c6109c672e82710a794d9e017802d06ad4d963738968963b1e1c58e5363805a16bc96bc61725ae184252ec0a70dda0b6c16e829f021e29740185361a3c60a7c5a651e3806206648f1535f88ca13ec214535d8112022c04f488d8dd611e4446535b854644dc9acc2db020202ca9abc653046a38729aac3c70ed14d4e19e835ea6a31a742b8534f8eda1d5c3aa876b0d6209ac3455049a09221a29a3d34715a54d3625b8ceea6972b742bf8ab2a69312dc69c534788a62b129a2c0f501e634529a1d0630629421e843848ea68314a408185590b2d4cfe07d8310a67b0a04210533b96362fa299cc205266f0b8c84e5335814e0b72999c279193d4cc6843806ca65f14ac241532d84c60a12438c0f510e14cae9958d331a3612e41418ca2a65712c425f8d1d05063292994c6ad1ea94c9e896898aa64b1ab4991c76b0ede3d528cdc7710ed61dbc3d4876d246e088c8cd8c46a6431db43b79022a35b074c0e791aca4d70f944eb88c1115e1f2493591a2a63f195498ec70f0da547461ea8f4108020a1c8e8531b81460b7298cc30924f94c5e21d86090a214c569138030a6271f241f48d5aa6230f9420d48cd87e22332987c617228e1842444c6f111114c3614f83cea17f006c85f530b81e64172984c4730b9149a62b59268a60f1c3c3ef495789fe255a47cc1d911f1497e01780270042006c5a64e179c2e4172403c7df100e22ba020c04124bd4c1602785c88c1f183c1e752578caa495a008c2bf0022001441087f10fc214ec1158643088e1992981c0471c714c061c880c28e031c042b752ff81120bfc939522b8ebe48aa251c5550945269601c84270a32269497ec0e900d14bee38e856b0f7d4be617f82b4a5ef156c25452f58f92499c3df52f3934222ec11188d8903b00ec15f881d0a754bc632e86d8a5df00d404c52ed822a0542975c11503094ba685582aca5cf075c1e28376a5cb278c6be89eca5c717e40ce52e18cea4b0a96fd0ab1021385e8318310898b131470b52dd8856153424e52db8ef24b663bb8b0ca5af07640cd46718ce24b0a96ac02f005a0d5c7fa52d3834a00ec04d52d1a0820b2c10e52cf8ac210d485d52cd885e39aa957c6dd255d4b2e39191411fcd4b263d082d696630eb459852c789fe185a884c0f3221201a2962c5450b054b0e0288246a58304a4018439387261e241a287c907d20e1c0ac841ca57f1e3c3a38666a57b1d8c3098617087a39aa95dc5630a113c963b88f24a5731b7c35f51cd850e38b2382d1cd0e0a1b42815c58f20550f9e0fb83e708314ade1c780c2a4fb190493e8666a56b01449254e5f8a52397a154c2a9053606ba845c0fb21154ace0d9819c8ff701543fd4edd8aa63b72247c54d0856126a158c4bf0a32123a10dc2b1055a086c36852b1823e3efa957c64f0da5436e1cc90daa55b15ec31c420b80c2017400a8021065a082c14252ab8e061b4a954c5f31f454a9e36287a4a54b1b9c7c452a387a62412950c0f300d14a7e4d48ea9133d0f5e1eb8400a53b1a74475529b8caa25aa94ccda311d9352e3b0875f0326352c6ef529787360e0a79fc555040a3cfa94ac4e90da14a4e366850aa52305ec823528fa25606ba946c6a712f9175e2d085d6a04f03c40f8902700d14a2e0fd9289875a05da943c21f1d514a163b2875d07114a0e6b1867b1ae10dc601b909706e14a063e38e2ea4ff0cfc1ea8372a4fb485c10f828705ad) (ReplayFast.packedGroup 6 0x1475053318c8e00e4998507da23241f424750ff8f9243fa1c7c94907d20e3ca0c546785464aba897c53d225e14daa32c0af0dda384aa31c23b27b93b26150865d1d915186a0a868a9f7717842d2861b1f75515e37891209d0317c474054518afe378aa25c17b2739067e0ec819e9f87168c0bd90450b7618bc7e1500d8a7640344dc544789d250e6387856ea7f718f49fd54338c9a4f729fdc44127b94fbe220821f27b94f9623693baa77b159428453ad802a007c0a34eb180a219d475853a7845e08e4018539d87aa42d29c8c44f0b7d4d8e135821305a90bae17782eb1d1945e68bc8a14a62710e414252fd8956098c18192aea5df1d843ad87672155048609093a8a5a717c47c3856725a639e4031801b0ec2268c95587c2a5db1dbc6df4a3d8b4a28f2969c0630be23e1c06b9270a557038407180d7236248cc1fd5271825604ec01852418caa50e2182c10d0609272675689c881ab03549b4523d89f64d8a8f9c1bd2721455e07592d2a117152c84547058db61c126c4c02b1b11289e06f8a26a233153488c51178a2a4e9a113c10f044d41b63e793fe9fab151c9d64fb98dda43427a7c7c727dd3cde1cb93128ce308443384f29806a4bf272fc5591cbd3b762e58edc9e4f1b6c95543e787320f9a380c1b527f5075636d8700834307540d04e4f87e649c26c5c6db24790c6637383188d331e0c34c4d8980324902513c3eb23e525463148a2692271b4436b8569122521b630693e4900701347dc452b83864bb21bec1f70831010615d92ee8017015c0e48802800b002c0028dca801708147658ff30fc600ec9ce8d7700220a0476d4005840a3b2c41488530cf60df477f902910720bc410f824900163c3c29580051db60a1407d8721277a0102005c2051d9620a4429867b001640a441c82f10aaa10ac836886d1aee3b6c07d8ef302ce3cdc0f38e4e80170814765882910a619ec03e8083001625446e58f0f1e7e1a4c34b84ad26823c541be8eff1b0b012c217852b08fd001633d8ecf1fe61f8c4368005273a3612436c67b1d9e20a4429886d1b0b0a046bb4d8388221e926bfc60d1eed2be617f86cd13312bde1788f4e95db1d7c8ab4adb95b6361425c84b50962360a56dcadb15da12fc25d8d8895db3c9c2608d7e95b7362c7944acfa22e3c1255dc7cd28652aae31a8fd50c01179656d85e528a128861848d868bcb288456781370bc928863528aed0d5e2aec2278af9144216e24e4cf53035d179635589c9288e17945558af715f246421cec5f307392be656d83b328ad1796a258af90f021f2456d85e515ee0ec47d994570bea2aec543c57f0e462a1c31a545f8ece1d7c6f5860b1f2951761d691a2a8b70e5ca1743258f920c92a17c7c9285d21f63b6887c838b189c0e2545987d2106a03ac07501460442a2bc5d90bc63e8c57c54558f9e34f2a29c79b1c9951466d88af884c3098410e544f84b6097c38e4b398f1231bc1a683f1167151361f983cca89736c456d54498c9a3872a23c6af15753cc63b68f30a4ff1bb469e43058abe0c12510c5a115b5219e1ea901b24fe219c7a045e59442179456d4a218d56511c57c45e58d562be42f28a20a88f35f456d4d8b9b163cba9bdd37b048d3b7e7628dcf05763b7a4d9c6e909f6119c29f473780fa015407489b2844f157c39b4011840a016415f803b00fa208400887e10faa4d4c1134f4f8aaa19ec7a7544582724b02a21c4ff0f421b5c36a87630f5a1842a20c6290c2a18440eb875f0f8550fe07286270e2a50f630a861106ee1d7c3b18deb15c21f0c77386d8a877025c16354398e1e15bc36c86e10ff950de027936aa86b0a14180c30104c550ce1d2879d86d21d843ce54318c7e43b204ac781012940e61f49038a85f50643df542d880a30cc31b542b87ca50646f5542987a61f0aa13c7290c66101a9ddc6dd2775295e52b85e92846176c53453118f924c42a12c4411141050e37887210285508e2ec910a94af295c52286af164e29820a1c1430f85295e2f385e114ad508653486af148d507e9e98763258d01be169806ea307137c2c947358282171c8c140018a8e0002396c7350e5a1e92a0ec5e1147d506e2d484ff261d50663e4841d083649a43de500b8aa2402aa0bc08d057621eaa0ac06b1f0d504e180814ea823013c26940b781fe02daa07c04b09a550363818e0ca8171e1c3df4ff99ff21efaa04c5590a11501e1779316892b12cc24a5405808e06da24ac495091d500e14691e8a8030ea47444b2b868a3c945954523889a148a9ffc6e71a794ff608c819ca7f703fc9fcc04701654fde03584a69c671b5c16d85651c65448636f9120856700bc15682b305fe44f29fac4ff1c8d4fce32e93d291b71b9c46d53f18dc20a8c16d53ef8e061ef20b8c70702e14fb611b9300a7d71bb416e5039868a4adc1c7903908354fa63918fe70a2a252a9f3ca7b0af62952834c08b0ac641a29f2c1d924253aee2488eba9b17361425e8d8aa7c7195432786b0a7c31b9c3768596a7bf043c7b553dd8dd619da9edc6e10da14f662ef91b6a7af1bc433653d58dc20a8c36b53d389fe0ee29e8c0cb0362043495a853ca79f1b7c37681aea79b1e849e5c5370a7e48b608180b0832b073c08c8194a0f31bb49164305860a41e2959c1192565413607b904c893303e424c500b884e402a9e4c04b2495)))) (q (q (ReplayFast.packedGroup 6 0x114c4508b5b1c5a2ae2451cb59152a2ada365c2fd0d960ab410c86b1163a1e8ca1c46cb8dc2228c37087a50f5e4f8c368401f85fa007c3d186e11ece4ba200fc2fd003e0ab410d82190e1e1b2c3b586b0803f007c339c76b0ce5007e00f88a38eae228c368401f85420f4c14387a50f5e1b442b7865b127e007c4f089e513be50c44f3493f927e38b44a6cb531287439c5b0493f957e1ea47e28ab8803f022400f472f8c9e1db4890872f1d592296050853c8df30a8c45293d4817302e437c8049277524f63b3921a9273494c0808332926724cc1e292c692671b7c27f87b90da924be6fe89570ec613fc9e992e70c2924a65f490a9180d09661f88258923b1da4169c00705a5245e09488c891d31c3c94d48c9800e46ea461c0070462272c32d9486917b21b436848b78cb64aea454c70f12f5228e38786b0913b0fa4899488596aa177c5a946bb8dc21e92105c03901e23de209fc78728161eec1e986f1235e0eea096c6550e1e1b4c3d0897a80c32f8c585825916a5017623285c880473ae422d401f800e04fc09640158caa1b8436c87fd1f99001e00a86af002a1aec00f805d074a2aec030820b0d361a94003802280c3005400f805d0d7605ac55d405d910a005435d801f00c2017449482850d360c7c00388bd114624e44e3893c8d77007c00a83af002a1aec2fa90f10c32087c3ef8885000e005449c90d5127e1c0ca5a8022910b1a9400a46bb9f46005206ec6452301032e178947680c7109422d405f884a3cfa00ac05f00c6005400f831f00be17ac48e85e3027a230c454892f11a24a32031c01f21b6529202fc6bb12ea24747de898a802b005402f84df0bb2400202fc01f00be0174945889d00c6005400f80dd0196018402e8929050a1f2444286ad0b32440469e489da75a018e09e8062910b007c06e80cb0b3622dca2a4063803e00542b680dd0196018c49989750b36250c2f389172379018e00f83a10ada44b431d81e11129008612182dc802b00544a68885003e018c030805d113a139c22083a1050a087c010813d0d4e388c335896480431dcc87b8020913b176400a894d110a007c030805d07461a9c142821f224e4afc4be48958f921082010c7790eea4a7200ac94d110a005434e8fd1119100564a6888512ba005400f8f370d3a225200ac01f002a0e5c44e86a711a223a200ac06100ba005401082850d4e091a4aecda7129b221400f83ad00c2017414286a70d3a087c94f49338d4e1a744cf89a9003e0e84030805d250e0a12494c3ad003d248e30c86f11345247693d9326864f39bc0d7420b803e0c9c8de820a91ff0d1ca3748ed9fe61f8c95040538bf2142200fc01f0736014a475c6f30bc9014e029801f074e0ecc6d3892891c702bc9f548d58e4a1bcc37b901681b33fb4295405391c6014c6d888ec80a70ecc00fc01f00a603646d8895c81b3247406c80cb00be01742f88177026e080244acfd111d5014e00f805312ea1aee09e88d5253204f487e88d4803f014c491801f11aa04d402986bb1246007c46a889520ee100a44ac06100be0f4c1c188ed07aa23fc8aa813502f2463444a4923926617a400f89231afa230a499c5e92949007e87386bb00a6247449983590b6a12b402f805d003e262c0bb93ad03c24e240d1927b1aee372c4d78e28926717646dc8eb9131524a66d188d49247358487b491d80a6221644280071b6224ba48ac9151ce1036e31f844f0cc9008e06e80db0196008c00a89390be624bc240892921e2166c30d8a1f0c3224cc49187df0b3a1c72029c69b0d4a1aac3e28fa30d5e1dac06d80cb00c20174003893d127218fc9438285066619947a985f3129a014c49449158cf639ea35dc6bb122a1abc48e49158d763f4448a54b580c60184a59c6550e1e2a5aa58c7a10da1245634e8914a95f0aac1e754ad8dc20a8c70d83cd0eb61d943d287af12d552ae2d487e6a9531da41e392e8a8570f948f0942aa94f1e1c9f1870f12f60e2c34554a58f1e1ddc3bc88e2a947189c8a454a1a4ce50ba7e4c3ad1f91527e1339184a93b300c85b8a4aa9371b4436b82ff25d1526617e92eea92f038ca22549587a650baa49c4e91e790e763c2839ca9231bcca38d4710e4552363c4948ca91f1dbc91385c5100552360d783f11e9d21a628b8868a917062440f40ef81de372407d8dbc81df03b40778ed8a9131e7c2104daf857236baa22c9a307f53d1e03f8f468c1318242b192469ca30f247e94dcd9ca237340d28e26a02f109402d8555202d283e0458a0f2889521e3b48f258b6216bc0184a0f88763c92506c3a3083128167d185f50be6279c4fa94870c321f7c3788a0512e2283a502c69f0e0628144b08a0ca90f3e8c2fa89e7187615fc3558a0ea90b17147b95483a29e4dcc33b54818bbe3f12a3fc6e10dce1e8462083f10f120a6c97d8e2ea8fb4f542b2896aa8f7193ca314e5d9e9a31ac2ed8c52898f131c72e5479854642c2949c5652525253e044894e9fc701fc7f1537f83ae0f0c9bf4fdb81e6015417385551fb551de07484a2a8eb0334070859aa8e7196c32e9270a8e3145435b4b218b3a2c846fe546f87ca0f2298ac05d00864c52a36c7c70e8a1eec08484e3246151ae1bf8300a4d31ef493487bea8d3173c2474f859f0a14aa998c4b32661506604082e1203139de087859a800b3c6c73b8f151e0e) (ReplayFast.packedGroup 6 0x1b7c22a845709122e5c3bc86e30f1d12267a082871b4e4c7c606445796262c643c3865528721c3c36984e9050e180430c87c313260f4c3c7874b077511562d1863f08aa0cfc244445596321dd4223c78f0bbe2c3200ac2fd0436169c96f400d802a1aac006443d9c8e22dc7934015802a111a147c925067e0ce4584838f155d060619f87790ea5005600a8bf7152a2f7a00ac00d030200541478be517d213bc7e88be30e12186430087490f210a3e22991d91822487488a41d589de3f9a00ac015001a0a3c5f48fd117c61c240ea88a724ae186427483d3050e18043a883ba851f003434b818108a644544508ab8830300540068be1180e168c0c08c0309de3d447ad86190e1230043ba864520ce22fa0c0cc070b46259460087090d5207520bfc5df17d900565ac8b6116ae2d4c22988852229003600a800d17a22d445e6869b08790036006817f03022f7c85385fe830305fc00a828f03010a4634d8be2851f47642778fe70de2115c3ef418182fe003400a8be51586228434d8c0882ff003400a857d17c2300c5fb84ef0b46301449d89370f8a3d447ad817f0302186443f87df18021bc409f86b705220a3c32588650c3a35444e8845501da1f6a2becb5d16b247645a94015802a111e5ed8bcd133e1ddc5e7438f800e1e241c74015801a00545ef8b5312562f945f3892717c213bc34c8be30f0e111c5c48fe70de2268c22bc6191e762f72223c4ef1296332c7f3844708ae0a4414786f10dea15f43658f510c0a1d4430c942907791b2e0bf81810fb515f62be830f0e511a6643f8be68bff252c5fd4015801a007c229894b002a304200fcc0721862fda006c00d0d32237c00f8bcd10ce2f4421ec5a31315007e34c800d10ce237c21e85ff17122f845f1878102f2021c1d780071d52087c00f9495077917fe21e8be1001a1a644338be317ce2f7c46f87c502f22c74522939d1ac2285c58587510de223ec717443d801a1a6443385ff08a610f42ff84530d321b2c54680908d9717fc22988df001a1a6443387c502f21b2c4508b908d97114c45091150bb24e744b18b128bff237c006869902f22fdc60286cb10d613a42ff46cb971e02442ec9045222a186443586cb0fbd23ee1e983bc91bf003434c886712ba2d42433c7810ed64c1c32a812503b23dfc3b44699801a1acc3588679127e237c47d869917b62f645c3886716111a6647d800d0d62237c49f86790d661a645f38be917122c2c433c77910cd23ee5a9869916a1237e38786550f0e097c3458f650da225f44ef86e103ae0fdc46f4699801a1ac447d8699152b2ffc9ec8bea8d3305e434c493f8e1e19543c387c913461ef40ef8125249e3dfc016876925761e8c36848fb82f22fdc34cc70f0caa411430c886b115213a4a58401f866a0ce41b48ab0802b23ec876400d803e1d643af87630ece24fc3e285a7001a4c1c38794392482005403585670d31003600f893f0b3e00345e68b5113171f1454a400d927e007c3e285a70eb2003458e898a9ac322848bb851512ad262e95388af102225d601592108bff30146b085ff0dc2292a4aecb5912ba2d4a49fc01f0ece1d8c3af8759127e1c3c4ba943924821e84345806b294d25d63b1875f248e3d9430480e301c22a5c3e1825f288924fe4c58975127d169e3af92470c12169a4bac01f0b3e25d422988a10b722ae660685df17dd2a565e98bd50c7e3aa410f879d155e0ce43a9877b179d1e761d48a990f392a362ec91148bff30146b08a4b0bfe1b0e3788e528bff22bc36a86d107a60a1c3b28e2d28022ada21ec8a117f1007e00f84e90bfe1dac3e2869b087a2f445e685a30f4a1b0c3ef86190c01255e50b91fb0c0110f600391eb0a1210f43c087c50ed6022c4ab8be7163a29143d286c3115e1f7c1e98619151a2e24706926727060e9419584210af6078431c4a8da0362f9a4abca8d12ae2fda546ca8d08a61f1458e8ab8951b47ac284843d0f021f143b58c05163a292c6b08b8f0f4a1b0c7388e0d27052576a188b5a8bff007c7b285ff17b62f344cf87750ef22f5458486550e1e097c54b45ff803e3d9435886550e1e2a5c12f85ff17be2ffc8628b0e8bff1c3c32a8a9704be4cec2d186550e1e2a5c12f85ff08a63d542dc45ff980e4314588401f803e277c54a87c5163a00345e88bd9179a290c5ea85a30bfe2e1c04885d90b762f322ffcbd3142e3aa4378821f04461b647bc8aae801b277c3e28b1d12ba277c3598a8d1e7e2d4c5f38a451f9a2e240038be3125a1e04754821f04460ebc5588369071e0cd41a4942f16160f4c180877d077a00342ff8eb29f9b277c5f1830d22ee228428d82c7142e087c11186f115621b647bcc3a90eca0da279fc45315733cfc4508a4d22222ae279fd1150bb239ee1d48fa2951b1e045258c051ac22e3c7d985d9151a2fb2738c3a51f46388e2ec90bc9b731c543ef4d618af645da58ec76b0d752a5600f86b113bf195438786d893172f6c7e88bd4803f007c4c5876b0f8a4a9c45749a98b4243d24cfc78f0bbe2f3a4c5c01f0d6225f63c3870f223a50e24bacbe1180e30044b2d48117d925765fb8bdf12af2fe485388a0927f2fa4451cfd117c51b2e28a9276803f0a1c1e9801f0d961dac3e2878125be1b84868943911462f445a88a95155d228e4518bf7127e2f7a451c8a3127e2d4c54a8ab0927f)) (q (ReplayFast.packedGroup 6 0x1c8434d8a4d1142112422c8023148d24de4f28a4b03da0c34a16492d876622da495c28f091622da47dc38f116e0a3c3ce88fb0f8a1dac7a98a47026a24962768ab291f722dc1d98fa311bf17647de40238882144c2fc8723142e15b42ce8a4f2596216442280228f3b3ae45f64751953a406c50d428f916e1d441478bcd22ce1e7430c83af18763e8a3cec28f17ce2f348b38925116d0a3e3a888b7051e186446f83af1f4617643ce8fbd179d1e763ce861911c9237e60288fb17a50a3e46f8751116e25243c0838f1f6617644958bcf051e2c242d0877f0ea63acc3208bd5260e2f5a495d1b707762fca46fc8df116d249693b87de8ea324943a88be7124f2f6450f8bf28f3b46dc5f94751916e1d4430c879d179a508c472479d924a1e745c39189236e2e2a3cec38f116e24943a88619284623945e786370f3a0f4c1ff8c168ea322dc3ef86f10ea2394c5e64751916e508c492875123822e1a3a8c00d071e22dc49288c107a61e745e788c107a6114c2dc859f0ea23cb41de479da03646dc52191b70b421f1434d879d17aa45b45574925916e2f84487cc0517a6237c30c88fba6e22fb246fcbd3180a1b0c3ef48b79ffa22da46ecfbd17e922de5fa8eb917d111563c48454910b1bc4a144867980e1c266d88bec888f1bb435f43bb91ca47ec729438f96a63ae45aa401f83c249ba006c00d0d560e3a006c00d071e1b943e3801f07762d4c5f08a4521a213b455841818ec21d941a48f4f10223c9a00fc01f071e003422387091eaa0eec5ef8b5317c22fa44f089ab03024dd44c847098dca18147c44181932218647e287091626060460446a98f2a301a1ddcb01077518160038e430e061b943e387550eae0c8c7a787bb1e4e1c143a281df05fa41aa223c7c71ea61d5419188e308e2083422385ff856a4be417e87bc888f001c3e38f530646436423887570eaa1b943818f4f0e0a0a743a2902b0f750f9e37287c721a10e5632a9264871f0034223876b0f8a0e541f38b5317c20e3c5588f53257229148df8be4871f001c4968781074a0e3ca178b0b07a60cfc2458a45216e4ae45f243e7872a111c3c0800d0bfe2ff460285a307620f9c5f98b170efe181455e90992572303a302c00716be25045fe942f07a6433c09a89ea8bff0e54223800d0c0a22142ff86a917ee2ad42768a4887cf0ec41f489491c1a2d14914826b07cd1aa63c08e231f65192e36f931c8bff003422383950c0a22143c087c5074a40e404788b7026a17fc5248b0f17d60cfc2d0877f0d521d4c7598bfb0c7a219c5fc45ff800e1e04a1783d30b4617fc19f864b0dbe433c4f1861b0efe180475984e9287228122ffc5ff139d1aa6320828d0d721bcc34d8bf88c970cfc3e2864b136e1aa44f448b7800e0e943c0942f0f8a40e4588833f07a64ae4a4e4885910a2d6244fd11508822aaa442d2b916ba28cc83a869b16b51816006848b088d17fe32589910c362c3222bc31f02d610821cac4470f8a1dac006839517ce2f8422b829195623d4c52282231d520a4222bc00d0f8a3ee4522921917110e56223800d08ae0e54245860517ee2ff45c68ab51492088c50b91bf0de22fec36f85fe8c0b18146028a5122622af2433c6df28721c3c2b892648c0b168c3028867146e44c454e4867a432168c3c68a1b06721a6c5268eb30ef65082365c6df287118165c78a4b156e255c50b833909d21bc445783d3293a1814716464b82f622144c8448b8f8a1dac7a943958c96122c5fb8bfd171a29241ca8b0f07aa406a1cac7c5068a0e5486883690dbe087c86a8bfa89171f14433848b172a29443658b1702a61b8c60746cb8f8a388c7724605850e1b7c36a448b89160cfc2d187c521a21b7c3028a370d522e4a302c33f0b460f5480d8a4f0c821d4c3bf8a4689171f142d186cb0ed61f142d1851315fe181446e8a17061a255c86886f10aa21b7c45787df162a0f4c30c828d12961bdc937848b2089219e6028b8f2432292a325c3590f8a0adc32585a310cd221661990b488af1f143b58b5916ae2d7c5a5888515263d4c519869b0446115a442c5a310ce486451948678f8a1e7611b879c8d972a647724447803e111c5f08be90d962ac458d8f3711a229123a5c74d0ccd1b2e5f4892d071e2c6a22ac0070d95111e00f800d08aa250c2238bff0e962afc43384ed14a5219e55f87c917fe3d4c3aa8867208a4a8c819486782f205ec4f680af121d1d2e3e48c130b4625143b8838f16320cfc7a98a530d523044371c6df21a11aa63208b3f216e1d4c378889e888f001c00f844712821aa458b87890d970fa4a2d46a99e96177c5f944478f92111c1f48e0d0de21c94184903a888f369c96c8446830319040c046998f923d4a325ca491f722ad230ec789207118167a98a2888af3aa45ad401f803e115a2ffcf350cce0a1c31e86d288af2fa43c8877717b9007e1dd800d003e253422a8ffd1822435410f8b970bfe2c6422b930106be2afa2ffc33f07aa3d049ce90b7050e05ec52989ed0b4f1bb405782da8afb4c64392448b858611647914489843e4c0222acc0723321e5200fc01f0777439c5ff401f8b46003400f894d0dbe11543c4848921ce303432a94390e1e1b4c27482870c0218643e183d307761d3c24584568913253422a85a31d52087c7e884571d661dec5fa445786724c0455f44558b46) (q (ReplayFast.packedGroup 6 0x528c5ff4b55928a115250ec6a916aa0e6450e4b4b875a356a50ec7c907d238349eb841a93c74bec3de47478f0e2c32354c6a922162d2c354910b13c6304c3a387911b4e1dd458b82591815278e5a6886713c61d1c0068b5707e21e2450e8bb9157e07b4a138a230612050c10f8447226e0964608947f24f92ee67e887910eee09645f74b5796ae2d545c5cda316312d5e55f8da714fd2d5696d8790969b04f400649e3967e2d5a3a3c6a922161d1c5a547499b622e2a3a3c6a922162cfc3a38b61182627b44a98bd1061a294c9f689248e8f219c3548b3f001a278c5a687950f221d1c3a487730eee19945aa844112a607b47da8e7d07a62fac0a189910c5a1c8a5abc9ed13c736c44f1497382f64372354c00d0d5217cc4b948f5918623d24b9c973172d1aa600685f316a200345ab86a90bb228763ca8bf503da28748b08637128e101c5dc8bdb0c32294c184872117fe1bb42d48dfd17ad2d5e2ec8bd48d532d5c3544bd7a4fa30425eacb3f25c92d165ea8b45115d2f560ef90fb07f52d163c087c50f724bec06f8b4497a32e5c4f68b911f692f3e18b832101c92e5654b86b097232d845cb83d516312e3e0678f6883fb1e1c38787c283eb07f40fa8f6f129e064c1e64b8d863e43fa5c3c7c9081e2c225afcb5f170e145c28a8dc2970f3bec28d8dc696bf372478685191df92d763da86d896b717cc8854b578be600325a9c61b0c712d466098b4d9b622fca5a5c875172e35f45c54a219442446a030c7810f8a1f7c80a80611ff11b2e27f86ca8d5317643544ab3956647b46be4b3f826e0032595d02f088f111c55f4b1d86660bdc17c87c296371d8c3b39460888f088c529406181c21c72006c00d00c2111c58ac3e516612b0e1d68b0c91ff0f948f0834711fe45541d18f912622468c164804d041a0bd40fb81ff0252065401882af0a0e2b0a51bc32b146d228e20a819d06aa20aa223c00d00c20f948f083ad1ece2ae2030c0610d56111c0308be90d2e228a223c4470d560182003c007291d253e003894e9627001ca504b11800e521a587c0071e492c36003942a941f001c5074b0b800e51ca401c00710052c2600392689603001c9d34aff800e49c2572c0072555244e00389129587001ca1f4abd800e49aa182c00706092ae6003942e956b001c847406f800e01ba39ac0070e692ac60039068955f001c7ba4a9d800e2caa0b8c00702e12a6600393a4952b001c9e34a8d800e402252ec007279129460038f62949f001c95a4a4d800e40c2524c0072729291e0039360948b001c8f14981800e2602521c00714b928de0039090940b001c97a4807800e201a4f5c00725fd27a60038b4c93cb001c93349cb800e49ca4d5c0072581267e0038d8e9327001c92e498b800e2b924b2c00724952576003922e92af001c91c494d800e48ca49fc0071b5524ae00389ca924f001c8d84463800e118a479c00711e5243e003907a91bb001c8394883800e3e92418c00720392026003907e8fef001c6cf47d7800e20c23cec00710111d4600387d68e97001c3fb4581800e4292072c00701c900c6003803088b3001c7a441ad8e060a8c0d644479d72439c5fa43bb8e061f1c4b582a30eca1d7472383cf10da1eea148c2750e8906b621e87ba80c300340d68be717c22e241dd89e103da01843b587c51106459c5e682910f8a07b44a38fb914890eee5f3800d088e1dac3e289c907762f32223c00d00c32fa41da8da716163f441f88060835b11642c084470e9623743e2800d0f3a07b4441856d0af61d440d38da31d7205e45e79423035a023431b85bf0b7642f430c84410b3e471c29c8b0f09fe13dc27d93b68ea3461c0f6888323f21f143b586370c3223041e98f530ea1220e31c91fb0e451e7675c89e28e972374006879d07563e8c31185d9043e1d2c2dd444791ba1f143b5800d1392243c49388dd0ed600343e289c9121e04d449f81af088e2abc52182231ec23cd462e8b08888f114c4508883260e1c3c30c88af11ca0fc48c384471ec224aa49fc13511ba1dac00687c51392243c49f83bb179e2abc5eb85a10c822cb434d888316121bcca3f857c87770ecc7d185d90775250e0c98c6e927f23743b587c50d75243e3b5800d0f8a2724487493b868e0e9c744493785a625aa496c2a3288522de5cb901b14a5003600686ab116d24ae5218a1f148d24967c78abe91bb3d5487388dc91f71b9438184ff27ea448410d875d11ab0bf47a7468b8ae21a2a441cbd5143e2fba223cb09143e2c321bbc7030f8e42bc3dd875f0eba1e243098ee71e4d0a3e6d88a4680471dc4737400d80462f9c5f0828f116e00342fc844706ee2f944a590d5007e1a6c5f186f310fe3a3c391437789fe1b7ca1c8be3114211042ce892b28ea189c1bb9214888f1f143b58f53148a3ab45f28135237e2ac21c7c56d1e85008e00688b7051e008c47d8447071e48f4441879d125a235475c8924925b001c7d1848d0bb21e043b58139025216ec01892390b3e3dec1b4492b8dbe13fc8ca859c91ab3ae45234883916e0ebc011c0230b033ae45f940238046116675c8b8a804722dc4968fa30bb223ec147838f001a008c1869177142e50b42b685810de207b431881e7115e278c44183d31f3611042ce89e9216e23548924023801a22dc14788fb125a3e8c49585d9126e26dc0f69161285a) (ReplayFast.packedGroup 6 0x1d9c3b2843f088216fc4a58c4487c30e8c47f87810f9a405446089a3179a419438e855f01a21a94006813908ae02c41f0816b0842373414086312245282635283a311fe1e043e6800d0afe04e414484571f922ae40588b1307da2f341f08b930abe201c21043e187c205aca2949f9941225844fc43e19c4a06946e4428f8bca0f841474bb3821a16625d4c2f90e390f8609e83e10d5e2a2662885db18d10f863578c690d5e04f47de8c50851f0a3c09e83e1027a27f64fe8bf10bb62f924feca8923150f861f08c511f7a31a21f0c13d01b60e8c7d9876102722aec3e68fc9280209d4133827b046202c476d903f1d4235dc6e583e113fa3b0206dc6a5001a1a9406d4b939ed6166c9d5949681b70e8c3e6869b02d610841848e3d1916321406d8c4e954f25c44918aa6875737ec6fb87211bd90a3e5e4828f075617d47d1428f851e1a945e0428f97260a3c5d4844f1f3a2eca738c5a91ce210bc30b4efb91c6169c17a90aa9c2f238c238911b20f208340448051085e293c4c9819122e116263c485888633385c05983189cf70c0c3de428ba6ee3874095813b1301090e145824321f20da409c8e7a8bc7369c2f147798ef21e42542c791150a2fcc3bc4143880e0f4c0a145e38bc61e52542c7911eda2a126b3c5f71d412da60c992bc93eb022404282da93e31b9c044808526420b62405c30916d116263e387be80eb162403a42ed90161fdc98d80e48527359c7f38ccb05da0a4a4f0c9f113ea12444f04ee78b4a444a0bfc5eb02fd3b9609b8eb71dca2bfa63fcab50e892706374937708e64c248ff89c08ea74b3c27346658c82199463f87529dcb0d4c14f8e83879e4e149fe49e7805e0c8c58086e713cd39ee23389569557186c5554e718b52490c8a44e4f9eee024a719c141025e2602711d11b12ca41e270bc6e7019e0ca497782d6944328844714dc78f8e44aa6e1c4ab05092f465f98bd09b57028c0724d9f8c3242b2158c0e90561245e1a3891686631b94198404181d2010242dc56310b50006078800091ff04d447f4d8f886252126c4c02d1b1135f61e0949882430dec09047358b861cd26b0ce330da5355601b940698bb02949e84a438192290a3eec0590fb930ce08a8ff6985b037c72742b1807a0ac260bc44b2371125601c8494981f0c24a0b4c0b81ee4e8a24cc1c10931216e21d885a948b47845224c098dc24d6a603c0f31c2d128e17884a2980b301491b4a47a3c2291a4f4d1e113d103763bd80dc910b18644424643888a190c3324c058bd648ea601c5e923a92c6e3af8b1a980309fc47149d58dda029c4ea4bfd85ba0b6c5fdc31705692fe686a921c97ef166c29c4bf38d3a1e3409e8ffc90630fd41f9883097d70e9c4ab89ab005623225ecc17717b24ea248bc3a7122d2f9e2ae855f12f52f8e3e483e52815178e2f485e2964b17a48fa45e38bc62c925f0c55d0abe51125eed4ab079d2f6608b817697af11ac2a041db83ba076c3df43bf8bd20efa5eac19717a618543b388f897a7065c30b4bd18ef21e3a5bec5e916f91de63ba8778979b075c7414b338be239f23bcc7770ef22cca451c1d911452ee637490d096b30f4c55c4b5781be43ea5aac7770eea2b625a6c0d106652cfe957809f0e2a142259cc3f70e1a4a021f1c3e308312c3e5878610965708fc9804233848208cc01840218dd6008258bc0cf01c6166258ad2cf0a712ade73580929567158c8974aaf8b1e161c0724a9d81a203841004a939f52489a53fc323054611c2525c3e3185928ce01782ac9453086c36a4a1d82f63d422c8d305006116262c4859101c901d64c580e50fee01d250dc3f701c9279e14f82d68f1705143c549cf938217242328afe938316ac57f49b78a6e503c29e49419aaa05da47ac1df01c922764a4856b1c190e661cc889c917f36c456e478b826200c21a8c78b04be0e6c0aa877102722a720aac35102a91c6e38d871901c922f63c483f111ea2ce2455caaf1621219e4a687688e9313f49e6472da2ce2f32389d0b714a505fe0bf8be08d1702bc0db456f8e221c4c07244478d1615ba147c5f31cf500563e387030db600547a7400d888e1aac223828f162a003221ec7030db63d3c85787610eba22f41e5433186623ec2006c00d08791c2636d8d3c801b111c1478b15001914867e88bf8801b0a3c3848521051e00345a687490e5a3d843bc91ed0f1d1d2653f913114510036223906d00191cb66d18a1a8e13111c70683e90f8e00343b7872d207514865ac8b4d156e219c5258339088e1f1c006876f0f4a39bc3728c0317a60a3481e949d02f20f4c4538c010eea22fc32284e909de1d4c2908bf6851f1c241478c07088e1f1c0068b4d157e281c5298f6116321e241f88e2f1e9e1bc46088c5d242d1c26147843d980e111c0068b4d157e2d845038b2a851f0a3c3a44327a7fe0c9a147c28f0e122d3422388ab1fa210f2455c00d088e1f1c5038327138226dc7e889e704b23d844e743278ede0c9a147c709169a219c4558ab3205e088c14748ab952623445194867801a281c223443d9b623ed44558bee835b1f1c0d64015802a10f2354c3af1619111e00686a9012a111c60988671b4e2c5a433c6a9088e250422a4447801a1aa409e8867167e28744f68b5516322afc19b835d128a1f2422383ad1ab63f241e983e513ca2d8485a817902f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xace1598dd28487196c30e40b3827208dc12186eb17c23a241a487610ece2fec0594d8b8dc21e648684be1a6b20b5a5a6cb4d17c2311a554c76706962aa25f9c6df07720bfc3684be18896113c6104b4d889a113c60a4ab991760a344814aa9a5ae022c2838bea93fb15fc4fe49e1a7761b744b2949a88bf037c066845e91ff038c5a6474984f62b6a377c4650e9234f230ec6db1b161b42250c0df019a0cca22fc33326590e862c9845681871f2430e80c285132aa42dd40c3826a23fc713813905122fac01186a70f923f2403c8eb50742128411b80b10dde117c4f087871572038c0614ab98f92279420d831b1d7d278655c8b1307d60fb45f084f50a711bbe01180790f923f24353813917d6128411b8ec089431f2401183a10ee23e444f087670ec21d9418f8b1309422fcc3774ec18ee21bba061c0e109ea030a75fc7c913ca03945d4841d03a61f0275ac2890f920e8409c88ff1f922fac75f87611d123e44760802f1d693afe32d802f16263afc38a850327b53afe5868ab91626204475f4eb58f6a204475a89e49d831f2481b4ebf8e2a3ad62818d6a9d5f42ec2734c499cba314c64491c11851308e86a866b18463aa42298c488187117c0614eab868e0f2c775819502ed0f6e1ed89790bb6263a713c6ad004537ee0e58e2693c34c0401183a10d3a27826e9c4fd077135de13a84189ad7196c36c4be797ce309a061d3cd127e030c29c4bf788a6314a20bc417036d2fce22f84f5087d2f9e6288c8d2862321a5f2c0850116032406b8bf6977300b42404acf9ad63bb425b8ee8941f156c2cd4023826a008a4fecc130af62f6a4aad2ed08fd2256767909d05c63bba011c13d00450f8e36f853e874b2ee46bb43a387c6358a061d0412069008e01183a107461dc41b4876501861d8495b816717ca0a241a493151ba6008c1d283a107461dc41b4876501861d8431181670ece526c3d0933c874b0e840118167063e22521d1c27b00450d9604584fd17d509763e78e6e84374c5c3fd80e91b91008e1d08023256e3e441a4821b0f9e2fca10dc13900464adc1448f9112ae0d241d0862301860d9414283a3043607fc0fb825d25fa1ac212ec25d01ca140c92043a38f9a1a6c4fc4365818604e40118f910eca0d2c1a483a10c460c7c928856f06ca4adc1448957074a0034358895507462b6c2b886850db125561d285f68adf4eec4b2809e874b008c18f81390742188c7c8834924a20d2c3b280c312aa1a6c352871306ca115c006436588f625941dc402381860d943e780228747164c113913c86cb08dc118823f02720e84061826704ea0e949f186b10bee2f9c1d181ff03ee0d940ac8acf23e20a245f5856f227a11ec4fe43a38832108410d83a30f42283c40886d697cf0e8413a83a50bee08fc3588237046204e4061859328ea1b7c5f3868f03fe2fac2b7913c874b0e847d1827502d60e926e9c503162537362bf8c292446314a6e5ceaf1d5612bc75a4d779e0e44e46bb43e39d3612dc74f43a387460f8c10d42ff85fe0ab2642c6d30daa022c16943a5874a1f342104bf3865a1a5c4fc4abb809e12024fecadb00190d6623d8456851f0b8c14740c38746030c1ac81671ba50d661d180c30f9e0cb434b8359256e27861b4834913f10d6606186a3001a030c1b281390f9e3f2411b80b11662099c35585f71eaa1a5c351832d07461dc41ac89e120ca2b6c3da84d293c30cb438f83fd13c10d661d183fd0e3e1cc44f043159cca36cc15e8e8c851f03cc18a90632041036e832843e8187030c1d1828102ce2252061c28f256e0a241d08f9106921d8406180db15760d6434987c9157227e4207c40f17b102ce37580b286b327f45f98c87001a31a4628844f1f35036e06180db0bed0a3e1fe8359018608fc1474bd197b21072147cbf3051d2b3e3b8836502522b3a506c6872829086e1d18a0d0bee2f62061c3a3190a030c10d878d1eaa2f42645c7711c620d1c5884c85847e086c5f9c78d17e61ac25f8c55b1ced2f9e3b88177121a108450683650702283c26993cc97cb041c44a40b38272188c3b8824300420b5c05980cf21552b3e343806b1efa50524fcd435083525563e68fc913f23dac2af87de88af2b3c22b89551ae92f3678c8f0d0d6a3afa5dccbb91aea12d46b84bb9897244d2008c20500224cda504c6e91a79276e2978d3c8e2709dc83287de87c31a940064393851a298210dc3e1141217dc7aa83a30f0e276c78a839311fe0e8c10d857f0af600345b0894516322f6c19f8ab904860f4c38949db8f922f9c4fc421b91fe1f242fb8f550746304c6358c530b42276c644821b17723c545c9c577185128261d185f71eaa1ac43e488ff0726086c78a8a090afe2d845fa8be9181a458c58c421b8746164c4fc86e90486038c2ac855f04363c3c78d86b51d8128266478b4918d6314c8b18b8487c30e8c1f08fa293c33c6c6bb8edb1d42372c17880f32686380a1f0c7cd07460f844f092b693f339dc8bf842093c305ac7ec4457a21a12bc6b743e18d360f841d1878108ae40544d190650e3a157c352800d13f215fc7828aa713c1115e35283a311fe1e043e6800d13f20a2422b8fc90afe2ae47f08b131ed61d2c78c8ebf23d61ad478643e18d361a9450483e104ee0e8c3c087cd02720a247e48beb162647ac0b583a30f9a1764210827506d2) (ReplayFast.packedGroup 6 0x90c2ec822d17fa4d8c3d08285261e140473d424397ce21fca488de30cce3a3a0c0c89b0bb20604116c70127f20334486418197fa4d8c3d0828513060c5c5ec89e282ff04f40bf86ad074e01ac7aa85f70d46003423d839282ff01ac01080c3027a05fc0c086a71dc6312422f85df0d8a1bcc6288c27143e31a20c0c06b165637320bfc0c300d6008409e817f0d4e3b8c78d85df045a50c46ca417f818601ac010813d074e3d542fb8dcd047e05fc0c0824306d238dc3b383490f424c3c21b830109d24b3c2e8829d173e2eb460b8b968ba330a46298c1718250a762c98f150afe372c7958e8b1c123cbc3628e6f0ba24e62121c4410b7e3144626822923d2314a0c0c76106d105fe44d8972804304e41d380c302fe4fb411b8e890dc21d845f0829d029e00846c58fa2829f1f1c381814f1e9d008609e806b02fe08dc09c86e117c20a1c9f680c300421a9c77188811e822c8c59b8b41143e2cba010c13d00d605fc37083a71d120d24094813921a600c49f6823717c212ac3b38f551b9a18740108965061222d44b686f100d61c9463e90bd18a505fe0bf86a50d5e00341d38fa30d56460c389813d08f605b422b417f848605fc3c48b2b068a04a409e813900d61dc44d088c3260105fe09e83a70302090c09e806b02fe1a9c22f85df1d52087c09c83a715520da2440cb7516c62dfc50f8b6e8ccf3ef460d45df98ce313450f8c2488bf318475c8c4682ff04a409e813900d61dc46e6823f0c9e18744bf91df08624bf44f0876102fd090e09e806b018604a409c83a70ee2177c12183450f12220400a89a105a61da47b9843b26023b8c82d8c491ad61bc4362424384861ab41218079027a04e409485df00d6030c1d38ee3163e312459f8ea90d8a1bc4333821f0186117c5fb8c850f420da43b087651ff2484c36c4bf789562fea333c139004e199a59fcb81142231e4a258b428e9b2fdc61446698cd21d3431f85bd1899090e09c813d0252177c1d386b10303060412183688bbf1a9c30e8b3f23be177a799d18308ad3c6e5e28f1b16813cb62b287ba9e4b07b430d8f329e37321c5bf815314e13c566068a5310f230424d0c979135a256ca1889a093072a744c14eed8eba1b4a771cbc51da72e7c5da8a1f1759373623d800d1eaa17dc2c98dcc9cf72f3c5d486290f752cfe30e8b3f085e027a737c5bb1b29226e1448c3f18a2305444d8c4c9b2b2cbc6288a6102a62dba4c1cf6f13052d761e28b5c8603098c1808e7a9b0f1d747934c63937a284c50890751415308e1ea8a34930b45e44c24973992230a46358a1518fa25cc5c24b1f963e2f125fccbcb178a3bb45e34ba194f2252c5384b279eb23f843de4b1f98e6282c5bf944b168126ae1fd89e293073fe40e887be8f4f1d743d386d092ff187435392748d8b1c8c50b93e6843b1b14737417f8c3a1a9c10e927523be10bc0bf406b80d64fb4542496d8a0e4c3a4b0c6291dc5140e28187150da11e3e604804727e11de6a20943c829f053c3dd4021846e4c4c010406b80d61a4c0358b2b0ef11e367fa8ed28e931ecc95d86d08bbf25940bfc2ad0e2e22d2035c06b0d2e05fa244c32f225d05fe035817f138601ac3c6932912da177c006878f1f8a1ddc6318c2f12c2316a0bfc13d00d61ab4244821f0bbe05fc542848900d61e241a287710d5a4fdc006847b0f8e1e342fb87490ada1cc458f87ba92db1ab403542b385a60acc01849679e2a4de2037c0310a0e01ba2efc06b0db62a141a283a70ee236543c48e43091208c411e8f2504ce0552244d30115090a46084828484871c0c36d87c7052208c40618771026a3c4c1218489002a1d74793905b1022037c857827b1f5e2432244c7c70e06161c2448f270eba3d3c84987ba8913416c40880df0c5642ba121c2310912141c1214489847a08c472189aa80d704f43ca806b0f1a1a747aa417f97f205fa035ca85074e04d409c8129117a2a143c48129068a177c3b8848900d6009c014865f1da501ae09c806b0ccf00bc5f5406b950a030c3ca8789025204e41a2877100623fd4035866691031e241fb825b0709122654285df0f2a1e345be83db091204e409a923d17d512262448c228bbf177c1d38623150a1e241f888808ccf1e342ec8ba11eaa3d345938079061a361c27345df81860e9c542879502721e3478d9301046204a410f8789068a1dc44b680290bbe16cc3b4863d0cce259ca40897e92db1e2401882d31b76099c1c288110db21bc45d08f4d142e2c9a2efc96d0bbe260a792c2d3006236ec36886d70e2e0ab278dc1390f120d143b883db260204a446148bd8c4638c41a2877111793c563b192608ea71d4c29b4f07a73a3c1c7a04f0f88d61ac2737d2df0f790e5636f87870e1e0e549e140158f8e1c0c00a87ba872b4d441ca4a978f8e39ba3c5c65b0f0e1c3c0358267152d1bbe71881450f161b7c3774f07850e05e4a0f45238aee148a77eca1927fa3bbe06f82af27092f6e14391e88adf30445ed84ef17fd0876327821d0add3bb65e4907514813ba66288a6116de2cbc0a98bac9d83043c7604edb81c6098a6e6cdcd169a3caa760d25306653afe91a890c9d6b2a748bf4e27a14614fa21bc43709ae0774309422d845a2d8a5fdd25105090e4e5a68efe845b2e7c5918a5502a6309a114cc5107262dba001c229000608b230ec23f2775)) (q (ReplayFast.packedGroup 6 0x27f45c98c1293430d341f889a68cb31964018422f845e3b224c2ce070a7d260e4a5866b114217941118a7292ff13e4514497981a2163475749738e7a14f24b6c089010a0b624b2c29f24bd24ee1fc8aae92670a0413d88e2925f005c014848124c5036e232913d09fa036a109c2d704260a12496c2811ad911be055846e92570a842d3488f89fa00c209ac6df026a3d744474135832604d2494c5a91191248636f84f90abe14da48bc459123923565588f2c9193189c93641c3838637ec6ec41c38386071c6fc48c381f603cc6ba48bda27a3e041558030911f13fc90d46678cce34e2210c3ad08411f3e44789928e0b0fb41f587cf13ca29243ae870491571b7c15193f1015a029c39a8085124e27a49c28831047a13e436a47a7866a087c3d3489b815a1202447c2ab13d122261558e828df30eb403c831f05ae1a746e146e389fe4f5437c87630dc522061e9858890b71f1c36d90b885131e24387825f0d3a0a223d3c9a71f8244da3c9c69d16a91de631385050ef11e36356800c8f17088ca1d40d586560c6c06a80e48c3b198430e4659804e279a130c65904c1192e32a864a8a07196c28143318f9e0cc23bac76310b51cd632d8dd280bb16ac02e41f58ad607d2105c05504151c5e09787348ddf007c83846e3926624ba362c1c31e8d19a6133936286fb0eb41be4667896634d210ed43913be1e8c10e465790de1152311c1b90c551876226800c8bbf4d9c6dd448d8d2612322e8c965161d14064478f570de24a52246c7950d4e1e443bb87750bd62fba223c5a1214110de36886090f8510860fd842084c30d3c13043e79c664f721d4c3e508790e9e2f591ec868b07dc0ff834487230a8c6b04369a092380a1b2cc0900964fc21a8c1d901c90d2e26c85f6869313a437888b4868f028c4e24345a6ba08f218cc3f914350a762af855d0f810a3643687928513195422341ad8546361c0d640138856004c88c424396de176c5ba423d8e2e1c540724237851a42dc44486b884631b9c17641818f920fac93c4145850e13a404f413182622cba09ccb77188d04d627f92c70c2a1d8c3d691208263176c59b412994d2025c60d40c3941607b45e2406b8e061b6c72386d10eba08da030c9fb0bb627fa010ca2720b5007e00f878700420d1c7188771074e24ec48b81350272188c01786570f16322c77e4021803e1a6c010834500d604c403083a7003e097c3c3815502721dc49808231072622aa030c01f0b52438c1a84021826a04f400f8131074e01ac0108e890d260d241a5869702720e4c018923d00c1008600f8697018604f4094806b0042007c78d8ee90d3a3d549c8800c826304d418c4129803e01ac349839500c31a746e640218d26007e00f83a900c2188c1188347280238c435280210ee2483c3578fa30f8a1e04389800d04f617640948f99133204644648a511b76272474185af0c22186422b856d0c69018609a801f075201843c283451f46057c098838880c304a400f83a90042030c3558fa300c248f4246813917d501865a280608253007c3e286e30041007e09a8129003e4c0411e839127da0d1c3c483f118de22f408f8386803f00843b88def026a04a449d801f048604a41a3806b018604f45fc83a706d23e640bc918d0539007e09a81291276008436f8129068e38c43b883a7122e04e41b28369005a007c75687a71185007e0948347074e0da410f806b0486030c0a281810bb23d5472e807908be3aac75483d317b22f1c00f8a74828b1dc40108129068e3ab47878145054624b474141458ee23ab41a381450dde4f3415584ff1d05090e8f28129826a04a211fc6e50f8e1c0c7218aaf18fd04a601083e7025105fe6dd853e825304a401086ed21a601ac09e813917d648f4144412984860084035823f247a04a409e817f0727263c4bc83db1f7908fe121878900d604a409e823f0a02087c21b83928a034c04121423f80d604e41a2802101861dc411f86e90a02193c4c089b1117626b44908879136914063c68676886f10dc7548a1118ce4a4463c443794160e86639929118c10e4e5c08ea916fd090e010813d063201ac061829d04862ed475c8bac8487090c1c983a11d7231aa1d0c1ed1d7229a459b83d524dd0e4e5978f071b290c66035813d0513090c144829d93f63ae44ff428985123f0c75c8c58851330d49488c3e84872dbc75c8b74846f1f1c59388d5029d08b680a871c83030a246268ea9188d008609a80208263099c9804021827a0e9c0108623047e08dc09e83a700420d1c7448623047e01ac06181311f32060478986ad08f602cc7aa8efe830305e4771822d231a318a098c02102620e9c311823d1c6204f41a38771122e04a432d85071186090c143806b074e00841a38e890301090e1e78b5d079108b650a8c29130a29ea098c021074e188c118823d068e3a2477e822d026208fc11bc6ab0d5e3e8c389827b08f63ccc0064131868e38c43b8813108b20b4c3c08768845b04f41d38021068e3a240358e83050e0606311823f043e06049c68ea908bd06063348c2114160b14538417f92564c02059cb4d125100861d380211f4605b435787130d4a003409e847b0d560e82010c021025204f409c83a700d6030c0bf93ed046e3a2405987670ec20d2418c89a100623734256807908be177c754863f11421d3401f81810bf2) (q (ReplayFast.packedGroup 6 0x110c5c08bc705461cd485893f10612014420083d313d10b4e1c682d319190e3603a8c8f184a0bec220801f082e2bd217dc01f15ea01d4647838d184a0bec2318c8d082f219420b91c31899118e1c682d385f6309403a8c8f08862e044d6846327aa0b4c613446389d221921c6c01f15ea110c5c0917d09d20e3464688ab13421ad21c6c01f15ea0bb464184431702332c1438c4107190bee1768c83026e3802176c075191e1e74612857b093a110c5c082ed035e0bec14f8287191a26b44058c7903264af46c493dd08c639c44bd480b89de48349fd86bc8f3b12742218b81135a007c57a8bef071912762218b8105da300a17dc44317020bb40d7801f15ea0bec2d3821f1882127217dc37f0f3a2f1c8e782fa8f3b110c5c082ed035e1bac40542fb984a01d42218b8105da06bc6478c8d133a0f241e68af50eca0d340c98b4318f23e8427793ef10c90bb603a8c8f06fe110c5c08bc7119629d418682ed255e1bc417d8a8318490bee17692af0de2110c5c088cb14ea01d4647837f178e447c39a87af145e27a42b682fa85db0a1c1bf8bc700ea323c2218b81119629d41768c4d0f3a27cc612479d86fe2f1c03a8c8f08862e044658a75061a193c70e821f05810bb62218b810dba1e74612813505d91e7603a8c8f08862e044658a7506fe27cc5e346b5843e12767d08b42882f110c5c084e909de437c63c42ed882e31e203ac7c700ea21f46414075803e2bd42218b8100ea10f41f8838c80eb110c5c0849d22521f1c1938c4d135a32340d786e70d6a1d541918fad1492034403a82ed181a087c8b746b588862e043e3928e893b110c5c087c70eb64a3c3b2843d07823c9a237c401061224444714443803e3e3c57a441d8476169a20bc25f18cd104614d82d8874b1bb449f846f1c450e6649f907880df0664037437f803e2bd41bf838d9b462d0a1bfc9ad08a90d5e1c686b886571a7c00642cf8cea11ea139c60d257509a62ae88f48183170424040bf817e03046ae84b51abd030625b84b91cc102fe72b8d590982396205ac281065a02d425693df017e159c9b782ce817f0e6405a83ad065a0cac0fd84ad27be0e9422b8a2b0822007c6cc874b269e049c09b80bf0886360ca1b8535005e06dc1ab8f671fe902fe6cb847a816b07ec1d6832b06360cb405a85810aba3dac2cc80790f3a077490140b5817e02d40fd83ad0502355a05fc0b5075a02fc1408d711b320b3a05fc0bf016a0eb40d183fd082e09cc96e80c1109e214440c8fe904d23f940df892c84e70a046bd867b04d6358a060c1df075a02fc20b842b016a068c1fe92dd109e214440c8fe9018209a47f281bd0502135c6a742699aea3c6413482731d3e3b3c73a40c186d603047f28d751e3209a457b8e9e81830dac06081bd04a20a046a7837f1ac5105e3dc9132859f35e40fd83ad063e0cac2b38a3703be07640ee841d02ee04cc3d084171212480205fc0b51af20eb416740b59ae602d41cc84d6816b35cc6bc81fb03460c7c19581331b0e02fc07880e901ea35b472d8dad010a06cc05a8a371c1e144c2b3856b1cae398c215849d10963fc442b900509e60ed435986b524aa391224ec49d04d638fa6c3cd8703f60eb403281771b1717648ee4d87a0be1fa440c83ad03460ff40f891f30376376482f87e91032068c1fe91f314561f943f883ad1ae635e41958087036628dc3a585671bea361c6d08d9d094609ac6cd4d87806a026c28b8df69ae70eb46b94d79875a022c2b18a371ae7077c8994d6d81e203d46f04d6ba6ba115222cc14108b12fd63b687c908852d461f08b5097df0fc46378c411286063c5fa8bef05560a7c0d74c03847606ba5fac47727762a425f7c6e913023f1c4c943919e8a1e421b2c6eb0c9e232c15193bb07224f4c1b24bed98062fbc5f68fd117e92fb66b086a517d93586330800c98071a4c0064245848a08d40184061980601826a9c05b0106153480c489185c62242645c7a10a813216042808b0a79318e6b98d790bfa354a065ce971ada3bc46e080cb1ded3126106801f048d309e70d876527a9305e3ad83ce98270eb474a4c098de615f23f3c76d0dc6193ca3382a3119e1cd44f489271c364e143f3921e97fb088c00f8a8e97f7033c06683fa97f303b4a0c435787860d5a5fbc3c31efd003e7fd88250ba6154c0078df097d700e4034887101e238fa5f3c1d103a623025dcc01917712f860678dfe97b30bdc4574807844e201a5c9c27720ca1eea2e1c5c31b1e139a5bbc56b213d2d760158019048d2d5674d85531d452ae655c89b084c30a7c130486790ce17da116c22d0fbd2d363eb82dc8ca71bac32982350ced22363b1888d08b12d1658082d490cf1e243b6866f10cd0f9e23983e6967f4b3c97b91f70a6d25ee6068c67189a363461245db843e4eea12fc5db0c36097a44fcaaf0a79097e2d1889e81b71a4c3278473051647fc120845901b62bfa10ec25f05121c3ca5987a10f4625ec2b3821c9657193c89049138ac2244a593c42d04652c7e0268246961f2abc2874aa988ce11dc4a6486788f21704234886694e7389c2c942d38cb6063c1698b0101524fc250dc17b15d127f60bd9032869f1b84817821f23de0b72117c34f045d087612f8789051252cc387869d0dc215c458d821c89fb13f48be4049809248b24f3d16915a527862d580da938b) (ReplayFast.packedGroup 6 0x3b8441b885e88ef033406780d1000e3a7c3188e3b0fae36cc0828d630342432a14ac0071d3e18c471d810b1d26033406780d10fae36cc0828d630a9206842158517052a21a43f987ef109a211c247861b09e10a560038e9f0a2e068406782b7057e0aec7328e8d13321acc279841710b1047e0858e93020a358c0038e9f0a92068406885130a36118c74c8e8d085e142c359811f082e20ba08fc2bb05c2016c14a8f1104063994527841717f2071c0e58e15023e3792231c5130a364a4c2178e988887068420b441d8cea312220bd0251e5106860038e9f01a212b40d08ea1097612d474c90c11d350e062098e9c8343068425693bf03420344752838110023a621c0c3811d46001c74f84bd0497092c6b14381800e3a7c2a581a1095a039c48485711d323a7425e80830a2a358c0b9810701fa058c71d8e931b66379402082e700ae06f47ff41a1895a001c74f80e707463a6c08380fd020a016c2a384af1d2636cc71d8e9900fa06843f883751d4a0b9c82781bd082d0dd60838e9300b6001c74f8547020a38ec07e8db300fa06843f78c0b1d2e0e041ba441782c637921c0c0071d3e092e08281c18c6238ea0d0c0450082026628985171d3a10bc70240418a7609ec7324007820604246d98d631c06001c7528109020636cc0878e9301ce1f943f88099008106368408e148133358c04c8ea1006a0634275804f0e62460c289853b013a399415b82bb0cea3124746418d895a4efa04cc4bf09723a649cb8e9a8083068475087e50fe21f8c41280071d4a04246b181031b6600d40868e3b021e3a4c07380cd0382092c74d818d09aa3a6476e8ea3082602644138041056e0e02209c1a3034a385408c910e831b001c752856d0e6206321c0ce6515f23a32125c0071d4a10d42668e7883833a741258e9b099a3a7412581c11d35092e0d08ea10fc620940038ea50212358c02a81031b6601f40868e3b021e3a4c2a6848f1816172c12543758f723a8a0e0ce9d000e3a940848d63020636cc9cb8e991ac226920d0c0071d4a043471d81c1278206820e0c1c1037e092e75181e38f723a5a0d0ce9b0fd220640038ea50212358c02a810d1c76040c6d9810f1d26039c0d0854d16aa3a743dc886d1d2e38541ff837483431f8c03e8c0b1d2e1ee4751800f07cd001e0848d63020636cc01a80e7000e078c275806903c63a6c2aa824b1d46043c74982e70212358c02a81031b6601f40868e3b01ce1f8c0d08861037638520f1c1e31d42092c75180071d32043c74982e70212358c02a81031b6600d40868e3b099615c474e85510a323c8c70a81a11c05092e0878e9305ce04246b181031b6600d403e810d1c76039c2ab81c120b1078e0038e99021e3a4c17381091ac601540818db3006a01f40868e3b01ce12fc9d787e303c63a8c2ab81c110c1078e073810f0212040c6d9810d1c76001c74c8d63006a12fc9d781e30fd220643f287f1204a015474980d1019e33ec0d08e15034a06ec1588041013602640f88e111d3a3a3428982b707fe1554304905b1d2e3a6c1e08435099a3c720d0c7e50fe21f8c0038e99021e3a4c17381091ac601540818db3006a01f40868e3b01ce092c60588611d2e06f46f2811f0702146474e860d256206840d18041078a3a321c0c09d01360aec0d190811d19092e2a88e9d0c1a3e320f1c7eb10761f943f890251d260b9c6b180551cca14ec41382bf0a32068c0d283111d3a38540f181191c223efc2ab8ea2800f043c74982e70212358c02a81031b6600d403e810d1c76039c67d84c51d3615542098ea109724ebc3f187e50fd6302c43087f110763a5c0e081bb037a3a8c70a8de5000e399441382bf0495001e08f80cd0192135c090838114a23fd41088f7b000e182c4ba4413898a3a6c2aa810f1d260b9c0848d63020636cc01a807d01ce41640868e3b037a0f9e0af8de4871b1dac3e289c886ff1a9c7aa42fb95621d4483c42f5832652b209ac135035d0bb605584770a7d004e02d808300250b4e5ba8f8f15bd06363918b50800b10740c680050d1604641768087015e1db4169824508ce26cc8be8dbb078e29f47bf42d38d460014345811905da021c17a8a9113024f742338031053e0b4a17ac8e305ea0014345808702320f9c17680af03460adc0c982b50ca611b4140827f0d4a0d2c1c6418d800a1a2c043875f083a08ec47182f505f606341bf84f7179d0dfe83c85810c210bee351841d000a1a2c04381190eba233c11d93dd08ce00c414f82ed05a73f4c06680e114fa0b4a176c2ed0c9e233c9ae8245125600c2176c46709f900160b581f9015e1bac176853d2236119c6428127048a169c0f988e3121e15842b284731d0e1a947aa800485db1a9417d893305d90bee11d8c0085db1a8c9b682fb03f202bc0d186eb056e0dfc17683e70d4e29cc433838d9eaa379a176ca850d464db417d81f3015e144c15b837f0b4e238c17a887304d61a4c03a89eb05da35ec1b48dce85db4a0c1b482ec86ff049c12242fb88ce1944a3142ed9b8a19ec6d9400584fe09ac00242d3a0f245f4236859a80eb0dfc5e38443170201d450881ed003e2bd47da8da3034e0f4c5a181791e0101d62218b8105a60dfc5e38075191e29d418682ed1906007c57a92070bf6100414383d308250b4e1768c8305f60b4c4fb8c8c85a70b4c05782fb06fe)))) (q (q (ReplayFast.packedGroup 6 0x35f41e082ad0d9a0adc4348e9c81cf033406780d10fae36cc03e81051ac600d40858e93000e3a7c04c8ea30a9206840738e651e52086c15f87e505ce0b843f88ea51d1a21a404e84631d39020604c80410ece17e430980071d3e0264751808101fa36ca040c0410202068c09180cd03360f1c746808126fe3a5c17580991d4607340038e9f0496001c74f80991d4615240d08035262d04060038e9f01323a8c0d081011b66046c71d81051ac618b4750818502c237940f892eb038238520f8c417102507060858e93020a358c0d082bb1c51061604c8ea30082071c0e581cd1c2a379474b837b1dd5046e04c8ea30223001c083c6311d3d04060038e9f01323a8c07ec0ff0381026602081a1000e3a7c1c08e3b0222026474c80fd1ac62fac01c87e30fca203c3f881f11c2a041c7489027020236ca083cf8d020e36cc1c080470082046c04c8e9901fa12740d080071ac62fac3f18847030a3a7c06485f922823a7421a8957270e4b4c73e41f181323a640d08007070203f46b18beb0fc6211c0c280411d3e0334091819d1f7e0dd2083c0991d320684003838101fa358c5f587e3108e061471d80411d3e03340d284131c2a3a74091819d0bf2450207ec18501320e0471d8041019a03f46d98107034a38540918409033a010c0a3816d1cf906161c081f1030a03f40db418583e238540d180991d3201041c08e3b022206840038e9f1ac62fac01c84930fc6409c6d9880f0203040474983ff1f1a3a5c2fc8121030a04546f241f18346026474c8041070238ec08887650ec21d9c0d080071d3e039c0678cfb03e2358c02a8beb092640946d98101093a028c0528e93295236947468e9d0a8a50620f8c1a3020f026474c8041070238ec08881a1000e3a7c073810701fa3a4c6d9851b1d221fd43fc88191086422c75287b921123a5a04cc09900e6358a088c1bf037a3a5c0908de481330e0471d80071d3e034414a8de502223a840c380991d35061e2e7800082230e0471d82951bca06f403280550082001c74f80e712123a6c2a3811102023a4c0c3902528323a3410c81f1010601fc74e8e15024629720f8c065070238ec4848e9b022204047498055052a37940de80071d3e151c0c3902508ee01941c08e3b12123a6c08881011d26001c74f854700aa302c3f181f0852b0e0471d815f05290e061eb8e990192034406788dd1d2603343eb8db3020a358c02087610ece06840038e9f19f63ca43f1902d0702144c28b8e9d085e39ac359811b009e00c440182191cca3c4474643d78192034406788dd1d2603343eb8db3020a358c02087610ece06840038e9f01ce33ec28d90cb056e0afc732811b009a200c37784230cc243ca1bac5f907ad0aee02087650ec21d9c0678cfb056e0aec1ba441d832a17e430683d7a2823a721bad4a91d1907c66b181878342418208fc01f028d026621684c91f0d01060208ea1013236cc07f81f11c7502661eb8e99030e0324068811f019e0dd471d88dd1d2602646b180411d4206840038e9f1e52432c3f187ed056e0afc15d8847108639947468fa713323a9435986cd222e3a721ebc1870192034408f80cf06ea38ec46e8e930132358c1c0c1a1083a432a0c3c0c901a2047c06783751c76237474980991ac606840038e9f0a26145c28d8e9d1d324b3435981871d4a152c17387211e521f8c42a86fe830f144c08f80071d3e145c74e860919f6061a1bac041052b3a840f8c00703c718cc74f409980823a840038e9f020a01163198e3a8083047c14a8e9b098a36cc0f880451d32001c74f851b020e3a4c0d080991d4a422c42e87f10081026602d80071d3e151c28d81e3020a38ec0838e9300fa302c3f78040808b07c42628db3000e3a7c02284db013207c426d81071d2613146d980071d3e0a5474d81a10702399429d87f91086422c1ba8ea4870307c426d81a10cea00320f8c4c5052a3a6c08f81111b15061e36493b4822336cc6b18035000e06840f0844302221fcc409881710b20c2479487e300fa001c74f854700b6039c7c685f90702145c74e860d1c2a06940dd81f1030e0f5c430438181ce033404d9119070113f679487e510361f8c41280350a363f547de8062898b068407e80ff1ac638ec830811f052a3a6c24e8e990fc61fac41d84fd01fe38ec0808e93000e3a7c2a3805b0342039c26c8b51098a3a5c3dc8ea50aae3a743518d848aaf0b9c02d883303ce3bca27ec11f052a03fc24e8e991c76040474980071d3e3a6c2a3805b03421c8475284d903c613161e983ff18161064483449d81fe38ec0808e9301fa358c0038e9f1d36151c02d81a101ce0344067803909c201a433c87e30fda40944238843093a1c7c3908ea50f721c7474b86b3037e4e8488b8e8d0d9a3a7224ec0071d3e03fc71d81011d26151c02d81a101ce4b1474e886d1c2a01fc0dd8c0b08ef413474b87b91d490a5608f80d119f613445068276823f001c74f80d119f63a8c3168ea1023e3a6c26893bf09522c6c341411f819a033c06880071d3e3a8c3188e3b0fae36cc0828d63006a042c74981a1052a3a7423b857b023e3a9417391091d3e146c74c8e93083b0adc15f82bb1cca3a34028841c88ef0a5474e80cd019e03440038e9f0c6238ec3eb8db3020a358c0858e930a9211dc15b82bf057639947468af913323a9435982e70e42) (ReplayFast.packedGroup 6 0x14ac70a860d1d3a41f40808513008103362b580e4810300d474c84c90049018e74f80010c5a3a8201ac0011d423a7c0a880631c76059c003800f004a000422080631c7605646f28ea11d3e358c273803510e2159c3f18ffb108e107470a882d06d63e8c00f83db234e046c1b340638002078c750404580f2358a000c02500c6009426c815f1bca05ac71d8e9f02da358c00085d31d46151c07c80250bb212b40038e99007221c421284e10fc61f948128ffb09fa36cc0228e15036621b4703818927f1011600085d5037a015407c807f022a20b43ea83410c9219fc9d88372806b068c0da8160804b00d4012816b1c75009601a816d019a009474c8111020e03f407384eb008a020474f4107804a3a64003851327f236cc28d81071d3d03f65f680251d32046421280fc823300d40b68d63004a3a6401c80f100d21f9440d85d91f7a116a088c03502da358c06680251d32068c0888e9f023205862498db28233039c0d181e1000e06cc70a818500fe06ec5a8816d01f2001c67d8d6300aa00e443890270fc60ff42ba886105be0c2c749833305a23952088c1e1019a00d4003816d1ac603c408c8e1502c204443f18847030a3dac2c9859b1cbe3a8c2ad8e9d1d36144c2a7418591b625a2088c0251d3200d40b68d63007233ec088806882c306dc08cc0251d3200d40b68d630072068c67d81b31b66041c04d87f3204a3ca4088c4970089041e00385130a3247f45f08a8d1d39033601a800f0bed011601a80251d32001c07384eb141e3a7a01ac00f006900960078025006b3a847d18f54804b00d4012852f001e17dc67d8e54804b003c0b6802507460f842fb403582da003c2fb85d9004a110423d80351d3e0e8c34f85bf0e5900d634f8592804b013c0078cfb2046009401a91f70c9a489c3c18f551acd00d600f9372804b003c027842d08fa408c01a8027004a4db434684a4806b00d4007804f204619bc2168cfb244e1a1c2534035801e013c811842d08fa00c401a804502ce38ec351838b100a041c7514045964e4e5c7528ea1040610b433080450d460e2c5f88ea30c5a3a7a022cd631cca144c749930b103a1fb46d988430a623e9c74f4035801e068c01a8e15121205b40af816b1d46358c6f28e3b18663ac43f480f120ba399201ac00f009e408c0438119130210b423e86e9006a06cc3498270806b013c811842d08fa1ba400f9482801f011474d8111085a003c74f80351d420334316838b1d4504460078e9f006a3a840228e9b1cfa04420a8c62d1d45041686b81871f0638ec29581951c29011601a8ea1001e3a7c25a80cd008a2fb2066c035019a39f4750800f1d3e04140888e9a820b033401a8ea1001e3a7c24384e70c66059c71d40cd895a00d4750800f1d3e001c235846109ba13246b18e9b019a36cc09b93f8819b0334022c5cf1bca056402240cd9e521f8c7fd81051d3a18cc3168e3b1d46056413980cd1bc9048ea45853882373afc0e980e503020802088c6330c5a38ec7cb8ea2806b17c401a406389a23a6a01ac0630a2600d2031c00f1d3e171c74c80e70b6a05b46b1803910e21f9440d806308b603f674d84270ae23a72073c4bd02da358a01ac5c71d32003c74f85b501ce3a6c0b685711ac63a7425e803910e21454213803481cf171c74c800f1d3e16d400384af084a04dc0b693f91ac636cc01c88710a3600d688387e4801f001c00780351d32039c6ed92311d363a8c07e816d09d62fb42e983e681fb3a8c74d8ea10962172c5f640e7806a3a640738e9d084e003c2da8007095a137c750813727f236cc01e851908b6210441e88250fda3ca46b184cf02b63a6ca348de481cf003c00385590b2a039c075c4df1d41039e0078559006a176473e92470b9100d626a803480831c046d94035801e33ec01a400f8082003c74d805d273d003e020805d1d4216d40078e3b01ce3a6473e84b10c5e03f475185850c5606e40ef81d903ba0e0c70a8de5022a173c0a8880d107e0442073c0411d4211ac23980eb02b6039c6b1410589720402075c5251d3a15342988db51b66003c02d80411d42144c6f285cf1c7637940de80eb025604dc0bb827b05023994749803b0a760afc3f987ef1e72401c60582e10a563a5c0c68e8c819b14ac70a400f8082003c4ed80cc8203421c79440cd9d423a6473e8f71032a05647518e151bca17347c28edc8083144c02040818d2a4bda020c5c71d3205b46b185b5000e05ac2f88e3b010213ac2ad8d6525ed003e289800f02d6010471d400f9d4201740668e991cfa03f42668ea100ba033474c8e7d01fa161425685c90b6a3a6c0808de515da173c0828ea3001e218c088ca850bd904167b890ee8203056471d862f1f163a8a07eced11d3612c45f685cf0b96379475181dd153d0336750846b08e603340b38e3b1d42001c39f8f6b0c5e3a8a066c00719f6358c0668e9b01cf12e400640cd8ab6440a04cc4e31ac501062da800702da171c6b18e9901e2010404084eb0ab6426a040c0f1008200e403487e51036018c22d8e9b08463b42020c039095a132c0348e9b0fca206c0314035892e164a003c0991d46001c0888e3a800f020404c8ea3032a38540e3804101ce083c06680cf01a21f5c6d9807d020a358c01a810b1d26001c74f80991d4615240d08f2904361f9417282e705c21fc474b8ea51d1a)) (q (ReplayFast.packedGroup 6 0xf94a2f807d112e064c90d8d4b1bbe25841e687bd129e07d4366832480fb01fc03e81aa882f007c24286be8827038c4bf44118e462b1c31a40ab8dbe14dc2a080ab077d10264f781ed173d0fbe0578a7322350f9e50d8a9a876f414416e42a1805e1b8432e82a1076d0f5e018892726190f4646e81b6877f022c44743b78da64ef436b43a79daa3bc41ff8e48874725940d743818b923f3c22c40cd83a603321bdc4cd16290dd62b88ed10a71033e0679052868f11ec240804b27d50c563578b50860f129c254802f1db50bae0fd8bd085bf007c56c42d190122c22166c2cd003e1e447b68792859b007c7b683a68577007c10c42b185f22f62152c83107910a5634e8074822b064c08a427385c2081c80942718bc22a1a0cbc6e1032d037637988e111423f9c39185a10b4a03747474255880240bc184821f239a0b5a073c0e7156d030621880c08497012447d4007897e001a10cc8bf15f5083e0eb8bf683e31c449e2419f9146067a0f1c2051129073e3af8436838f1d743a441c1857e467a0dad2af03430a1c79a4199806e23b44484197926a113431e8500831b2f6c1e44187a50e22aa0c2c0050fcd05c62d488ad283606cc9634167956249045bb4161882a4d520add179080e2f2a0acca210882221a0a8ca3118462902094c12913fd04d653c86f314f5047e2e487670b56222457f411b91d62bea08cc1591461039e0248e4e817f1d7ca1285c8815b007c55f406f8ca219da024c7c7015a04d405f80ad009201bc397804d1891012605f86e521a202b435180eb01ce01246bf87a50eb63e62024c0ad0d4602fc37290d101d61ab469e86e5009226ec29b40e78dca4344049811e80931b942c589bb009214fa05fc6a301ce02fc037c6e509fe259ca0f93f30daa01bc0cb870702e22abc45240bf8dca039c05f8dd10eb651ba05fc0e70236046454280be82331ab437280ad035e0d3408c895107e22ce43c4858910de0f449408aaf136e10540cc899f0a7a14dc23280a10062085c8424119869a1b9405681af0eb249845e9861107920fbc3dc8aaf09121d1205fc6e50236046429e85370096110464280ad0d561ab434b80e712a200348fb92ed09022ee401785af0ba2185c90d88c91baa207c55a85f71eaa1d140a88ba1017e2b3c3dc83ff1cfd05665fe8b4082a32f244a58bc482331aac356811b01ce1b94056858f0e821cc409a89510232438c2d48aaf0c2e0fcc0cc830704aa05442e3898482a301742c841198ada1b944978aaf07e6367c08c411f9eba184208dc6e501ce4344049860d182e36fa08ccf550c69039e07384ff0dca04645b384f7011202b43d2875b14320f2c47c82a5155e1ee463f41198c1a1e943b8809281cf1b943d280890dca1d643ad875517a6039c29e8fad155d039e3ac921b0ede1dc430b8199270d02b63728119015a2f543e3887d1f7227c419180e705ba0b5c053829b129e2abc3a240e7815a1b943e387a510fa3ee44f88bd50232039c14d82cd113d039e191875b13e21b9416c83c9014e1d2c3a28587106102b608c86e50c1a13dc073811b015a1e9208dc75b064623e41e583cf1106029c2c7811a815b0c8c07384fb01161b9458082dd259202b414f803081cf046427d84f70c1a022c372802b00320d5452288f9079e220c3fb829b014e0b7458787c7003221f435680e6823304648e586c10c221d642d7811f015a196208fcbd50dca14f44b98411155d046e37282d905ba143c14f8a4e82331b8c00f8092822f1b9c0c98dc71a961f1c3ad8323038a44ec6b488310f720d1c3a24115927a0f3a088c29b074901960db940502060192083c23b06c904160bc8b7a82032ce43e386e50e8a24ec71740fd80a211fc2f7848281d700bc00e824681d303cc7888037201d039e4aa89ba81b30efc5444099a50635ea040c7c922b5019629993e11c71018e351800c808b3a9c6058834808317e4288403d847a24da01ac0e91029009635389c4801f1a5c97b400780724eba000c025095a000401a8e990082003c0d180070a2614a46d9803d01323ca407483b6800f00040208559000e01142cc4047964a279a022c00119f6125a007c0410002001c007852927f1003e0128045006a3a640128001099a3a6c2568db31e521f8c41284df1d423b7475187eb10761f943f8806500821564003800f1cca011c2cc8513219614ec15b83151d26243c25081d303ba4a22023c71f0e821cc47498ea505ce26e2007c025000201042ac800f000e0134256801f0d4e1ab40a385990056144c12382b721950106000802501d601040ad8d63006a3a6474e84270002009425684cd1d3615340238db31e52146408087e30b96211c75184f10aba077413e40479d3a009400084cd1d36153401a8e99000e01040ad8d630072015404184ad010a011c0da81b31c76385407893af0c5e06ec3f18ea310c215740ee82df01c9011e023800f0082045c08f40419d3a00d474c8001004a12b40038de509be13342718ea11d36358c2e78039008204042478db3109e214c9fc8f830fda144c29593af20fa385471d85f9039e4aca020c0351d3200e401284ad03460ac46d981b5036638ec70a80d9275d00d600084d50049000674f80011d4218cc71d81591bca3a7c0008ea10c6638ec0318ea3006a3a6401284ad01023a6c2e784dd1ac6041486b85f91f06) (q (ReplayFast.packedGroup 6 0x47845868511038e1f02069ce0d068a153c010807d0d5a01e425681fb003e01d40fb81e10f921b8405b80d308361ef43e0936904ea09ac18d8a370ec2116c2b380010132032c2a181a1122a00dc177840f0232086c1ee829d032a3e5214ecb7f04462a6a069c1fb0dc202dc03e8e0d068a153c01086ad095a01d40ff81e107d60f9482b80d313ca1de40d0829d259e1b1c207848312323b7c133867b0001103e9f38b5314d10a76706807900fa1f2400f829d050a27e43fe92f0853b416c36c867116be118a010c6ad00f207fc0fd81f70f922c5c5d9855d23062a3444e829d0abe1de43dd840f27660f943ae86e10db212ac01082848a9f07fc3e486b10e061b6c8a1854f053a3d7a1a2c07d0d4635ac35286a700ea0d142c989c5255e22d478c84ab259e000433d8f048aaf1ff4241c87b090636bc6de454f8db6390ca0683e520ae1c12299c2791aed14be36e8e848a431efc2b587bc8a371ef43e09095038f140c0e340bd945a4c4458691a306361d848d680bd28dd0d1e4dd834682ff3fd40bf45178f921ef419889e4816b02d42104511875a14448d691a28a230eb451b9310804b0c3438f80250e5107060e08362888f1dec223446388c62b12080c7410e620402242c04901ce024c27a88f90c550ca61949334873f0a2c2fb43158bd6179c61f42df85be144462d42df8a1e0b7c61786af07022fb216fc2df073e4aa216fca8500ea0b7c5ad8c2e85bf2a1403a82df18ca0c5424242df950a01d49b282df14ca14448988c5a8a231a94287c07d00e913f627e807d175913f6287878909fa2eac3e286af1712258c2ec8a868a1f146c5d2850f175a145c2888ba7003e122c55089c71471145e2888ba70a362e9428b8b8922b22e6228dc50f0d4a2eb2288c69b0a21145e3578511975a143e6d38b0289fb1a5c5d386ab1fa22eb2130cb3b1f422ba206fc0df01c60fac3869094846b223411a826089ef1ba492c407b8eae1db48c2404580f6011210dc07b0435082e03d820a89e301ec7ed400b80f6002a275c07b1aa9138603d904c893301ec24c44dd80f64c5a26dc07b0fb9136603d87da899f01ec3fd437180f60dc2265c07b218d132603d9096898b01ec3e844a980f6413a253c07b10c1129603d9018894301ec3ec449d80f63b1a247c07b1fb90bce5348c6b15ce3184353807b0c9e0c342008947037e26245f68729142e489407c85730de20bcc60d904f255e22d459587f1050e13a462c8f350586087c8ab8e1d10d630d20dac57b145e0d24378821f036912268e9834883af075c0ec88c085431aac150445985421a9463842a185422d6c61e81a10703179c9c842a196b61f143c081a1054209c461543158f8a1e042f38a8685430684a11939084c72d6c13183150342007c1508ba3154a412c51d42a1803e0a845648a590d36271c61c426384c60c565dd80910bb206845ad8c3d089e2b8c2dc426396b6098c18a81a1174646745d7431596b6198479b845905431e0455381a084c71e040d0801f15922a9c55241a18342098c150831518f90a860d0826305421e32195c95317790a86350832b17fd08de19c8236852b1a8c3c6426384c600343568db118ad098e1318b510d223f4463b42638d421a3429041a180fa0682129cbdb00e906862448bff0342123c1298295043e098c7c78b7884c71a9c63982a311d244dc62088ab062e0a8413188e900ea22ac60f82a3132e2284a188441187e17c41c0878e852b40bc24e82a316f1094e24481a1091e094c14a449da05e3e845bc8c4116750a5624e8c731d5201d48178b791f42096459d4253891231ec5ff8253050e0a52129c489091e2ffc24e8c73043e31ec320869d00ea2284379872528e20c241298c1e893b31ec349807523d20a1c7c78b791882124e6d18b3a8343122424984a117fe1a9c2448a6d177a12742478c73183a29b411181a1188112867b6848e893b122424784a1093a1a9c5368c7316f22ef4111830d1f42496c7548b3b18f6087403a449d891e128435384a511a21272252cdb114c50a568f48294894312242504493891e122424984a197fe123400644938d4e124c639849d8d3a3f44636449389262a1453682231d520a52249c3970f122c342498a6d09da2de2249c8d10d3a3f44535448f8912007c574848f0eee2b52247c01f09121e4457444898d5e0f82242c6af17d9120e43d8c0f057a39b223fc6850d6111f617e808911e6250223bc7b30da1118e7c78b6288c3397437980d888b7189c46e4459986e2a1461f87cd075e1a6c61c89c714b23a540f080910bb21abc8c78bde86a315741a841f5a80607d2221c33906b60d262bd93bb088221941a48722886f271c03a443586c640348cf442d90fe07d220ecea900e9105e1af87a706c507d6349807481072b144e68097144901fe36f84f912421b4203dc07b00fb0b343ca407b803e1214339807b123e01f46a0889680fb020c03e899500fe411c4c6407d810607d4477807d1286240203ec08300f907d60418da303e906b60d687c70c0a3d4a1d8c39f1d850c9670d82a306aa0f341fa803c81071f143b583250f4901f645981f480f701f403d8995003e12146eb8b7312ed01ee00f807b0762020c4628abd116623da041c0910be601fc041886b1e7a257a192c01f090907d600f88d680fb007c20b88d700fa22cc480407d8f92) (ReplayFast.packedGroup 6 0x33640008c9f19d2346468e8d21037e151c275415799b2000464f8ce91a3634746908205084a017c2a393310416349c08987b902ae34942e98cc682ef1d543ad815f071102ee0ef817703ba07640008ce9199e346405d8cc682ef084c69240d38eaa1e7c0bb81db121a0dac66c8001193e33a469180f101a60bc46938a4d0c6634820b0c4ad04fe01e464f827519d200dc03687e50fc209ac00082050d5a086c08581e106121d543cf876b0ede01f41688b0902c203841e980c711aa0adc54e822b07321014769421b8eaa2e1a109c7550f3e24120efc1df19b234943188d2083ff1d5458940f58cf2327c0008ce901ea12dc82e8d1d0fc61a147f98ecf1a4d05863aa879f05ee0be43de414982160802069c20502920db2056c27f0eda1dbc3d18c9f0e821ab4690800d098212f425b8d231a36347423d84c7093614f2031cc9b194a19ec65740259a4212dc68e402382fe5192006c3e1001a1234056800d03fe018c5a8816113da008c06988cb182200940b089ed12862e2a012c56f0859008e52980d300462e5c031802516a1034e0b089ed128a034c5b0800d1b460d8c58c821f17dd034e006869302c227b4006800514a6018c5a88023172e01d41098c11205e087c0698946825f38740978232842705844f6800d000a294c031940316a1034e01183b504262e443c4816113da00340028a530dd21db40318b51172e251432793bb1c3a2aa45f487691e86167c31980d28427008c0318b5102c227b40068005116d05867c7806316a2068c5b0800d04262c6410d8a5318de0fc43c48c41134230440b0828706ad05863b686f10de61f0c03a864d02c1086e0318023172e2e745a8421380c6008c5a88b9704262e745294213801a0cdc3758023172e018c5a881ed06ba087c203836506123044349825305ad07fe7c78b608047008c0ff8b608047008c49241ff80462afc6d18657163107ee07682bf062106b603e8c47035a1aac62241ad80fa311c0d6807d188e1f1404c8e35095a1764006807d188e1f1404c8a86838f1f343578781012217643528a87001906c60d8807d18a2071c3558c4e838f01f462887c50cc2026461886af04e200320d8c07d019a19843578381001906b6357800c832b09b469141818112022c1dc4167814a06c40db40a986a652ba051c0a50dbe0efc29e858d0d6100f615186e101460b6ca3c8321047200f4613808b064900f615186e101460b6c11c94790642021c01e40a3810a028c0548325007b063c0c5803c82631ab45f040fd85ea06b203fc6dd0c9e1db462082ab18de063c1a6912910de0fc404c8bef14a201fc07280a502fe04cc3e740d98a422f3a065c3230dce488452440b7811e517204cc0b70132368c06c40998f0202643c48b2f0f021e2406540d58eba1d8406a40ef811e468a071d159183d03763e48c1281b31e043c38075003e2b7c56980dd043203bc5788a1f158a036451290750bca1b7c071825f15d1038e3ae875f22421ecc6fe40d98f021e1c03a801f15be2bc450f8ac511b21e24547877301b21bb46048ea90bca087c07140ef803e1e045698adf0eba03bc11d86eb0d4e19dc55f84411f3903be3c080dd003e086451280ef155a0c343538e3d157d03be3c080dd0f0e01d43b080ef0dba2daa077c01f144a179408d86450d720a1ca37923e81bb1e0400f80dd0d462bc206ec01f0f022b4c04c939115ad036654d833f0b423aca06ac9a70f6a25aa069d02f234a16e2066ceb918d1032e7de8b3681331e0404c80d3016e033452b878700ea39740658139003e011c3c48131066e0f6c06a84fd186a3aa410f822501ba036437080e323a2090a071c75d0ec244dc151938528fa2f3a06ac781016e032c09c878700ea22843c080b7019604e400f80470f1204c419b878700ea1dcc2db8eb281a71e0405b80cd14ae3d5403c80cb0272007c02387890f0e01d42ec87c9075a2d2c18f82eb18263f241f2806103c2090c754834f043e084c14289f90dda4e2c33440cd8f0202dc0658139003e011c3c3843681971e041bf40b78f12178a04cc7812651023e56183e523c2023c3e481fb0042007c3b0946f1f2a2cc42888b4b051a038c31382af1b52006c8bd408f87ca07fc0fd91ad00421f24047876128de3e54513819d00562d2c157408f87ca47843e48deb0f7a30b406640338f021aa4048869b00660ebc35586a50d5e460c13b800d012a05cc1ac40338fbe0244460840b2756252482b869b00421aac1168569006605cc04840338f021a94357800d01221dac3e4801f08ae42fc96a80fd13f1008601081ff0f0e1f2438787bd08160f9473988a90caa06040b38b1280430eb41a280210d5602443578095230605cc006871306b100861a2854f0d5a01f40ff81f700421bc411e89b51ca6256a010c3450a9e008403e86ad00f212b40fd807503fe1f2406980b7043e09d4133888b262200cc4b68d5b13ca1de47548a0b07422dfa019c00101de4c4470681ff03ee1f2400f83fd01d62d740ab808f0f7a1f043ae83670da602640658c4910ee00cc6f683ab051d023e706808f0f920fac4f28a2920b63bb446a40b79c1a01e403e83fd0df202dc53d93e71aea3c6473a87290df6301a05bc1fb016e38340fb81950ef20354988821a832b07ec05b8e0d03ee06540e390570437155c14241c78f92146a0cac7c907ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4e45e240f3815a1e7ca2c40ed815a34343908d270ed601d42568ce906da1fac41d87e50fe200dc3b6876f01da4cfc0898a7101e6298407a8cb7286214ea079c7b901e634942a484ce81eb02b468687550eb61e7c1c38d190a421efc1ff81dd01e9044e6748037015a34343aa879f0f460b7416b87d31a3e151426e81b901e6346429083ff01eb1f5c66c40f3a8d61ee466381cb1a4903b60568d0d0ed61dc4172830b1a322ab41f88f8f169d03161b687ed108600dc3b6876b0ede1dc410c8c531912088c88480c52862160a036c76b0eda32243b787a30ee24b0c8af8d1b0a821d32012c0bb000e1a240124067806e1dac3b8872104320b9c3b69109044601f464440258d3a09b40124063a69a33c2012c0250019017e67b8ceb0f7233d2022c77f14d1001e03384df000d00262af855d0f75001e0318067095a001c004804519e613542668d3500be0654682405f806e02b468b92a10fc6209469c8425204a03cc02a82e30332017c264836b1a8e044c3dc8d450aa64ea42528647029a3332022c067008a01b2069c10d11e501b63b5869d059a01d2022c067099a018c03384ad000e0024056876d0eae1dac3b787a30ee2135407a80ed07b6034c023806d0fc620944e38a5705ba0b5c0818e5f05fa09a43688461008903b6378856d0ed61dbc3918e5c80c7019c003876b1956133465280630f7201f465685cb131e0c143178c9680c7019c26680ed0176018a076c0670ed601a634e850e80cf00243b6876b001a4414358867901da32ac64c8067194612c4652855b0d1201a2033cc99195602b43b6876f0f4611ec29882dd00cd03b63b6876b001244143588679001a03b42ad81570eda1dac00491050d6219e4076855b2182003400391050eda1dac00486b10cf203b4342868902ba12fc0a58cff26723fcc3f1930a82bb156c02a80ad1a2e351c68280f305ce078c0088821205232fc42b81032682126c2cb8d3f1a6a144c80585511a1612940dc888281db0034056876d0ede05740b08176817709b464f4007800e137c8828007800e1a7405d80070cf20024056876d0ede00340ae80ed195605de68b8d39096634d423d8531197e348c008826d1a0903b600680ad0eda1dbc0b08c9d19423294172805b0962328c23d85250a62144c6538c930a9a00ec07682bf1e7206fc0e68c970ffe32b20b0c00d015a1db43b784bf097234cc689847b0a62144c65e82bf06d1057664c8cef097233ca0abccf3097e4304676414b815a327425f8d108177001c3aa879f0d0a1ef2034c0ad0b36164c4ea810300ce345c6828011197d019e00685eb2335001e3aa879f000e1efa022cd3b1a8e34dc6a484252021001e00480bb01ea15b43b6876b0d6212b426684df02ae001c0bb814b008a03cc03487e30fca1fac81288470fe220ec0b080f30a2602b43cf841f0aba14ec0ae82e500ce3374658852919be44646a985f90c45057628987550f3e34a46958cb9084a14a4696854d223213cc2fc86b316ae278a033c76d0ed61dbc3b883ff049e019c27e81a30bd2030c09cc223155901163b580ad0eda1ac428984df099a12b400480f51946325c6508ca5193203dc9c782e5037e04e402d8425192614a4653854d1aa60114254848f109a211442b92dd08ba41d4279414b801203d43b6876b0d6212b426684df000e05dc056814b192e328464c938f193e09b464d81d9107240a48a5815d19290766172824f03f60adc9818c9282971dac3b686b1099a12b42b680f300d21fac41d814b02c333bc6758cd3037e3a9c278872282971db43b586b1095a03cc03487e31fe602b43cf841f0296336c66c826d19aa452c0ae8cc082971db43b586b1095a03cc03487eb10761f8c7fd84cd0eb605846948d2b084a34641368cfd0332128c17183711a62044c0ae8cc9093a052c295854d19a234b430681d90fa639420b0c76d0ed61dbc17283ff00ce13f40fd81a30bd2058406184090cc643b20bbccf3195634bc69c8ce101e60b940df8069099e1fac2aa854d1076351c69f91510fa6342a0b0cd291976019c12781a3056e454a003c0ad09be00246888c9d1a2e335c6878ce7000e1f8c7f98d0d04da33e48a5815d198903d607a8ca3007e32620abc1e10c3215b431c41398ede1dac3b686b1095a02b43d1808d057e14ec16e87f3204a3ca452b8caa81771db43b584d50d61002613c80091a36327c3b6876f0ee2135416789bb0a2602ec07582b706d1002664f80090ed61dbc13380010272133400684bf0bee348a09cc0ad1a1a03cc693876d0eae1d543b5949f1a3a12b42514009815a099c09c87550eb6343464f80011a3a03cc01c82e30966109400692a10d3a137c3f187e51a46209476e8d250f720e1468c81570fa63424837800906de044c8ae8cc682af348c64f84b3007202b468680f31a3e153424a84cf0372173c26b8cc682731db43b584cd08fd02ee68d8531196d02b613a80ad027202ec3a08bf081eb00e401b8cec815b02b413f8d20815b0a0405d800d0eda1dac13f826b01ea02b4358413981761d04113934e816701f405940bb8f4602ec09c827513e904e613f80bb01121e8c3ab808b0dae1d6c75b8085002e009c3b6876b0ee2091c6848cb719d21a7455c82bd1fa222c2069cb7d027102ee13a826b00f209fc0b084ad0ed61dbc069834b09a2137c05d817702ae) (ReplayFast.packedGroup 6 0x3ec63e857f062a026461f800f272231cc0028bf514da2ef480d8a2f110a18d207dc0031bdd03ce2bc800c818b4e44006406d889e0032007c00f0d560312007c00f00da01f45de406d818a1a8c03e801f15d2280c00780c50e3e31cc1958fb505ca01b461f91db086901b600f807d140631cc7da83d301e62de457480c500da29b41118261069a364c20e406d94063ed41e987c7114e068493f806c81e7007c0798ae9130e0682079c0c500fa03cc63983390d2e01d462c877b01eb42cc75940f38d460312071c61911010316062845900fa31f2062c0e3001e06844c380c51779038e07981a101c6261c50140e381c603ce0f681a10afe03cc07a94230c75036e36e80da818b098c06240f5a322178462c40f38afe45d2076ce4b0019038e15086a5140103163528bb6804b000c7a9400f801e01f40628f370049031601280c518fa292c0628c7d16f2038c3518c7281c729b400f84ed15d103160d080251c1a1bc44b840bba26229b2056c099161901ee353800c804b0094542800f092501b6071807480cf456414a405f8d4631f2012c01f001e2a14574400f8542003c3528c54801f0a8400788df0121003e04a8c370d3e071c61e400b8cba00ac155835301524f4c8d44003800601e4991800f00150046084817c801f000c3b5876f09ca17da005c0030506348a003c1090abe239a001c0112646002c003800f000602b43cf87a3277e1d12007c00f000f001c006876d0ede11ec8758024800f001c8828d38800f1dbc3b687a3125e003425b90eb1a86000c3988d470b1e001c2ae87550eb61e7c3b5807d0a2e04043de883128261a5c682867b00e9001e00187550f3e46840034025a656199a007c00f000500463568002800f001c00180ad0f3e1e8c3a286ad001a4efc00891052691004600186ad000e002e3b5876f0bee32aa003d325000700440b4800b00f602b4003934520be1fac41d8011075a0e6c03680c5004a000c05d805f0e42019c18882e305ca341c67e816f0f72338a033c07d01d9017e012800b00220e6c1d68007000602ec05680f500f64d1482f87eb10760314681806705c60664188877d0f2203b2001c00b015a009407a800700f64d1482f87e50fc21f8c0368055018a0c3402f80031a0606646d1908c800703140368007001601ec056934520be01543f1830b000615d40f384a680071dac005800d015a009407a869d000e00441cd80c500da01ec9a2905f0fca1f8402a87e300be00dc0018a8500ea3354079819880070c34001822b04120d7a02fc30b19a633c41ff87210932017a07ac279002102ee3b5877101762ab47d08b0681e7001c005800d00da03143be802519aa0b8c390807b015a4d1482f87e3104a004402a863f114219f422084870a8e3f5427384a702ca0534660401180da02b4003807b001600340628025050a1a74056934500aa1db43cf87710eb2417c3f187eb107603cc1fe841b29123f2421081f71a42000439082e31a4e0c443dc8011056e34943088b5d0a9206747f18cce81e71fac41d821f015a4d14079876b0ee20004171831101ea03ec7e88aac81f71db43b5839122622f1207ac76d0ed601d44988bbe81e71f8c7f9821f00aa1dac18580f303c2000407a80751b4e094207acfd10eda1d543ad876b0ee2100c75483d315e20e147d08b4081e70c2c18687eb10761f8c6908cd90e4212641278d271a4a1ee468c406d815a001c03d934500160314012876d0ed61dc410c806d015a001c03d9345018a009400580f301f60b8c82f87eb107603d418940fb9a0633540b786331a0903ce0b480f281eb01f43b5877104321db48988c8881e71dac3b88219015a001c03d934500160314012876d00db0a1400082e320be1fac41d8313056e01f4644806d04063d8412640e980fa314a03dc0071952327c0b78169195618cc64b406380fa4d1a008c565011607fa005c0c5004a001c056876d0eaa1dac3b784ad00c632a464d80fb05c603a4651847b0a2603cc1428c990d62081433c93370022208441490291fd2324c42b885309364cbc652807b194e151c25a842b1aa6446424f8cab0c4a32b43dc81651942002c64a40f380c64cca074c0632666001c0318ca9095e32943b6876b095a1ac43428caf0a9619e425d8cab018a03ec0128c9b015a0a1464c8165099632540de8175192d018e0038063095a03a413c8d2081d31db43b580070d6219e40128d03015a4d1406280e919e1018e25680c5004a1db43b784bd096e018c67f8d0108f6126c75893970a2632d46728d0705ce1c848064063896e12f403182791a361dbc7588d1c80c7031417184c1097a12b40128007015a1db43b582850d6203cc0318ced19e6126c9cb890902ca32cc67b8cf51986152c0e5873681e719e4056934501d34ee499c40c5800e02b468a8d0d02de05a468b863319ad02ee3b785e280cf009400380ad1952340c68a8cf1268a3fac99c4025800e00941368d20804b09b413380ad000e02ec9a280250eda1d543cf876b0d6212b406284ab01e634346748d0900ce0db407482e11a4e1f8c3f586b3060640b441d871d25f609cc99f80e1052d03ce0568267004a02ec0039345018a12ac6748d0d05723422062c07d0eda1dac06286b081db1db43b5877101e903163b5807519d202b4686825704b612b43b68771018a03cc076830d01eb)) (q (ReplayFast.packedGroup 6 0x1f459b437f80fa2dd21bdc07d15bd0dc603e8b4e86df01f45e5436d80fa30521b3c07d16450d3e03e8a54869701f4562434580fa306a19fc07d173d0cae03e8c28865301f44f7432580fa285218dc07d13790c5603e8aac862701f454d431180fa2a3a185c07d15a50c1603e8b06860701f459742f980fa298217bc07d14f50bd603e8a4085df01f445d42eb80fa2d8a172c07d14690b8e03e8b8485c301f457e42cd80fa2dba15fc07d12050af603e88fc855f01f451842a180fa2d2214cc07d13b90a5e03e89d8851f01f4534427580fa2892139c07d139909a603e89fe84c701f44e940cd80fa27ea05ec07d019a01f41348b8304c62f243e480bd141202da10bc2170a1502f603e801f0bca01d405e822304e629e205ec07d00ea098c5e48275136206c4139828f17060eb428880bd01dd0a3e00f902f0bc909ce03e801f0bca09d450980750362098c5e487c913623cdc5a3833716963f241e983eb07ca0fb40728b83077a05e40bd94a3001d098e03e826304e60fc41a683cb02f209d48c68a12819b0334628427380fa09ca146c00d0afe178431d428180fa0cdc8f3807484ff4644006427580fa31a403e8eb9026e3142139cb47003e368c2f242718d4e03b2134c3b504c7007c2f2807d1f1e2e0a037c6e908ce01ba0c8c191001d09862d4800e81370d34022405f80be026a055c04f0155065e022947d27aa491c9ea82a3032d053647186ed0b4e0a7c117911b021e05341f7422f88ca08ba12fc6ed0a7a226c29b42518266388a088c18b031e02bc3768471076e0442127c611001d09368a4800e847307444048b4c82c3112c00640e38bba0032061c0270d6101d622f813704a231841278bc5018601d4610845f01c632242bd92ad16a61864007824d2291038e1278bc51416007c57880c30f8e058412f8a7080eb093c03a82390186117c013800d01c6178463040e3804e0034071918f1911038e1278bc500922dfc86486370806038c5a04075847201d422f425f935e467a03ac251001e318403a800d1416093c7928bc4849f093c128425d811e2e32129c21f065109465bf801f1f1e2bc2127c01f15e2195c8b940bd925202f2126c19322ca282a121c01f15e108e609b845e846b1bb4437834d015e008c001822f88ea2572115c86f069a08d479042278b8a2aea112cadb09ce003210dc69b0e2505fe112800d04362ec40bf838116b613f2112c6af02fd086e352817f80fa2ed2001c00302fd085e00185de8427000c48b420b80062a4a104c0031f55080e001852683ff000c35d41fb800609720fbc003123907d60018a96802b000c00a41e3800636ea0efc00327ed07760018dc683b7000c77d41d9800610320cfc003033d073600186988397000c58841bf8006200a0dcc003139106d600194148343000ca08419d800629420ccc0032701065e001860e832b000c96a417d80064ba20bbc003254905d600184d282d3000c9134165800620aa0b0c00322550576001829882af000c10b414d80061cf20a5c003092d04f60018ff481eb000c7c440e780061e92022c0030ed1009e357813701ce3a0400780270be204f407a86e90dda1b7c03e814b023e0d8c898814d008a04620a6c3632262046453c83370cc9052e6438af114162dfc9268a70823f273454d929115bd03d6001813d026e039c74080271f122a1407a89cd155a2a6c54783e7273903d60738027150a3e3c6d18afc80ef000c03b87a481cf04dc03a40778f561da203ac01f1d0211ac2f885c900ba1d7c3b38ee501ce01d403b80791c0e384c3d08fad0d3a0dec4f185c30b0a20c2073ce8108d617c42e487630302047a011c003069a06bc05787891286008a013c13701ce11ac013926300f20e6c2f88b0b0276273c2e4805d00ee095c117922b15da381c9e58bd709f20f7c23e86d281cf11ac013926300f20e6c2f88137166604ec09589cf0b92017403b8e13129a095c3b18e0725a22c04142407581ce3602013c07d0d3a1bb436f86e50dd21abc00f807501ea009c0a6815d02ae06bc0a58c91173a284a0a5c6e90dca21e40a5415d82ba1794a01821882bb05744e38c8682bb500c8df8c8882af1b9436f8b8310f22e120a6cbc5179246fc55640278dbe1bb437486af003e0e5c22a8657004e022400b92f31572091c73440f58dda1abc45d80f508aa290207ac6ed0d5e03d47da8137137903d636f86ed0d5e1a7403a86e5026a29e43748a7107a603d41a68b9a81eb1bb4357869d00ea12b4a10877b0dd229c400f8a25146a0ce407a414b991246fc10c41399912451486a407788d601dc34e89788213006c00e865e82031c0c82a40bb88ae0032007c0bb0542003a05dc00f01761aac22c40bb8342003c3e287810d4a09c462a400f80fa003a02fc7f10951003e02f81a10212003c6398c7d0202307c22680bb1296065c63d4109843e02ec373832305ba02340808c1f001e148c639405f8212007c574902f16f202ec02f800f21aa31ca05dc01f15d2003c05d8c7280bf268463d400f801e1bac0808c1f00be31ec32786a728f61a8c00684410a0231f202fc05f001e1a4c03a823b0dd61bcc089d083050e19b416b400f803e2ba4536800f16f21a8c63e8101183e07d42218c7a801f040405b800f035e29b43518c7d177a04040da8c1e82132cec7d0801f15d1040600781370342) (q (ReplayFast.packedGroup 6 0x491203ed0e315fd004e00681ed003e09cc28983b703de079c4a590d5237e190c22084510442019c13485e106be3e3c19e8293098a128427487e31026062481081830ada130c823801280cf0c6c0f682f480931aac00ac0fb002a1a8c03a801f0d2e143c024834b138e0d3a024c6a300ea1a5c033850e802b1a5c28787c70d4600945038075002a019c1b64015803e1f1c01280150d4601d434b850f28620d2c175863f088e0d1200ac0150f8e0c9c04c80490dce1a8c06580fd00ea1ef405e86f10e6649f2024c0150f8e0c9c07d86970a1e007c02486a300ea01f4a18830b06063d8417c407d82020d2a024d48d002b053c00a808f0092024c098807d022e0a5203ec6ab0d4601f2098c01f0d560d2a08bc01f0126053c00a808f0092077429186ab0105024e35181dd029e005404780490d5601d4049806702030d3c7b0836681271a5c355850e811f1aac35186970d5a00342878075020204c404987b9029e00541f983f507a6077404787c722b207e43728aaf0e8a2ad41978ab28203053c0ee801f0201024e3518093088201d40fa814a81271f1c04987bb01321c2408b4093803e053c00a870301261bc438187310e5602f409883d3001e023c351853700ea07540fc4131829e005421e86ab022f1a8c00781dd003e023c34b850f017a01d486a86ad001a04c403a82231f760a3a047c14f002a054c08b808f21fe1cec0ae4117829e00541d481dd145a0f943e3804925da026408b8dea82a7053c00a80fb01dd053e10486ad001a077435186970f8e38bc1f880fb0d56143c03a9159029d0546724879b1cb1053e00f834f05d613b41a5413186f609cc7928314820301d417783dd1ec20ee206fc01f032a1202035c15706010056355801f02a2067c05e86a30db61c0c72181dd002a092c035875d0cba04047a781c50d5a18a455a885b28da48c45fd81d9163e0a12035c24b1e4e01ac92882ad0262216a035c6db0e061b442828f270496390c351820d00d63d3c85781cf013218a455a86ad217e054a035cf27054e1b6c38186d1049601ac3db860902f901ae0fd8376802b07740cf80bd0e061b6c3e3806b002a1d7479386d101be053c0179409257614243a290af01c23fba0a7c2ad10222d5c85740dfa286037c519940880d7067c05e8e430e061b6c035832d2286037c1988587047e1c141be406b833e02f438186db0f8e01ac3a2831d1b22053a035c1dd033e02f403587c7040506d62d2837a833f007c3518075033e1a5c28786ad001a456407d834a833f0a540ee81b5033e1a8c03a86970a1e270c8ac834e833f083c351807509da067a107c1dd0d4601d417c86ad001a30149c841b5a37e08c20a9c5c902da05bc14241518d2e12ac135826702a60b5c0a8417786720cdc170415182ee1ab4006826d0d2e143c00f84ab02a2103c1bd83071d7505463518177017a054c356800d00ea1a5c25582490a1e1f1c0a88603036a006c1078157138e18fc157877d22b219fc4a5834f0de211043dd87752795083e00686970a1e18fc3b989c7051e124434041b584da099c135826f0d2e1f1c4fc41778d2e12ac3e38f270eba197418041518d4601d434b850f0492271c157877d02a1054e356826704da09ac13786a300ea1a5c25587c7003e1b6c37386e50e7202f40a991bf02ed054e05e800d00ea0d2c20781530aee11344fc90bf1d99067e14082e082ef1b9c12486970a1e0b94157877d02a20ce40bb83d3166105de34b850f055e1df4124837282a30b9419c82af02a20dca0a9c311062609d40a98314822f067c3de40ff8696088c1a740cb940e045c3738aa3003e03fc08b83d302ee087c1fa83f301320eec05e86a3036a27c406541d18aee00320dac07503f245340da40ff803e012408b80ff03a21a2c2388025041e1d0c21641d18d5a0744118c6a300e907460068049001e05dc1e981d0822f0c8c08b41d1a41206d627e8fb50199045e08b82a305fa022437387c707ea49fc04c843504a6292208bc3d302ee07440da811703f106d6356800d05461a8c03a844d03a202f41e082fd01121b9c118811708721f1c1fa8d3d08f6026452481c50bee040c0da822484631b9c80f82dc83a30a8c05e86a300ea190414383d302ee003c0e890e103f31024201833e83a30a8c05e86ad0d4601d417e83f5140e074405980d1203e08c20e8c3f50849052e4a580bc81ff0c8c35180750dce05dc0e8814b01fe07e43e3885b07ee1d1405e870b0fae435410f82dc83f30fec3e3870d0e8903fe0e881770dce43640fc8b8f04022a7407f42399d52143a07fc0ff047251e410f8435817a1a8c86a807483f307440fc842486b30d64006442d94fe121483c4425a1b21b9c1f98a070132292220fc8c7001d107618692250019106e898807484871a4c287407d80fa090a03ac07d00e9047e03e811e827301f409c429d80fa0a72041c07d010504d603e813485e701f4179440980fa102208cc07d0231054603e8150825301f4094411b80fa046a0adc07d02b50b4e03e82d2881f01f4924440d80fa3732205c07d22890e4e03e839287db01f44e2422980fa08a21f5c07d22f10f9e03e93e687c301f454543df80fa256a1eec07d11b10ef603e88d2877301f447843b780fa224a1d5c07d11310e8603e88b8873301f44c4439780fa246a1c8c07d18690e1603e8c6a8703) (ReplayFast.packedGroup 6 0x9963df81318a4209f206cc3c90ec20f340c591e102621e8406c4131879a04c413281b305b504c602483c90eca1d841e68193031647840898075007a0c5c5e7832102621f0c38d8565149a143c83c82ed18120caa098c17900921864098856316ee41e428782ed1f6e0d1201ec03d01790bf62d3800316010bbe0c8800f033e0f5a122c69d081908ae8e481fa822700144658245022608ec1778789069a3104570828705fa143ca198691045604f493a42fd8de2420c05e42178b26085a177c6a3048a232c00f80bd00560014349850f0c8a0bb41b38ee70689085e1f6820d842e3c32089c8cb017a1a8c0028619041a1104089813705fa0f7a089c20d05de044c12142fd89de219417e41138d46186446580bd022613bc43f82fd9fbe03a2089c8cb017a1a8c002832b0de6044a177c6eb119634f423c84690f620e8c4ae420d919602f418e84ef000a1a8c106808d05de0fb428f42ef8d220bb4287420d863a232c002820d0d460bf4177431d800a232c05e86a30656044c379824285fb1bac11d87ca85df2d7c3538592848b007c01588cb000a064c79882450f620f2c3b383350eca07ec966835b27b909160c982dd0322003c045876308760912176c4ef21ca1bcc0ff4113800a1a8c375832b0d2608ec089850e848b1bac1eb8245009e19da16ec19304050b0e86a80bc8583038406880d712250ab627780bc81c7038c7de42a7855e025c1b3412382460892152c26313fa0b82151cda304c50a566d182a0852701b47cd40f3843203cc1a5420d8ac6083210bcf170bfa38920ffcf3d070906d628e80fe83530c24191831f02b505ee2ac805282af157413e411b84c2093a07ec1f90405024e031827504e607b402489470431018e1398049043201a41a58093062a03f44df829302f6018c0bc800e80c7024c18a8049043201a41a5827300560c4c03180fd137e0a4c0bd939d03520c4404687891f6a254c12783d3061207743e19293216103f6024821900d20d2c139809302ad018e015827300920864034834b0bca046c0da8063054603f20dac02b062606d450e406384e6012410c8093062a01a41a589bf0bb21a4c03a817b049e13a443284410b92018a0bdc261008d046e024821900d20d2c287811b1ca5024e034834b0092086401587c902f60a5413081ff0bca0a8c4a4824f042e024a151c2610c3223942ec91470b924b340fd42178f0e268c1278719042d0a561a580490432026407e86c3134503f602482190c3203f2140c71503ea073c9d9417b80d209cc015831302f61f241a581ff0bca43741bd4069839a09cc18a837b00d218645b28047004e0882034c2810092086418a827303da0a4c007820304c213a40fc80470bca18ec43f806904590a4e015811e850307341398179231a0c52006c4af001909b625b800c84a712f4006424b897e003211fc445001908c6228800c845b15fc006422789220032110c5e1001908462f3800c841f17e42d9420d8bf21432104c5f91fa5003e309800e8407185400741fb8c2e003a0fcc4ff001d07d6282800e83bb141c00741d989f6003a0eac629001d073e313800e8397183400741c58c16003a0c9c193001d067e2d7800e832b16c40074111810e04420a6c0270299036e9ae80da8313196c4f041878092278a0c2c0491639060e9ae818482fb012411641718dbe104a0aec431044d001e2718006827f193c2974131810e0d4208ac6e905d9032e0248f6680f301e47aa407b830222f202fc763039d00ae03d805f0056020202fc00f00be0206185837b008e3ef202fc07b0092017c10c407b827e02f41a5807b001e13bc098407b822a01ec03a834b00920864040806310c90206065878702ba1bc40408049069608642d48137062a09cc4df8b7110c9057609f80bd00f601d47f3811581961e1c0248219069604fc05e83dd09d213bc007815d008e097418a89bf04e62da490d81150ece0a7c09981ca82bb0d2c09f80bd09de003c27480490432437c6d4827304ba055e30c8315029f07b495640cb809208641a5813f017a032c03dc2430092086409f80bd28a201ea09fc14f027e1bc40a9c34b0092394c10c414f87ba23a4287818511564a1c03a413f91d2143ca33896b00ea1d8c0c3834b114245642208063001a04162f885c880bf009c082403b827e00ec10c814f001e017c1bd804706163e6c220859d164215b43b194570e45053e10c814f020b0414006414f8a1e029c013803b0dbe2284220830b0b460dec0238aaa827f1a7410c800d027e392c18a413f801a1e1c10c81170f921ea45434117822e00ea098cf3d06f5045e36f8b72820b15fca0e837a80bf1b2c0b8850f088211cc45080748077086418980bd020a1bc4379850f0f0e00ec3e48e0d0f7a0c441e993928077041410c80bd0dee1bd415b840f0626144c1de8315061a0b04161803b20362e744a383d903de017a082c2b7081e02f410c8313020a285c18a41058f92485c03a81052106143c09f86910c3200343d48fca820b009c080c971001903f602388e481f71c3c3c38080819701d428786f327d1029e3538074812713a443f850e811f46340828fb480fb0cfc19491651e020f4c0fc40778dd211b434887528057012404786ed0b52232403e801b00560d4c14f8a47054a01dc1088a42811f1bb401384fb26be11946d480a71ed6)))) (q (q (ReplayFast.packedGroup 6 0x51416240af8c32018431a40a984c60a9c8cf40a58c36053a044c0d50c9e065c5408364810f1e244a6804480a705840f94023810e007c00781af00061b6c0448019004601d434e80528147087c11c8074811301240078087003e143c00c802300ea02bc0448ea913e603fa044d1310431021e00c80b680df083c022405f9ec20a82029d13104320c540798f42809b021c0bf4043803e0c52016c00f0dbe06ba011c00f00064f3c1a781af0dba01d400f8275026e00768ed82f8803306e43d08003801e06bc00181930152039c00c801d03ea008c045804d00bd008e154944c803b064c16e81fb0f6246ca00cc19f03ba07ea001c00f026e0f8400c8099000606bc01684e900461d9c3b283530da21b5c0cc86f1050e022407a804300a600744c98a95009e14fa021c00f009204dc0d7802d09d2008c3b286d701ea1b440018019078e010c044871501321d9c0cc86a701460454493846700dd028e7aa83e10092164c1f6863b0c6a17f470f8e2b07fe16ec27e404380921b5c14386d10de20f841848ec1127214f4029813f0d4e11041f685bd0e4e03a2011c0f5001e06bc01684e9026e0f8400c800301460f2c1e980430a1e012400f88b50da201d431e80af014a3aa408c913f004609d2057c2f5138e0c52051c179208e05fc0078049035e007c043402d805a003c09b83e1035e181c0bc83cd079e1d9436980438f5e039a016c00f026e0f8404c81af0092180430c8deb0c0e05e402180af0cb6140c36886f1003a1a9c016867504f2085c037c53702ce166a016c06f0cee0fb422087230a3a0caa00ec6f1003a00b400781af05560224143813707c200642878003009201d402980a3047a44a419a8eb30efa046475440af826e003c1f086010c32181c0bc8043055202240d780af0eca249c3688715009902be00f8137001e0f8430086190c0e05e402180991bd600642878003035e01241e583d301ce1ebc45a86d10c7a029418291130629029603a850f01563aa40528119222609d2055c2a10432102c7d040a5a4de18c47a1408785e60dea03fcf3d02fd014e2878049003e01d40a9913f055e04641508f35060901364c59404808704dc04c8deb00060064255800f035e0aac154808900921f4c36787c307ea0f040f1808700a601fc0268042810f13e407280a5131606da021c05302f60344160818500fe010c027828502de089203fc1691ef9006609b8099001e06bc98f943909d201fc1f086010c3200640fe83c103c50066007813700fe0f8400f81af00921a4ca1c84e90d1e4c7c04c808705561c3c32a8019124e01ec08e8044803300640f886010c0e18640bc81fd280a034c055408780ea13a434e83ed016606d4335407f801e06bc0248693287204dc0fc824480bf1f3c01887b10321008e287877d0092007c10c830d077a01d475988a11d5218042038a1706860d04213803f0aa207bc0f386fb09b1000e0078c4110de000c0d782ab18de063c3c4834d0282084a001c00f035e008c57080030f120fc41a6816518de063c0c9820f027a4eec1339084800731bc0bc8193001e0fc40118ae1003e06bc00186f103fa054c01e9047051d00f603a89c70a1d000e437834d225208f462086cd05521e2403f80a5000614f429f893f1575008e00f8049001e195c0738c6f03263104154828702f206bc30c87ad004601fc03a904505f213f40748c750615008e00f83f10f12017c822809b05f20c2c327841a801f00f40078c6f02f2064c6208287004606cc3788ae10c3204dc1154023801e310414f829b050e31bc0c7834d22521e2443783f1007a1acc08986ed015e008c11a83a5000606740a68346801f036400786ed015e00943d58111010e063c1e283c305f9044609b8111001e1a2c06c83f30726262a088c00f0d16078405780d9004a1eac3d883e50dda0fd41f983d301ae04dc093813307ae0bbc01784f500060e9421483c11eaa11042388309222a101427e400f826e0364007861907ea0fcc089803d003e00ac02481110326073c0c581b703c2262c1ed8636831702146d5400f807a007c01580490226062c0888193001e0b740c8819f011604cc1eb411180ea190408881d283e7084488a41d3870a0d141c884532389062e06c83e507a6044c03a803d0c82007c0158049056e0ed420f82d9022205fc1c2839907020d14200830f1f4213bc2018fe7040e079c37a896e822316948cb8b2d06cd03668f080d9050e0a6c14f811105920b2c0a681d303e6062a115d04513360db20f9c03d003e00ac089807505b2064c0e783d083a70364143829b053e0444164814d022600f400f802b0ec20f2c16d8192831709943e1414da3c2044c03a803d029a02640c5920b0f85062e0c5868b031e1604128418b82160bea088c0d90456238c176829b23c200f4359818b02220bec0e980d104f904460888e168317238c05786ed053e4784345804d078e264c001813701310446376829f05364784024810d03e6062c08889eb07de1f0c117809883e70f2c3b087c303e6272a176c6ed053e0a6c8f0819307961a2c026835518ba0bec177422b81b20a1c01e801f0056044c03a82db03260f2c3b3822a85b701d414382d98c82332c2778367240a0d12132c11300ea00f4320890b01b106ce0898075242e00f206cc3cd0792062c0c9876101b209943d081b305b1) (ReplayFast.packedGroup 6 0xeac18d83ad16b200f201fc6f1242e271c05580bc807b0ce471690b7050e02f44ef809f0079008e0018099000a268c378802300ea1a9c08040238132000c3e487bf07a638b41438023063e00740018f1f0dda026416b896d01b2087c11c4023801e026400187c90f7e0f4c7168287206605e44a4801d076a008c05e812d01fa143c1f0913f0549008e007809900061f243df83d3206605e471689a30de20ed43598641046e3f9c114831b09d23f0c101400f800a000c04c87c9016a10849eb89a2800b01240748eb90709000e02480050576000c0248005064a0dbc7c782e3231a05e463780dc800b001401182f5008613f400791c322620d8c22085db00e9008e0218005001e3e3c1b889a1014d001600180050086008c18d8363044609c403a4023803a003c01188ab11d2060c0514023800a000c00e8043001e1b7c04c8053052e0d8c19c825507a6008c108822d0821008e10f93e500ea1a740118268800b003c00e85130086014c8e18f8f08820d8c1af916b043e00fc19e833b000a4eec03a91310892295c20b82bd09421fcc04e919e80a7003c00180cd00a6018410f801d11562e7417c406186c6010a029c0431f1e0b32021c043003e000c049400f801e000c00f809300c2014c7c7806305990186859806081030844062406387e20d3405e8259031a143a030c0030b76018400f800f1b463ae4169808f0701003e27e8eb902fd001618781e9080d000e00e8019001e000c00f809900c60c4c1b8808108de0f4c0028d930ece0cd41ae821d043e076a002c00500ea143c754821f02b1020600f82e506260d8c138829c80c7007c7c78080808f007c06a402d888e0a3a011c9a90a1d003e024801d00320b8c02480628007008c0078f8f0005003e08e8003808e000c00f83128007011c001802d001d011e00f831506220f5485a81791e820a1c023801d0d1611c40f091d6808f0c54188804904320f5480d827480433ae41bf401d803a011c0104063803e3e3c10c405f803e3e3c1bd4047826e007400f804904320d2c139804704c2018c04181ab1aa205e427481fa808f007c00783b5023d008600f834b0616011c2d0837a803b3e3c007c089015203bc00780230092034c00e82f7064a041c0e0836e803b022405480ef003a143c46680a4803b00842bd801d1bc602f2010c089015203bc05b401d80be022405480ef001e008c069804913a2394c378801d00ea193c1a4935d116a087c12084e903ba02cc119830d032a021c010401d938e04cc00e40b78112008c007804906560d3c082832881670dbc14c833f15820bd2057c1cf049d02a61cd83ad014b003c0448023014a02a418240a58112008c6d180d280bf017c00f80a5015e09ca052c0a500be003c04480af06360ca413490e9017a02cc05b850f138e01d414c86a7083902ce07d829920360f4ca49897c815f008c04440a580be022402480230649017e059800f0346034c07a805f015e0bd41a780a5051d02be186833f015e106a02fc00f00920cac02f82ad03fd03d6059800f0346012408380f50af604141f340f58346003c059810701ea04a45a981a5208d041e024815a81eb068c059800f01a61c9c37880f5069e04165ce833e81eb007c0d180490a3e13a427780bd009a22d45a980750f16019a069c01f01a502ce05b8088815f02cc1568ac081130bac00782e5003e0c4c02482e30af602240bb82e106ba0a7424480bd04861bcc8f482b90e4d022602482e30af60afc22a8f4306e101f60f6829680433e84157400f8042003c1758049017a0b8c2bd807d017a1a4c03a894b0112114c1668261020902262778f3d06fd01f66f1850e801f0974007801f005602f4024807d011231bc6208179050e0d5c12c850f0de60c941f581a68113007c01580dd015e022206ec049052902be00f802b001e0a8c0578da306ce43a48c6814f02f2186412640af803e00ac053cda3060901f605e80a718820a1c637817907e2003c00f802b013201f41af80f506ae1d3c8e186f10d7a146428a87c3035602ba053c01f0056014c75c80899b460e02029cda30605008601086e10006007c015808902250086029802101b9014e08382eb00920b8c1b8805306fe186c0a78137052d014e1668049020e0bac17186e100a6029c229943110ca511c287410780920454083823b05c60d2417541158dc201d408a82eb024e0464144850e823304cc08c82cc8267098445081058882041430e4127822a007c189811d9b460b8208cca1f06fd045637080030227007c4d0802b00ea288c10f9137061206a46d189d106cd008e011800f035d04461068c6304da3c2471085fd1e0503fe33a867300a2007c3d086ed073a4dea006c00d1ade09b477c400d801a094c6b840f5819a463427e40b9845a0bda055c70f0a1d00ee02482230075025e055807480bf017c03a913105ed017e02f80f50649017e02f836f06560bdc0d18097017203fc14186a707da164c6a68ed70496458207fc32b012e03fa02fc32b05ee03d4192809700be02e41d680ff8d4e0fb42c98dc880bf0bdc03a80ff05c6195c02f40ff85ee13b403a40f580463e3c17140f38b3e14b413040e586320e0a06cc7c90f761c6450240d584ea0ed401d404781aa0c2c02391b5014d035618587a902c216e2011c0230dba000a069c093062902ce1a4821f1582)) (q (ReplayFast.packedGroup 6 0x15c4352803d017610bca1b403d82da00aa018c00104de000c73a802b0be635d402a87990f2e09ac34d86a51db2230c98587e30fca211c3f8803d1e0a02ec5dc847b26fa144c29d8dc9010a012c6c28031018205d4786842308661534279806b0d66096c04d8379056a4bec5e6403da0ca15c418381df1e323c3412d821506f20b9c4198df703923bd201ac00302e635d40d187990d4a11ec289803d006a372201ec53501cd00ee3898002805f000c389822702a100ae7d18002801f000c1d7800e803b0c04142400f80061a9401d800f009200bc0568b6d0056297c00e84ed035900ee00180910bb246ac1af801c80671764149402f838e000a009c1f90502004a016c77d0de61914113867c8057000c3e68e95039a00ca013c00323d616e488a859f015d0076011801c8043186c3bd82270bad0076001801d0d4a000c048801f0f0201242ec8aef045a008200ec049003a008e3578002803b0074001822d012217643cb80218e46248c31a401d8006007c0078ad100da02442ec8f9b15b900663528002802b201c0014013a32a164a007c0950005002e7b58277017500267fc8131208609f2002c69b000700240028003001e0074013800a801f002400193770039002e9ab888d261208ec1cf4005803e0014005800f067e000c009801506de009c002817f10ea08b451f4013801600140048003001e0cfc013831504c24c24488839e801f144c00e400b803a000c005800926ee003c719812f0012000c9bb8e3304c24c243748027005e07643498b3f0e2d003e00580150012000c1309309004e0e7c10f836304ea08645ce8272801700740058019002a003c18d800300260a3a007c00b001e000c1c28019064a004e00489c10bb23e4a007c009000611cc007821f28924eec28788790179003e186800900060b1c7a1808d0ada13da005c00b05ca3e3c13a400b80163e3c1bf8049003a0b8ca49800900060e3c7cf40098092000c00e80270d620024007805f06fd003e00781370005003e004801d001e0e5405e80050012002c001801d004e01d41108013045a46fc033863a8027007c0248138801f007415b8003004e01240078005072e0dbc43a822d0c6a1ca4391863b0c42187c07b803c801f00740248003004e007c03480091f1e0b8c03e828c80170074024801f008e0c4a004c01f003a006403a80090056002c05e800f0f0e0084002801d0dda000c013804902fe0e1413480130afa050c7da4021803a002400180270032007c015800b017a003c03a864100422cb41108259000600740138049000a0a84131827f0609008600f90b30055003e00280750c8200743768003004e012428788a11812435411f823106de0e1419290b31f6a089c596877b26a6136c340400b803a01240048003004e1bb4866801911d206240058afe8013001400f801d0006009c024807500121dcc3c3850f001e008c2ec8021009a089c51e40218dbe1d740fc84770041008e0018787017e143a007c0750012000c3af80bd00462bca004c01d003201d4001802d0012170400780bd007613a401f8cca807701d4024800f017a000c2d58763003a006401380410086006c9e6803b0f76208c1c58b9480871d9c77794ab143101063789217007f0a1c01d400f80061d8c00e80270092007c00286df009a003c01f84e907c61b4429b80a10e2a166a01fc0f30005003e00f801d0032000c0248005009a1b7c9e584e901e50026001802d04c216b43b18049000a007401380090dbe06044e7801b055601ec36b86f109d201fc0ff8a17001d0026001802d0b56098400e8019004e01d409d815d00760a1c01f80410b56009c06880b106ea00248c985652736322c3dd4009a79a00240914041817a000c00e802700823e1c9e6812302ae482c3dd403f80920384a3a8fd7008214e201dc767270a2f72016c01d000601d4016805d0b924c1409584410296000c00e802700921b7c01d868f0d6100ee49381f6805b012400e80190006009c01186df219a1b7c2e3812b027607dc9e58353077d008e00280030bb2012400f801d0032009c03a80bd02de29dc04b822d0c76019c7a190d504460c52002c003000a00740e68023017a1a4c03a802d035e1d1c5168be312961054220816f0b9100b603a801f003a000c0e68049005a102c01d8137000600740e6828f004e088402480b90742008c05e83fd063618ec007872903d6079437a803d85ce123a016c0750586008e00e81cd000a03ec1ca4005809200141d68003003a1f2458680271412032a002c0050a1e007c001801d039a04dc01189c108e60a2c374813b02d6087c9e5853309d20fa4016811702ee0d82016c0bd0c8a04d435b4023803a030c001400f81721c8a002c00f000a000a007c0230dba003a011c00328aa007400180db0d6100860fc811a801f1b6c3584005804e0072001c003001e001438f801f003a035401083128007000c0e6801c801f003c010c003075a02b2007c00f00420b32007c003003a073400187c9013200740078043007a0f4c01187bd00ea00fc01691bf050e143c32580bc807b007419c90b7007a07e405e404385f23ae4147402d938e18fc01682f880470f4c002871f003a003c9b68023039e000c0ea8619075a28dc20c81e10c6e18e42ec8f5500f215b403b400f804618640018099001e0f84300899109d2) (q (ReplayFast.packedGroup 6 0x148fb8001002a003423d800b0092004c00b81fb04fa044400180a0802f002c0008007001e0c64004800d17724df46db4011800e003c004800d00be0de40d0400f800e0004004800d17724df423d800b00c2012402f8067070e0e0c1a6944f009e00941594001801a003c2ae856b0012001c03b83f100ea11ec0008171227a097a000c007000a0034015800f0aba00c42b58009121201dc1f8854301c2034400a8bb926fa11ec030804900be17fc00e83790242000400d801702e6012c0128011007a0a1200dc0f90035007600781cf001200345dc800700be05d409e810900dd006e02c800706d6007400d81bb037a376200ec00706d637a470c8ec505e21b12007c00700ee0fc403a8015001200349be806b01264be4101806b0abe00c403b80e101a22a6403a8543000e0dac015811102c605cc137800f0386000400b80f900363af404b85fd1c31006e1749002802f001c1b58ddd1c82399c7054015801200345dc847b0882018401585d9002e00540e7806b01261c64012801b004e06b200dc01f1305005604a8009001a2ee40308007002a006c8e3819a80370054004800d08f62ee400b937d00c206e4012801b049e1d8c0028bf30111006e004800d08f600545dc801703f2001404440158012003423d8bb9002e071400a4017812a082404792e2802b0054003800d0012017c3b281a0802b00340e5800908f64df4030800700be026c0228335004a2fcc002801f001a0024220802b0bb20d7c4c185bf1595004e003802b02c609bc03980e4801b00fc015400b801200ac00b802900324daa004c0490012021404580c901ae2f942cd803116be08b44ac4009813a001c00483f90092007405d800d0b260054002800b01a2040c00d801302ae01ac0508257004210a43e982d48043001c1f8806b0de20bfc24180490202008430d8a668027007405d800b01a20014006801301121864010cc3b0055006e003801d0176002c08180d1002a01242c9800907ee0fc41fc805f04ce055400d827d002621240108b4503b210a2010c0070012099c00e80bb0016006c1f880d10032017c0aa810d003e03ac0518021024a06fa010c02b017600fc00f8065229d006e00e80bb0016001406880490b26022436f80a280170014003801d0176002402483190016006a00ec0090056058c003805f00e201cc1378319250a2bb41c48075087e01ea004c02b000e019c9df8005003a02ec0b18008803b01a40308049000e017c067947502ae004c0c3401b8abe01aa008c01f01760b3c33a805126fa388c123400f80ae016c6f9400984de4a5a003c02b02be0064015803f000e007c004804900460044018947502ae01ac3788723014a2cd2003c06100ba01240118005003e00840189475019e001c041800f0025001e0118049004200c42c9802b000e033c002806100ba007c04780250086003c009820b028e453c00d801c80430024011801183a208b4024801f26962cd462f8c191ec2023453340098046001401d802d044e017402480210056176400f8df300ae00fc004802f037a00cc2c99475000e35c400780f11df22f9401c801520423b541d390250022055c3dc80131e16138437e80e30362310a008c02d000a00ac011803b044e00cc024801f00ba00fc00780cf00d63c242af871d0c36004a003c0490022001c03540338046001401d802b02da00ac01f805d0046007c00780ba801300ac01f8023000a00ec02481730012164c1ac4009805600fc0b980090046001401d802d044e35c4043806100ba012400f8513011e024403e807f013e02ec3eb937d1b8a0c041b48285056e4b0a004c0870046001401d806100ba012403c80090ffe073c05d937d01be0c0400b805105a20a12016c02300420014015803305be00b42ec8b3d007e0a4c59440338056007c575803f01022b32016c02b007e0184024802d190208b40188593011a0264537402d806601b462580ed005900ce01585d91ec23e6c016cc4b14b608b401880250b250086029802b0082001401585d90046008401f803500990086011802b007e012401585d9009a00cc0238021045a00c47cd8441002600b402a40138092164c03086df002500ce019802a808317640208063007e0a4c0264043821e010a052cda315b9028e03080e68143166c73b8290801f013c5dc814708f6023c06f4009801e0022001c0ff0005027e0078148813b086c0014099a432000a04bc3b1000502560eb8002812736e40014091801e3ad2047c38d000502362458002811305f4001408797ce000a041c00f135501fe0078a9c80fb003c5c7407b801e2b9203cc00f1ff101de4eb800280eb47ac001406b8fbe000a034c8c10005019e457800280c717d400140618f8a000a02fc785000501763c0800280ab003c5e04053801e05fa026c00f09f9012e0078200808f003c5e14043801e0cca020c00f160900fe2f98002807b003c47f40378766000a01ac00f018a2efa018c0030d5e000c018802b0be6007c3c087c50d4a1a6c13d8b9301760b3c9be802525c100c600186ab005605b4001800f0f021f14015869b17261a9401e8e750062081412485f31aea0a1405d8037056211ec01f8e4d02162f9c01a8200807f003c2898d751e1a3c14215854d01e240843f18ff3108e3b2c2798f190d662ea497d80d1004a031a01ec0030056) (ReplayFast.packedGroup 0 0x1b8023003200ac0af800700222bb400783f90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34743 : (runProg 6 (evenMask 217) (s34743,get4 s34743 0) p34743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34743 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u112 112),Z5030,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5693,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7267,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4074,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5316,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1762,Z5854,Z1762,Z1762⟩,⟨(R (R Z2637 u52 52) u179 179),Z7540,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z363 71),Z4415,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5432,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1908,Z6422,Z1908,Z1908⟩,⟨Z2852,(R Z7747 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z618,(R Z4603 u107 107),Z618,Z618⟩,⟨Z1386,Z5579,Z1386,Z1386⟩,⟨(R u48 Z2050 48),Z6857,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z5203,Z873,Z873⟩,⟨(R Z1658 u94 94),Z5741,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u48 Z2408 48),(R Z7355 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z286,Z4200,Z286,Z286⟩,⟨Z1056,Z5342,Z1056,Z1056⟩,⟨Z1792,Z5994,Z1792,Z1792⟩,⟨(R u116 Z2704 116),(R Z7593 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5461,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6550 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2888,Z7782,Z2888,Z2888⟩⟩,⟨⟨Z651,Z4688,Z651,Z651⟩,⟨(R u84 Z1431 84),(R Z5608 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2086 57),Z6916,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5245,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z7424 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4274,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5367,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1836,Z6174,Z1836,Z1836⟩,⟨Z2746,(R Z7648 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u74 Z484 74),Z4504,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u57 Z1250 57),Z5497,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1976 u110 110),Z6662,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z714 7),Z4940,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,Z5639,Z1484,Z1484⟩,⟨Z2164,(R Z6992 u28 28),Z2164,Z2164⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z5275,Z958,Z958⟩,⟨Z1740,(R Z5805 u107 107),Z1740,Z1740⟩,⟨Z2560,Z7479,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5391,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1862,Z6334,Z1862,Z1862⟩,⟨(R u126 Z2807 126),Z7699,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4556 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5530,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2016 71),Z6800,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z758,Z4992,Z758,Z758⟩,⟨(R Z1579 u63 63),Z5666,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u48 Z2247 48),Z7197,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),Z5044,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1637,Z5698,Z1637,Z1637⟩,⟨Z2332,Z7283,Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z5321,Z1025,Z1025⟩,⟨Z1766,Z5860,Z1766,Z1766⟩,⟨(R u116 Z2649 116),Z7554,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4427,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨Z1919,(R Z6454 u28 28),Z1919,Z1919⟩,⟨(R u127 Z2856 127),(R Z7751 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z625,(R Z4613 u107 107),Z625,Z625⟩,⟨Z1391,Z5588,Z1391,Z1391⟩,⟨Z2062,Z6864,Z2062,Z2062⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z886 u20 20),Z5210,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1669 1),Z5750,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 Z2443 127),Z7364,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z290,(R Z4218 u107 107),Z290,Z290⟩,⟨Z1064,Z5347,Z1064,Z1064⟩,⟨(R Z1816 u107 107),Z6010,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2709 116),Z7606,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u76 (R u74 Z469 74) 76),Z4474,(R u76 (R u74 Z469 74) 76),(R u76 (R u74 Z469 74) 76)⟩,⟨Z1224,Z5468,Z1224,Z1224⟩,⟨Z1954,Z6570,Z1954,Z1954⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7799,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4702,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z5613,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2115 121),Z6926,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5250,Z917,Z917⟩,⟨Z1720,Z5779,Z1720,Z1720⟩,⟨(R u57 Z2522 57),(R Z7446 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4294,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z5374,Z1103,Z1103⟩,⟨(R u116 Z1847 116),Z6198,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2757,Z7656,Z2757,Z2757⟩⟩,⟨⟨Z493,Z4516,Z493,Z493⟩,⟨(R u121 Z1270 121),Z5506,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),Z6706,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z722 7),Z4948,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5648,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2183 u110 110),(R Z6996 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3818,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1002 84),(R Z5283 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1746,(R Z5812 u107 107),Z1746,Z1746⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7502 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),Z4346,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5395,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1871,(R Z6362 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z7714,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 (R u74 Z584 74) 76),Z4570,(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨(R Z1336 u94 94),Z5546,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u71 Z2022 71),Z6833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z772,Z4998,Z772,Z772⟩,⟨(R u127 Z1586 127),Z5670,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u48 Z2254 48),(R Z7228 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1641,Z5703,Z1641,Z1641⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7310 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z263,Z4110,Z263,Z263⟩,⟨Z1041,Z5327,Z1041,Z1041⟩,⟨Z1773,Z5869,Z1773,Z1773⟩,⟨(R u116 Z2695 116),Z7572,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z386,Z4446,Z386,Z386⟩,⟨(R Z1203 u20 20),Z5448,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1923,Z6502,Z1923,Z1923⟩,⟨Z2863,(R Z7756 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z632,Z4636,Z632,Z632⟩,⟨(R u84 Z1422 84),Z5593,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2075,Z6871,Z2075,Z2075⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),(R Z5757 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2463 48),Z7383,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨Z1073,Z5353,Z1073,Z1073⟩,⟨Z1820,Z6042,Z1820,Z1820⟩,⟨(R u116 Z2713 116),Z7618,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4480 u107 107),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1228,(R Z5475 u107 107),Z1228,Z1228⟩,⟨Z1963,Z6598,Z1963,Z1963⟩,⟨(R u116 Z2910 116),Z7827,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R u76 Z1439 76),(R Z5619 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2128 121),Z6953,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),Z5255,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1728,Z5784,Z1728,Z1728⟩,⟨(R u121 Z2541 121),(R Z7450 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4303,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5379,Z1118,Z1118⟩,⟨(R u116 Z1852 116),Z6258,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2766 u125 125),Z7667,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4535,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z5521,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1993 7),Z6758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z739 71),Z4962,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z5655,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2204,Z7003,Z2204,Z2204⟩,Z3317⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3854,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1007 84),Z5301,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1754,Z5825,Z1754,Z1754⟩,⟨Z2596,(R Z7524 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z339 7),Z4364,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5406,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1893,Z6382,Z1893,Z1893⟩,⟨Z2825,(R Z7734 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z589 76),Z4576,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1361,(R Z5555 u107 107),Z1361,Z1361⟩,⟨(R u48 Z2035 48),(R Z6841 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z779 u12 12),(R Z5012 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1592 127),(R Z5676 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u76 Z2283 76),(R Z7249 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5195,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1653 u94 94),(R Z5722 u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2401,(R Z7333 u28 28),Z2401,Z2401⟩⟩,⟨⟨Z268,Z4116,Z268,Z268⟩,⟨Z1049,Z5336,Z1049,Z1049⟩,⟨Z1782,Z5974,Z1782,Z1782⟩,⟨(R u116 Z2700 116),(R Z7589 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4458,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1212,Z5452,Z1212,Z1212⟩,⟨Z1931,(R Z6534 u28 28),Z1931,Z1931⟩,⟨(R u127 Z2868 127),(R Z7762 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z644,Z4675,Z644,Z644⟩,⟨(R u76 Z1426 76),Z5598,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2080 u112 112),Z6901,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u116 Z3114 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z5237,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),Z5763,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7405,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z298,Z4245,Z298,Z298⟩,⟨Z1077,Z5358,Z1077,Z1077⟩,⟨Z1827,Z6066,Z1827,Z1827⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7637,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 (R u74 Z480 74) 76),Z4490,(R u76 (R u74 Z480 74) 76),(R u76 (R u74 Z480 74) 76)⟩,⟨(R u57 Z1242 57),Z5484,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1972 u110 110),Z6638,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u116 Z2916 116)⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨Z1464,Z5628,Z1464,Z1464⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6976,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z5269,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1732,(R Z5794 u107 107),Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z7470,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4308,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z5385 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u116 Z1858 116),(R Z6310 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2771 u125 125),(R Z7692 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4544,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨Z1288,Z5526,Z1288,Z1288⟩,⟨(R u71 Z2007 71),Z6786,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z746 71),Z4977,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,Z5660,Z1556,Z1556⟩,⟨Z2242,(R Z7178 u28 28),Z2242,Z2242⟩,Z3321⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3966,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5308,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1758,Z5830,Z1758,Z1758⟩,⟨Z2613,(R Z7528 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z343 7),Z4399,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5413,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1900,Z6406,Z1900,Z1900⟩,⟨Z2831,(R Z7741 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨Z1378,Z5564,Z1378,Z1378⟩,⟨Z2042,(R Z6845 u28 28),Z2042,Z2042⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z795 76),Z5018,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1598 127),Z5682,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2295,(R Z7254 u28 28),Z2295,Z2295⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z5034,Z811,Z811⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5694,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7272,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4075,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5317,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1763,Z5855,Z1763,Z1763⟩,⟨(R u116 Z2642 116),Z7546,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4416,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1909,Z6430,Z1909,Z1909⟩,⟨(R u127 Z2853 127),(R Z7748 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z620,(R Z4604 u107 107),Z620,Z620⟩,⟨Z1388,Z5582,Z1388,Z1388⟩,⟨Z2053,Z6858,Z2053,Z2053⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5204,Z882,Z882⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨Z2412,(R Z7356 u28 28),Z2412,Z2412⟩⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨Z1058,(R Z5343 u107 107),Z1058,Z1058⟩,⟨(R Z1813 u107 107),Z5998,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7594 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4470,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5462,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6554 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7784,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z652,Z4695,Z652,Z652⟩,⟨(R u76 Z1432 76),Z5609,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3633,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z908,Z5247,Z908,Z908⟩,⟨Z1713,Z5775,Z1713,Z1713⟩,⟨(R u57 Z2515 57),Z7428,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4278 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5368,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1843 u52 52) u164 164),Z6178,(R (R Z1843 u52 52) u164 164),(R (R Z1843 u52 52) u164 164)⟩,⟨Z2748,(R Z7649 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z485 74),Z4506,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u57 Z1251 57),Z5501,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1977,Z6674,Z1977,Z1977⟩,Z2924⟩,⟨⟨(R u7 Z716 7),Z4942,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,Z5640,Z1485,Z1485⟩,⟨(R u74 Z2166 74),(R Z6993 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5277 u107 107),Z969,Z969⟩,⟨Z1741,(R Z5807 u107 107),Z1741,Z1741⟩,⟨Z2570,Z7482,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 Z1863 116),Z6338,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2809 126),Z7701,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4560,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5540,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2018 71),(R Z6808 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z761,(R Z4993 u107 107),Z761,Z761⟩,⟨Z1580,Z5667,Z1580,Z1580⟩,⟨(R u48 Z2248 48),Z7209,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5045,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,Z5699,Z1638,Z1638⟩,⟨Z2334,(R Z7297 u28 28),Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4098,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,Z5323,Z1028,Z1028⟩,⟨Z1767,Z5863,Z1767,Z1767⟩,⟨Z2665,Z7557,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z368 71),Z4430,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,Z5444,Z1191,Z1191⟩,⟨Z1920,Z6478,Z1920,Z1920⟩,⟨(R u127 Z2859 127),(R Z7753 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z628,(R Z4614 u107 107),Z628,Z628⟩,⟨Z1392,(R Z5589 u107 107),Z1392,Z1392⟩,⟨Z2068,Z6865,Z2068,Z2068⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5211,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5753 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7365,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z291,(R Z4220 u107 107),Z291,Z291⟩,⟨Z1067,Z5348,Z1067,Z1067⟩,⟨(R Z1817 u107 107),Z6014,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7608,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z4475,(R u76 (R u74 Z470 74) 76),(R u76 (R u74 Z470 74) 76)⟩,⟨(R u84 Z1225 84),Z5469,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1957,Z6574,Z1957,Z1957⟩,⟨(R u116 Z2905 116),Z7808,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z4703,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),Z5614,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2117 121),Z6940,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,Z5252,Z935,Z935⟩,⟨Z1723,Z5780,Z1723,Z1723⟩,⟨(R u57 Z2524 57),(R Z7447 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4298,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨Z1849,Z6210,Z1849,Z1849⟩,⟨Z2758,Z7660,Z2758,Z2758⟩⟩,⟨⟨Z509,(R Z4520 u107 107),Z509,Z509⟩,⟨(R u121 Z1271 121),Z5509,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),Z6725,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z723 7),Z4949,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5650,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2194,(R Z6997 u28 28),Z2194,Z2194⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5287,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1749,(R Z5814 u107 107),Z1749,Z1749⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7506,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5403,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1873,Z6366,Z1873,Z1873⟩,⟨(R u126 Z2816 126),Z7718,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z4571,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨Z1341,Z5547,Z1341,Z1341⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u48 Z773 48),Z4999,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u127 Z1588 127),(R Z5672 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u48 Z2259 48),Z7232,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1642,Z5705,Z1642,Z1642⟩,⟨(R (R Z2344 u110 110) u125 125),Z7314,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z265,Z4113,Z265,Z265⟩,⟨Z1044,Z5328,Z1044,Z1044⟩,⟨Z1776,Z5954,Z1776,Z1776⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7578 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z387,Z4447,Z387,Z387⟩,⟨(R Z1205 u20 20),Z5449,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1924,Z6506,Z1924,Z1924⟩,⟨Z2864,(R Z7758 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z635,Z4640,Z635,Z635⟩,⟨(R u76 Z1423 76),Z5594,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2077 u112 112),Z6873,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R u84 Z894 84),Z5223,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),(R Z5758 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 Z2472 48),Z7384,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z295,Z4239,Z295,Z295⟩,⟨Z1074,(R Z5354 u107 107),Z1074,Z1074⟩,⟨Z1822,Z6046,Z1822,Z1822⟩,⟨Z2719,Z7619,Z2719,Z2719⟩⟩,⟨⟨(R u76 (R u74 Z477 74) 76),Z4482,(R u76 (R u74 Z477 74) 76),(R u76 (R u74 Z477 74) 76)⟩,⟨Z1232,(R Z5476 u107 107),Z1232,Z1232⟩,⟨Z1966,Z6602,Z1966,Z1966⟩,⟨(R u116 Z2911 116),Z7829,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u74 Z683 74),Z4722,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5621 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2131 u107 107),(R Z6961 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z943,Z5256,Z943,Z943⟩,⟨Z1729,Z5786,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7455,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4305,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z5380,Z1121,Z1121⟩,⟨(R u116 Z1854 116),Z6294,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2767 u125 125),(R Z7689 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4539,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),Z5522,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z740 71),Z4964,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5657,Z1553,Z1553⟩,⟨Z2207,Z7010,Z2207,Z2207⟩,Z3318⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3866,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1008 84),Z5303,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨(R u116 Z2598 116),(R Z7525 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4376,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5408,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1894,Z6386,Z1894,Z1894⟩,⟨Z2826,(R Z7735 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z590 76),Z4578,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5556 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2036,(R Z6842 u28 28),Z2036,Z2036⟩,Z3018⟩,⟨⟨(R u76 Z785 76),Z5015,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1594 127),(R Z5677 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u76 Z2284 76),(R Z7250 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5196,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1654 u94 94),(R Z5723 u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u48 Z2402 48),Z7337,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z269,Z4191,Z269,Z269⟩,⟨Z1051,Z5338,Z1051,Z1051⟩,⟨Z1787,Z5978,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7590 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4461,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1213 84),Z5454,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1937,(R Z6538 u28 28),Z1937,Z1937⟩,⟨(R u127 Z2869 127),(R Z7765 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z646,Z4679,Z646,Z646⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5602,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2081 u112 112),Z6904,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u116 Z3117 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z5239,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),Z5764,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7413 u28 28),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5359,Z1079,Z1079⟩,⟨Z1829,Z6070,Z1829,Z1829⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7645 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 (R u74 Z481 74) 76),Z4491,(R u76 (R u74 Z481 74) 76),(R u76 (R u74 Z481 74) 76)⟩,⟨(R u57 Z1244 57),Z5486,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1973,Z6650,Z1973,Z1973⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5629,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6977,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z5272,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1734,(R Z5802 u107 107),Z1734,Z1734⟩,⟨(R u121 Z2550 121),Z7474,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4316,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z5386 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1859,Z6314,Z1859,Z1859⟩,⟨(R u126 Z2800 126),(R Z7693 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4548,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),Z5527,(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154)⟩,⟨(R u71 Z2010 71),Z6787,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z748 71),Z4986,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1564,Z5661,Z1564,Z1564⟩,⟨(R u48 Z2243 48),Z7182,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3322⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5310,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1759,Z5833,Z1759,Z1759⟩,⟨Z2632,(R Z7530 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z4412,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5415,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1902,(R Z6410 u28 28),Z1902,Z1902⟩,⟨Z2832,(R Z7742 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z609,(R Z4592 u107 107),Z609,Z609⟩,⟨Z1379,Z5572,Z1379,Z1379⟩,⟨(R u48 Z2044 48),(R Z6847 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z796 76),Z5019,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1600,Z5683,Z1600,Z1600⟩,⟨Z2306,(R Z7256 u28 28),Z2306,Z2306⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5042,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5695,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7273,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4082,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5318 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1764,Z5857,Z1764,Z1764⟩,⟨(R u116 Z2645 116),Z7552,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4422,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5437,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1911,Z6434,Z1911,Z1911⟩,⟨Z2854,(R Z7749 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z621,(R Z4608 u107 107),Z621,Z621⟩,⟨Z1389,Z5584,Z1389,Z1389⟩,⟨Z2057,Z6859,Z2057,Z2057⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,Z5206,Z884,Z884⟩,⟨(R u1 Z1663 1),Z5745,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2414,(R Z7357 u28 28),Z2414,Z2414⟩⟩,⟨⟨Z288,Z4211,Z288,Z288⟩,⟨Z1060,Z5344,Z1060,Z1060⟩,⟨Z1814,Z6002,Z1814,Z1814⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7596 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4472,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z5464 u107 107),Z1222,Z1222⟩,⟨Z1951,(R Z6558 u28 28),Z1951,Z1951⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7797,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z654,Z4698,Z654,Z654⟩,⟨Z1433,Z5611,Z1433,Z1433⟩,⟨(R u57 Z2095 57),(R Z6922 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z5248,Z909,Z909⟩,⟨Z1715,Z5776,Z1715,Z1715⟩,⟨(R u57 Z2518 57),Z7429,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4283,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5371,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1845,Z6190,Z1845,Z1845⟩,⟨Z2749,(R Z7651 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u74 Z486 74),Z4508,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1265 121),Z5503,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),Z6690,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2928⟩,⟨⟨(R u7 Z719 7),Z4946,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,Z5641,Z1487,Z1487⟩,⟨(R u74 Z2171 74),(R Z6994 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨Z141,Z3732,Z141,Z141⟩,⟨(R u84 Z997 84),(R Z5280 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1743,(R Z5808 u107 107),Z1743,Z1743⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7491 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4336 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5393,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1864 116),Z6350,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2812 126),Z7706,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4566,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u74 Z1322 74),(R Z5542 u107 107),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u71 Z2019 71),Z6812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u48 Z762 48),Z4996,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u127 Z1583 127),Z5668,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2250,(R Z7217 u28 28),Z2250,Z2250⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5047,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1639,Z5700,Z1639,Z1639⟩,⟨Z2336,Z7301,Z2336,Z2336⟩⟩,⟨⟨Z247,Z4106,Z247,Z247⟩,⟨Z1032,Z5324,Z1032,Z1032⟩,⟨Z1770,Z5864,Z1770,Z1770⟩,⟨(R u116 Z2693 116),(R Z7568 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4434 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,(R Z5445 u107 107),Z1197,Z1197⟩,⟨Z1921,(R Z6494 u28 28),Z1921,Z1921⟩,⟨(R u127 Z2860 127),(R Z7754 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z629,(R Z4615 u107 107),Z629,Z629⟩,⟨Z1393,Z5590,Z1393,Z1393⟩,⟨Z2069,Z6869,Z2069,Z2069⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z890 u20 20),Z5212,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5755 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2459 48),Z7371,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z292,Z4224,Z292,Z292⟩,⟨Z1070,Z5350,Z1070,Z1070⟩,⟨Z1818,Z6018,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7612,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u74 Z472 74),Z4476,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u84 Z1226 84),Z5470,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1960,Z6578,Z1960,Z1960⟩,⟨Z2908,Z7818,Z2908,Z2908⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z4704,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5615,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2119 121),Z6941,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3645,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z938 u20 20),Z5253,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R Z7448 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4299,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5377,Z1108,Z1108⟩,⟨(R u116 Z1850 116),Z6218,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2761,Z7662,Z2761,Z2761⟩⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨(R u121 Z1274 121),Z5517,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),Z6726,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z725 7),Z4950,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5653,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2196,(R Z6998 u28 28),Z2196,Z2196⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3823,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5290,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1750,Z5823,Z1750,Z1750⟩,⟨(R u116 Z2587 116),(R Z7512 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5404,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1876,Z6370,Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z7723,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4572,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨Z1355,Z5548,Z1355,Z1355⟩,⟨Z2030,(R Z6839 u28 28),Z2030,Z2030⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u48 Z774 48),Z5000,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u127 Z1589 127),(R Z5674 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2266 u12 12),(R Z7238 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5054,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1650,Z5715,Z1650,Z1650⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7322 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z266,Z4114,Z266,Z266⟩,⟨Z1046,Z5330,Z1046,Z1046⟩,⟨Z1777,Z5962,Z1777,Z1777⟩,⟨(R u116 Z2697 116),Z7582,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4450,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5450,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨(R u127 Z2865 127),(R Z7759 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z638,Z4643,Z638,Z638⟩,⟨Z1424,Z5595,Z1424,Z1424⟩,⟨(R Z2078 u112 112),Z6874,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z5233,Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z5759 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7385,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z296,Z4243,Z296,Z296⟩,⟨Z1075,Z5355,Z1075,Z1075⟩,⟨Z1823,Z6050,Z1823,Z1823⟩,⟨Z2735,Z7623,Z2735,Z2735⟩⟩,⟨⟨(R u76 (R u74 Z478 74) 76),Z4484,(R u76 (R u74 Z478 74) 76),(R u76 (R u74 Z478 74) 76)⟩,⟨Z1235,(R Z5478 u107 107),Z1235,Z1235⟩,⟨Z1969,Z6614,Z1969,Z1969⟩,Z2913⟩,⟨⟨(R u74 Z689 74),Z4724,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1447,(R Z5623 u107 107),Z1447,Z1447⟩,⟨Z2136,Z6965,Z2136,Z2136⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),Z5266,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1730,(R Z5790 u107 107),Z1730,Z1730⟩,⟨(R u121 Z2544 121),Z7468,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4306,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R Z5382 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1856 116),Z6298,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2769 u125 125),(R Z7690 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4542,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1280 121),(R Z5523 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1996 7),Z6773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z742 71),Z4973,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5658,Z1554,Z1554⟩,⟨Z2209,Z7011,Z2209,Z2209⟩,Z3319⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3868,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5305,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1756,Z5828,Z1756,Z1756⟩,⟨(R u116 Z2602 116),(R Z7526 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4379,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5410,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1898,Z6390,Z1898,Z1898⟩,⟨Z2828,(R Z7736 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z591 76),Z4582,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5557 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u48 Z2038 48),(R Z6843 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z3020 57)⟩,⟨⟨Z787,Z5016,Z787,Z787⟩,⟨(R u127 Z1595 127),(R Z5678 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u76 Z2288 76),(R Z7251 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5198,Z859,Z859⟩,⟨(R Z1655 u94 94),Z5728,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u48 Z2403 48),Z7347,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z270,Z4194,Z270,Z270⟩,⟨Z1053,Z5340,Z1053,Z1053⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7591 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4462,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1215 84),Z5458,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2874,Z7770,Z2874,Z2874⟩⟩,⟨⟨Z647,Z4683,Z647,Z647⟩,⟨(R u84 Z1429 84),Z5604,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2082 u112 112),Z6910,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3120⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z5241,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),Z5765,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7417,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z305 7),Z4266,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5360,Z1082,Z1082⟩,⟨Z1831,Z6074,Z1831,Z1831⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7646 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 (R u74 Z482 74) 76),Z4494,(R u76 (R u74 Z482 74) 76),(R u76 (R u74 Z482 74) 76)⟩,⟨(R u57 Z1245 57),Z5494,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1974 u110 110),Z6654,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2920⟩,⟨⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5630,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z6982 u28 28),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z5273,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1735,(R Z5803 u107 107),Z1735,Z1735⟩,⟨(R u121 Z2551 121),Z7476,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4321,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5387 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u116 Z1860 116),Z6322,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2803 126),(R Z7694 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),(R Z4554 u107 107),(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5528,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2012 71),Z6788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z749 71),Z4989,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1565,(R Z5663 u107 107),Z1565,Z1565⟩,⟨Z2244,(R Z7192 u28 28),Z2244,Z2244⟩,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4060,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5314,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1760,Z5835,Z1760,Z1760⟩,⟨(R (R Z2634 u52 52) u179 179),Z7533,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z361 71),Z4413,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5429,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1903,Z6414,Z1903,Z1903⟩,⟨Z2837,(R Z7743 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z611,(R Z4598 u107 107),Z611,Z611⟩,⟨Z1381,Z5574,Z1381,Z1381⟩,⟨Z2046,Z6850,Z2046,Z2046⟩,(R u57 Z3033 57)⟩,⟨⟨Z798,(R Z5023 u107 107),Z798,Z798⟩,⟨Z1606,Z5684,Z1606,Z1606⟩,⟨Z2310,Z7259,Z2310,Z2310⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3425,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5043,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5696,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7279,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z7553,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4423,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5441,Z1177,Z1177⟩,⟨Z1914,Z6446,Z1914,Z1914⟩,⟨Z2855,(R Z7750 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z623,(R Z4610 u107 107),Z623,Z623⟩,⟨Z1390,Z5587,Z1390,Z1390⟩,⟨Z2059,Z6863,Z2059,Z2059⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),Z5209,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1666 1),Z5748,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2441 127),(R Z7359 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨Z1062,Z5346,Z1062,Z1062⟩,⟨(R Z1815 u107 107),Z6006,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7599,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u76 (R u74 Z467 74) 76),Z4473,(R u76 (R u74 Z467 74) 76),(R u76 (R u74 Z467 74) 76)⟩,⟨Z1223,Z5467,Z1223,Z1223⟩,⟨Z1953,(R Z6566 u28 28),Z1953,Z1953⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7798,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z4699,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5612,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2097 57),Z6923,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3641,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z915,(R Z5249 u107 107),Z915,Z915⟩,⟨Z1718,Z5777,Z1718,Z1718⟩,⟨(R u57 Z2521 57),Z7438,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4291,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5373 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1846,(R Z6194 u28 28),Z1846,Z1846⟩,⟨Z2755,Z7654,Z2755,Z2755⟩⟩,⟨⟨(R u74 Z491 74),Z4514,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1268 121),Z5504,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z6698,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z720 7),Z4947,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,Z5645,Z1490,Z1490⟩,⟨(R u74 Z2177 74),(R Z6995 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3756,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5282 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1744,(R Z5809 u107 107),Z1744,Z1744⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7495,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1866,Z6358,Z1866,Z1866⟩,⟨(R u126 Z2813 126),Z7712,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4568,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R u74 Z1328 74),Z5545,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u71 Z2021 71),Z6823,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u48 Z768 48),Z4997,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1585,Z5669,Z1585,Z1585⟩,⟨(R u48 Z2253 48),Z7221,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5048,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,Z5702,Z1640,Z1640⟩,⟨Z2339,Z7302,Z2339,Z2339⟩⟩,⟨⟨Z261,Z4108,Z261,Z261⟩,⟨Z1038,Z5325,Z1038,Z1038⟩,⟨Z1771,Z5866,Z1771,Z1771⟩,⟨(R u116 Z2694 116),Z7570,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4440,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,Z5446,Z1202,Z1202⟩,⟨Z1922,Z6498,Z1922,Z1922⟩,⟨(R u127 Z2862 127),(R Z7755 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z631,(R Z4616 u107 107),Z631,Z631⟩,⟨Z1421,Z5592,Z1421,Z1421⟩,⟨Z2072,Z6870,Z2072,Z2072⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5216,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),(R Z5756 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2461 48),Z7372,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z293,Z4231,Z293,Z293⟩,⟨Z1072,Z5352,Z1072,Z1072⟩,⟨Z1819,Z6026,Z1819,Z1819⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7614,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4478 u107 107),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1962,Z6586,Z1962,Z1962⟩,⟨(R u116 Z2909 116),Z7823,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u74 Z679 74),Z4711,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u84 Z1438 84),(R Z5617 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2126 121),(R Z6949 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3647,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z940 u20 20),Z5254,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1726,Z5783,Z1726,Z1726⟩,⟨(R u121 Z2538 121),(R Z7449 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4302,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5378,Z1114,Z1114⟩,⟨Z1851,(R Z6254 u28 28),Z1851,Z1851⟩,⟨Z2764,Z7666,Z2764,Z2764⟩⟩,⟨⟨(R Z514 u12 12),Z4531,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5519,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1992 7),(R Z6754 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z733 71),Z4954,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5654 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2198,(R Z7000 u28 28),Z2198,Z2198⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3824,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5298,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1751,Z5824,Z1751,Z1751⟩,⟨(R u116 Z2589 116),Z7516,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4363,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),Z5405,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1879,Z6374,Z1879,Z1879⟩,⟨Z2821,Z7729,Z2821,Z2821⟩⟩,⟨⟨(R u76 (R u74 Z588 74) 76),Z4574,(R u76 (R u74 Z588 74) 76),(R u76 (R u74 Z588 74) 76)⟩,⟨Z1358,Z5549,Z1358,Z1358⟩,⟨(R u48 Z2032 48),(R Z6840 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u48 Z778 48),Z5010,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1590,(R Z5675 u107 107),Z1590,Z1590⟩,⟨Z2282,Z7242,Z2282,Z2282⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5193,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1652,(R Z5721 u107 107),Z1652,Z1652⟩,⟨(R (R Z2346 u110 110) u125 125),Z7326,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z267,Z4115,Z267,Z267⟩,⟨Z1047,Z5334,Z1047,Z1047⟩,⟨Z1779,Z5970,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7588 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4454,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1209 84),Z5451,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1928,Z6518,Z1928,Z1928⟩,⟨(R u127 Z2866 127),(R Z7760 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z641,Z4644,Z641,Z641⟩,⟨(R u84 Z1425 84),Z5596,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2079,Z6878,Z2079,Z2079⟩,(R u116 Z3105 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z5235,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),Z5762,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7387,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z297,Z4244,Z297,Z297⟩,⟨Z1076,Z5357,Z1076,Z1076⟩,⟨Z1825,(R Z6062 u28 28),Z1825,Z1825⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7633 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z4489,(R u76 (R u74 Z479 74) 76),(R u76 (R u74 Z479 74) 76)⟩,⟨(R u57 Z1239 57),(R Z5479 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1971 u110 110),Z6626,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2914⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4925,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1461,Z5626,Z1461,Z1461⟩,⟨Z2138,(R Z6972 u28 28),Z2138,Z2138⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z5268 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1731,(R Z5793 u107 107),Z1731,Z1731⟩,⟨(R u121 Z2547 121),Z7469,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4307,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z5384 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1857,Z6306,Z1857,Z1857⟩,⟨(R Z2770 u125 125),(R Z7691 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z545 u107 107),Z4543,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1282,Z5524,Z1282,Z1282⟩,⟨(R u7 Z1997 7),(R Z6783 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z745 71),Z4975,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,Z5659,Z1555,Z1555⟩,⟨(R Z2210 u171 171),Z7016,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3320⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3939 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1010 84),Z5307,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1757,Z5829,Z1757,Z1757⟩,⟨Z2611,(R Z7527 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z342 7),Z4391,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5412,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1899,Z6398,Z1899,Z1899⟩,⟨Z2829,(R Z7740 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z597 76),Z4583,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1373,Z5562,Z1373,Z1373⟩,⟨(R u48 Z2041 48),(R Z6844 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z790 76),Z5017,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u127 Z1597 127),Z5681,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7252 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5202,Z864,Z864⟩,⟨(R Z1656 u94 94),Z5730,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u48 Z2406 48),Z7348,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z271,Z4196,Z271,Z271⟩,⟨Z1054,Z5341,Z1054,Z1054⟩,⟨Z1791,(R Z5990 u28 28),Z1791,Z1791⟩,⟨(R u116 Z2703 116),(R Z7592 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4463,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5459,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2878,Z7776,Z2878,Z2878⟩⟩,⟨⟨Z649,Z4686,Z649,Z649⟩,⟨(R u76 Z1430 76),Z5606,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2083,Z6911,Z2083,Z2083⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z5243,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1706,Z5766,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z7418,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4271,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5361,Z1088,Z1088⟩,⟨Z1833,Z6086,Z1833,Z1833⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7647 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u74 Z483 74),Z4498,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u57 Z1248 57),Z5496,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1975 u110 110),Z6658,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 Z713 7),Z4937,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5638,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6986,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z5274,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1739,(R Z5804 u107 107),Z1739,Z1739⟩,⟨Z2556,Z7478,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z330 71),Z4330,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5388 u107 107),Z1129,Z1129⟩,⟨(R u116 Z1861 116),Z6326,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 Z2806 126),(R Z7696 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R Z4555 u107 107),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5529,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2013 71),Z6789,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z751 71),Z4991,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u63 63),Z5664,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2245,Z7196,Z2245,Z2245⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5315,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1761,Z5853,Z1761,Z1761⟩,⟨(R (R Z2635 u52 52) u179 179),Z7535,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z362 71),Z4414,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5431,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1905,Z6418,Z1905,Z1905⟩,⟨(R Z2849 u63 63),(R Z7744 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z615,(R Z4600 u107 107),Z615,Z615⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨(R u48 Z2047 48),Z6856,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z801 76),(R Z5027 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1614,Z5685,Z1614,Z1614⟩,⟨Z2313,Z7266,Z2313,Z2313⟩,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34743 ok34743)
