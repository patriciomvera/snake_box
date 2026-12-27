import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25745 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350985551916) (lf 155653) (lf 155653)) (node (lf 1053944579064422562) (lf 828747002958528520) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311441764505) (lf 3244321)) (node (node (lf 5436219409) (lf 963869283820683316) (lf 5436219409) (lf 5436219409)) (node (lf 104466155389082) (lf 1071957875780075532) (lf 104466155389082) (lf 104466155389082)) (lf 15101321377) (lf 3359083)) (node (node (lf 119307280507017) (lf 117661435084876) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575865442438) (lf 828759099599880230) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129207851638955) (lf 12482723851)) (node (node (lf 123705863938193) (lf 9372062994310682837068) (lf 123705863938193) (lf 123705863938193)) (node (lf 62128917192781) (lf 1044942878440718398) (lf 62128917192781) (lf 62128917192781)) (lf 25233924214) (lf 9371927857734559154200))) (node (node (node (lf 188423) (lf 981879284283686956) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1044931879700398088) (lf 11879702699) (lf 11879702699)) (lf 52232909840411) (lf 3522871)) (node (node (lf 3422773267) (lf 1035926877858742324) (lf 3422773267) (lf 3422773267)) (node (lf 96114251522628260181950494) (lf 127555698081814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15504007331) (lf 3506547)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (node (lf 129207314784459) (lf 127557845696550) (lf 129207314784459) (lf 129207314784459)) (lf 131407411994799) (lf 16643981323)) (node (node (lf 1482915) (lf 9372062998708729348180) (lf 1482915) (lf 1482915)) (node (lf 14430150867) (lf 972891881875308612) (lf 14430150867) (lf 14430150867)) (lf 1720444884563509310) (lf 100066027552796))) (node (node (node (lf 81000833945388945089052676) (lf 9150404814656219037748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92484965266054652776169490) (lf 8781532959386884407304) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 69825498701911) (lf 3375445)) (node (node (lf 14295670941) (lf 136351656640566) (lf 14295670941) (lf 14295670941)) (node (lf 13624713411) (lf 828753601236353050) (lf 13624713411) (lf 13624713411)) (lf 13208400242012121219110) (lf 3473791)) (node (node (lf 87971467575436) (lf 139652607492186) (lf 87971467575436) (lf 87971467575436)) (node (lf 114912724082885) (lf 1044957171152568368) (lf 114912724082885) (lf 114912724082885)) (lf 811091) (lf 1117015861950873696)) (node (node (lf 8486322024707295297670) (lf 9150612004428334268512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564368595) (lf 999917878491463760) (lf 14564368595) (lf 14564368595)) (lf 17047683296) (lf 9150548916650155622428))) (node (node (node (lf 1433735) (lf 7822338320538517733428) (lf 1433735) (lf 1433735)) (node (lf 1107989974220062870) (lf 828750301761896460) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9371954918371161194702) (lf 3342687)) (node (node (lf 118209782145171) (lf 112162668904506) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377182403) (lf 127555698163744) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 10469212171)) (node (node (lf 12819095707) (lf 15704391786) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 118760544862278) (lf 6375989319) (lf 6375989319)) (lf 7986798679) (lf 119856968712216)) (node (node (lf 58827831877675) (lf 1144039658134306916) (lf 58827831877675) (lf 58827831877675)) (lf 135804653084887) (lf 3162383) (lf 8633895976193365557292)))) (node (node (node (node (lf 1204359) (lf 8265060173910305767468) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 7231844327605877866504) (lf 3288702989) (lf 3288702989)) (lf 136904298930389) (lf 3309867)) (node (node (lf 14026940557) (lf 8634058110177997701172) (lf 14026940557) (lf 14026940557)) (node (lf 483373) (lf 8781559983183671934988) (lf 483373) (lf 483373)) (lf 15101206689) (lf 3506539)) (node (node (lf 14563942553) (lf 126457528238156) (lf 14563942553) (lf 14563942553)) (node (lf 5436399625) (lf 909828290939273254) (lf 5436399625) (lf 5436399625)) (lf 129207784521898) (lf 14362402902)) (node (node (lf 1008894837821505680) (lf 9371909876321398472788) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 123709085573325) (lf 1044946176975650878) (lf 123709085573325) (lf 123709085573325)) (lf 16712130777) (lf 9150611964845915668504))) (node (node (node (lf 1237127) (lf 9150593961442522431532) (lf 1237127) (lf 1237127)) (node (lf 12819226795) (lf 909828288926007304) (lf 12819226795) (lf 12819226795)) (lf 1558297154224209946) (lf 3309887)) (node (node (lf 10403111059) (lf 1144013269855240244) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866543) (lf 7674728322658879438870) (lf 140200551866543) (lf 140200551866543)) (lf 1876069) (lf 3424633)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (node (lf 129207314768067) (lf 1044939578563608618) (lf 129207314768067) (lf 129207314768067)) (lf 1144045712696983726) (lf 1008923973335646294)) (node (node (lf 15369412771) (lf 1008923971792142422) (lf 15369412771) (lf 15369412771)) (node (lf 14698602707) (lf 1044957172494745668) (lf 14698602707) (lf 14698602707)) (lf 17114783935) (lf 112160655638556))) (node (node (node (lf 112711552868493) (lf 9150422829054728552500) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 972891877848776712) (lf 1499191) (lf 1499191)) (lf 105784551419033653416149022) (lf 3490133)) (node (node (lf 116560313417874) (lf 7896161326730020814902) (lf 116560313417874) (lf 116560313417874)) (node (lf 14161600707) (lf 1044942876024799258) (lf 14161600707) (lf 14161600707)) (lf 135805726957799) (lf 126452897726475)) (node (node (lf 4228128799) (lf 15033303136) (lf 4228128799) (lf 4228128799)) (node (lf 936861435992506508) (lf 118760007991358) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023651) (lf 1144042956669141003)) (node (node (lf 15637880999) (lf 9371981940512506298464) (lf 15637880999) (lf 15637880999)) (node (lf 1761367) (lf 130857454731374) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 1116978477548830748))) (node (node (node (lf 1695919) (lf 9150503893848021368884) (lf 1695919) (lf 1695919)) (node (lf 12416639129) (lf 7453232280287582666764) (lf 12416639129) (lf 12416639129)) (lf 9371954918370892693662) (lf 3473761)) (node (node (lf 7896026202252887867526) (lf 123157785346106) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125358554259650) (lf 1044942876427452448) (lf 125358554259650) (lf 125358554259650)) (lf 16712016103) (lf 11543085067)) (node (node (lf 14966841503) (lf 17046683760) (lf 14966841503) (lf 14966841503)) (node (lf 14027448519) (lf 936859785516154954) (lf 14027448519) (lf 14027448519)) (lf 16712130791) (lf 128653061865496)) (node (node (lf 129204361732267) (lf 1144040757645934694) (lf 129204361732267) (lf 129204361732267)) (lf 135804250415255) (lf 3162391) (lf 8633913990591875072044)))) (node (node (node (node (lf 1597587) (lf 8043744281021662281772) (lf 1597587) (lf 1597587)) (node (lf 96768634470540) (lf 1044923083607244808) (lf 96768634470540) (lf 96768634470540)) (lf 1117015867454570708) (lf 3375413)) (node (node (lf 11879587985) (lf 8634085131775761973300) (lf 11879587985) (lf 11879587985)) (node (lf 368669) (lf 828753600967917590) (lf 368669) (lf 368669)) (lf 7181475939) (lf 3408241)) (node (node (lf 119307817394313) (lf 139651667968076) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663051) (lf 127555698212902) (lf 1663051) (lf 1663051)) (lf 69826572574827) (lf 15033171979)) (node (node (lf 2886000675) (lf 8634112170965712289876) (lf 2886000675) (lf 2886000675)) (node (lf 1008921229322190992) (lf 127557845893182) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712016057) (lf 1116976278525575192))) (node (node (node (lf 9739988966106397196292) (lf 9371999926323713490988) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 127555697967112) (lf 16040583343) (lf 16040583343)) (lf 122060489244874) (lf 3342663)) (node (node (lf 12147957907) (lf 116560447045686) (lf 12147957907) (lf 12147957907)) (node (lf 1144019321196232862) (lf 1044943975268007958) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 23891583044) (lf 3539321)) (node (node (lf 981886983952629915) (lf 136353804124246) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1053962173263995074) (lf 118759605272624) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129856716849) (lf 1117010364392734806)) (node (node (lf 125356406571170) (lf 1117010363386036310) (lf 125356406571170) (lf 125356406571170)) (node (lf 14698569875) (lf 999917877820375110) (lf 14698569875) (lf 14698569875)) (lf 140204310388959) (lf 123155772080156))) (node (node (node (lf 112161729937549) (lf 119858847760436) (lf 112161729937549) (lf 112161729937549)) (node (lf 11437512784544503578646) (lf 999917873659625480) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123710025195679) (lf 3490135)) (node (node (lf 84023517438318590189256710) (lf 9150548930943806783542) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8338874188302428700867) (lf 828753601639006240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631) (lf 954846692946640920)) (node (node (lf 4228112407) (lf 128658162139236) (lf 4228112407) (lf 4228112407)) (node (lf 114362968211596) (lf 909834889216999492) (lf 114362968211596) (lf 114362968211596)) (lf 2023543) (lf 774702706307989528)) (node (node (lf 1908913) (lf 1144037459111051360) (lf 1908913) (lf 1908913)) (lf 12618104422856248672326) (lf 3227913) (lf 8412526040109193527340))) (node (node (node (lf 2214731789) (lf 8412670159695316156468) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 828759097855049740) (lf 16711622837) (lf 16711622837)) (lf 193520556818512) (lf 3391845)) (node (node (lf 18143619768329) (lf 12483166266) (lf 18143619768329) (lf 18143619768329)) (node (lf 6912925767) (lf 1044946174962384928) (lf 6912925767) (lf 6912925767)) (lf 61030076604459) (lf 1008905281637974068)) (node (node (lf 53328528744465) (lf 9150548943038434689100) (lf 53328528744465) (lf 53328528744465)) (node (lf 14966972619) (lf 127557308973136) (lf 14966972619) (lf 14966972619)) (lf 17114783959) (lf 8265060162915189489688)) (node (node (lf 102816082649251) (lf 1144050653250650224) (lf 102816082649251) (lf 102816082649251)) (lf 9076798002144061571270) (lf 3326231) (lf 116559775957036)))) (node (node (node (node (lf 4630585349) (lf 8265123224305089069100) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 972868788104249352) (lf 7449485359) (lf 7449485359)) (lf 1117015867454570648) (lf 3522869)) (node (node (lf 1204243) (lf 8486529193584326639668) (lf 1204243) (lf 1204243)) (node (lf 69823216672799) (lf 891813891356016662) (lf 69823216672799) (lf 69823216672799)) (lf 15369789635) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 125358553464916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 120410416455883) (lf 972886382303821862) (lf 120410416455883) (lf 120410416455883)) (lf 61030076833839) (lf 15704342535)) (node (node (lf 11476983971) (lf 9150639019429028773972) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 972886384317087812) (lf 5839167571) (lf 5839167571)) (lf 2089087) (lf 9150359765465805717532))) (node (node (node (lf 221195) (lf 100067638165556) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 1044939576281907208) (lf 11879686289) (lf 11879686289)) (lf 999919527894007962) (lf 3375437)) (node (node (lf 14295670931) (lf 125356540198966) (lf 14295670931) (lf 14295670931)) (node (lf 5033746499) (lf 999917874599149590) (lf 5033746499) (lf 5033746499)) (lf 127558718603460) (lf 3359103)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (node (lf 42336231399437) (lf 972891880533131312) (lf 42336231399437) (lf 42336231399437)) (lf 202317723467824) (lf 1144034160575987723)) (node (node (lf 15503515811) (lf 9150612001129799385178) (lf 15503515811) (lf 15503515811)) (node (lf 186922681647172) (lf 1071984267951456326) (lf 186922681647172) (lf 186922681647172)) (lf 1148553160883421374) (lf 10469900316))) (node (node (node (lf 1302673) (lf 128654940913716) (lf 1302673) (lf 1302673)) (node (lf 855785096552431766) (lf 1071984263790706696) (lf 855785096552431766) (lf 855785096552431766)) (lf 140202699612375) (lf 3473755)) (node (node (lf 100615582834835) (lf 9371972910223507357750) (lf 100615582834835) (lf 100615582834835)) (node (lf 6778691653) (lf 891813892027105312) (lf 6778691653) (lf 6778691653)) (lf 9076870068535266394310) (lf 1035911486239457304)) (node (node (lf 10805829783) (lf 128658296356966) (lf 10805829783) (lf 10805829783)) (node (lf 7449747535) (lf 127556503666756) (lf 7449747535) (lf 7449747535)) (lf 8121147447) (lf 9150404799263056248856)) (node (node (lf 15637881009) (lf 1053967664647323748) (lf 15637881009) (lf 15637881009)) (lf 122610110882003) (lf 3195149) (lf 100067101294636))) (node (node (node (lf 3288473609) (lf 9371900851529957670964) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 936849886958714892) (lf 34638576050203) (lf 34638576050203)) (lf 15101321433) (lf 3359079)) (node (node (lf 10805780631) (lf 918836586081779770) (lf 10805780631) (lf 10805780631)) (node (lf 127008023044291) (lf 999917875270238240) (lf 127008023044291) (lf 127008023044291)) (lf 1630361895557480490) (lf 954863185621057590)) (node (node (lf 123705863954589) (lf 9150611993433217990732) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040845519) (lf 127558248497246) (lf 16040845519) (lf 16040845519)) (lf 16577650871) (lf 8265105198911463276568)) (node (node (lf 837765199746654370) (lf 7231799291609604079624) (lf 837765199746654370) (lf 837765199746654370)) (lf 9076798002144061472918) (lf 3277083) (lf 125355869110316))))) (node (node (node (node (node (lf 286725) (lf 139649520484396) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 972862191034384392) (lf 1417261) (lf 1417261)) (lf 136904298930391) (lf 3227943)) (node (node (lf 9731940489) (lf 9150548929844295155764) (lf 9731940489) (lf 9731940489)) (node (lf 12550750362) (lf 7453340366678639755276) (lf 12550750362) (lf 12550750362)) (lf 15101272273) (lf 3391851)) (node (node (lf 119309428007063) (lf 119860458373196) (lf 119309428007063) (lf 119309428007063)) (node (lf 8486466157489704943750) (lf 855785095410728998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857656139978) (lf 13690830859)) (node (node (lf 123705863905425) (lf 8043744303011894837332) (lf 123705863905425) (lf 123705863905425)) (node (lf 7584096337) (lf 7674737351848366751806) (lf 7584096337) (lf 7584096337)) (lf 25233924214) (lf 8486511163792654336024))) (node (node (node (lf 319495) (lf 9150566939844758159404) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 855785093397463048) (lf 12819243183) (lf 12819243183)) (lf 50033349713947) (lf 3211583)) (node (node (lf 1237139) (lf 1053941276368257076) (lf 1237139) (lf 1237139)) (node (lf 105015911309487) (lf 1071957876451164182) (lf 105015911309487) (lf 105015911309487)) (lf 15772442819) (lf 3252619)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410416439491) (lf 1044957170481479718) (lf 120410416439491) (lf 120410416439491)) (lf 140203773485263) (lf 17046683655)) (node (node (lf 1876131) (lf 8412697199984778100822) (lf 1876131) (lf 1876131)) (node (lf 14698586323) (lf 8191291225207982391364) (lf 14698586323) (lf 14698586323)) (lf 1720444884026638398) (lf 9150404801462079504412))) (node (node (node (lf 81000834017446539126980612) (lf 102266661453876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 972886380290555912) (lf 1482805) (lf 1482805)) (lf 69825364451415) (lf 3391829)) (node (node (lf 98966516727954) (lf 139650191573046) (lf 98966516727954) (lf 98966516727954)) (node (lf 14161584323) (lf 882806692369694746) (lf 14161584323) (lf 14161584323)) (lf 13208400238163494748198) (lf 3506559)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 882809992917844030) (lf 112713566560397) (lf 112713566560397)) (lf 811059) (lf 1144037459715145824)) (node (node (lf 1515687) (lf 9371972933313251541088) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 127557846040656) (lf 14295916741) (lf 14295916741)) (lf 3449251) (lf 8634103132980131954716))) (node (node (node (lf 1695879) (lf 8265060178308352278580) (lf 1695879) (lf 1695879)) (node (lf 12416639157) (lf 972865489837752332) (lf 12416639157) (lf 12416639157)) (lf 8265145767599913156766) (lf 3375457)) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377247941) (lf 1071957877122252832) (lf 125908377247941) (lf 125908377247941)) (lf 9076870067985174806694) (lf 1008892087498440732)) (node (node (lf 14966579355) (lf 136355146301546) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 999907981276201030) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 123155503644696)) (node (node (lf 90067113590792198824411146) (lf 9150639029324633423974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610110881943) (lf 3244303) (lf 819749697698054188)))) (node (node (node (node (lf 1335431) (lf 918828889500385324) (lf 1335431) (lf 1335431)) (node (lf 11879686315) (lf 7305631303900850290696) (lf 11879686315) (lf 11879686315)) (lf 123709622493337) (lf 3178801)) (node (node (lf 10805715081) (lf 981883682330198068) (lf 10805715081) (lf 10805715081)) (node (lf 483357) (lf 127557845483532) (lf 483357) (lf 483357)) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 12416393353) (lf 128656551526476) (lf 12416393353) (lf 12416393353)) (node (lf 5436383241) (lf 936849888703545382) (lf 5436383241) (lf 5436383241)) (lf 1071985919098699946) (lf 14362001419)) (node (node (lf 1008894837821472912) (lf 9150566961834990714964) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 123709085556881) (lf 972891881472655422) (lf 123709085556881) (lf 123709085556881)) (lf 16712130745) (lf 9371972893730832941080))) (node (node (node (lf 1368199) (lf 1035922479812231212) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 936849886690279432) (lf 16040452267) (lf 16040452267)) (lf 1558295504352788506) (lf 3350935)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866527) (lf 1044942875756363798) (lf 140200551866527) (lf 140200551866527)) (lf 195719848542276) (lf 3449251)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (node (lf 981897982156300482) (lf 127557845729322) (lf 981897982156300482) (lf 981897982156300482)) (lf 1076488969238724782) (lf 1035945571099918422)) (node (node (lf 1482925) (lf 9150593984532266614870) (lf 1482925) (lf 1482925)) (node (lf 14430134467) (lf 972891882009526342) (lf 14430134467) (lf 14430134467)) (lf 17114718431) (lf 116558702215196))) (node (node (node (lf 112711552966797) (lf 112162266251316) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 8191291192222633558024) (lf 30239992635415) (lf 30239992635415)) (lf 123710025195735) (lf 3539285)) (node (node (lf 116560313417880) (lf 9150539923744552026166) (lf 116560313417880) (lf 116560313417880)) (node (lf 15235342531) (lf 972891879056736282) (lf 15235342531) (lf 15235342531)) (lf 131407277777095) (lf 819738704125280280)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (node (lf 936861435992506508) (lf 127556101013566) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023635) (lf 139646433361931)) (node (node (lf 15637733513) (lf 1053965465624068192) (lf 15637733513) (lf 15637733513)) (node (lf 52232641470487) (lf 1071984269562069086) (lf 52232641470487) (lf 52232641470487)) (lf 3383707) (lf 6715425585324827770924))) (node (node (node (lf 927837191354318982) (lf 7896161325630509187124) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16711622839) (lf 828755799320117260) (lf 16711622839) (lf 16711622839)) (lf 9371950412022486253726) (lf 3490145)) (node (node (lf 7896026205551489900678) (lf 125356808634426) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1026937276964839618) (lf 7674737335355692335136) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16712016101) (lf 12080021511)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (node (lf 14966989007) (lf 127556906319946) (lf 14966989007) (lf 14966989007)) (lf 16712130775) (lf 10201464856)) (node (node (lf 102815948431523) (lf 9372063008604333998182) (lf 102815948431523) (lf 102815948431523)) (lf 122609976631495) (lf 3211543) (lf 9150422824656682041388)))) (node (node (node (node (lf 1597603) (lf 8412679162496524402732) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 828753600028393480) (lf 3288719403) (lf 3288719403)) (lf 1008925627905638552) (lf 3391797)) (node (node (lf 14027071633) (lf 1008905280094470196) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 828759098526138390) (lf 1564735) (lf 1564735)) (lf 7181492323) (lf 3441009)) (node (node (lf 119309428072601) (lf 117661971955796) (lf 119309428072601) (lf 119309428072601)) (node (lf 58829979623499) (lf 1071957877524906022) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929871) (lf 15301640203)) (node (node (lf 1368227) (lf 9150621005030519259220) (lf 1368227) (lf 1368227)) (node (lf 123159329751184) (lf 1071975471321563198) (lf 123159329751184) (lf 123159329751184)) (lf 16711884985) (lf 9372062965723380514840))) (node (node (node (lf 10268844169) (lf 1116987273641852972) (lf 10268844169) (lf 10268844169)) (node (lf 1450033) (lf 1071957875511640072) (lf 1450033) (lf 1450033)) (lf 122060489244826) (lf 3408201)) (node (node (lf 14295441555) (lf 117659958689846) (lf 14295441555) (lf 14295441555)) (node (lf 1144019320927797406) (lf 972891878788300822) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 128108474425541) (lf 3187075)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1053962173398212802) (lf 127555698294832) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 202317723713616) (lf 1144031962157006934)) (node (node (lf 10846928735012479320070) (lf 1144031961552912470) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043744303020015894674) (lf 127557845958726) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204310388927) (lf 125354795368476))) (node (node (node (lf 112161730035853) (lf 123157382692916) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015777091751) (lf 127557845450760) (lf 105015777091751) (lf 105015777091751)) (lf 123710025162959) (lf 3359067)) (node (node (lf 84023517546404981246148614) (lf 9371909859828724056118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 7305703374689027883040) (lf 1613893) (lf 1613893)) (lf 135805726941383) (lf 963853892201398296)) (node (node (lf 6375596055) (lf 15301738596) (lf 6375596055) (lf 6375596055)) (node (lf 1695823) (lf 936856486981271620) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 9371720692151699734552)) (node (node (lf 1515657) (lf 8634112179761805312100) (lf 1515657) (lf 1515657)) (lf 12618104422856248672278) (lf 3293449) (lf 8486313016404165951532))) (node (node (node (lf 3288473613) (lf 8634031088580233429044) (lf 3288473613) (lf 3288473613)) (node (lf 16711622809) (lf 7674638245168773726220) (lf 16711622809) (lf 16711622809)) (lf 193520556818464) (lf 3424613)) (node (node (lf 153933775577110) (lf 136351925076026) (lf 153933775577110) (lf 153933775577110)) (node (lf 98531217821735768159698950) (lf 972891879459389472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630363545429098570) (lf 1116991672695062580)) (node (node (lf 10625473221738958618640) (lf 981896876469731404) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16040714443) (lf 122060287705182) (lf 16040714443) (lf 16040714443)) (lf 17114783927) (lf 918817894384107544)) (node (node (lf 129204361715875) (lf 972854494452875272) (lf 129204361715875) (lf 129204361715875)) (lf 8191327264458147414166) (lf 3490073) (lf 117659287601196)))) (node (node (node (node (lf 4630618117) (lf 8412697176895033917484) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1044926382142177288) (lf 4228243495) (lf 4228243495)) (lf 1117015867454554264) (lf 3359031)) (node (node (lf 1812127763) (lf 1026919678603984948) (lf 1812127763) (lf 1812127763)) (node (lf 11732412989545260630046) (lf 936849887629803542) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789603) (lf 3391859)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (node (lf 129206509478091) (lf 972891879862042662) (lf 129206509478091) (lf 129206509478091)) (lf 110621361574202983892762670) (lf 15704342539)) (node (node (lf 15235080355) (lf 9371999948313946046548) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 8191246189211708604484) (lf 6107603027) (lf 6107603027)) (lf 69826438225983) (lf 98966515908636))) (node (node (node (lf 352267) (lf 7896026217641687826484) (lf 352267) (lf 352267)) (node (lf 97318457409680) (lf 972885280778911752) (lf 97318457409680) (lf 97318457409680)) (lf 1826911) (lf 3391821)) (node (node (lf 12147990681) (lf 126456051843126) (lf 12147990681) (lf 12147990681)) (node (lf 5570617411) (lf 127557845565462) (lf 5570617411) (lf 5570617411)) (lf 61029808136231) (lf 3383707)) (node (node (lf 88521223397517) (lf 128657491050586) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388872717) (lf 8191291214212866113584) (lf 44535388872717) (lf 44535388872717)) (lf 974947) (lf 1026943869403299936)) (node (node (lf 12282355879) (lf 1053962167089184858) (lf 12282355879) (lf 12282355879)) (node (lf 186922681647172) (lf 8191291228506517274698) (lf 186922681647172) (lf 186922681647172)) (lf 2089209) (lf 136349911810076))) (node (node (node (lf 1433745) (lf 12080513076) (lf 1433745) (lf 1433745)) (node (lf 1107989974287311014) (lf 6272586616372495335436) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 122610245099679) (lf 3490139)) (node (node (lf 100615985504407) (lf 9371981917422762115126) (lf 100615985504407) (lf 100615985504407)) (node (lf 55531042086981) (lf 936849888300892192) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266394278) (lf 83571944325144)) (node (node (lf 12819112095) (lf 15435956326) (lf 12819112095) (lf 12819112095)) (node (lf 5302214727) (lf 1071964475802632260) (lf 5302214727) (lf 5302214727)) (lf 8523800679) (lf 102264782405656)) (node (node (lf 15637880969) (lf 9150639028225121796196) (lf 15637880969) (lf 15637880969)) (lf 119311441748167) (lf 3244301) (lf 8043600165833586163756))) (node (node (node (lf 5435957257) (lf 8043744285419708792884) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 118759604977676) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179297) (lf 3408231)) (node (node (lf 10268893321) (lf 9150548933142830039098) (lf 10268893321) (lf 10268893321)) (node (lf 963883583311200390) (lf 127557845647392) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407411962059) (lf 963870384875814966)) (node (node (lf 123705863954585) (lf 9371972922318135263308) (lf 123705863954585) (lf 123705863954585)) (node (lf 1712209) (lf 1071978769453793374) (lf 1712209) (lf 1712209)) (lf 9372063017957162926262) (lf 963853890657894424)) (node (node (lf 1053937981860438178) (lf 7674521149379438624776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9076798001593970114710) (lf 3293467) (lf 126455380754476))))) (node (node (node (node (node (lf 286739) (lf 7822338316140471222316) (lf 286739) (lf 286739)) (node (lf 3288703019) (lf 1044919785072312328) (lf 3288703019) (lf 3288703019)) (lf 123709622509721) (lf 3309863)) (node (node (lf 10805715085) (lf 9371909858729212428340) (lf 10805715085) (lf 10805715085)) (node (lf 104466155389082) (lf 8191264172823892541452) (lf 104466155389082) (lf 104466155389082)) (lf 123709622460577) (lf 3441003)) (node (node (lf 10805780617) (lf 123158993305676) (lf 10805780617) (lf 10805780617)) (node (lf 5436399685) (lf 882806693175001126) (lf 5436399685) (lf 5436399685)) (lf 130857656139946) (lf 14227767303)) (node (node (lf 725166411895472272) (lf 8634040113371674230868) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6510223377) (lf 972886383914434622) (lf 6510223377) (lf 6510223377)) (lf 3080313) (lf 1008889886931681304))) (node (node (node (lf 581639) (lf 9371927868729675431980) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 882806691161735176) (lf 16040468655) (lf 16040468655)) (lf 1558297154224275530) (lf 3244351)) (node (node (lf 1269907) (lf 9150639001836842729524) (lf 1269907) (lf 1269907)) (node (lf 105015911309471) (lf 972881983183503382) (lf 105015911309471) (lf 105015911309471)) (lf 15772442787) (lf 3375481)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (node (lf 129206509461699) (lf 118759605223466) (lf 129206509461699) (lf 129206509461699)) (lf 140203773485231) (lf 17046683659)) (node (node (lf 12148121763) (lf 9150566962934502342742) (lf 12148121763) (lf 12148121763)) (node (lf 14295916739) (lf 1044949475913236548) (lf 14295916739) (lf 14295916739)) (lf 17114783983) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 8486340042399976734772) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669964338) (lf 1044943974328483848) (lf 20669964338) (lf 20669964338)) (lf 69825364451407) (lf 3424597)) (node (node (lf 116558702772370) (lf 9150503894947532996662) (lf 116558702772370) (lf 116558702772370)) (node (lf 15235326147) (lf 891813891624452122) (lf 15235326147) (lf 15235326147)) (lf 131407277777123) (lf 117656804573195)) (node (node (lf 2214846491) (lf 126458870415456) (lf 2214846491) (lf 2214846491)) (node (lf 114912724033677) (lf 891817192172601406) (lf 114912724033677) (lf 114912724033677)) (lf 679987) (lf 1144039658134208523)) (node (node (lf 1368201) (lf 8634112177562782056544) (lf 1368201) (lf 1368201)) (node (lf 14564368581) (lf 1044957173300052048) (lf 14564368581) (lf 14564368581)) (lf 3482023) (lf 9150611967044938924060))) (node (node (node (lf 1433759) (lf 8412634130898297126964) (lf 1433759) (lf 1433759)) (node (lf 101717107974297) (lf 1044923083875680268) (lf 101717107974297) (lf 101717107974297)) (lf 9371954918371161194654) (lf 3408225)) (node (node (lf 6715326495144419672198) (lf 117660227125306) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 116561924366530) (lf 7305793446681575456800) (lf 116561924366530) (lf 116561924366530)) (lf 136904835916005) (lf 11543085063)) (node (node (lf 12819095703) (lf 139653681234026) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 127556637884486) (lf 7449862223) (lf 7449862223)) (lf 7986667575) (lf 125354526933016)) (node (node (lf 90068884532267569981440010) (lf 9371999958209550696550) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 135804250415303) (lf 3260687) (lf 9371765739143089799212)))) (node (node (node (node (lf 1597575) (lf 9150503889449974857772) (lf 1597575) (lf 1597575)) (node (lf 11611234445) (lf 7674566185375712411656) (lf 11611234445) (lf 11611234445)) (lf 136903762026649) (lf 3211569)) (node (node (lf 11879456905) (lf 9150566944242804670516) (lf 11879456905) (lf 11879456905)) (node (lf 434221) (lf 828750302432985110) (lf 434221) (lf 434221)) (lf 1859683) (lf 3309935)) (node (node (lf 14563877001) (lf 13691125836) (lf 14563877001) (lf 14563877001)) (node (lf 180325276237892) (lf 118759605190694) (lf 180325276237892) (lf 180325276237892)) (lf 1957999) (lf 14630469643)) (node (node (lf 1008894837687255184) (lf 8634103163766457532500) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 123159329751244) (lf 1044949475510583358) (lf 123159329751244) (lf 123159329751244)) (lf 136905775456473) (lf 9371981900930087698456))) (node (node (node (lf 1630343) (lf 1053936878321745964) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 118759604944904) (lf 12819226791) (lf 12819226791)) (lf 122610245001371) (lf 3547567)) (node (node (lf 14161240211) (lf 9150422830154240180278) (lf 14161240211) (lf 14161240211)) (node (lf 1144019321196298414) (lf 7674737329858134196246) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 23891583074) (lf 3473785)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1053955576194228418) (lf 855785096081817648) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1144045712696787118) (lf 1053959967663112203)) (node (node (lf 1876141) (lf 9371981935014948159574) (lf 1876141) (lf 1876141)) (node (lf 14430134419) (lf 8191291226307494019142) (lf 14430134419) (lf 14430134419)) (lf 17114718399) (lf 117658213859356))) (node (node (node (lf 94568470151309) (lf 116560312827956) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638307581975) (lf 1044949471886704648) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195727) (lf 3359063)) (node (node (lf 47832447000599) (lf 8265105215404137693238) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 1044949473094664218) (lf 14161633475) (lf 14161633475)) (lf 135805324288199) (lf 10200743943)) (node (node (lf 2080595991) (lf 139653010145376) (lf 2080595991) (lf 2080595991)) (node (lf 114362968260748) (lf 1071961177267748926) (lf 114362968260748) (lf 114362968260748)) (lf 1859795) (lf 85772107743256)) (node (node (lf 1515697) (lf 9150639026026098540640) (lf 1515697) (lf 1515697)) (lf 52232641372183) (lf 3178761) (lf 98967589650476))) (node (node (node (lf 1187857) (lf 8043735278220454035508) (lf 1187857) (lf 1187857)) (node (lf 136901614297241) (lf 7453250294686092181516) (lf 136901614297241) (lf 136901614297241)) (lf 1843297) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 126456320278586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125358554316997) (lf 972886381901168672) (lf 125358554316997) (lf 125358554316997)) (lf 136355080093924) (lf 12080701492)) (node (node (lf 53328528793625) (lf 9150539935839179931724) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040730831) (lf 118761215950928) (lf 16040730831) (lf 16040730831)) (lf 16712130743) (lf 136349643374616)) (node (node (lf 129204227498147) (lf 1117021358502314090) (lf 129204227498147) (lf 129204227498147)) (lf 135804653068487) (lf 3227927) (lf 9371783753541599313964)))) (node (node (node (node (lf 106663500726406) (lf 963864885774172204) (lf 106663500726406) (lf 106663500726406)) (node (lf 3288719399) (lf 7231871349203642138632) (lf 3288719399) (lf 3288719399)) (lf 9150593986187843240088) (lf 3473717)) (node (node (lf 14027202705) (lf 9150593965840568942644) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705591) (lf 855785094336987158) (lf 69823216705591) (lf 69823216705591)) (lf 15504023779) (lf 3457393)) (node (node (lf 7969822190145161576584) (lf 119860995244116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 99740291179273090748661770) (lf 1044939578295173158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826572574823) (lf 15436144742)) (node (node (lf 1400995) (lf 9371981933915436531796) (lf 1400995) (lf 1400995)) (node (lf 123159329734800) (lf 1071984267414585406) (lf 123159329734800) (lf 123159329734800)) (lf 136904835801273) (lf 94568469331996))) (node (node (node (lf 83572548509830) (lf 1144008871808729132) (lf 83572548509830) (lf 83572548509830)) (node (lf 1369121227842879504) (lf 7231979435594699227144) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 122060489179290) (lf 3457353)) (node (node (lf 12147990675) (lf 119858981978166) (lf 12147990675) (lf 12147990675)) (node (lf 9371806279240076607646) (lf 8191291199919214952470) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15369789637) (lf 3219847)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 7674737344151785357360) (lf 1679437) (lf 1679437)) (lf 202317723713584) (lf 1144031961552699403)) (node (node (lf 11745419427) (lf 9372062999808240975958) (lf 11745419427) (lf 11745419427)) (node (lf 186922681647172) (lf 1071975471858434118) (lf 186922681647172) (lf 186922681647172)) (lf 140204310257855) (lf 126454307012636))) (node (node (node (lf 81605370723245044590002182) (lf 125356405981236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 1071975467697684488) (lf 135802505339063) (lf 135802505339063)) (lf 123710025162911) (lf 3391835)) (node (node (lf 84023517546408279848181766) (lf 8486511180285328752694) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5704884293) (lf 855785095008075808) (lf 5704884293) (lf 5704884293)) (lf 131407143297191) (lf 981868290710913048)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 5436465223) (lf 118760410644548) (lf 5436465223) (lf 5436465223)) (lf 8121147495) (lf 98966247473176)) (node (node (lf 1908921) (lf 1035953266137808996) (lf 1908921) (lf 1908921)) (lf 12618104419007622332438) (lf 3326217) (lf 9150395803058917769260))) (node (node (node (lf 5435957261) (lf 954862084565925940) (lf 5435957261) (lf 5435957261)) (node (lf 1116994424628740248) (lf 855785093665898508) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 193520556703776) (lf 3457381)) (node (node (lf 153933305790472) (lf 139650460008506) (lf 153933305790472) (lf 153933305790472)) (node (lf 118211393151171) (lf 8191291205416773091360) (lf 118211393151171) (lf 118211393151171)) (lf 1630363545429098538) (lf 12214255623)) (node (node (lf 87046200935750735069642768) (lf 9150593979034708475980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14966972615) (lf 15571026104) (lf 14966972615) (lf 14966972615)) (lf 16577781975) (lf 9371900836136794882072)) (node (node (lf 129205167055019) (lf 5903633718300100444168) (lf 129205167055019) (lf 129205167055019)) (lf 9076798002144061571222) (lf 3522841) (lf 119858310889516)))) (node (node (node (node (lf 1105927) (lf 8486484153190006341676) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 7231916385199915925512) (lf 7449468967) (lf 7449468967)) (lf 1794139) (lf 3408183)) (node (node (lf 3422740499) (lf 9150611980239078457396) (lf 3422740499) (lf 3422740499)) (node (lf 11732696719070832476190) (lf 118759605059606) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15772475619) (lf 3424627)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (node (lf 120410282221763) (lf 8191291208715307974694) (lf 120410282221763) (lf 120410282221763)) (lf 140203773485287) (lf 1106032)) (node (node (lf 15235113123) (lf 1117009263874408532) (lf 15235113123) (lf 15235113123)) (node (lf 5704933395) (lf 1044943978355015748) (lf 5704933395) (lf 5704933395)) (lf 1720444884563640414) (lf 810733702350274588))) (node (node (node (lf 614411) (lf 8264961099116549947444) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 8191237149027105013768) (lf 3691421747) (lf 3691421747)) (lf 53332690034775) (lf 3440973)) (node (node (lf 14295474329) (lf 128655075131446) (lf 14295474329) (lf 14295474329)) (node (lf 6644359235) (lf 1044957169407737878) (lf 6644359235) (lf 6644359235)) (lf 65427854647335) (lf 3408255)) (node (node (lf 10537361549) (lf 14630649946) (lf 10537361549) (lf 10537361549)) (node (lf 1495239061920104516) (lf 999917876343980080) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 974931) (lf 1035951068658057312)) (node (node (lf 15503581351) (lf 9150639022727563657306) (lf 15503581351) (lf 15503581351)) (node (lf 22817710148) (lf 1044949476315889738) (lf 22817710148) (lf 22817710148)) (lf 2089185) (lf 139648446742556))) (node (node (node (lf 1695889) (lf 136351522422836) (lf 1695889) (lf 1695889)) (node (lf 1107989974287310998) (lf 828747003226963980) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 140202699612367) (lf 3277151)) (node (node (lf 118208171548823) (lf 1116992771199991862) (lf 118208171548823) (lf 118208171548823)) (node (lf 117111747289283) (lf 118759605141536) (lf 117111747289283) (lf 117111747289283)) (lf 8781695141208057757862) (lf 1116976279532273688)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 6375989323) (lf 909835988728627270) (lf 6375989323) (lf 6375989323)) (lf 8523800663) (lf 112160387203096)) (node (node (lf 1044936280432230536) (lf 9371999957110039068772) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 119311441748119) (lf 3260685) (lf 8264961094718503436332))) (node (node (node (lf 3288604689) (lf 8265105214304626065460) (lf 3288604689) (lf 3288604689)) (node (lf 12752216234) (lf 999900281742016524) (lf 12752216234) (lf 12752216234)) (lf 15101321425) (lf 3424615)) (node (node (lf 14563877015) (lf 9150611983537613340730) (lf 14563877015) (lf 14563877015)) (node (lf 1035941177349128326) (lf 1071984265401319456) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411962027) (lf 1008906381149601846)) (node (node (lf 88521223381137) (lf 1117004865827897420) (lf 88521223381137) (lf 88521223381137)) (node (lf 6510223437) (lf 130857454469230) (lf 6510223437) (lf 6510223437)) (lf 2039929) (lf 9371909843336049639448)) (node (node (lf 1053944579064430763) (lf 972859992011096072) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709622509781) (lf 3178785) (lf 128654404042796))))) (node (node (node (node (node (lf 548883) (lf 8043699245025388494892) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 828750301493461000) (lf 26941055131661) (lf 26941055131661)) (lf 136903762043033) (lf 3195179)) (node (node (lf 11879456909) (lf 8265123228703135580212) (lf 11879456909) (lf 11879456909)) (node (lf 483381) (lf 1044946173620207628) (lf 483381) (lf 483381)) (lf 15101272225) (lf 3457387)) (node (node (lf 12416458905) (lf 125358016593996) (lf 12416458905) (lf 12416458905)) (node (lf 4765294601) (lf 891813892429758502) (lf 4765294601) (lf 4765294601)) (lf 130857655943338) (lf 14227767307)) (node (node (lf 1008894837821505688) (lf 9150548947436481200212) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7583965201) (lf 1044943977952362558) (lf 7583965201) (lf 7583965201)) (lf 16712130793) (lf 9371954879332323426328))) (node (node (node (lf 1122439) (lf 8634085127377715462188) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 891813890416492552) (lf 11745452199) (lf 11745452199)) (lf 1558297154224275482) (lf 3277119)) (node (node (lf 1728659) (lf 9371999930721760002100) (lf 1728659) (lf 1728659)) (node (lf 140200551866551) (lf 7305793441184017317910) (lf 140200551866551) (lf 140200551866551)) (lf 8634112179769926238370) (lf 3408249)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (node (lf 129207314800843) (lf 127555698245674) (lf 129207314800843) (lf 129207314800843)) (lf 1144045712696983758) (lf 1008922873824018516)) (node (node (lf 15369347235) (lf 8412724221582542372950) (lf 15369347235) (lf 15369347235)) (node (lf 14295916691) (lf 127557845942340) (lf 14295916691) (lf 14295916691)) (lf 17114783967) (lf 837755300114546716))) (node (node (node (lf 112710479126669) (lf 837768494254080052) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515701) (lf 1044946173351772168) (lf 1515701) (lf 1515701)) (lf 69825364451359) (lf 3473749)) (node (node (lf 116560313385106) (lf 9371864823832450269238) (lf 116560313385106) (lf 116560313385106)) (node (lf 13624729795) (lf 118759605092378) (lf 13624729795) (lf 13624729795)) (lf 128108608643271) (lf 123154362793995)) (node (node (lf 2214846487) (lf 128657893703776) (lf 2214846487) (lf 2214846487)) (node (lf 114362968260804) (lf 936853188446388286) (lf 114362968260804) (lf 114362968260804)) (lf 1666396739890462770) (lf 1117019160485757030)) (node (node (lf 1908903) (lf 1035951067114553440) (lf 1908903) (lf 1908903)) (node (lf 118761551708356) (lf 127558248759390) (lf 118761551708356) (lf 118761551708356)) (lf 3514795) (lf 9150638988642703196188))) (node (node (node (lf 1695903) (lf 918833287546896436) (lf 1695903) (lf 1695903)) (node (lf 136901614297269) (lf 828753600296828940) (lf 136901614297269) (lf 136901614297269)) (lf 9371954918371161129118) (lf 3440993)) (node (node (lf 7895918115861830975622) (lf 119859250413626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125358017388738) (lf 7674728328156437577760) (lf 125358017388738) (lf 125358017388738)) (lf 15638257893) (lf 11543830572)) (node (node (lf 14966579351) (lf 16643981424) (lf 14966579351) (lf 14966579351)) (node (lf 14027448523) (lf 1071965575314260038) (lf 14027448523) (lf 14027448523)) (lf 17114800375) (lf 126454038577176)) (node (node (lf 102816082665643) (lf 1117019159479058534) (lf 102816082665643) (lf 102816082665643)) (lf 119311441649815) (lf 3293455) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 9371864818334892130348) (lf 1335443) (lf 1335443)) (node (lf 11879686285) (lf 972865489569316872) (lf 11879686285) (lf 11879686285)) (lf 136904298930329) (lf 3309875)) (node (node (lf 14026940553) (lf 9371927873127721943092) (lf 14026940553) (lf 14026940553)) (node (lf 434205) (lf 1044923084546768918) (lf 434205) (lf 434205)) (lf 6913040483) (lf 3375473)) (node (node (lf 14564139161) (lf 136353133035596) (lf 14564139161) (lf 14564139161)) (node (lf 180325276221448) (lf 999900283486847014) (lf 180325276221448) (lf 180325276221448)) (lf 62129856929895) (lf 15033171975)) (node (node (lf 1335331) (lf 9150611997831264501844) (lf 1335331) (lf 1335331)) (node (lf 114912791199888) (lf 999917877283504190) (lf 114912791199888) (lf 114912791199888)) (lf 16712016089) (lf 9150638986443679940632))) (node (node (node (lf 1122313) (lf 9150638997438796218412) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 999900281473581064) (lf 16040452263) (lf 16040452263)) (lf 120410684874907) (lf 3227975)) (node (node (lf 10537345171) (lf 112162400469046) (lf 10537345171) (lf 10537345171)) (node (lf 1144019321196298398) (lf 972886381230080022) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 195719848542276) (lf 3506553)) (node (node (lf 981871590655615122) (lf 14362214486) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1053962173398221003) (lf 936849889374634032) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1144045712428351662) (lf 117656804786262)) (node (node (lf 1876149) (lf 9150639020528540401750) (lf 1876149) (lf 1876149)) (node (lf 14698569923) (lf 1044949476047454278) (lf 14698569923) (lf 14698569923)) (lf 17114587327) (lf 119857237147676))) (node (node (node (lf 112160656195725) (lf 117659824472116) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633159703) (lf 8781587002582412951560) (lf 65424633159703) (lf 65424633159703)) (lf 140202833862875) (lf 3424599)) (node (node (lf 84022336846697872777953286) (lf 8486466144289054965814) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 127557845598234) (lf 15235375299) (lf 15235375299)) (lf 131407143526599) (lf 10201653272)) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (node (lf 112713499443340) (lf 891820490707484740) (lf 112713499443340) (lf 112713499443340)) (lf 16510632146) (lf 94568200896536)) (node (node (lf 1450121) (lf 1117015860944175200) (lf 1450121) (lf 1450121)) (lf 65426780905495) (lf 3211529) (lf 8264952087519248678956))) (node (node (node (lf 1140957193) (lf 8265096207105371308084) (lf 1140957193) (lf 1140957193)) (node (lf 12416622745) (lf 972870987395973132) (lf 12416622745) (lf 12416622745)) (lf 53332689952801) (lf 3375461)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (node (lf 6912860231) (lf 1044943975939096608) (lf 6912860231) (lf 6912860231)) (lf 1925227) (lf 12080021515)) (node (node (lf 53328528777241) (lf 8412679180088710447180) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893198023) (lf 999913478834339920) (lf 13893198023) (lf 13893198023)) (lf 17114783975) (lf 139648178307096)) (node (node (lf 129205167038635) (lf 9372063010803357253738) (lf 129205167038635) (lf 129205167038635)) (lf 135804653068439) (lf 3293463) (lf 112161729380396)))) (node (node (node (node (lf 872488965) (lf 9371909854331165917228) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 7674593206973476683784) (lf 4228259887) (lf 4228259887)) (lf 1117012018962530456) (lf 3506485)) (node (node (lf 7674638256168252833928) (lf 9371954894725486215220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823216672815) (lf 882806692101259286) (lf 69823216672815) (lf 69823216672815)) (lf 15772459235) (lf 3482023)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 113813212455107) (lf 7674737338654227218470) (lf 113813212455107) (lf 113813212455107)) (lf 69826438324327) (lf 15435874315)) (node (node (lf 1859747) (lf 1053958868554301524) (lf 1859747) (lf 1859747)) (node (lf 1728595) (lf 7674737355146901635140) (lf 1728595) (lf 1728595)) (lf 1121531562716496056) (lf 8486276978811053899804))) (node (node (node (lf 106507) (lf 6863008549512073887796) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 972881982243979272) (lf 11879702701) (lf 11879702701)) (lf 120410617757850) (lf 3162443)) (node (node (lf 14295474323) (lf 123157516910646) (lf 14295474323) (lf 14295474323)) (node (lf 1597507) (lf 1044949472826228758) (lf 1597507) (lf 1597507)) (lf 15638241477) (lf 3416479)) (node (node (lf 18143888236557) (lf 125358956118106) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921869) (lf 972886382974910512) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792661942320) (lf 1053962166686400523)) (node (node (lf 12282290339) (lf 8412724223781565628506) (lf 12282290339) (lf 12282290339)) (node (lf 22817710162) (lf 1044957172628963398) (lf 22817710162) (lf 22817710162)) (lf 140203773386943) (lf 128653330300956))) (node (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 1044957168468213768) (lf 135802505322647) (lf 135802505322647)) (lf 122610245099727) (lf 3440987)) (node (node (lf 84023517546408279781031942) (lf 9150593966940080570422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778626117) (lf 882806692772347936) (lf 6778626117) (lf 6778626117)) (lf 135805189808295) (lf 1008889888475185176)) (node (node (lf 10805829787) (lf 139653278580836) (lf 10805829787) (lf 10805829787)) (node (lf 6376005711) (lf 999906881764573252) (lf 6376005711) (lf 6376005711)) (lf 8121147479) (lf 100065759117336)) (node (node (lf 1908873) (lf 9371981942711529554020) (lf 1908873) (lf 1908873)) (lf 12618104422856248573974) (lf 3178765) (lf 6863008545114027376684))) (node (node (node (lf 2214731785) (lf 9150539922645040398388) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 909828289194442764) (lf 1531963) (lf 1531963)) (lf 123710025179345) (lf 3506533)) (node (node (lf 153933775577096) (lf 7822338323837052616762) (lf 153933775577096) (lf 153933775577096)) (node (lf 127007486173379) (lf 1044949473497317408) (lf 127007486173379) (lf 127007486173379)) (lf 1630363545428901930) (lf 12214255627)) (node (node (lf 88521357631641) (lf 8634103159368411021388) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040714439) (lf 130856380727406) (lf 16040714439) (lf 16040714439)) (lf 16577781943) (lf 8043744270026546003992)) (node (node (lf 129205167022243) (lf 828744803935240200) (lf 129205167022243) (lf 129205167022243)) (lf 9076770979996205891734) (lf 3244315) (lf 123156845821996)))) (node (node (node (node (lf 73735) (lf 8634058105779951190060) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 972874285662470152) (lf 7449600047) (lf 7449600047)) (lf 52232909905995) (lf 3424567)) (node (node (lf 5570224147) (lf 8634112153373526245428) (lf 5570224147) (lf 5570224147)) (node (lf 11732696719070564040734) (lf 999900282413105174) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15504007363) (lf 3473779)) (node (node (lf 120407194837147) (lf 14227996756) (lf 120407194837147) (lf 120407194837147)) (node (lf 129206375243971) (lf 999917875672891430) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994831) (lf 917515)) (node (node (lf 1417379) (lf 1144030862041284692) (lf 1417379) (lf 1417379)) (node (lf 6107619411) (lf 1044946177378304068) (lf 6107619411) (lf 6107619411)) (lf 1720444884563640382) (lf 9150395794262824747036))) (node (node (node (lf 80999653353768227677749252) (lf 8633895980591412068404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1044942874816839688) (lf 3959873587) (lf 3959873587)) (lf 69825498701915) (lf 3457357)) (node (node (lf 14295670937) (lf 12214730806) (lf 14295670937) (lf 14295670937)) (node (lf 13356277955) (lf 1071984264730230806) (lf 13356277955) (lf 13356277955)) (lf 13208400242012121219142) (lf 3441023)) (node (node (lf 10805813389) (lf 136354072559706) (lf 10805813389) (lf 10805813389)) (node (lf 1495239061920104460) (lf 127557845778480) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 974899) (lf 123154362925152)) (node (node (lf 15503646887) (lf 1117012562409291866) (lf 15503646887) (lf 15503646887)) (node (lf 119311307530437) (lf 127557845991498) (lf 119311307530437) (lf 119311307530437)) (lf 2040033) (lf 9150503880653881835548))) (node (node (node (lf 1302663) (lf 139650057355316) (lf 1302663) (lf 1302663)) (node (lf 1107986675685179542) (lf 7453178237092054122508) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 140202699579599) (lf 3318163)) (node (node (lf 118209782161559) (lf 9372062982216054931510) (lf 118209782161559) (lf 118209782161559)) (node (lf 125907840311491) (lf 999900283084193824) (lf 125907840311491) (lf 125907840311491)) (lf 9076843046387410583718) (lf 1143997877296545816)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 936857586492899398) (lf 7449731147) (lf 7449731147)) (lf 8523800631) (lf 116558433779736)) (node (node (lf 1400875) (lf 1117018059967430756) (lf 1400875) (lf 1400875)) (lf 122610110881991) (lf 3293453) (lf 8412535047308448284716))) (node (node (node (lf 5436088337) (lf 8412679166894570913844) (lf 5436088337) (lf 5436088337)) (node (lf 12752216218) (lf 127555697999884) (lf 12752216218) (lf 12752216218)) (lf 123710025113761) (lf 3457383)) (node (node (lf 88520954929289) (lf 116561923440716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1035945575395639430) (lf 828755801064947750) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 131407411765419) (lf 1035927978913873974)) (node (node (lf 123705863938201) (lf 1144026463994773580) (lf 123705863938201) (lf 123705863938201)) (node (lf 7583965261) (lf 972885284402790462) (lf 7583965261) (lf 7583965261)) (lf 25233924214) (lf 8265123213309972791320)) (node (node (lf 1053944578930204834) (lf 1044917586049024008) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 136903762043093) (lf 3211553) (lf 11543642156))))))
set_option maxRecDepth 524288 in
private def p25745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x338616582c90a9d337e1b482fc99bb0e841e34cdb8ce6195c2124cd98736109266bc223047533560b380e499a7089411d4cd1892e12e2667c06f002e00c223fc47f0311333614182b09997023401a4cc98a5e14b424e8508998f028c07646998b8a1a62633c1650052319a662c0e700220bea2ffc5d90bfd330e34f82e899730de465c425784ae153a660c4970a1132fe24e84de8c0318040ba4cbd857e0f7c65dc37505f532e62db8cb2996f0afc1724cb580260b9a659c2310a5d32c605a8caf83420052656c0c10835325660581b098e30ddc2324c69811600d25eac1650c191aee11885ad05611ade2db823105651ace25b82e88ca319442a346ab896e1a8615f82e88d3f0b14161854e8d3b08c42d682b28d2f19ac23845d780e2175a1f9c3f307e9078e01d81e28d1b051c63845fd828e17f2343c037192900c600f8030823300e408c41b3804606ca021c037008500fe01b803e862b00f418a42f3804a0bca06bc02101ad034601080d081a7008406940d580420352067c021019d010601b80408d030e0419e467d97aa1ee2339c6ab0d3919b6355867c8c9f1aac327463b8d5619ca31bc6b70c75178635985e08c5b1acc31b46198c5a18622fac62d0be919ae336866a8cb719b432d46518cda1942324c66d0c9119fe34b86868cf31a5c33f463f8d2e18fa31ac6970c6919d634b86748c1f1aec30746618d761a0232fc6bb0cf118ae31586608483197c120468b8cbe1a3232ec68b0cb9151e35085468d331a7c2a3460f8d32151a120c60f04812fae0168bea97fb024c5fe41c18056070217ec02d05f9039601480e481d700a407540ed805203b2074c02901d1039e01480e685ff00b417f4301805a0c0217dc02d05f530261638c0897a300ac5e84c67846231f235ac4a3002903e607c81590c1b00a463446078c1a181a0f2c039029e09e410d8191049a079430386b50c46319a5efc02717bd32ae004801105f90c0e01683029953024c1c94ca788ce11a4652c3a9086d328e049838e8c53197c3144ca180220ba264fc0a5002932761ba84e28bcb0a243d24035804e00d202ac5e500a9326e1b5806a84d309a412d4c99897e19ee34d867a98d7015463580d0992f09342e94c95802e010a649c3c501fa106a638c01f01e203422f0c5e100a91a6e35b869b0a8d319e13c829a8c0b0d1402745fd81e201dc10a85d28bdf007c2fe45d3803e174c32f8605036600140018c668ba7007c2e985ef18e1189e34586268bef17b42fb46098cbe1822648c0690725323e0ca82108c6318ac31845db8ba2176a0f1c27903c532361cf843d084d322e11182b0991300ec0f14c87850e23ba2efc6090cbe177a642c553087e1882641c39b18b5171e2e3864899031af432ac6b70ca91aa635586a88bcf179c02a46438d6e190a63fc55d0882168234ac0850d291ae635d86b9189d31f61b6806a98f70de423346a380b20132301c6a30c05180630085d18d46174263cc02100aa31ac06b4c77812612140c545d98d6a176263acbdd0cdd31962a38c650cdd175e0a2813700aa01042f086b30bad31ce288882a8bc7178c02a462f8d4618ba638c0310002033a306c6b50c1931be1b3806a98db31ac02a45ed8d4617b2635c5ed0d46178a34ac13f009917a635985e88bfb00c402a86950b9917e634585f882e701f40b980550d2a17f2634c0a301c9319e06780310bd21acc2e64c658d761a62631cc1707f5318635e86838d6e1a0a62fc0a90265182e11a80550c161a5635985e08b8b171434a4bdf810600d2333c3f507ee0dd423242af8aa62f7a156c2af00ca0ab2310c3830ccd17262e486208337066c2a74c5d870611c262dc3b718b319242c185c78b8e1aba62bcc410b97172c35c4c5581be097a629c04706a131462aa857e989f154c2d04c4d8d4e184e35b86128b97172c35285829897158417883d0989301a42344c478aa6160a622cc0b0029310e32283b69883157c2d0461b8d76186a61fc4710c861adc3324c3d819a094234ec69d0a8d191635586449877033407945f38b8e17ca329c6410c3f1aec32945c38b86187c1284c3987a230de320864d8d76193261ac54f1867003c00884a69863011c0c08140985f067411581fa985b1594615c0cd07a530a611481f8984f089c0fd4c2585c60d1a611c59d0a661ae435d868e8ccf15fc1cac4710d521aac333438d871a01741ca4c2187320ed260fc01105c930760ca8282983709fc1418195183308a40fd4bf5858e2fd260bc36f058e0cca60ac0a30185304e01682fd0aea0bea608c0270116041401a4c0f898e13342a74c0d80c60052605c1970a9d0fce2ba83f3005a0dbc17e4c09805a0dbc17d4c0786e20cca602c5670ad61182601c5490a9a0fd2600c5690b2d04460458027022200d25ffc1090835063605180c4830f063402c818697fb11fc5fdc36b07252fe6032818897ef024411d4bf586de0caa1fcc3f90a960fca5f9c36b072601642334bf186d2119601682bf05f91186232806708c12fbe1b4839297db009c047803497d70da417d41a9835200525f4c19903f12f9e2c08be5895a2f8e35386718d6e19c25f0c31308552f7e2c0859f0d4a2f7635d86b897b7155c2c14bd9815a04ba5ebc5590b052f5614887fe97a70e941d3801497a3066411381c0979f10f45e6c39f084925d61bf838312e9) (q (ReplayFast.packedGroup 6 0x1c722ffc72b0b1e1cac2ff86db14aa0ffc02f805701de062c0048ab1018e09c4644c0271461295602f85ff00c629542dd8468956300b40148309156203c457746db8bfe2954395806300be16ec23484070db52ede24784aa95730c241858b4e8dff093437f4a55805a009c5db830914ad1cce0668ab88e5717fc399802d004e1bf6528830917611b6e36b83830db5099e2b682670df91c562b58af88d9700b40138a550976290a2ffc6cb0e2a17fc2dd806300be00b401484690e56119a57cc02d00520e841fb471580c6017c2b587148d9717fc0158b1f00522ae46fd8df900c2017c02b8dfd03162be4078826b0d9609346448b8e9bfb09cc6fc4dfb804e29426fcc5ff0e662dca5e5c06300ae0e4c5e0473380c6017c01680290b7611a4233856b0e570ea41fb47158ace11a237dc0f115bd17fe2ff859301de018c02f805703160e4c37d46f996462edc25d8bca8bff163c3678273080e10342dd8df90bfe1c5437c86fe8e2b16ec2ff805f00c6101c2348dfb0e2a158c178872a8bff018c030802d005615a426f85ff09c11cae02f806308d200ac39987290e5611c43318bdd0b3a12ec5914dfb805a2d8a361c5a10d2f1a5c3614df9805600a42b6825e9bef00ac01482a704c11bf6015802904bd1bee0148027153628ac0788ada8df31bf437d8c370df137d624a84de9be7374c6944c4b8ac219446254c378732312c238864d0cc5182603185f980ae0e4a2efc399186d177660682fc84f30ddc17e41e38a3e127426c411985820caa001c279040e000c08c8001000a177a001c5fb0bf218242ee81e3000600fa2efc2130bbd37c60a6809b01ad37be042813b009937b61d58deb859e153a6f4c0571bcf0b0400a4de5885a2fd26f1c13d1aa533e618c8cf89bc30504052813289f70dcc27d82cf0659377e33f86589bbb1a9c33884aa9bb70e842bc854e8a87150c1224dd985b212ba626c3a90862351c1fd461585ae12aa29fc53f0cea12b429d85430b023134122453f8c2a1ab4122853f0b01375e0ad8d769bab10fc6ea85410a7a13cc630859c9bab10fc6b28dca9ba70b6469f4dd186420d3a6a0cd410971373e18d834c9b9b0d4424183c69a8b14442488d4509e5372e21f84249b93012c1084b5b96b628cc1838b669b8f284c5828307160d1a4e31d869296672c9c53f8207166537161c0831316d1370e1bf85329b832f742cf4dbf8a8e36f632483b49b7714342cf4db9892212b26dbc559190536d618984249b670e6c1db4c3d8aca30f261bc565019a0f4c61b83b69b630c4c27c46b1874610da262c4c50a9d170e2e186be8b9309442e486b09b5f19246d6c6af17ad36ae21f84268ccf037c1d08667078d36a60ce854e9b4f153c0ce8282872311a402c83909b4b026c6354da3843605542f1412d82c209ec0964da18ab6167a6cfc15b00d536765aa830b16d9366e1bb83009b3308841058d97832a07e235cc6b90d4936561cd84269b2712c46c8cbe30b010fb61d583ed0596153a6c0c0291b01363e1d48d26895f12442574d8d8b7a0aca6c5c5351b1317143564d878d4e361632183b69b0719143424c819902109a6c0c02d07f1177e10385de991316ec15945df807e177c6444d7f89aa07026bec14d013604626bdc5db007d35e60ea8a4c9aef08a40354d758a0a305a635c02118d535ce24f86078aee153a11ac213046a181c6444d7182be02a40764d6f87be35b61ba83009a8f0dbc6a34c6d828e31b406a4c2984f630a26b5c4f51ad30a4c0ef827c9acb196c36186590cfe1444279853b0b39358e1fe82e498af0a5462b47978ad6159c2a887971aca23d46b1828f0f4a239447880bd0a2a238c6b485bf11d135a66ad84410c82359e5ee859c9ac7358c4218d659ac60a1c145856d0ad6159c41c879b10be213c14a80bd109a35642df88529ac702ec6b0cd6105160a240d587949ac31e9414881ab0fcd357624784ac9ab70e641db4d598732356a3cbc5691ab20a2c1448d5d017606ac3cb4d5f8cd61b0a6aec28710ad356e63f83b70c8a1afa6acc56911d9355e2a98c829aab0ea42194d53814a04b26a8c5110b3d353e11482b29a9b11341964d4b87460f1a6a4c3790a5d351e16382fc9a8b12ac6a1c63b0d09350616082e49a7f190c33884ab0a820ed269ec6370cc934ee2bc83fa9a7315e412e4d2d9a5a13da69bc54d09720b0c1724d358af2037c12e4d3383de0a0a27bc51109ed34c624b85029a5f0c842184d2d8cc218e2695c643088234a633284709a4f04942194d25887e10a2621c39b1886195a691c2290561348635385829a3f126c24c80149a3b0dec2384d1b874610c20c0c18102f201aa68cc1ef0a09345e0f7827c9a2b18fc32c4d13832a07ea688c03d00763412687c6a90d0934361c0833e9a1716d413f4d09991a195c683c6a90b05341624884f89a070e6c2154d018ae216e267fc03d06be1782539c2bf05f519ee33d84c088ff024c23f407b80f601bc03c8a72993705740498c9a99fb12742814cfb8c520a6a67cc45719ef0ea42184cf582be02a40964cf380ba016c65985ff893a14b20bac03f0bfe05d2067c151049a033a678c3a9089610c2677c0a502ae04e40964131825a04c4056843099db05640c54ceb82b6062a674c0950475339e02581408d6b129435a4ce5899e134c2a74cc587ce3312671c4a70a9d) (ReplayFast.packedGroup 6 0x145425f46b38b8e1612317c02d005215342a483fa870f113c0318057070e174e2418392870f113c1e283870d662dc21c3c38706121acc6444387805a2d7c013802d070e289a25ec5c70769113e25e844f0ba618bc0ea86b88c5f00b40138a428ba7113c317844f03aa093a25ec0290d8e12f40ea8aba897b03dc25e83cd08761b5225ec02d00562c640168029155e1b2c0168b37097a182401685d301e2122457645d3842a12f403c80f702a618242e98c97049200b45c2806100be3632000c361003a054c1e686c500f208542f08c6b0b9a000401846c780c6015c1c984bd005a1b1c07b46d59b021c22365c0f7004e0734516844f00c6015c01683930d8f2d84227843b1b0200a40138a9d079a122408a8e030da5113e016844f16c20c245b646b9849e1b2a270c307174d093e1848bc281ef03dc12786b909c1199e2bc86668d7300b435c86c716c200b45d981d9166d1b1e18486c708fa2f0c7058b6c8d8f2dcc5e381d916791ae601586b906121b1c36a8b7303aa2f1a36ac5bd00c2017c014848108fa2bcc55985fd049209341598b8a8d8f2c7c23e8b1a8d7300b45b0862f805a07545d944e1849e12f6227802703aa294a23dc6b9188d113e0138a2c849f093c013844f145e075452b444f88f203da1e7c12504fd0aee2b98df6849f03dc016802b0052093c185830705760ff4205840909062eb458b8aad08f62bac03b80f1028e1b7436985570afe1a945ee864d07a20e7c36a844f0dbe383c2d042bb86160b4c241802d00120aec6ff424f81ee11e41274387805a0c2437142bd95ca0c24573424f805a00241278b9b16c60f1415dc10f053f091c063424f8612120c5d18bc5078a1aca07bc6db0bfe1d0415e82bb049e1cf417885550e5215fc353864301ee0c24183829f1c0210041c3429f80521bfc08786d70c122aa40788e1081ef0af42ff82bb00c6015c01383cf0db617fc3a0824f0e7a0aec2aa857f0d5e17cc15e84bd0dfe043c36b80f501ee0a7c1828d78853f051c2ff87410e7a15542bf86a517ba1ab431a82ef0d8e009c00e8e19147a0c3c25d807f1482076450e821500aa189c14f859d0e850a7e10a81470b3216dc51a824d053d12f636d85ff0e82093c39e82bb0aaa15fc3538643057a009c3048a2b060a28941e28387877a1c9a127c2bb057a1b6c2ff87410d8e018c02b802d005600a4013801d001a093c25e84e105a61bfc1e28e19145e27dc2088bff08360ba41e48575140e03bc25983930e7e138c51583870a1a0d545588a23055e16dc3a144e18db60af415d824f00c6015c01384e1144a0c1470e44e185761b6c15e81d5097b093c2ff806300ae009c1e7c3cf147e0c141c98a4c879f009c37f8a30849f018c02b8309049e38241c98b70849f00341e783c5049d0f3e183830900c6015c0168029072637fc554810f0dae03c470942bb857a1b6c2ff874100c6017c016802b05760f3c184862f097a1cf42708af90e52155c2bf86a70d5a19c42e2873b179611a42b784e30a1a14cc39f44bd805612f43048b1a879f0f3c365c02714a50f3e15d82bd0db617fc3a0806300be00ac014802714a227f450c8e15078612f439e8af90e5211a41e786cb0afe1a9c338873b0a9d12f62ff874105e212f425d87290afe1cac3528d670e850aee15e806300ae009c6fe82bb14760c1470d42bb8db617fc3a0872705a60aea6fec6db0bfe1d0415e83070e4e0aee15d85848c5f0c1c1848e0c857b018c02b802d004e0af43178dfd14862e641858e069bfb17fc01680270836043c5138ab91bf918be71082bd0db618bc36b806300be015c01680290726388c1858aa701e2062c5724e2380be015c0168029155a03c40c58aea9c4300b40138a271c3f075452242bd8db600b415e8e1f078a2ecc0ea8b609c3f17fc0318061005a00341748e1f16c22ec45d984e703b21cfc59b8531176a16ac2974e1f805a1bfc371c6b316c90af62ff8609057918be05e80bf0dc60a3c37842bd805a2d7c37f8baa85771a9c32183bc849f139c1744007897608742f1862f05e6001c15e82bb18f2093c1258b6f8afe183c352473b85a6123425984ab0e751b6e2368b6f0db6387c6bcc06300ae009c1c98d789c3f018c02b802716de1b6c70ec3931455386e1c98a489c3300ac0138a1914261bfc50a4e178a9a15241fb4e1580c6017c01383c707420e8c2318a508baf00e42eb4e138bfe1bfc0318057072638460898ae69c1f086c64b4e0b83b22ce25b7ce0b03aa2dba706c6091741382e5b786db1c12138257cc57515f11386031805709c138262ff806300ae1bfc704830707262e92704c02d00c6015c1c98bae9c0f0e4c5d544e187262f0a26ec4e10a921372089c05f00ae044a700c5ff005a106c1e28e009c0b2a5c0788ad69c072a740788adc96df1b6c031805716de0e4c5b64b6f8db617fc0318057005a380c5b7841b078a0e4c6ff4e038bfe10441e2802d0db638063048dff96be2d4e1838b5296df1b6c00684011bfa0c1c3048b6f16a62dc41f083d905d212cc2a746b3801a1aca6fec02d0c122d7a6fdc05f1bf3015c0c54da58aa61672636c3210a052ac6126821b18d9295602583508dff043c37f41138226062a37fc3c5083505360a68da48d9700ac0138a19005227f42b985b10ade16d436586ff146d1cae2b88af88e3b2ae451346db8706))) (q (q (ReplayFast.packedGroup 6 0xcb2713c2a504f902b616680ad181a0cca712c34106ce0f1c1d283a30665388e2b8854e9c430d9c1c94e1f97a60f1c1608e1d816e005270dc33306ce0d42504ca090f65386603382b29c2b10f43104c9f878e0b0464f49a38882268a709c40b1c1d3846342863b095d383e05280c29c1b019c07240dd81ba0fe2705c57d0b8138261148e0782c20ac2701c6551a51380614388f29bff00440634dfd8736361e6c385849bf7213414388e29bf30a1c4744daf847a0912006c00d1b5d37de1d580149bbb0504063809302ef05dc03544f9892213e26eac17d018d372e08e81409b5f018c1994da3859e0cca6c1c2a71b05367604981409b1b124c2aa8b6e9b1315ac1f84d838ae616e26c0c6490ced21e6436887910e52e765ce885c9aff2fa4513ca270d7d354e24a8d529af709746bcc15f015204ba6b3c545076d354e27384d89a87139c25c4b9d851e1eea4cbcb9d10b521e64cb8878992f1a9c2c244f989f2360c1db4b9b9736217a644c4e5092a2eb2621cc43169d14de272853698af045c149827e985f1a0c613c6910a65281e2ca8a0697d70e0c2994be98ab614542ce499790ea1d0443749919322265a4fbc9f710b12f2e152825c8417082c0ee4bad8ad213625d1c9610a2a25625cec28f0f71264628a899097370a3c3de4b978a22145c4e34983887e11044c14b838ad637b25b5c5110a2e22825a7c39b1b952cf600a8b37875a153a329c39b1a06194c1da4b35875a038469d4b2785b22c7e69f86a6962f10fc23d4af9851e1e82575cd9d1459198e30f866295cf31641de4ae5998e0452558c49117cd2ab66d78d5a955301940c549958a1e2652553c2f1097d29a62888112949f31646ad4a4185b2308251ec511055d172e2e58c7e946b19fc360859e944f1aa46234a1d8a2a368250bc15700d5285614787b0941b1a9c6234a0b9a8612b23d2c2d91b251d1e3d28746941305bc3b248fb909a0a3c3d54847850e23ea3cec84705161e724fdc0a5019127e6450851711511e9614782870f4927de14787b693eb08ac29647478f360a2c4214003842e000a0bac55f18ad01c603881748d73156c35c47438046368a1c8c36b0721199e20086668da3155c368401d86f60072270c4e117651d062888dd48a4f058c293405f82c6017a39fc22f1afd1ade0b486b688ff057423f468780de1a1a38ac3ff0e291cf627e8c2e844f089c5f4473b8e5a014239bc32f065a004c1668d2703fd1cc609284348e5f0494141472d80b601740fd801306591cae1bc8729845601aa393c38108e11c2614387008dff0a3437446e3807a1cb45e787368b8f356c2e38bda8dbf15fc354863c8dbb049436246db8a7236242c246d988b2355236bc2870ea91b565b58b7d09e22c9a369c2db095d1b461cc83d48d9f0a3c14887d48d9715842ab855d13d50076184801c8d930a0c1058c1a849f294c1278bb28a53005c29446c78106013a362c3a3086518ae0b18d528c13153c34f860189420052089c553022517e615f8bea8be3132c13c45d38332309a294c06f1af600c2293c371085a119a25ec4a3063e140a227c19303810e7629380690a510e1e2aa848f1bba160215ec39b0769044e2e5859c81ef1074231405f885a04ba016c037007a29a2015c585073612f200ecb9d06162eba003c14700ee0e72000c06300ae044c1c98001070e00b40138007144e28941828a2a800f000471083870002174c227810f0b2a03dc21d802d0052044c20c841b07820fec2ba85710bf2017c2f883c90d8e00ac0138361057a001c182846f142a290425d873c800f00ac013801d142e293c25d873d0db21d1c3648171000d17e603180610a5d17c60168027141228341828a0a8ba700b40138a45147e0c14526405f889e043c02f8df9022700041c3844f005a009c0898a27144a0c142418a2a8227000401680271c3e03dc22783870002120c15e83cd02250af6014802713f20c144fd41138e12113c004810f0d9501e66c485328003113c016802b00020af41858079162e120c3044079889e01e424180630bf201e615e830b0002113c07b843b00c2017c016802916be2ab45d7810f02a616540ec8b3500f2106c20c83c107f615e42b8811305662bac5c1824d0bf901e610a8079005200b4556806100be121c57580f10bfa16f464b824905662e0a1cec0f10c0200c215ec001070e113c07b802d169e0e7415e85d3090e2b922e9c02d169e043c0148aa701e21b3a15ec02d172e043c0148aa71bf60af423780f10dad0e761ce86088a6f125425c439d870e00040168029154e113c2428ae501e20dec5a7810f173a0c342ca86350dba0346356858480030e1c227802d00520c1c184800101a20e746ff86d5152d0e761848307070e0e74227848301a300040778309060e0e1c01480d101e2182455440d180be015c304818b15cd0006184830701ee0e1c227806300ae00b42e985f11bfe0e4c0158b05079a054c1b0801d090a034456b8405081e01dc39786c500021cc400385851b1214da2f8c44f021e0e1c183830900c6015c07b844f06c2174c1e680d107260e760ea8ba481a31b4c0a9846d08060ff436e86d10b0a1a9c32183b9073a0e6c06884490c5617c22e9c06300ae00a42e98aa88dab03c42428ad68d970ff414f4387870e113c08783c500120a7a363c029004e052c0a989f48d73) (ReplayFast.packedGroup 6 0x2f460b8bbb087621742e98da50a4e198e42d8973107110a6238866308512eee2b883fb18c60394155827e9153223421e888291433abc74145d38ba60e8c36e8125078e10dc4088371180a11a2407c4df09b206f429645d38182174a334c88f114219a42b48c17101d19a6433888b11460c4c5dd45d38a4e170441285d31aca223c334838d09d63afc1c18bc4911f3af4447843d1109228644088671116228c45488a1087a387a75fc88110ce222c454844306fa2f1275ec441087e21ea2e9c5d3184a0d3c7578047078e0e4c2c78063198f331c25c46db8d4e18dc36d8209067d01e61bf80789d770c5c1c9462f88ce18ba6b2c88710fa218c448889711260c4c6b24eb980c207ea73cc1171835096612c857a9b8b195442c884b17c22142293c5271b8a39e41d186dd024a117441584369cf3149c2dd8dc505c2149c73c83a10ae2207c0008eb69cf33a5405e8dc505c6149c75a8419071a090c73c827512ce243c1c08b6c9d6f00540908c189d6b3a2c0908e8b1cd20474073446380ba118a753c2a70ae609a6134827c9b8b149c6e28ea70db93ace2c18ea18ab2155c4594e63831605026e2cdc50a4e169c2d78e630002331c2a74dc59d2a3ad41e38eb71b8a0ffc7594dc58a4e3adc75a80bd016e369474a824304ea3a842b8838d1c1a0a3471b87f50fde37143ff4e0d982e0cbc70683fa9d073a0c1e34eb79d6a02f405b83c70a4e36942dd84190ae2207c60c8c63823a04f40728c63069d3ad629385bb1d693ace1468e370fea1fbc3ff8eb30fe53ad672f85271b4a0e847578e791d293a8672f8e799d6a15641468e371cf23a843fa4eb5916a22bc45988bf117a3ace1c18eb186263a72757c3a5183604f470dce1b069d3ab61a78eab81120e4a6d2c2a71d1609f408e8eab1b4a07ea755c2a704fa39a4034822b1b06398c23183e3078d398e1d08e629d53155c2ac88cc9d4f04942d7827e9d4b0b4400a4e69854e15cc73e82609cc709f413f816308c601a4689473d9b060a9c2b9827d0e7a153a6d2c2a71a7b065413e45278a4e0e8c36e8125086e0dc4408846910560f1c602c3e1103e30624b9c5590c4120ae17182c10659202e2888da48a4f149c3f2466988c220ac41245278a4e19a47528d3d101520ae1708461074210ec60285ff016e005440fc49b0a9d202e29386691d4a11841d0843b104a0f1c1f0881f1d2a202c4b98e629017202c146880d10661d0618987409017154c146880b062620ac413c4950a9d207e3348461104a209c40f8e689d4b2fcc61246698cd21f9274ec43d1c062f3a34bc55d0d2e167269ec2d31a7a3a524b9c973051a208428883811d3925ce74f89729d3b01e4623480b8c42202a69ece371a7a39726d0c4930a2e35ac6d04d3d887e0a343f7831306fa0cf469e84708cd3397474a8527087e0a3471b86691d3a1d04750c3130fdd19a66128ea106f619a42e287ff1d4714442994ea19a3a309274ec80b0626202c21f838d17770df45dd4e938aee06fc24a84e709b53a1614688209c7b11044924e1f862638f2663c49b09323872644c4431b4920c66c58c46904b0e841ff83c6903b12546a148178a2a14ca3a9c4df09b60ddc17d45278ea60dc42938467102305a413f480f892a139474947539c6e0c4436e8c17001a3a541468e9d1062174c197833100ce0d9c1b98013059a0b3c6448e1f1cd610346638811106a209440b8753101e10f41c08ab4902320ac4088e85103920ae21f87411c7a20aa74ec28d10060a3474a86dd1c6e3a7441188211d3f144462386ad0b8a2faa74ec3111d371d043ff45d385c6174c25c858f1c4a0d4409e8c1a9acb0e7c2218d6508493a660e284dc9d2f110c2ce4e95851a1fda749cc8909be0dcc117852c9d23101c747c4e918013a3608b8e8b854e09fa744c1df1cf70a9c13e4d8985e21ae2642c6570c9e30b2418c3a11b110f461e8882d8c9e195a40fc28d103e20b464288308ba7003424d82cf18320ccc052806706ce39ec09742698ba609a2743c0e507f5268e21f89a29b130ffc6c44e85888238f2741c0bd08313a062bb84a10a9d39fe043804c9cfb174c13e4e7b802a0b0409e835098330a0c60c827e9cf3160c353828d0caa1fdc3fa8bcf0fe539de14687fa934f110c4d3479f8d9e1e7a73ac3a3078e39ce16082e69ce315d42a74e6f854609f2736c43f0cae1afc6928c5798ae313a735c56d0a9d3996159827c872b0e546234d919b2212ba71ece3d18c239926decdd91b7a19da4d2c399134938d671a8e3f851e38fa71ace350f35209e14688269cd30a344174e6783be0a0a732c5170ab61672731c28d10452dbe11e8b6e9cc30b6c69f4e39837e38e25f2c49117ca311a72fc28d1001397614687f49cb7217c3f2c28d10051d4e3f28817019a1d4a72cc0850099395e2b5854e9cab077c6824e2f9c5e19da728c2f11ca2160a729c65f0d4939463568679097d393e247855517cd183e11e85630c1d39360928c1a9c9715dc12f4e499a8e0fc2718c5771c61391e03281849c8b2004146885c9c870a343fc4dd5808e37540a04e4196d6217a71fc28d0f291e6614687989bd70b346f54e3d8926145c2794e3b851a1fc271cc57704b538de14687fc9c6b0a443e6402980520fea719c1bf09c538c60df84de9c5f19241de4e2d876204ac2194e2b85b63082714c2c706de)) (q (ReplayFast.packedGroup 6 0xe0c6f948a98706374c61348a585b20e6c6de472d8e5a2452448c92d117a30ec3b4445d88ba0c6421a482d905a0f4a446cd031113377c279487990c63652358c1250d6121ce721885490db3974428473b9c6e2162329c31305b60af43298647022e19fc72a82828e6f1fbc146884a8e5b22c43af89130de30e7c37843b398320a0c00783b28de310f46428c8c8767004c1d98da88d670dfc19e46958ac218be1cc8dbe8bff017423445d3886a1cdc39d872d00ce398a006ce4d001900a62ab8d08801b00340d785bb0051149e6db88b6885302ac07443b5905a2f3a1b8c371065d099e1d5854e84131444418400d801a17020f8c43f0aa6341c32b86bf18ae1aca0d4c31100c30b4c1a3400d89d61a540d4800d05be018442981a9001a0b7c0308695041221340d4800d05be0184169869510a21a541cd83b50c82187c42f843f0d6617fc08b852680c307c413e828302c2048403041a984ce2414133890304ce1a544258267041202ec0d484610826244421f8bc684cf082460d811704ce245c49a82d50ca60c4c4a3426784121a542e981a91836045c43986f106fa10a436d8313130906a660d811d024218bc030c1a90016099c030442988521b6c4c189888de3306c08b886d10e518be1d5862e80c3005437880611cc921b616a886d087e194c189896490e7082448a833504121a542e98c1b023a048405d82d506fa34dc1c6862f08c2104c073892515662e845e082e5079a0afc5d5462f8ad618bc2a7486f9a5630822e9c85310a2174c426469584861a52436c2d506fa30fc15e48638cae191415e4695805216ec34a4823873e10f461646959c9a208c74a828d0fca38dc3fa86950fde0c4c74d46958dce1a5224dc26b0b2d0036006849b097120fe13685968d2b126c34a483d8506353c13f465f8cbe1a3a414c50f1391208e27580289033088413e469589720b7c34a480d8d221a3c3418bdd0b3a168c29d8d6a80533934014480987323612403c5110abe16723f0c37106591f7616a8c208fb718843ff445f8372137a014c0290fb6082422f87dd0fc221a443b888d100e22923f0c7db0052082422f87dd10122144425839b05aa1f8415e83130c9236b441f45d387360b541be87e1057a0c4c32185d31a5120263ed820910991f76431883d112a21bc43688868fb7117c01488910fba0a343ed8823105e2034403c39b10311f8616a837d10111f6e14687e1100e1f6c2ac82d515cd1f8614687ef10da0e6c3f0881985aa0df41898809876a0cf431f86468fbb0a3441488090fba2064436c2d50ab2316415e486185aa0af222fc0291112082443c8e8b1cf6045c454843b08be214c428839b1b8a1994238838310b5117e430886d10e6117c4374879911200a443c885310a225cc32b885f10b2212c1898b4e92e7191415e82d5109521e6104886110da21cc18988789153360c1158d12914f0e6c5f048a380260b92444c02911123a2c08b8891051a38dc3f787f506260b543294893892a181a444c02911221f941468e951c6e1fbc3fa831318851ace1cd8daa8937126c24c8eb68bbb11646c740298052306a293c5dd09720b7c60e8eb680531704293888905a60b7c0148893114e228c359885c914f397c16986b311470e5c711489384122134448c2091c7500a62b8854d0936125401486f10b5e09f2444c1250b82149c00681a31d6e1264440c3ab1c4521d671d884c9057305c1f8481f887e308a359c6b3077118be090811d024a126c24c8c0d0c5e3ada2eec49b183100a6090881f0bba00a475b45279c9a149a38ac37108d1149e104852705a60b7c2e080011d6e1c542a885a904fe045c09e882b10a621d41a6837b11020ef432486430d5e19942bf88a908e121d6169831110a2194c43a88771c2a21aa415ce3b077a1924357882a910321b436d886a905715fc72f47cf97862bec2378bc68e2b003c1d9881e8de711042ef46f19d723ada36fc00f018d1a560d18eb68cd3024c62945278b820824208800d0a4e19a46ff400d80ae0032334c2091d4e149c24c84b903aa075c33486f1022a1a540be86df1d760d42378cd7104fd19a600882a9055603b408a81390d2a0d3c1a883171bb9149e29385a903e209f2293c5270cd11b7e1a7813b04fd018e2a985590aaa236a006c063001a0e4c1a341f19a2601840f88eb68a4f0ecc19fc12118350826060833f04120b8429383a10e2a15ac334c81f1d6d149e10485bb067e0b8c104838d1056149c2308d650cd2223c1c183c517810826060833f10560b8417185270b821b7c1d08571103e1bc475b82bb04121bca378c6f11d6d1b7e19f82e31056170416985270dbe02f475a82090f9e2294434888d110625d475846df910e21f44318891112a224c189855706fe1b7c19e482b87461b74092843706e220aa2e9c8a7087e222219fc5d30b760cfa3e7c88110ce222c451831306fa3a7236dcc8d087a380a22fc31306fa10a219fc0c10ba60cfc1d186dd08b23a0a19fc5d30a4e369422f86db10ba082642d88390ab221442bf86a70d5a216431b85c510960e041898539067e08243e646db910e218c44887cf112a224c41e83130ab20dfc36d857e9143124c28784f4907715642ab883a88bf174c6d288a112e602dc05e8571074230941a780470726019c22f83691d0d25ce45083a10ba6149c6d28853016e) (ReplayFast.packedGroup 6 0x47414680e50fb20a34248865d001a156422e85830d4e1a0c3ed85710742124420e843b083e0fec2798d05182e14340ef86d5098e13b2213c0a10b6a34a464285fb09220a342138ea71cb517ee05085b51a523214248828d084e3ad472d44278fe60e7c22e87d887a7144450542418736063e35386a50caa2f7462b84268143321442c80a1031e0e842da8d29190a0cfc12085990aa610fc37683d3144e16746b58e4087a71bb421f83a110722f5c35386a50d5e1aa43418bdd0cd639b46d0847106220c4c42b837b109609a62ba8609068d0906050818f0b6a34a464282410576396a120c85f0742107419f8571130a090421d8662848315c41d080bd107215646c882d305ae318c425418f9a5232146398a0d10f22132050c5b51a52321439e82690492124420e888f1cb6154c4278d2b073e04d413b8c3f18fe045c35e86bf18321a6c327818f01420f4c12085fb1af91cf62da8d29190a1cf2695c29304fe045c014473d9076213c21e862110b5034606884ac8b97085c040860a8b6b32146b285b50af2172c1d08985024a397469542bb85761cf2695c3a10af2261409288508e7b376c1d085791cf639a439e819d07c60f1c34f8eb68b9716d46b28c8510da0cfc09283a91b1e09fc60c843708b6115c151800b00260cb46ea806a8b6b16d46958e5d1a52049413f8293051a154c2e587f29a5732146958d4e9ad735cc7408eb69a9f353c6428851190a049413f8293109e35644264d07824a341c6c74d659aca166432e85c09acb31cc6b585b51aca39722dacc73190a16d44364d6b98e632146a788511acb1b7409285dd1a0d353e6398c851a5716d44284d298cba321472f865d10b93426153857318b116d609285b49a0f116c41e45b584fe0e8c36e89830b6a2612642c0c10bea31cc642872d03e224ec627c553149f293c2bf472d8aa6049413f82930b061a9c352864317ba0edc3968c4e990b24742fa8be518e717d41a48b6f12c930b65eb8a4f8d4e21e63388dd890370acc409c231045a13722fac00d0cba255432e85f512951f7e1d5849f1ce11b4e16d8e2f0da517d643c83490cba39342fa896a8fa30eac6b945f58cba24fc21f8c1b022e0b642fa472d88760e5c69345d3801a250a1a4c5d30692003448c8a4f0fa2003439687df17ae1a9c32188131b66206a409c5dd1ab6204a527c5d3001a0d2448c8a4f051a2152527c00d0e5a22e42ac8a4f190624da527c5dd124f293c494472d854e15cc39645d38692149e006865d12a90d262e98c2d069231cc293827d03be09fc08b85dd0ae2251c49a839b124d149e15385dd0a4e24d2493c927192d31ce2e98c73069130b61a48c2d0ba531ce6168c730bba37f43fa40f38b0a1abc2f980f298e730b46398c851bfa177449d8a0b0a1a3404481c43b1205034633a80d0990b17746fe893c98e70a9c2ee8c73054e22f42ac87a498e737f445a8c438ab22ac2616c65d12c617745f1c8a5127d174e2e988749417282c34886711b711cce70889c88ba721e41a485710e66174a5b7c3b30b09249e32a8683084e2724448c43b0a1a16e22e9c8b10ab2174a43cc65d12411cce153872d84c6316222ec55916dd0d26726845d0e660d24396482d8d4e3aca396c72d04d30a9c2b982691d691cb6416828d0fe6155c396482d90b220ec558473386921974722445d869221d21d9cbe31b710d261a483b308ba171c493445d869219744a543b3922e0d2605d845d0692197475a83b3022e1ccc46088b5005222ca399c7330ab21cb2399c93f0eda24c421e839b0aca20b22fac879127d0ece75a8c2d0cba10541d9827f0aa216d439685f511811cb62c186a70c86356c1db839b124917d649f876d126210f4399445d817611722e9cab11239117675a83491836045c39643498cba049405d828304fe00341a485af0ba50d266398397024a3a2c60c800b0506077c13f82ab08ba35dc0238141012617d44588349117917d609280bb028205ac60c8013188624741db864b0bea2242621c1250506077c1a481250506077c6214c73824a09fc4c285b51a4d0d266de83b705a6191c1a4867f06223412621cc431a0a0c44174834898871a143548bd7124120b6066882c8a8f159411e8546905b20b4213480d9a2a0cf232ec80d001a19744a1468f9b821a3a32ecc43101a251a224c0550cba1122621cc43101a274262cce7d04b5310e726880d0182245c4528934987f15741cf8443190216825cbc1c70826165a4e8ce9510a520a65cb882913a119ce11e85650ce530b66b880e9001e3062445ce851115168e4e48c610b4520d61468834901b00344068953001a203461688728fa3390c3e84c2d901a00342dd8e4d0182255c49b8919184b10fc1c18beb97d611c2406c80d12e603042dd8e4d101a25a449e843f123e0b6473c887897d71994454c6431b6520366168e4d11521fd43fe843f101922a67268c2d1152309421f880d051a2162454c0c1185a3934454843f12062faa505c4910a6a081450589c897d72474406c511101a2faa454c93b122a14444544c3b84e6165a616c5bb1c9a25044b28e5b01822294491497392e6216a612c28d10a1301635e86831cce27223bbc43f08821dda5ddc43f1c7928d651a89c9892213d24c4c51718e526166d38c1893070494693843710221c5215ec2d9057925ce14687fe9207)))) (q (q (q (ReplayFast.packedGroup 6 0x54095827e9e2708c428245db8bb61a1a788c31b0a0531962868d188f03319425547778eee1e043c34f0f84f20fea786cb11154209345a54f0b893a14742824f09984e005269fc25b04be05946b28ddb01cd18ae21b862b0861348669f8d209e0f07ac1414f058a3a1362781c015016e014a780c2e3078d370663980148e630c84398481182c6204244fc56f0a3a136a422c3a91b811f4e3e9884503c2227a77fc8030ff628743ff4efd87423bee2bc80df07ed30e6610839918713be61cf8db49de30de47784b27814a2c9a77bc5150ab6308a767c57504d23b3c00a4ef592be23b414a88ba9de70da418045458a8a0f5265fc52d197e14ba778c2310a590bbe51680f11539009601282ef0bc13bbe00780c2807f005c01f41f38a4207cc2824eed9b5207e2098c16104f604c2003c017000d3bae20e812e9dd302541c74ee780b2019c1c7416782ce03aa772c01505c206c2771c03b0072296a770c01105cd3b7e0458cec9bbf02a46ef4edd8116062a181c36f058e0c0a76dc94d0ede05bc3de4ed986ca0d642384ed786ca146a76ac321086d3b4e05180e89da3037c08a4ecf893e0be426f4ecd81620052167c54d086610dc16787e09d970dfc16b86938a661a4c2554ec997a60f1a2e5c35702aa172a763c32908613b160aa82970c153b0e1d683f69d83287463a8d5c8c1702041ab860a985f124433a84ac980f30bc279482b980e20aa75fc45919ed3af625d8b648b87157c2e18c409d7707d40f3800c833b07f40fc819d0a05017e054805e93eb13fc4fa4eb9892e1412319c6430c653ade586824d1691342e24e8d18953f152c0928d0b1a4d1bee54f86fb145d3ad618885029d670c1c5d24241887e0902758c04b069d3abe60f80c49d4f016c02e852c9d3b0194033852c9d37141411384e29d2b000400a44e189c2294a742cd4719be0d1a740c0e107ee36b41fa4e7981c2097a736c25d0386098206cc0d904bd39a617184b89ccf000405780149cc712542bb81bf0ea5397e24c82e10971000e03980029cbb152412e4e5582d20ac270ec0011c39393604781dc9c87016c5544e41828202940634e3d87ca338271dc015024209fa4d6c3ab05a1099e2bc82668d971b2c4d64b4f82b620f2431c863169d387e2258d549c2b0bc44da4e0d85c60d4259bc575166d380e0ad8d4f031537ce1b584689bc3048c5934221844208942824ddf82be039a6eec15f015203926eac06903f1371611482009b830b341954dbd84be096c6dbc16501cd17ee02c85fa8e2b1c5421b4dad86ea0bf20a6c3cd029936ae5a48da796e6166c5bb4d958762048c6ca8da58fc210da6cac43108660cb40918c0c934b16d44d2898a9ad7047c21945c98aa6172462348f5851223d26b2c25f015702ac2a74d4f80b601641584d4d816a0052695c3e907ba153a694c8f3052a230266acb6d16c232161848a2c990323d4143885e98e715e459b4c638876044a62ac57918a9315e025834c8eff05fc24547778eee1dfc22187788f031e04627c43d0ef930c64718295116130ae49f843f129525fe1be897e984f029c2a7465d8aa61972602c05d00ce062a0bec15d08d105de0be8176821304240a04be5814a0502513c37d144d2f8e0c0806b008a3782593c3b1086526b62aa89ac954f20e414a884290cf0df44334a2785aa2e82506c51118450f4e1e98d5087e30fdc66a83f0930b22f43b480cd125903d618380f48017002c39d849101a22612505c125086d261600586091c89225600683a3024a30640098894914b05e409c883c912b1b746a6843690f3016c02c82b28feb0afc17f47db892213ca39ec03503b9002e060800a8ca7110c329472d80c615fa376c0cd1539198e11182b287a735a44e4400b8016393433182bb07a625a462789608dcf0eac6f682d087a70f4c4b286d5964e311a1e9c3d31006355c3fa43d387a622944a046a987360e644924663923a0aec3f8891f07a6248a329c39f185518062878aa683e3112c6c7400b801618240f844f98ce2309a0f8c963057624840f88be28017002c30489211c9a24fc487865312c5002e15d860912c625ac005893f12ce1444498855d0c01002e490800d024a09fc14181df0452002c2288d270e620e5c18884f88cbb15742af88d08c9f0a8c152800a8c1316fc0064601888618042ce8117180918062ae8443073e32042ce45fb80ba11aa005c00d024a3064618800b00d60c6422687308beb31946ae45d38556047413f45b587360e7c4c345278a1e282a1a4c38b071201aa15dc5bd001902866ef8be0801b028400685d283e304941d482ba801b0284006887301820d2429380a1001a16d448c895703e224da2dac3490a4e028400689190e5a255a1a4c00d0142390c050800d10aa03041a445278142149a1b8c3711c19117e2888383184511762ba854f084f127c30042698942117a050c26901423a5220fce8100290aee4c285791a0d09a6050894704d22f9415d433f8886063a15dcc73014203044e842698142197444a80c10be902861348e37014109a605085b51a520aec20f843f0aa60cfc14686e719061fc42c183a10d4e1a9435786a90d062f743358e6d1b4211c418883130ff60dec13487ee883f10fc14687f3073e063c62342bb990a396c6398427017a0e8405085b51a52321419f865d0ae2388c15d898504ea) (ReplayFast.packedGroup 6 0x7bc2838f2318f901e603c857e9ddb028c07340ab8156039a300c4930c013ade5b08b0d09762dda34dc3990d353ace2208b729b170b645d7c48f1f112e2620e832a965f15542878d8a96533adc54e4aa58a0a003253ccfb7154929c61d88a4d83ee0a0a51fc3a317b1007600e8a4d1d662eba47cc5030a1208ac776401d803a28fc522488f86fa0e0c47c4887880e15ac7c844f1972a2e242788b2882f7309c1e18c44801300440048cb0826f10140bd4003826e000a43ec88f10fa221a03ac07514f20204538407580e601d45974f5b86de21146044ad3974e2ecc1828bc280ff020403f4a5f806e00f452f407f80fe2b4a578cf5b15e1234e2ab88d294c701d403f8a629b830a54478426784ce37020a6c03902993ede5c783cd17093ed61cf89149f67153c1d8c3b1075e00527d8c4971f5f3e6c7bd4f4f8c863d3a7d6cf3b06e634622d3c47900ba01641f085a708d13eae2de8418944328842988a4c9e1312940f685049c2f11dc1c64d0f83de08424e5c8291395270e46a82f11199225e02c8067072521f644b844310f9269e4d389c29143314468788a0951f385c60141538296054c5474027804e3c227d4c4ed16e93af65be8ebd162108a61148f129f4f056c0c44e1b9812138a69ac83d0559084e01d82130bc527c604a839293c7278c4f84c2185b638bc69a46338096386a186cc210c660c327d2c48f0c29312e1cf843d18953e8e17e83fa9f430e0429c4ded874210046f68f51057e0f1a7cfc015094a376a7cec3730655385e6d68e169f37148467e4b47833e0052596cb47165a14c45a64f9982de1ee267ac3a908b21b642b88cf507e93e0e11b823900d538ae71589469e5b2f440e0822f1d71355662683e319ea35523d3cf2d12ad1e763ce8287051e1e9a469c5590aa6234a7afc65d0aca237a406c43d06fa20327a8c0b3002935f60b48d7c9b2b003c6ca4003829e000a797c0951f053bf60138f5e9d2309cc7484ee38aea3d4276fc10d006930561018f2e913f03ec60a44a1893a227a0f9c4a103e503fe07f8ede9bdb100477e49f586e627d2318c57d0c61317e01b8ee282bf057c62f460581121812683c5791bd905361b0814c8e53155c72846538aba194a365c5dd1a0d18c62a986ca815b10bc0564603981217e41a645ed8a0614241bb8728889f113c0ee45d58c62175401840cf80b200d2002c5ed0c060014067403f840e00fa010c02102a2179a7a4c2c106860b9a799c3671e652e660b08d7696bf152c12f4a3b94763d245cc471d8e3a2d7a7acc5491eb13e5e05b84269c571da40b787b69a430b6c6904b1f963e16126c0c48f1c56360469a4f9588821b0a663c2e3198d03ce06680f29f27374c64b4adb95ee165456d4f9189d630ea7c4cf89148135ee2b98e8b054e35ea6c5cd8b0b013e3e1bc852c9f1b120c5864f85860a3e127c5cf4d05cd3e266c084aa9f0f08bc0ee4f85891e12fa7a4cf491755279e1168bd104f9278e4f189e70a2e27b24f1c5110a2a278a4f8c9eb13e2143c4f74f1d9e3a288a571cae3154603c45194f8386da0e4a7c0c57507ed3dfe22d8d6a9efb147467e4201893a128410044f98a2213e42574f7b8a12140c115852e8d1f1a3c2994f798a2a1a4a7bbc3c51ec9062e24a8e70812302440c54f7587ee028c1f84f73878a307c0634f71824a30627b7cad1152203c4509422d845a0702279c1610565028618980a109e51fae14387ea8d3708fc34d4f6d88b236ee1d48d2e8a77123429d8dbb0a093dae79b854d1da93bc61f18dde9d4b0f1475245b78b6e3bc20b3c3e302cd3da661980c28c570e8c190862a8bcb17943ca4f6785221fda7b2cdff05d13d8e67082fa9c8f016c7234c75900e31d42574f618a2227227afc08b1bad37de0538df688a7114c245836907f1107e6b9841e9ebb02940974f5b94ca0ce45744f5999c20bfa7abc4511ad53d5600981f903fe08ac25e4f53821a2fb25e5c3810a65150e33886130a8612b206dc0db179534d616d84aa84cb099469a4f51893e0be426c4f4f8a7a0eda7a6c01101853d2e2a5825c9e9328ec1858a429df3127424b84ec8d27123c349480d8626203477c42ef85de2b727a3c3a11e013d162878532867f0e7c19f4f438652140a7a0c2d306223ac22e4c295047e03342e44f3f8ade15a42e04f3d82d211a279dc1ef0a113ce66e882dd002a12940fb8f378642142202bc0570cd2024c6f3834c809b0d1c1a780890099367e1188d9e8eb71d5c3b782950eb53cd61ce852f06e61422799c341071d31f604a8c7c9e6309fc10044d189a2135c2a74c7d844a31f26f8c149042e17826bec36d0b6e11dc23441b38d3e0052002c00503652e862168c168bef37c42fb8d7c898b13242624a3b9e6228ec1848ba09e630c141838a489e1f0e847874f2f9e4a0a244214f2d91720a5447543e587ca0f6c2a74f2b8fb21f9c14a88029a5334a44b548d997ae2362794c8b7052a23a2793c57907e9135626a8d9a9e4b0a3414387e68daf1b5c3ad4e059c0a2892791c28302c209f20bdc17b091528fe1848305147d3c8600982e89e3f0e847384889837e077223ac38108e9109618988890849177e21e85de999333242834f1d95aa03c454a449b8ada126a78dc3c505d13c162b7849d1e093c661cf83130ce61a142794d4586a20d3416983111a893c5e0f5827c9e2b)) (q (ReplayFast.packedGroup 6 0xdfc5508b711dce03aa41dc0f3107615f413a88ef09ce2dd420c8e69035a2324425897300f214442de8e5a91df2324079858511de3a841d9903691df2dbc42a48c981e6216445e87b18b0a19de35386131b5d09be35386711b723fba079c0f30356404c0d580f304de40cc05f8fbf017606bc009849f20c21ecc6dc8ab10cee14f42a885570aa615643248fb3207a0edc6bd88c881e706ac07987fd035e2dbc80a40f3835603cc3d88c1b02423f923d8c1ab01e6410c7f0469b8b7a230a079c1ab0d3606ac4779065001a03cc75089270afe1a9c404906681e723bc0d5800d20ca1e843d880f320c51ec63a682910e9d1e863d082910fb103ce0d588ef001a41848328ea10afe1a9c33884af05a61ec449386a50c9a15f441180f302de1ebc20c8d4a8f633d9c3d849278fe60a443d648ef8356249c34dc5e50ffa1a6c2bb81bf04c6096c12f80b51b6d1a6e34d81af20291a6e750857f0d4e40fc2f2849101821a6c14488e31012239234dc7f10fe61a6c3f347fd8ffa0a244774927a0ca06ac83481af1ad2002c7508927123141a60608d69835e06ac83087b30cfa4194750857f1ad216f481e50678fe20a443d550658aee06fc131825b04be0a947765063835e1eca3d4c7a905221fba830c7fd05221eda732cf231cc9417e34f82eaa0b715bc82d505d8a9e1a7c1e182e491ef0b6416b88f6a07740ec3f74c319862248a82dc427200d410e05c8fd48fa315dc13181bf04be03843e88cae9f6b004417c90428a8b03342a28c3c9f1f3ed44894317862e203a73bce7710ad06f60de8e879d3a3e3c74350599252356c48c5057801a405282ac56f1f65414e092883ca0a3127c4d6504f8a22275a75dc857051e1ed24d3c36d0a5905860b0869c9347268c4d3443984fe09f408e8ebb00d504a60948438a09b04a44088434a09704a421b48cf8aaa233a68fc0b71a3d36d61cd8db4a09340343da47d7851223a23e5c7d705120a1c3e54f7f9efe0ea46f08e86a08f30540058872a08b0044821c3ab07e141060b4816507f140fe45582890fb13c960068c159e4a30543e6503d8f7a0a444015039a07a1fc2279d03909e6306a81ec28911c540ee14488e0a073344c13e422384462062467c5570ab2233a734c4951cd140de2c186a70c2636bc45c4fff88020e847ff48f1801a20de3ff828911e11dfe21d837b0efd1f5e41b828d0fad40d602d81bd0e79405680a87f8a06706840589031884e39c226dc42709b540be1708e1c877f12d41df502d9bbe39b2815c05d047540a661380c4a04f12546fa82bf0ea5313622c8c4c9d030eb47405025874e359a811c3b10861359e0d18e94848b160c35386430c26359c1225021814e031a80fc16908cd3a062bc8e80877f0efc2a7501d809e084280dc2df0971406602e80670311405e42b828711d91fee3fd828911d931ce6198c72a02b0a24475501381761792808c00d0946099a807c0c10bc910e61d88438a01b0a443fd500b87420fea4d3c9a7136d3dfe1d48f7e833b067428350099dda097a803cbd30a9d401602c805d08cd17fe02c85fea0070e8c2a745e58bca0a4414587e6a0030a8c152806a9ffb3ff47ffc3c705ba3d427fec3a51ea13fee1fe8ff985ce33723d9c7b305221fe27fbc28711c93fd6478828710b53fce05c8e949fdf3fbc3d94ff19d160a9c6ef82609fdb3fb44754fd38ae60a9c7e98d7a9fdf0a3c42a4fed850e21527f5c0a304bd3fa66b28dbc9fcf11040894e719bee39c27f2ccaf1fc70eac22e4d698d4a2f7435386831ec235a46a84fe198363f7e05280c49fbb05a441e4fdb87fa33727ecc3f907e60be46a345c3819a110c2e1436f8a3e148403541e38a3e078c1b78cfc9c37386c67e4fd79b5207fa7eac3a108b93f4e7dd8c5899eb116467a4bf980b62fe27e8cb6516e20c145ac418580ba019c0c24e759cea1ac27e7c3210d613f3634f82e69f0f39d468d4a71844a3e1a000c00114e105ee000817a8e5700043954a178002285a7d9c0011f650ec600083b084cf00041334ded800237b27cfc0011f3d31160008c44968f00045a34f8380023e0a7a8c0011ea117b600085ec9f2f00047cb4b9980022e62663c001198d3a960008ea49bef00046fb44278002109a22ec00108b9107e000841e98df000463741b3800206ca6cfc0011b3d3c560008f149a3f000468f4b3d80022cf2781c0011e053b960008ee49d9300047644ecf80023b3a766c0011d9938ee0008e3a82ef00040bb4de78002379a1a4c00106912f8e0008be2993f000464f4dd78002375a6bbc0011aed060600081809937000464d4cb1800232c2035c00100d52f4e0008bd29f9704947454881894622027e4c6b51a3135567918f5c99eb15c46aa8cf48beb123c2b085f49f8f077c1198dc89d37127474d4ba98b7e104a5cfce61192d2b265d48b9f08422b227e2c50105053ce60008f38810f0884043823a997332e413d8ed4994f0de46534cb986423cdc283849d197104c669787310a9a04c2693c001024a29c4693413186423cdc09884349d8f139c6a0401580020ec476380149f87153c35ac0010d693f061d784309f7f02c46574fbd8a3a342a657c001195d3eee00081a1195e128c7d94fb983122b927dbc0451a1d3e460f5804b1f220b0c166834e9f23000405380149f130b741e34d4d8002353263ec0011a1e) (ReplayFast.packedGroup 6 0x143c64c47b185f628ea3d7c57720111dfe2668ce1181a3d8a3a9c37514e51d3e0e187528e5b288452c471d96e228c41858b588d1f144434745fb8e3a17ec5a98a2a8e330e3451d453197922cfc2988bc28deb0f345b346d194622dc41848b648d3711045b145dd8bba2d5233cc291106519de1be897c8bf72ae41828a248bbb28b41838b608a731f1c148882e889338bc5db43d595462a6c2988a92852f0dfc14b43b3891e3082186ca11140e283a14bc2d505e20c32137ce530b0108d62fd848a835319c434184af03521f6a119c3a3052e0b0421b41e19d7e1b6418e81231d2901e611988bd0466078403c87a083c30f54119829900f306b4119807911722ac42a9869a80f301e411981ab08921e8203cc23303c208cc2c286a70c8601e42be883911620a1c6ad8db3115622cc2ee88b480f308cc03c8235017e0782119c3b304de08cc83043b3835609bc11989f6859f0494167423384de156403c80bb046621620b9c381179611d439385391db208640a5817284df0ecc0d7826e876719dc1d98c430f6519de1ea826e876706ac137c3b31c6a0ecc13780790cee36dc1d9c1ad04de01e41d985591fde364416986790d97100466e43b380f209bc2ac85810d4e19c41d986d10d9636e46fe89368da315645588fec8d53214414787ae8cf3293c47d46778b7a10142ac8e5b12e616043528bdd0d5a171428888070efe14ca30dc28711c117762ee85c08a8b125482a426f84de06bc30d85451c69186e0d6826f988624a41378aad1231184e3548f8e84df09bc05f807884df151413745f39aaa0a0a2a2c0790a8a17cc2ac85810d4e190c30980bb1ab636bc42745f3817a02ec2e5c1ad10e9151603c80bd0ab2160435386430ce236e482c43b3817a0eca261c7d70fed0f5605d8078852f0e8c6d286c4846b02f403c42058a82361a075ca551bce315a03cc0eb117a03ac11a80790f41078657c883880f303ac03c83d501e6130c14b85bd0e5a1a9c35286430d062f7410287d9117e22ec0f088aa852f0f5426180f301d6080c2de872d0d5a1a942e28bdd0dea1bdc45f82971185081606082051161130e07582350893003481f43d581d608d414cc8c9107108d60758234852f14441048a3d1016172c29942358b0a1a9c33881ad1b7222e2075c0eb052e08d4830429781d6258438d87190ab215fc3528bdd0d5a1714353864300f20f2411a873b01e603044ac891d07aa11b42de8965174628745f4881710620a5c14c808106ae36cc2244235835603ac3d88858846719dc2bf40f591fe0c4c48a40eb81d606bc07a420583e236cc49c8da1128106461c18f4481eb03ac2ac80f5040a15f413a857f0d5a171433c8973182a396c13b8511041228f42998233052602040c88e7709ce2df47538e7d0e79064624988a10982064411a42058b7a36dc07ac1ad01d703ac26180eb01ea1fe44a9904701e6253c4508205165d07860f088a0898703d43d943b98bca41246d0903c81d703d40d585590afe1a9c30980ea81eb30b41dc80f501e6156448c891b0afe1a9c35686710cf217142578df1123d0ee607a81ab01e603043d985590afe1a9c33886ad0cf217142578f5f20910ece2bf86a70ce236e448c426f8ab209bc2bf424b97da0c1c51840f58ab215fc3538613156203ae6d7885480f301e42c286a701d6202203ccea101d615fc353864300f222c46ad88b280f303ac2be8ea10afe1a9c20b867100f203cc13a8b7509ce03d44b789131bb224a207ac75f1bb21d9203cc0eb1d4215fc353867101ea244c4958dd9125206bc75083b3109e0a3403c87f281eb03ac750857f0d4a1934356867901ea1d7c3b383990926363417884c304961b4207ac0eb1d4215fc35286a70d5e17cc32686ad0cf2190c066854507321b4407a83b88a8b246c300891e846b081411a43d78eaa0a343a743d5801a1ff21d9c84f051e1eb2075c3b301d6233c2bf86ad0cf20f541eb88b30c0222fa1ebc3b311790f561d980eb11750ece1d987c301d6233c1ea80c11cee12fc2bf86ad0cf20f5a25fc7f3051a213a1ebc60112e50ece2be80eb119e15fc3e183d5018209d4352864d0d5a19e4734823d076636341cb80790c020bc41cf876b127a03341eb843b086235ac6f08c0901ce2a6203cc92f097e01e21d9c0eb119e15fc3e183d5076606b44a743d5919e15fc352864d0c3615f43b48985125a2564178854507aa0f5c1cb8541073e10ec728893b0b3610c46b58de112ca30240738fab155d3d9e20c896f9da61bb225fc8a11f8e2cba03cc4930afe1ab42e286790a1e3d1425f8079035a0c146c9896e9cd3213c42b860110b51f0e73487c31ece03ac467857f0d5a19e480689270c0219f27b3c7c320c203ac467857f0d5a19e43da87ad0c021ee27afcdf10cf939a683087c3835a03ac467857f0d5a19e40d58f5f1cd21f0c14788589ebf03ac0d588cf0afe1a9c3388db913ed282650489429e4b25247cc876a9d4b0bfc16483c69cd3253c4a98601125137c62878f851e8936de7928e349b2b155c7af403f80de00fa6bdc3c3204104de22a81369ad300446ca44998932406a52fc03914bd23be1e08ea480af011c02b407d80fa37c2300c5610c01202648e8809125920ee2738e6881d703cc47781ad107603ac464c28d0fb103ae2be827509ce39a40d68973051a1d3c3f987ef019a))) (q (q (ReplayFast.packedGroup 6 0x15ac2c6830100ba019c7dc46e78ad61b9a41cc0bf071a20223e3c38d0f8d1f5e19482d08f8f01ec7df80130f6202fc0d787c705da3ea40868411155a00723e3c7b1035e13b23d8c07b035e02fc7df85c109d215a474782ed071a3384086801c8f2712c43d9479183ae1dfc51d478f94722e341848b868f0b267428889a08eb31e9c6948f93186113261ca84c9131d0c5e24f8c17062d135e28488390a05132616a82d912f10e5616b82d912d907e63d987a9173e419a0c2c7a71a52393c77a40c585261ecc81e867d1d82412203dc0c5006a016403d81ab03f101ee03d80c5006a061443c8059034206bc0e28ff317a600441e382d3036615442df860d072906160d580c5006a01640c281f886770c145c041f98bca3f7c41e4185818a00d4047887917be016402d8d61107a09f40d581a103ae02e41e2812f03f63ce419d87a8818b01ec2df8d61163606bc03d81f9030a03143e382e9014a20f413f80671022056c24587b105f617720c2cd610172068403d81f917a60f1c0d98ff3057e1e147c481af0356135c0c282d309923b9c595847d1f0d1326245824f087613b42648cfd00f21e3c3c887890eb231d43c944d79ac206845e981f91fe63e240d781ab01720f1c0d982bf0f0a2c6c1778185830a391c2798ca3049e13b42648cfc83f335840d781a1035607e40628417014a306c41e8a5100ca2cbc3eb41f99ac20f1403d83fd03423fcc26b84770bf635b40fc8ce089af0f141fe84d7090617ea26bc0b903423fcc0d582c719c2346c2bd84d71656133459781dc8faf13b422747b198060fe46578b3719bd1dde24784ab1f4a1dce16c88fe8b132e2c51b8309170907e6266871c80f706ac03d81f91fc217921f9c4e91dc507e603d85e509e606840d780b91fe601940348bd3165607e47c48d4b1f0e06cc234856b0b8107e60fc8deb0b1217020fccd1b08d20ffc2e041e589d217020a6c069205501ee0d581f9029a031405380a51daa00440c681af034225bc0c387d703ca3a3c1f9883d13ce01640338811112e2cbc351803505fa0bbc03d43f39d1e03140538011030e0ab43b983f3167e2fb43bb43f38ad63dd20f2c1a1035e05344b781f9031a1f5c06280a5014e00440f2883d00b2019c40888970d4600d41a583f30f6107960a681a1035e25bc0fc818d0fae031405380a51daa13bc0c38fa914a2079455547d7818a029c0528ed50022104c20d856b14a21f5c3b983fb17e6401401a85fa83f307e40a6838d15363a3c55b87c705fe2cfe0d7896f167328ec0eb8ad2956f05340fc8a9b031a3a3c0d0856b0f8e3a541d680a50fae1dcc7ba4a9b83f205340d084130ad606343e38e9514a20eb405285e50faf20f403388111f451dce17e82791a8e01a40ce41f9835e05340d0896f071a063406280a5083613bc7d4849d14a240a40f287d7099a28ea0f2c1a1006a075c0e2805b00b221e40f2883d03f10e5659488b91b262302159c2ef156d05360d08ff3094600445e9814d0bca153c159803500b217fc00a8b2a8567004407484a317a6061c3b983292096005421d846906ea0de403482d1097a0acc54d82ef072a15a44f38ab796521d5a1cac7710ec61dbc1ca876c8ee700440748187165601940338897165e2ce455b85690a5e113c25e858d0ee52ce600880e908320bbc7c4877283cb10640f24ab785de16343e44aab855a10643bbc2ef0eb61dda0a6c1a11fe6128c0088bd3035e1794821854f0ad613b40a6803517be023c02c8b2b1e722dc433e837f0f5105360d081af0bca410c5e98ff30946153c2b584ed13ce00440ee8e7f029a2cbc5958f39156e0f1c15f8aaa965f019402c823a965704bc41e4b1b9bba2f5413f4b19946e0c1c5c2477788c21ddc5c7450b860237542854afb83f22322570c31f0a112b2e3388d5c9573143c8274ab783423eec1f080148e2b1c5421941bd9bee3b3c2ba8a51037a3b8a4fec9fd0f9328c457080f1154119e633c87c883cb2c845958abb159e07945c847d78fae2862559c4ed1fc632c24c6c41b1f51201616b82d9100925de4c682d512ed2ac61fe8fdb057e3fe2557c9e316f92ab620d83e505963b32521cdad05fa290c1fa4aab803a2a6c127482b85da00723ebc7d705d10fc660b83f1002220aa1b8c37100220cc254dc3c51d5d2a4e26383e4948f10845234a6187ca0072507c24f196e28624ffca0f13fd294624e8e7089bf0f9426f4a4f9a8e09e4698411982323dea524c49d1e3d290e033860c94570d1c6a3801c944f03041764a25801a28860fb827c943f0e346048369069e011c1c9486f85b221ba50ccba717860c2c5294a0f956e0c2c5554a079b2e14223c2c2c11fe51dce23087710eee2f023b8c7730f0a0dfc3b8450b9812142a501cc091b3634c2467c8cf14251dce1be83830ee527f63bb8b7893e70c7c7df49858a960b424b7c7c705d10cee5b88b59067629fa3fbcc090bf5142e6cd850a842b1fd4368414d871a3cbc25e407b8fee01ec4b78a03148627cc50f89fd14a201cc10a814c92df0c245b0407b967229245598bab15962f0410a807b029924ee4ba897d133a289c4e748cf960e0c2458548c99e6a141245ecc09099634c241cc22b03f120ce35a8504905f2bec52980f11575202617685fa8ff301bc03b8a608fef286458c830916351f5e15f824e8f8f004406247c38926) (ReplayFast.packedGroup 6 0x7940fc8137872a00d409b41f99d1e39c420941e5809a03742e081ab001a13a41ca81f904fe10e40f2813d06da373a0fcccb3046238620f2c04d01ba03042e0838d035e0bb4274839503ae10e41bb85fa81bb013465880dd03f212f40d581e503fe0ab426c8b4c83ff013406e81f9097a06bc0d581e50f4e3bd479588f10a4e1ff20f2c0dd03ca3b8c0fc804d097a01e415681ff1a5202ec20c8b9083ff127c1628183057e287c1a341f9862e07e415f833b035e01340608183002603741f783b903560ab40ff8b81172a13c44bb82d913220d2a1f7c1f9059601340c180dd0a050c5e0fc82cb057e0134060818301ba0ab417c838d0a0601e418b841107dd0cee0d5833a88bb24741a58511123d0cee02680dd03f2060c15f847f05920cec02681af0182117415680c1202a135c5bf445d98621e9c2668431106e240c261433b809a03740fc81830182117423f833a89b320dc3fe850f0ff5135e47b82891009133679588f5051220dc26187fd20761d04473447f8596140a22ec2cb057e0ab417c84e9071a1044281807907df34a449d8b8a87c3127c4c284d883f307e402680c1035606bc094433b8b1e01e41568d2913c6030405d841b172507e606e84a30a0607e402682c101820ca418881ab071a06bc15683e1170e0cec5c643e18f4e30c479582d9051223d4261886311cd07e616081f903ae1c621dcc7a718623bd416c8e2f0eed07e62c781f8858b13a45d641f9858206bc06e804d03f203041c684ed10562b4c086841a83f30b0425180c1058a13640d781f8858b0e3406084e703f2138c05d81cb044b106c51d41f98aea10440fc40dd809a32c406e804d06ee0b141dc839d0a5a132c11280bb20690ee6165818306ee3dec18bc0c105f23a3c05d8412858b06bc02680bb009a037406082c9083633947d44183858e32c206ec18301ba01342e081af062e0e74274856901820ee4174804d01ba060c2e08317073a13a42b483b91d1e030400882c3058a203c03480bb1d0e104a1dcc39d068e32c41b6849f101d0c5e0d7831701820ba400982c50356135a18bceb105ef32c4168c4a31eaa2b820c1c0dd009a32c418f831d073a17042748569062d037602680bb030606bc06e804d0772289c658801105ee3a3c2cb82d113090bde06082f720a2104a1dcc1af009a289c0c184e9072a00d41c6804d05ee28ea1cac05b00ba14ba17bc0c1082602d416886e719610b4635a839c8307013405d818283f30e345138b3883070b44026818301820e340fc8ad285a301340c180c1071a075c51d81f9835e0bb20c1ccad009904de538852f2056113a08ac1c50da1037602680bb01b9018e3d38d2918620b640318d9281bb013465882c10182045420980dc8253415c81c87fd0da640ea03dc07b1265045627d804d196237ac06081150aea106c1b9852f073a0194194860d18f60fe208ac2c10dcd03761c68b3880f722cc14a88e4809b01ec0d58fbf026e0bdc06e82bf0099037617b81371ac201ec7df8011025203740fc8b2b01da0ebc21883b9022a060c25e85bf05a10d2e4cf899513350b4603c81af05a213b44f18bc885a310ec7df83af002606bc0d5849f1f660b442a882d306961af41ca85390cf214444b541838d6e1cac13e41158066060c08a43b982520bdc6b0807b1f7e00440fc8b2b075e11e421843958b3a25aa1a5c6710f2507e603d8d611f7e0bdc09481370356019403386a309e612f4251834d069e3dec24182c3098a2dd206ec40519e20374595412985ee04dc6b0807b1f7e06ac0fc812900222cac1d7843108d201a41bc84bd09e504a66b0807b03f20bdc09b8fbf002606bc05f81ab00ca204409484f3097a128c286834b0a96154416882d320ce0ef432386410cea2f7481e859d0962268a1a5c07b1f7e06ac09b82f70d461a7c44b834a83f3358403d8fbf002637dc008845d05ee04dc05f81ab03f215242b589ad05a60e54086803301ba2cac67c806b07c201e449083bd0c8e190433f8bdd077214e21f0c1f515c10e5603d8d6103563efc09b81f9002637dc17b8011072a0374595843107de045472c847f0699037640880dc872b0bdc6b0807b1f7e06ac09b81f90a9226b4169856b0aa2004c6fb801107c20e542188b2a872b358403d8fbf00260bdc09b80bf0356019409484f3097a14341ca8ae720cd0e5649083bd0c822f7481e8c2b0b390bde09b8d6100f63efc00881ab13e60c742798065165507e66f5869f009904de03d8d61035e02fc2f687b1099a0e542df8fbf19c20b241638011035604dc2bd84d105ee103c019838f05da07e2207ca0f1dd2077209bccf116563b9c09b43958bda1ec42668d6100f63efc67082c9058e06bc05f81ab021a103c26881dd05da00445978b2b0862385c38e41f98cfa1ecc3d481f9072a25ba266c07b1f7e33840d784cd0b7e13b2207c405081e15ea3d8c07b1ac206bc05f82ed0bda1ec47df80110f8e13840198ad31dce0e3c595836706d63f023e3c10d090600723d8c5ed0b7e35840eb807b035e02fc17685ed1f7e004400984ed20661ec43c88ee716562b941d7818317fa328c218806918dd1ec624188088bdb01ec6b081ab1f7e06bc05f87b10f8e20e44bc82cb1a8e33842b5830100d2017403385ed09e525e61c682ed105604341c68ad292df0dfc5d24839835e3efc0eb883919c2)) (q (ReplayFast.packedGroup 6 0x15e413380c51836129c670818d1fbe3bec203847e831b091c33e8007016215e40d081af018a06ac63981b3017e209423f40c59ac2091c33e8007034202c4133857901b63eec09582830a023292058cd61048e06ac058867d000e06bc05f847f0ada031462c40b1831a091c33e800701b608a42b68fbb0162184a0c6c1a1017e06ac2a0847e81b7091c6b081ab035e06840fd80db0cfa001c13386b501c2031469c40db9ac2091c0d581af045219f4003856d031a036c7ae80c504fd063633e82471ac208a40d081ab03f6150400385bf08c215b40c68631030e07140e389fc8cfb16ec114454181722f4c35a854f1cd6159c17a422983561502112c5490a9608a41124679930e0bc44c94631800e063412f46138ada063412f81c71752126a2f6c1b703762bea20ac4151d2917967148f7e876703041d94541817e11fa1d9c95512ba243c1d989208a7302fc14a44f18a0a141c251832a817f06ac05f44d79d2a37dc05183f4864b0c942918502817f06bc05f449f9a9e096a20ac3b10fad099635a8266844b381c72a843281e71ad47a18e94817f105426b822504ca15dc0df80f3093a02fc69f4265844a030424f4225882a135c13280bb044a15dc0df8e4b04b605943e88eec844b105426b8265034202d405d84f11a9a171c2a0800b1ee214e435386430449150635a81e504ce18c42bf86a70c86089433884ad1aba150432183b71235171e2b98d091d160a9c440902c8a73311c62889d689e3325c33890151aba1fea132c41509ae099424f81bf031a392a24fc49f0aaa4122132c41509ae17947df80b11fa609942bb81bf1c72109c670829309c61434157903c84cb135c20a85e501623f4c0d08fbf04ca07ec251826709e113ee1bc8f7a84cb10542f284d703420ec40588fd31f7e13c42bc826501be33841498d3b087611ec81e44f18c62127a0d4c37b0351105617a85bd00f215f420a84f10a720bdc27d4227844e3c2a29cc0c109e301e42be84f08a4f15c462644f1882a179226bc26309e201e417a857d09ad13c680784f08a3f15bc28e8cfd18123a6a278c26300f215f427890151f2640e227dd01520722e7c81d44f185ea135e2de841585ea135c2e980bb048e0304658860d03ca220420a8ea10c26316c458875f0dda244a000ca9f024a00042a744d785ea1e840d085590f662f9c24f848d0ade39c4613892720b6171c83344cd9e5225320fdcc1903f63d72261c6b5200507ee03281fb1e4506d60da8e64893f160435387b31596412223fc7bb0522200221cc2d70ee5103e71e8cde87df351c638850287db28e45c0830b17190ee603481c0875f134c2814317812a335c40c823a85f3002c4aa42f5848e001a177c2c10a050a561d78800846b0b6c3df4223844208ea0fccb1916fd07d66ee81670d8906f624e8f9b140d0616457829511c104de80c8ca881bb38841a7406385ea3dea026c3b10865001e0038063009a02ec58d80dd114a06bc0d5813700f213cc02d80350b7e13b43e4876c826f03740fa8185009a018c05a86b5017603740d781ab1962030400385bf09da04dc25e81bd006a21e45a541bd835e0bb40d089e703ba088c0de418581ba06140fac5bf009a02ec0d780c1000e105c7d4418580c60a4c13e81f5009a02d435a8cb1000e06844f380bb01ba22940d781ab018216fc2768137097a0bb40de8bed030a3f420dec1ab089e08ec02e809514c2103a0c2c3ed07ca122a031c0dd0b7e013406081af0176001c031818505f1018e02680b5018206bc15680071566018c5a541838896005209bc137000f037402681bd0b7e07e406081ab017606bc76988a5000e01e4279805b082e00d400582ef0f11001e0de80dd0b7e01340fc80c10176229465881e5000e3b4c20b876d05de00d45f68234800f01340fc8cb101ba02ec0d581bd07de10e418b84bd0306229426e81c51da611b409a83b9000d0c5e1f781f9034206bc02680bb1962030406e85bf037a079418b400784fe04f400343b990f2206c0288dca862f147c4698ed3082e0c5c43c8035077110e61f7804d03f232c40f281a1035e02ec06080dd0b7e06f41498417062e12f417684390307060c67e44399d32138218bc41704fa07d413f8139023a147c235848b17da0d2418b82ed0e7e13821f7c1bd11a601340fc80bb1da602d40d081af1962030406e85bf03ae071c20b831710f20d2c1dc84bd144e0e3c3c843b9852614346cf82af05de1dd43d2878a875f0a2447942f9855a105c5a4400794462b5454a800714e907e602680bb037a07e406e85bf009a030420b8b7483ff1d6c5c841f9809a02ec02684e909ce06f406082ad082e1d645a441bd809a02ec0d080b503f232c417c81bc83f3013405a81af01ba16fc55940dd83f203745ba41e5824a0ebc194843681bb037402680bb0182104a06ec1ff01ba013465881ab001a128c19d81af03ca07e47718fa883ff03740268cb10356003425180c1067602ec20d41f981ba01340d5800d1962079425e84a3017606bc0d080c103ae071c0ff81f905da0e3419d8413062e0d2c1808a3a869701a470c433b8756395a0ffc0dd03ae01340d5800d1962079425e84a3016a06bc0d080bb018207fc2764317963609fc09c82b2844b24646d9893683ff39c43bf82ed071a08920f2c04d01ba32c40d5800d0946068405d80c10b82) (ReplayFast.packedGroup 6 0x103424d41f39a5e0c8427d41d1837e392a08fcb6b10b1042e00781b71b7902ee3bb808785ba0c7c1a3401b8ebe021c10a801b0bca1eca00dc75f010e012c000851f00f2006c03881790912373c0f940718096390200dc2150ebe021c02582030a3e11b403c8335026a03bc0bf8141014a1ad4168837b07120e2c2de81d108fa161408f86ad026618d40a1801b0216075405d401b94f62b74038852900360c3a168c19f01d508563af80870096000428f84a9042a102c24187ca842b1d7c043851f00f212a4025848305a107ce0c08f8303d23722043c0870f5e179403c857d0ebe147c3d88215076616f470e81f303ee3992168c34d06a20c7c174408780f215f43af851f0f6212a410a800104ea1ebc1688fcf09061f2c5ef80871eee1f42168c51f0f5e0ff403c857d0f6212a410a800104ea1f8c3af80790afa147c3d884a9042a1ebc16883fd093a00041bd8389071611dc08f864d0a1a1eea326c7910afe1a9432686ad0b8a14cc329885a8f77127400087bb0a091f8e00087cb17be1f5c7a481bc8faf1fdc1a347d1893a00041a385fb063e17c46ba81f703610856000827509523ea43e883fd000209d427684830f962f7c10a8a2a8fa3000413a84a909da120c3e58bdf14561a8436847cb9eee0d42043c001010d1f1e1a685030a12011c39547bf82420a0a3ddc19503611ec63af80bd0f5f00043d744fb89f6140a28fc0010a3d1d4618f8e94810f127404381b10372077228fc7b10ebe1d4403c857d09521eec2e0851f1efa147418f8f091c39147e254857d0ebe01e43d887510f76067c28f8e4f202d147e0f7851e8f77012c13a898d0b823df418d831f1c820ba46548a548f6702dc5a347518f5e01e43af85850d5a17144e88c1512e60e0c299850d097a0cec70e800f1065147e2f98e1c85a30b4428f8f0b0ade0e846d48e1c816b02d43a841d18406343c0e681d1039e1ea23d8c57d0f6217023a8c77f0a9a1d423d8c75f017a01e43af857d09521ebc3d8851d1e1212f473347b189da02ec08681d31f5102ee025820301de0cd409a80bb021e1ea23d7c5850d4e374c43a47a994620be453f40b5824a02d200acde100291a3e1698b1e8ca720d41468652835314446a8868f03521af20cec06906361e840ce47a59b6621ea3d0c31b06da0d1a3c9cddd07e91e462ac87ca8f17023c6294789897a14140fb8e948eff0c845054751864231b43988125209a329a08fc32118da047c1b78f7a823f0c8408f84348a770a4c29d84ac8ca71d443f188210ca620523bbca211c751dd60798f108ebf00043af4773970e12ec58a475f80f21d7c71a87471f7a393c75d475f80f21d1c5cd8e35132e1cfc15787598526345a39fce350a1a14546858eba8e53123c39446e783de3992369c50d1a151ade1908f3b1a2e1534098452183de342c2908e648d671a2c76b432b83de34cc1958f23002204ba351c2d709610eee16d83ba8cfb15cc28e81bf0355181e24e86068ca3123c6c446319f160f1a126c0111d0100161268004864b128c1924613879236522f9c4a315c117961d28f888bbf02dc47745db8002216a2e3c001192916b62b98ff0826332e4098454180d23ec229cc55d1f29001610d80048a4b3f2c4c144af895e2edc4f2442589221092195cf3b1f5a0caa291c1ef1a323c8c1b788c88a170e8c30345019bce408a26cc0011b6d0c9e22683271a35129e6e186b30a1a3ad223fc00111f5118e2888b7c8767000460a433b83ee3872138c6ad0b8a1a9c31b827085f3176c66742f780f60bc477a42f580021d1a15dc575167909c63408bcb062209c213cc0011c6909c62868d3084cb01146ce42639bd63ac2114c69f0319089e28e8eb883f7016423141af9a8e09e428341ab893a386a0d0c90f12c60c4c49f418d9816338a079c5250a4601aa062c0150b5603ca05fc5711d7e11642f240078aca001a05dca530a522a2a05ac3211daa10d42a685ab18d9001e3288822800302fc00380010356098c2bb81bf1c96028c3e88dbd017603f4747847e80030bd42dd80008163392c2bb825b02ca1eba004c2270941001e00480b10b7e03146588007067606ac1d94007801209c4058856b018a001c0c681ab05ee06840d78cb1017603041328cc319c20e7426c8b5a81630024138818d0162030405d80b503f506862dd8008831b00242dd82f4801302fc0c68001035606bc0d082bb04ce08a400486b505f10aee0c6800104c606bc0d58007017e08a405d80c1001232c42e382f90d6a12f418f85c11ef60de41b684171b9e04fc2454001835608a400082f5031a0aec2de8881016a353451281f70b5a20ca14ac1ef0be500060d5818d045206bc05f82f9031a08a417a85bd0001092e023834e800302ec06082f5017e02d435a80010eda2304498894b1242177c49f41299bd60d3a06dcb6516b2092c7e84007848e031406d80c1196206ac05d81a1016a04a414a800703f616fc80843b38946003214ac5bb0253031405f81af0765036e062818d035606bc06085bf01b604a2132c1c5093e00d20fdc56d0b7e2e5c6de418d835614e206dc0c5048e036c0c68007016a0684132418d835616ec29c40db818a036c0c681ab035e02ec05a81a10d6a0bb41c684130a162ce20c6c0bf035616fc14a40db8182031612380bf1ac206ac0d081af01b60ec433e80070162))))) (q (q (q (ReplayFast.packedGroup 6 0x146433d4017942601bc00b805f0ba9057e0a28309160d051603e86ab162101f658683c5160a01f4074cb0b016300fc76f80b080fb2c3401f8f53078a2fbc6e3405f961a017c568807d161603bc048c48511e501f60748b050122019c58683c500fa0afc53982e918260bf41ed882680fb01f41bd88ce81232c340a2805f15a203bc24380908293028c4ca414581d22c141bd80ef007e1cf401a88cf025b1aac1e28b0c81d301f4058c30b1425017e02f8a1300fb03bc01f803480bf05ac077802f1ede2c34051805f07ce03a407380b100ce0c02039c0010195017e017816b161a3dbc05180ef00bd00fe5868b1100e6017401f8b0508ca2a4c539403f807e2c2c18581d7142501ce01f8043919e075c588403f8112023c5338a1300fa333c01f8b13011e024c568808914ce0254580806d00ba016c2e685cf0ba218b42ec812d161a0514587804300e62c1458884cb0be2351c29582b7161213bc19c835d062901ce5f882bf0bf2134c26783db0365010e509801f002e371c1b083c500e62c4457f899b096e0cd43d18203008505165098b0d002e11dc0a28dc716220e3419a80430406081c25b87a315fd051658683df04262c42096cb0d029605240a38b0f16062a441f18d7c80fb023c0498b0d1ede01640778eed07ce028c02fcdc7078a0004063403f811e05146e38b0d00fa2c3c0a28b05012a2c0410c808f1426007c0448a67002e024c56883df00be3024584835f0672175c560803f199d01f65868145012a2c0410c808f142602245338017006e024c568806d06ca052c6e385ef00bf023c049805d00b203bc6628f6e807f173c2ec85cd028a2c1404a8b010432023c509801f0112299c00b803701262b4403681fb00fa17845818147152202a40968339161210b402f815f026a00fc13d8afe825b010c0208207026a04b457f41fb80ba016402d836306be2c1c58482c71bca2e84216834903f640146a38c1307d6128426381b3984e31120a2cb0d140e2c1c1b18095160208640478a130112299c00b8037012601b402c81b3028a17bc0778eed1edd05160498ad1029605140a38b0f15822a4407e8ef08367024c56881b30296051c58783e3152106ce5038b0706c602545808219011e284c0448a67002e00dc049806d00b217bc0778f6f14020f741f480e1181606ca503c095160208640478a130112299c00b803701262b4403685f9161a32f41f38b0f1ede0d940a585ee940318347b748018922012c6a2837b100127f61ce8b7c8e5f07bc39749f3816a00324f5c4991acd1ed63da876693cb00045ce49d78abe10fc50647bb87421eec79349ad8aba144474b49a386823ccc65a8ee11bd11bd65bd86f51545267e694801b0f4d08be1ce822f17a223224cdc4b705d91a5e2208696932b0f1406349938a320c523cfc41d08c113ee27d84308d9f1b3c3cf4991862214346988858931b101c4934985904a0b845218f748e9f125427285690e9d228603c8e89114125e61358e3892ef0f3455d430f84e60c3a001cb3116922c9453d8add00062b1a4bac3f707f20ea480247b58f6a05bc4a2496f8f7205bc4a440e987ce03a20fec00d03f91f1e5148a2f08422802270ca1919be13823d1c195000206c23bfc28f0f451cc6190877f0e6241342a6847d0f8d195e2488be10cae18ec2554541998215046cb48ad850e22b249dcf5720a5249e2b585968427132c6cd407380e6084a481cc05072a2aa429748f5969e09fa479cc0519511f560fd8bfa87830c0402e803484bb0d941b18b62841f097405888f5041e09743ea88f301960f0447bcbdf018e30445f243c1878223dc479c56d11e63fac061420f84ba02c412e84190ada104c10788f3816e36f2107c20f083215b412e889f04bd083e12e84190faa0f047bb88f30b1e077411c820f01ba3f42479c56d021606c21e0cf591cd509760df88f511e616ec0e281bf11ea071c24d8903037e23d40db81c709360f040e2825c8783104c47a856d016e3ddc1318e9484bb06fc47a81c70936104c2b681bb1e9a0f0449388971be63bb45a38c3504ba0ac45938294924f3d3417f86d092070e347bb871c91ef3d942ee48f588323ea2479c1b7036123c62518e1c91df0db429747d18a961f42473c37919390d865838361161d234e6918c8b042122ce1c18c36914b292c58e8af5167617f455a487b887e2faa431c5791cf11ff63fe8e01109120e621e8c36906f3a540eb8498906b0ff47a3430386063bcc3fa83469057139c73148218bca4094780481b892e31b240ccf590fea12e240ac4711abe2fa2407c515184520262b684e50a6e12540df8df51aca0afc6b347998a2a2772367c6cf0f31201652a8c5705a60c44431480189f23d0460340dd81ba0e32291cd170a5234cc15187fb0a4608e47db47fd850e21723fdc1210d691fde0008791018d1fae071815d1e9634ea055c0ab1866039a3f1cd651d2904ee09d82108fab15b43e8c54d1fd1105605b86b508291eee0708f9e8f630e7c66d4525874614923d7c5e51c391e4605181d08e571cac3ea828910911cae14687ea8c0318040c846039812180c1a7471589462a3a300c65f0c0119de4c082db1341194e1c184411ded19361ca8cd28c6b25d433b89ce8a530a9c68b451f9a5e31b479b8ed50bfe058c395440b9c2a27aa187c40d1d1d0b461d18714842b) (q (ReplayFast.packedGroup 6 0x39ec745885b03ee0484129837b017607b4347887484a714cc448847083db1d441a341e18002080c71a41af8002108a0c8c4930d3206420d3c89b10fe21c414b8864834306b40a94183857e0b9a0a9c04901aa0466000819a81ab04bc1d080bd017e012408c83c701aa09d40a981ad1f52267c2ba8fcc82a70ab413a8b4881ab0e8408c83c7016e035405f804901720afc13f9041107904f602580dd14a904661fe8119025f209405e8049074215ac1ff8f75057e04ba06ac0bd00920e846ee80b701aa0ffc2b5882507ee0afc62240d5816e3f5406a8fdb023302fc2e040e1812a037206ac0e101aa012405f8119034e40ba08cc39d09da01e455740e1817a012413a40d5817e170405b86b5018204e405e80491bba02fc1fe8fdb08a603540f68e9501c2060c3ef811881ab02f40248ddd07fa04e422980b70d6a04f41d082110a1220cc1108fd902c209f422a8152817f035405f88810ae20e84097c0b71889035617a80bf03de3ef42dd85bd0ae20e8409780d50be6302c13e81af1c3a16bc129900a825f02fc699812f017e0e843fd8e22825f02fc0f78fbd0b7616f402483a10342100413a81e1071a098c71188811e4606b477c81af025e3b847e842639a6602fa129cd791a65078620081f50a4d06862b883a11816068436c8c9f1d7d068614a80bf8b76012403c857100920e844f280bd034202fc60581e0834327940d085bd0ae20e841c680b7188a0b7413141a193ca02f42de857100920e8412986350ae20dc413a81a116d1094e05e80490742012c1a68a55078a0fc2123cbdd0cc2167c4e489ee83372e743af8fee831b2efc54583371785035e00984a503da035a05ccf071d29013e27680da809302e40d6804f0af20e8411482470af201240ea87b303a6338400e82470af21ecc6f58eb11fb60e32024c049035a02e40cd84ec809306b41d085790092013c05c82291bb6063416580da848f02e402481ad009e376c0008f6881a3073410840b9874235cc2bc8c45035a376c246819b017202dc5ce80d11fdd012606f86cb0af20e841e283f71e4e0afc6d683a11bb6107c7cb8048833715e41d0824701be09b412f819b1bd9091e2bc88250d3e376c000820d016e065c74a420d8092030a0a9c44b17c503863a88e951ffe3d3416e8eb081af14147ce850881ab3db42e0404f8af2013c1d08fc2809f376c0708339016e01247ed85791bb6128c06b80d5009e16bc0a9404f9bb6128c5248b35009e06ba06ac001016e0352027c5791bb6128c06b81e914922cd417e8067009e03842bc82b11cd9013e6ed84a30f762cd452482fd00ba3b7c05b804919be0ffc07084fd092e15e42dc8ef90e3a0734027415382d2128c25282b11a46234c6a78c8b00d2378c80f8e951ed602dc80e40d7874234cc0528c4481ab15e420080c301c239b2027c00104a610040618c73014a02642008f4d078a080c1fe818707fe15e412483c91a66035402786c5166a3a145fa8cdf035e08341ae847302a627fc06b85eb0bb2091c4b780f10e59091e5328a1115e21a1a027c1690b5e39546a788d300d2013c123846681ab1aec0b48f0e8093121c02483c500e5012607085791d86093402481cd094101262bc8011001e135c06a8487009212040c340d581c215e4736404981c215e4761824d000200441d6800f09ae0dd405284a70c0a12840ea818b0b8e33947708049041a03542988ff4894f121c0658011075a03842bc8ec3049a181c00784d70b6e130460784a6898300441268e9305cd129e2bc8011001e135c0b480e11d860dd417181b10f22126c10881d30b5e35dc04b847d0b8112861d684d110c5121e00780111ea232840078485896a099a239c249114a18d42398abd1646295c2fe8b4088e71614357866b08e637e442944779e2e0032216c5751f69108e146885287d3197430989b487bf016c64843db80b2017465580e4877312742658bf50a050ed612787f514310e2e28789f885ff0bfc1808013077106ae2bb81aa82bf075466840078de2057c211800686cb36e442c4363905227121b0c1210d6a09f40b0850486bf126c13584eb041d09d6000827486bb000436b435b82b61faa19cc49d0e2903a62aa80e8862b13ac0d1826b0ada125c0d68cd1101217b42a082c10fc50bce2e2863f0cea185416b848d094d0ade24785150d7a1afc36086710cda17145db86b9060a14ca142c5bb13f909be1358808848f0e8c6e8862b027a3b52109cbb70ce21a443378bdd0a2a28747bc8be91d8a14d2103c515106107ee5778ae9060e28420d9c5110d2d05ae0798fc882bf0ed4411414980020a3c3aa41478a2a194432f8532828b0e8c69b412d848e0322074c55b0ac226d206ad001050902c607e8148813f179474a409d8a22200203ec3ff124d01be32783ce80bf2f6c35386431481010e1c58c52807f155413784c0805b09ec6e24025883a0cca00bcb0d002e2c1401280e8802f005c7c68043025a2c42012cf8d002f00fc5868edf161a005c582803f0162371c5f78b0a802f2c3403e80170822163c5884017828a2c1c01f8b0d1dbe284c00b8309071a2c2a00bcb0d07920514583807d1426057c5858b110b1e324c548801717fe2b4200bca1300be0d14533834116120d6c15c806f005a0cd400b82f3199e051c2e680250bd218b434680d5062a027404f85630926) (ReplayFast.packedGroup 6 0xdec2998db908e5081e01f891b02da247c27485bb04d6126c0df85bf1246245c1c18b7112f2392c149853912260cec1f38c6709b900fe17a803f090d05ce0b9829a807f00fc7278920807f128c48f8515091e1c1400082b71d8221345f4829302aa117c2df89210b0a00fc103828d0d5a086c2e283f1102d117e0008917087e23ec6fd83cf122905b617989210b7e247c17989211162117c48d8563122e0e0c0b68475122611fc21d880f094511d648f8917070611d448c82f31242117c48d8147094511fe23f891f122e0e0c179892108be246c6c789150942128e2dd8922894310fc77b42f385ea0bcc243c1ad12310bce179891e88bf247c23a891908be2484179c8b10ab2006c47f85810d5a0bcc03c445f8b76000448f85bf122e0e0c23a89191162248c2af845f123a247c426828d0fe20a1c47188fb1a161cbc286881f1229117e458855f123e0e0c248845f0a22275c603843b088224541888cf7122511d600085ca88e714340d5cd0b123901be0d58e3513e61cc4037445592ae28f44a841ab9c6a1614353864308aa0f3c1498fcb037e0a3442d885f147a0abc42c850d0355119e2bb84e7037e20ac6708df488ab1fbc3f887dd0fe5114e2088718889717ec24185dc887306b460a4429835a36da138c2d504e1108e1e78c148803110c64489ad13222f320b9c62906e100b60168172804300b401043f1805a182a1e8c02d0e850eb60168c6a80ab00b402a4387805a178a1b8c02d0bcd0db60168c78867b223c474433b9a560f9c67984dc86730e541ce88ef06da3ccc7d743378706219a199cdc112d10c8e1a58f3c863b1f3c4e14319887e110c46642f5800221d2168c5bf12690b2e2dd8940857f11dc71d4063892e351c52780631b350ac61ee84288207040c6ee42918aea37d2109ca1b148a12ec52c415d8b62140a070c56700021cac54f86ce815b15b441f403d805a084a01dc8a9100a199468e403986361e84281402d866e1bfc070871f005a00f401d815d0d4e1a943418bdd00721c9427b871b0672345c14982af143a02b201cc15d0d4e1a0c32a82910e3e00b401c803d00020b2c2948e7b1f961c6c45081eb0e1a344438b8d030e261c1c5e9889285230cdc37f8243052206b43894291805a1bdc2ac8079007200f43af85810d4e1954165872f0e1a340c2158707073e0354385415d8b0a00b2083c43d179e0e7c2b082f107a100b619b828f005a1b82070c6e1051e0cda056c6d30e2d00b639085bf005900de11e85c2805b00b43748001051a1bba016c33902ba0a4415880ad0b7600b401c803700760164033811d14b607bc19982c1027902b6148815d056216ec0168039006e00ec0568a5b19ce07bc7c8883d007200dc7358a5d1b46041c60240ad852200dc01d80ad04f629ac2c98a6e815b3c5c090829102ba0ac42dd802d015a016c6f3813c815b0484148815d056203ac2dd802d06820d9c637878b01c2343c3198da3015a37ac73585690b0e162c227402d835a00f401b803b1d620d345368a5f05a631f40f581e7005a269c5418a8917e62a142cd87490e8a384468842b185620a4401e803714ee164454342b182ba0a4416885bb05ea0cc45c1815d0e221c0c15882be85eb07bc7d687fb18bd0b461978d0f03de317c08e8f8282bb0a4419c81250e5e05742dd82d082bb049452f8039007600dc52d81eb03ce0574000812514be050401c803b006e296c0f581e71ad20c646ff87e105e90c660bb83231819057609281410b7606b418c831d02ee353416882f502ba326c03582e918a50bd66f080c685a304bc0a086c502ba0b42165c7090ddd0a462dd804b05221c7c388803d006e0b2c31c82f485231c4438f804b05220ce63808287066f000437742918e5e1c0c38d82910e490bd6686870285971c3430f8039007a349439242bf807200f401b874b0e721cd46868d1519190ac638f803d006e343414886390c3e1b8a148c03d006e00ec6968d0c82c312a42be875f00f2006c13182910562054c14a8e8305a63b8465a838702c20b2c1be85850d4e18dc19e8311057e030480b42cb895215f403c82b104c61d7c00d8153052a3a0c1698387128a0a44254857d00f20ac4131801b02a60a5475485810d4e19c430a848d1e7e153a158c29100f200042c286ad05e625ca148c0bb00360a443f741619bce07bc68b8d3302c2141a148c75f0afa098c00d84a902a601e414a8e83052232d47708de70d6a140c28689011fce1ca415842bf80f215f47be85c08563244428e8908852b0e9c1d183a501ae3a52148c01b1209098e00d807904c623fc45885590b061ab4179891e84c7006c21c8b1e843323940f0c287035f0004427416d800237ea05dc1af0176080c81e816d018206bc05d82031cb506be0d78289051a000442141af83c205b4101800d035e000410c84a31bb6006c5248203051a311c353884b1cee19c47d24219835e080c00680bb02da02dc19d87770d6a3e7c7898e64835f000405d816d02e20a3443e847b052609fc0b6828d10a602ec0b88117109e00a442841718746260a0b6c0bb0406000472d86d510e902ee14681e1035e1614357866b0d5a171400085990522080c6db86ef0dd613bc05d884b10b62f2c0b987271f4211d410c8ed902da05c42f38e4f0d6502ee0008203182a1614357866b0d5a171400d8573054e))) (q (q (ReplayFast.packedGroup 6 0x36e0c8893d053624e42df89350706036c24d85bb09d6250449b8f79064a0cee1698825040d036e0c8826b127a16fc49a8383053624e4000840707fe1d841038325126e13ac5b880db17da024405887c8864b064416582c785b23de206dc00116e237fc66f80da8537064414d826f126d0a6e49e819105a20644254800108da0e0c19289250536081c18782c6864b11b42548001032209ac74882c70fed0bd61cc847285e707bc29d8d1685bf07bc13e8e65069608c427842c98a223b2a163c4e904d601f41074191927e0aec0c8853f126d0aee00081ad10d90a6e43782ca852f0004354428b84921d7c0008fee84c70274005424b82d22e6469a42458f0a2662108c2110a2e143c4f0422193a62ae44ea42118f3227620f4c1e90442084201dc43f007508fe094863284670cdc429415d8a220572113c0b71acd057634286bf07a5041e1198e82801305740008997020e00240ae800113ee1d1c4508eba820f15f40ae810702ba00040f6c1ad1c69002607081ed092a08fc28e82271a62354c1638c09001207dc15d400983da08fc12284e7001109160d681ec847f08fc0f64239800210a20f6c15d00023fbc0ae80011f2623ea083c0010336041c71a41a7808e19a40a040f381e613fc125415d82ba069c03c82630b7a091411c80e1000230740d882970516004419282df195207b214bc4970282011c61382f507263a5416f81ec82bb03840d3807902ba125c2a785bd05160e342be83ab05920b0c2088b38851703840d3807902ba125c138cc271acd098e122811d0242069c03c80e10d6a098c3c480f3008e09c2131c1a700f2091409080e102ba359c34f82b7034e01e42de857d01c22204670845282bb069c131824504720572138c12106c207dc129c1291d2908e603c816b84a6343c11c816a84a701140b5cd33024204740b54245876606b40d38263040b00047f641a7840a069c294800110ea069c10282a70a523f2c2de85850d5e19ac35685c501c200046fe8935048a222a102c001087200046fd80010b0a1a9c3388fed040a12b211ac0010469069e0d3823f835a08fa0d3c0010b7a069c7e582a70b0a1abc33586ad0b8a1a9c1298271123e190c33882bd1bb226ea138c0e11ba6091448b4253800216f40d38fcb054e1614357866b0d5a171435380e10516254c122c38304a508fe2de84d8834f069c7f642358c36212a0d3c5850d4e19c41b28db9190d0646000885082bb000443941078a521d1a070c5bd01c215cc179857301c2098c2b785710002041c0ae8191034e22620aec0010aa203840ae8583020e15cc0c8885300f209c4425419181c21544122415d8ae205741cc892e82bb03842b985711b0a20b2083c57301c201e411f80010ae215440834119856e07542ee41078afe1a9c321829a81c3041c08c856701c206b44aa411982ba064408c85670ade25742b883b7073224c20aec235020e057411f85670ade25742b8891708fe261a11ac56712cd064608381190ace15cc3bf8a9f115905762b3856f12ba15cc2b8815d11962344462829711b905760c88119047a041c2b3856f12ba117c24380e108ea2a7c19d815d051e1a5411a87c488eb0e64143847511f9121e2b389208677152419d447f8c02266222fc107035a03820c8c119020e159c2b8828f0f822a7c423415d891e124c4ed4107820e159c2b881190ade25742b9855102ba26940c889ab11ae2734178823d0f8506464d2845f11a226bc11e819088bf0e0c3008999107226f20aec9ed139e23744d889bf092608f462541078ace15bc4ae857108be11fc2088a03136226fc4e782f10a9210f4083831102ba2ec223fc45f0ace15c408c856f12ba15cc4e788dd1362277c4df823d090d117e2b38571023215bc4ae857308be245c4c388cb131608f423f898f090f123c625447f922e261c4c5843d082219e4501838317621f545d5445f88be15c42b38930876f123c3078641076d117e22f85670ade25746c5847f035a270223fc5670ade25746c5847f035a26e223fc5670ade257421e88b288eb123c239c5470c92356a08cc567000221dc42d84730232391211fc5490a9631b42d88d2e8233159c2b7895d0ae20004441889d175e0b4c6c088690ae6210411f847506f6295408c44758002159c2b888830a9211d43238d5a88eb1714617853318ca2162239c1ad08bf159c0008e44847f212411f83990be90cee68b85b31a310cae5df8bc708422b3a148c495052232dc25c42f580ce1dd215bc1d719a10a6e6ad82450f490a2e4db88a9122d04a634f8128835729e449581a58ee62e520b9c15b0cc505b624a85691f65044e716850081eb2fe480c8a17031223d4152827e81b309b406c403f85ea06b448f829b11fe05b410389210b0a1ab42e286a70d060bd401f891b123205cc089891717961434000884d050e238c0d58d0b1246247473d8fcb03be03d46824173853605b410389210b0a1a9c33882f5007e246c2bb87ab051636e425688e311f6247424681a51f660caa089c001109a247c0b682071242161435685c504921c141438dfb0b7a248c0d588310a660abc089821701020d5c0aa817283570bd401f891b123e143428881aa8537000417a8487109a081c49085850d4e19c414388e311f60a6c16984b08537247c10389210b0a1ab42e286a70ce20bd401f891b14aa) (ReplayFast.packedGroup 6 0x31406d85bd0309031639880c4831f05840008e35182a12fc0c7852501b5063e00089d102c230540c28e8d0051061672d8c471c6a12a43538671030a0b4c5db8e77078602dc20f804c830b061471a8c1502c227440068585162e10fc19f8293031e12fc13f83970af204847e14185982a3f6c19f84be82eb363c06d416d933225b41228424828b012c0948e1c82630f0c174412f96ae2d442108ac2825704ac0b6892d025e05d40988929092224bc0a282c9120105d62dd893282db05b40a281e111ca1cbc0b5852305bd05160a2816d8fe60a340d74145828a06b44944145828a24cc000884f050e0a3414788e50fe61eb44978163013a24b20b1c04b1a1e148c11b86e6828b16ec097c931026204bc49441318002213c14681ad0fe504be2be81af126204bc05d81610fe604c4496812b0a460862098cb6f126104be498812f16de24b2097c931051a16143f986a70d4a19c45ee85bd12660bcc7fb412b8f5a0004147884e824f0ab40d5807b099a3bd421e86f8822726243f440e5801a012c2e085731f9608fa03ac54d04cd018e1dc8bf500c634c202fc04d035a013403c857d04ea010c004811300ea106c5ba8497096e2bac2ee889711e60da402f839310f2071c15980e5166e0f6a03ac0430012000401f8075182a38d40638c83014e24ec06d41238072350c7bd4113808600045ef8c691c8238d2021c001009a010c0f640f38c060da47554043817a010a06bc2870679021e05b8ee48087013403c8497008615f413a8087071a035c66881d70bf62bac1f2805e81af068c8174087809a021c1708e1d03460132043c04d1fb601e4668805f0afa09d40eb844a8087013466380790086139c03ec2e31a3e00e41138087063e12f42f9889701e63dea021c2e3198e20d405e804302be00d4225805f917a280a029c7f30fb20cfc22181750fcd013602681610ebe014c2de805f003603140008c81009a1d7c029816100be006c03e80c58dba11e473a407d8afa01343af805302c2017c05e8c470d4e006c13a85bd055a01f423d8b4908760ff40fa8d1b152a30245a283cd1fee213a03ec6710d46061202fc04d007e0b640b080530b7a01d43af857d00360bb4690891100fa031402f8900818b16f420281f1055a06145bf407d8b7a09d45aa841703e20ab40c28b4280eb154c2ac88c280a7013406d8053001200fc15e86490d5e311c5eb88c280a701340b0875f0afa030405e82750036014c0628ed300ea3ddc1e1818300f903161fe8ab11ff641142ba8fa880fb15f413a8fa91f0212fc14c86ed07ad01d63af80bd003615f413a80c102c23f6c769873705ae2a5c25f8299019a0f5a029c04d0ebe02f400d857d04ea058403c85bd052a02dc35a80bd01aa035c060854f0af6014c1e3848300ea3f4460483ae80eb0ee40eb85fa80a73ddc6f38b75098a140a026c04d000222e414580531252035443940539172014c145804d00ea02f43b24075879215f407782751ecd014e0008873009a22e4145857d00f2035405e89290b7a3b4c13a876512ae03342e48aa111d61484276404d800215f400480791232066c4398fed0e5e013406d88a90d4d013662388d88043064c796400381b6000c0d1804d028a0084029849719a2379c27d4053818a065460585a51d7100860268145092e33441f784ef001e004460f8ff300a610cc6f081130a9e02a403e85990b7a169467a85730b520e342828f2d1b32005c75e86d112561b1c37a807504ba087428d879d0d160f540108b2c80fb01340a28053086602a424b843119a2153c0078c1f193e044c008807d0246049c6b1822504b1049e03e85c08247125c79681ad0bd9014e029807d0b8211e45ba4053835a33440268c1f0022003c7f985af1e2a3052026c4970642206c79b8195076234bc1bc85ab1ef5000e06d81ad092e04c40b18e5f0a16068c6b3812b037a2cdc6048f05092e04c40b18e5f0a16068c6b3812b037a30240018127009a204c15a404d8262058c0a28e5f1ace000c0918053092e142c0d1812b037a327c604807d0b82120c7a886d1039e40d46cb8b4b16663caa001c4970262058c72f850b0346359c09581bd181201f4613804d02da08942e0804d08f23d44240824f006a332c781805b1b2e000a095ce2d02561514097413189320c840de81a31e2a0ec40984163892e33440a28d4105ca32dc7be8d31086210dc0b1854f06de15d42d3816d049e00040198dfe82db11f41c8412f9fba3c5203ec5bb092e068c1d8812f00fa05b40f98d4109f504be0c885bb02da16fc24b81a30762147c1c681ad19a213ec1f783291bce3504103812f062a2bec3ad82ad00b600d43c741918b7e0642103cf151c5a39ac191419181de125c0d183b1035a16ec668816d03e613ec1f7838d1bce3504368807d006a016c2ff8e2d15f505b60d1816c828f0a441c68cb7022904be1948f5081b70aec06d8191127a0e0c16840db927a24dc0978925032216ec4a0829701b602f4103886f05a1036e0a38939032216ec06d88b5124a1d84066894103223b4c27485bf126a11845dd8abc825f24dc0c8812f040e0a6c0c882d9028e24e42748b590b262e9a14dc937032204bc0a389391d2200047b2412f83220a5c060812f10d9051e0c885bb1282051c1928f790676249206dc0db124a064449e829b127216fc49a86530595)) (q (ReplayFast.packedGroup 6 0x170411f824109020504022806b03ce0a0a164c235046e01aa161c03f01aa04aa15ec31302aa066c66c865902be18fc34042bb8736066a15bc12505630ac402780db059a02e215ac50f02a90ac6092825482a704747918dd719cd048e15880da806f048c0a98063006e046a159c22701750abe043851100c50a6e52b8a4714090a5e57b8aef0612284214ac87906960e4a148c30916e10a2e1cf82d70cad0a261cd865684f710742354267883a0cba12cc41d066104ce20e813281b710cc06d4255886a036a127c43701b5091e19080da848b10bc06d4241889a036a11fc45101b508de22b80da846b116c06d4125824a036a113c3a901b506d60cc81b482630b0c09840d98ada03620dac1b70369089639f874682eb10ec21f8174844306141ce84ed177108664bb8bb282e300040b8421795b21654576421199c20bf2104c45901b5081e0c7812e83ab00040ea416180020582102c1051db907d61768b54820f01f416b880d01b60e8c092810682db1b7406d4009801205b20f9c00912a907c6004876c83db00241f441e98012091a0f2c00912b90786004840a83ab00243fe41bd801219da0d7c0090e55066e004892083230024367418f801213220c2c00913c5060600485b482e30024722416180122e720afc00912950556004896682a700244624123801221a208dc00912e10466004890e810f00244be40818012217203ec00912c501e600488c080df00244b5406380122602029c009136900a600488de803700244d0401580122672005c27b1c1100260048001001607b47f7400980120004005857d002a006c43980d5033e2f4c05f80291d05013e6f080da809b084411040438746036a014c009002a012c3d983a51b99006e00a8009000206b441d801b00fa36da00dc009002a0b8c66381d703aa208441a84830fad00560048043002a006c2b98029092e068c803402980360054000800b02aa046c7f6401b8012000400d80290057035460a4029802a002402180011c1600a40d684670346021c501815f056e112a014c1710037005400480430a46006c1d383a51ace055200dc0150012010c29180010016006c6ed849710e5006e00a80090086148c000800b0afa006c74188730012010c00a85230002068c043401b802a006c00480430a4600040aa81a3010e33440ea81d700c6112a00dc00900860e8c03783cf0d62049470f8f57064e0a8c0358c09149a02dc6f48414802b00a4004801500860004005857d1fda0f3c358801b017a09547148e730aee013a014c015001200040d6889518290056004801503462f4c014854f002a06b400480430b0a1a945ee86a70d0600042b985771cee305472d8da10e7500a668f8008802b036c00580090086161400088731fda0354494833f002a045c7458956802b00242c286a7001600047f6887301aa24a419f839f0caa00a421589430b7a25ec18989dc801300540d6802b0002002c7f78553009a320c06d80150012002c0b8872f024a09fc149845512a501360058918805700240058956802b05540008c151c6a0054146804d092e020401f8009188e1a945ee802b0eee0a4c157847b1dfe143421d8d671d26349c59b805301b500ae24b81e501b601e401587ef05a60c7c091404d8102154c00a8001188e1ab435285c517ba0a344b98e370dca0132040c0090fca005600a800100163fbc0d6801504f101e616a802a802b002400a81610002017e0d68e5a802b00040b081ad10ea05840d680090302005406d8185031e01e424b802b05a6350c0d18cd100723dec6a38119038e07543a8840510c6017a03cc00110b621646238511041229a435682af042e111c22285c51d461f34375808100f20a240a9418f8002036c62386a71096190c4304185802a036c0b0800110b6000462386a70d4a213c32a8bdd080100560b0800110b6005421d8d7f14d221640c2850d000205840d6849718da34c47638e76830b058463180158002216c00a8859188e1a945ee8553035a00046a88293084506060b0800110b6214c6ab80db030210ec00a8e9f10b100560d180148303000442d88530aa618820b8c00b04090586000800b10a90556000800b10e5054e1b8824919f5046e00485290085043e6dd80da809b202c6a8820902363a8a005c5850d4e19c435181550b0a1a9c3388db90015006e16790028017006c485801b021e12a42be800b02a62404254855702c2013400581ef1c4e34cc291810f147e364c16983c70002384a0b0c00b0afa058429485c082ab006c11a411b842e05541f8410f8b0a1a9c6e9803e818b0d3c1a883671c4a120c4f840bf85ba387200dc5850d4e150c2c286a70ce200041b28001017e006c3a385850d4e19c400581ef1cde389c14186b70a522f6430388c9091a12b205fc00b0096006c0cf85850d4e19c419a8203095215f40628009017e16f433e87af083213b4087810d01de1ea2062c00b0afa170402584ad0962123416981e914aa0d3c01c818106921d4408d8140817710c406d40b58d8a036a037cfcb02e202dc2bc84c280170004254804d0b0a1a9c3218c15016a38d400588751c9e39dc03782bd01b501be0f8806e816b002c0048e5b1c6a21d460a80bb13a236dc2c28b9f0482036c05a87ee8017000471a84a9009a002c6db818f1bb61294478400b8952000471a8c150016) (ReplayFast.packedGroup 6 0x2540348080813f09b4518808716ca0c1c5ac821504de32842138e30810f09b44c682150b7e01f45b8830b16b21fd413786a0810308ec10182f880fb03cc1c64079852228c203ac22703150026004816080d7049406d406396860c1c5a2404594460114185830900ce2d0c2328b44808b183478e402b959a2f142108bbc802301140b08011018200aa008c0450021014e0078c1d032a3c8c77540458b760e841ff856b00c60004029804507ea028c03580c2808b0e842b58053008a01ae06a85c6808b011403180011c1e01ac0b48d3480d709fc3a340638b7e018c05983ff00d6067c04f406b871a0e84029856b07fe09cc412818307ee03ec66a4063817a09e2029c053110e15ac1ff804507422612029c8870ad60ffc02284e5092a10b40bd84b8809313ac24d40458002011441283ff0af201241d0805304d63a3c2dd8667049a0834031806b1fae0e745928b7700ea21641c587d280eb0a3414381130fd901ae05b857900920e847cf86b51a0e23e2031ce6b0d6a0032029c5bf008b01240d7804900220642014c3eb07b228ea00ac00f0026129400a401b822e1b6c09240159d2a07dc419850906e62e22008c00902e1002e2a68fc5049d00260d681f30012002c00a85731d16049473d81df003616f4008850d1b0610ec01480d503d604842e982a709de01146f58ce10d3e3b2482d85df017a02ac72e81c30b59011600a8009054e39ec0f58e3a8037002400a8e7b03d615cc00584ef035a012c2de80e5028a04a417440158012005400d804b0b5201140908062808b006c6738009002a0aac154804500a602dc0358c1d00ad014e022801b0096339c00480150b5e0aac154800b09de00040358177012637fc15880250699011600d8ce70096005400485a90b7a301405781290171006e00480150b5e00242de800b035a006c15b81f302320c4c0aa815f007e0e6c16d86810c7a19141dd401b835a07cc0058001010203540b6804502be10f4095401584fa002400a801b0ae200de02581eb025238ea00dc0090b7a012c0f58e3b1f2204a407080bf1d0500560058009000202040d681f3002a006c01b805300df049413f405380a616e42b782b503c9014e0f9843b008b124403c8119025608f418985650f6100de06a85bd1a0210ec1048029823200fc16d82bc803709f40ef81ad03e6002c24880090002020427a86890cb600a4680843b00360822014c1ad03e6002c248827d03be13d434284ef001200040408079023204ac33985bd0732057c083803e803701e408c8f191b6a0b0a00ac1ad03e6002c248827d03be143427a86830d2200242de815f02aa2f2c08c4011801216f40d681f30016124427a86890cb6045c092815f0232323445382c2801700240b5807c8013002408e81210022002c03e85230d3a3f22005c0090022002c1498125023a045c0d681f3002a198c6e48155003606840f68119062600a41458052805314446a88c610fb5006e2488036802b00240088121024a0a8c01481a10af201bc02280150736006a037c04b00c704a45a34045805206840d681f3092200240928117006f09042888119062622340cd4029825600441498009024a045c61f806e8023002409280370342004401b827d0b8206840048125023a045c0d681f303be07bc03e8491008a00a4344867f0cb61b045f0811b00c626b4043404583d6079c0258349017e0d4201bc009024a345c13e807d03ce0aec00dc1ad03e612440048125023a045c2e0819b047e0284446811906220d2462b4009801209fa008c39f025500262e08011001212046734009802206b4699816905260114004854b0a9a0a0c41e81df03d601d45e9827b01d206fc4734009802206b40f98d3300fa124421d8293008a00dc3df80b703be00a4342867f0c8a1b04004853d0736168400d400980120eec08c4037835a0044699816908760a4c02281f3006e20f403e8491083e0a0c0f2818503be00a42d18685037a18ec5db4037802234cc03e816908760a4c02281ad03e6068413d834b06ea0a0c20f822103be06142d181e080230a4c02285c1035a07cc053801102a6068405e81f101d602dc000817f00fa05e416b8063010e00dc760841f03c905fe0f78fc9046233320bcc0a702a606b405b801109de07cc141883d03be107c0c2873281d7339c2448c1d016e03aa0a9c5c1035a054c0258ce7000212240bf8dff05d20d420a9c1ad031e06b402281f3050634cc0ef807d09223844014c4f51b620aba008c293008a17040d6806500b2019c0bc82a502ca339c0088b89017202bc05b827505d6081a008cce7008a06b4009801100520684818852f031e0bb42768fc904ce2b22014c5c119ce01140d681f30052030405e838f006a07c413a848b006e3dcc16b8e04805334cc0d681f300fa1244022818103da0a0c0ef80010102054c27a8a350d0a014c339802882a708fc03e40a7852601140d6854b0a9a0a0c69981df03d607a402c80671d3a054c0538bd304b237dc05c905f01d2338427183e10392081a0f4cd330506077c2a6854b052606b441e82c905960eac67083a501d207a42868e3283d307cc03e818f03be1cca074c07d03e607940c280e903d228d433781bd095d0b2e05380b884b30b3412c42c99f220a0a144c2270592036a120c063003606f4144423f82aa14440374045856e)))) (q (q (q (ReplayFast.packedGroup 6 0x21e40b681d7038a06ac77a807b04321be2004c1a30072074c02e80130072023c00a8cb501060d3401280c300220bec0048119001e1ad402e805901ee016c0f381910a5e23240de8789033203b40934009802a0f0c08c800f00ba004c01c808f196a020c1a680250d6a016c00481f700a613144644009807200240008059001e04cc0418141008f00cc777401580ba00e404780c30022004c17d808300022b4c1e381db023205ac1a8823301ae02340418c8f015a005410b80c1113e06645af4039808e00e40fb800f0d6a042c02d8119119100e601c80471e2e000471a8f17042d00e601c811910f100e601c8011008e003c0de8145036e36f405e80aa80a7003c35a81f70a0900e6023805d0026042c17e800f012a3c8451d80c9023221e40de80c3071a00e40298c0b183a091408740c99a7a011a04ac11f0216004c27080951146004411f83b4812b02540078230812b042c00984e10232011c02e80591e4232d400883b501860254044834108d202bc64781ed015b016402d800f107a399477581f703f9011e02380c90012016406a80ad032d035602381190192353c0048059001e039c08c80d5037a064c13040c98026011c08584e10022025e0d18f20808f011c0de8145036e046424f404780ba004c08582fd023e011c173823f1475011e02c8009023e032400881970002030c7778119008e002408f80c9001e000402e801302160bf40ca8153012e076466a4153823e268c0a94195808e06541a6419783022b920cac059002237cc057813304ca30520a9c11f00ba065a064c05d0026042c17e800f1e4228ec06480c300720e32064c001001e0322085c0d9021504b60a9879a8217003c21381af0a9e0654008810b03ce003c096419580ba004c0ca410b80ba004c085819585f608ea085c013001206bc00784270216030c02c8011044e04cc0008195012a0224647800d018e07dc0568360832b01640078133018606540fb801506c2314c0568d7a832b067c006410b80ba0504044804720ba28ec17d83eb1eb600ae015822681271bf45e04085887a110c4a640098232024c045801300ba069c00882fb147608ec1da811f05ce02141ca80c303aa071c1a6817d032a0024085419580ba21e40ca8013001e20cc13e8025008633bc06d41a7810a024c045805d00b6004c00781a31e4228ec17e8c1305f603640dc84db023214b41a88b47032a171c4228cc8807308240d180391e42065e1c9808913e2036408c81c7021e323c0d383950026065c0ca85c70a0a00941224209834600e4790801301860e4c04784e1035e07ac104829e807300e411fc0c3071900e61b383891e4200e475884d8847706bc06c82688463047c4f540398d6a00e2114ca3b078e00a61ba80291ec5088661882d90f4d020601f82d905aa241a004c081001101e603c80088093012400442178c120022056c0ad001108561428008841b0d7c004420998760022103c74f0011080e493800883ff0c3c00441fb84de00220f9c2c5001107c61f9800883db126c00441eb9d1e00220f4c7970011079e600800883cb101c00441e1880600220eac591001107262c58008838f161c00441bd8ada00220ddc56b001106be2b4800883431394004419b8b2a00220c8c5970011063e2c98008831710340044183881200220c0c2730011048e3bb8476809f00240b58001030200240c18001024616640b580ef019609ac0c282ad10f20d2c09280c70506092c0274183801205ac13580090002060c553816b171616545c641838002060c07780cb0dbe37fc71d418590f600fa0c1c009000205ac0c0c2730ea905fe092828082cf1ddc15f41238002030c4294103801209ac139810302ce048a0bdc77b12563bdc3be4179801215a426e8813197d013602682d908b905de061818682e3163c004416f932a3ddc004858d0966309a0b5c00916da163c5b840cf81de032a051c0a3018e00440678eec82d30e0c4bf411380ce0174034836b0225058600481fb0b2a085c186830715ad057e00887f51d49054e00485bb173600242df815310a6057c0aac44110b60e0c08e869708e206cc42b850d0cca216467e865502a9057e008812a82ab0c445e6824682a700242df800902a61034139838d04662db20a9c00910a61d540b78187071a08cc56d8af2828b09ac0044087810e0952098c2d9089101ae21d843f00d504be2ad855d125504a63cf806e823f13ac00440a18142047a090c43f044d04761c18814823700242b5843b087e0fec6a380ba823316ec004411398de02ba087cead071900ae14d8ac9061600aa043c087025d041e5fd8d6d0bf503ee092824e81e700242b484e5204e14da070c0e1189e1e1a070c44301c103ae3c6843f0f0503a649588d50882236a072c139030d021e3e38307010d038621f877881b313a400440d5905e07fa061c5bf001305c400481d481833c8c51f828281733bb437d40b3876a12dc51d40af808602ea055c0530086302a032c0651891029e18882b2814310ec21f810e813f302403e8346810f2d8c562842116b9020603c84e900f212dc0e380d90ada02042a686b50451020603c84b70ada04c42a7407984da16fc2b680ef0b760854518808716ca0c1c03c8b59071a0cd41a2834114fe027c0408cc3096a0ce428181dd035a1ea40dd8d13166502061c6833513e2) (ReplayFast.packedGroup 6 0x58c4a340238242046a007c00f1299004e0318a22801f0d8c28a89ca80132fc4029400380060464009816b0186225c0048df303d63bcc0078b6116e6008c4f482f11365008e220892e801f000c009816b03d6002477980c3138e00f44d440038046030c009816b071a0004004820d0232225c6f9812b000600fc7fe800f0726044c0428b7280070024095801302d607ac77980c300060e3408c800116c20bc402c40098186000c0f5801302d60e3408c8001002200240268059007d013600481eb12b5002601180c30022004c0b5838d000607ac0048119000200fc030805d12a6216c16c828d15ba2d543ff8bf1009a037c0388f2480c300fc001805782320182011c01302d6000c0f581190002008c02b8011018600fc1c6805900ba0186098895680bb004401f805b058e250a02dc1bb102a10ec21f82271c920aca02cc95f129e0b6427c8e77202e3aec0b1895880af004c0b581eb023204ac06188971be6015c4a28eb312bd015e09582f1002605ac0f58ef316c1014e1b48d47021d01360dd897517f60fe201ec2f116c1008e061811912d222fc0f5895b002605ac14a88971292008c008815f025637cc178869a8047004c0b5838d023225a40f5895b0006254c247855f0002216c11e8009007e0a3416c828f0ffe2d246df87b900a60cca009c00303d604640008013004600440618049009a2534429891712921c3c4a188b705b20a3401e404d82320e0c4b4802307060df408c81eb0026030c02680490022002400180010ab6243445f895310b600fc199823d091e0a3416c828f1b7e1ffc3dc805387360494673404d818607ac02480230376004c0f5811916920d2c108811903d6004c1a58cb31d6e0ab40da822c8093256c1c18944804b01946a4402383d6008c3fa8b61190a075c5ba402380260dec00481eb02322d5456e830516c20c046b6837706962dcc2458dab08de2532009c1ed03d6004c0eb804d190a1fd45b0401383d609340088001018e07b40048ed103963152004c0030092004c0048023018600940298057037a330a02bd01900ba013409e816b17fa0d9c1b480dd1bde021a029c0490046030c012801300060e341768aea809b2d541858a2c804b06f40e580ff04bd008e00481eb0232008c1698025073a1e84029402580460b4c00480c3203204641a58013000607ac0128367071a3ac4026838d06ce3ac428184bd033a129471d404d809a00341108b92804b008c00481190026000c0f5816b00a601846a3831b0049014e009802300060202011cb55004606ec00980031985008e08c800906962d2403481eb0006004c79081c1002e086c0118ca101863014077901906a6019c3fa80ed16c22a7459482f702a200144e182770c4a0e1c09482a1070a369c477816a80732d8c5b3859b1689004e00480c3180a02f480c400980b200240f5816b020a014a004c04903d6002400881bb018632a40b58013049a00e40e58053945a0c2c1848b5508ca2d8201cc25f01fe33b401c8187000603fc6768a2d00ae0c2c0fa40138012030c654816b1c8604640f5890300220f2400981c101f2016a009c01305fa014a02dc1190106061c09a8139002e04645a48ac716ee2a74594821b029e026c1ac85f706da09dc1c284cc801307ac08c80010602016400480c31206390c0be805b02b60564106805303822ca45b98eb701d1016e00180011dba3d9451d400982ee030c000820d00b60464701817d00b207ac1808003011a00240458a3b00f60f0c05d87af1dc2379a046ce0302fa390c50b80b5006a01ee2c48093010a01ea02dc003023200040bb80c3041e016c041c87919d5016e09c827e80b3030c6544049818601246028ca90092080c0f58c69076901260c8804903d101466048d6d0175012608c80c303da012402881eb04fe09f40ab8bd1040a082a028c2ad10f20d2c6eb817311ea04ec07a4049832215240f680c30232012402882ad10f20d2c6eb8aa51f4d014600183b30f4609f2024c049032215240f681eb02321934117810503b901260618c0503d6390c0f68bf70002113c0458ceb142e09fc60a4003823e068c0f5804900b2279c10180c300b609fc6b88003011a225c40881570105000e08f82030092064402c805b04fe35c413e81eb1032068c4f38549097206b408c822b06720e541ce89f51a9202cc00180a5106e014410180c302322ca45e3818d0632231a046c05b023e07ac1018819032201642a484b9035a068c061808d012a04dc0c4808b0165025600682ef1c75023608f80490322016402d827f0346152425c81ad0232023403484f30a0602946f3408d823e080c024805900b609fc6b881a303d6279c0d680c3023211a404183171c9a0e4a041c2031032030c5d98b290639016e02c811f0406012408c805b02ca35c441e405b823e06442a4820303d62064061811900920a5405984b910f200d4077816b035a0d2c659832300b2068c4f3854b00b6036c141883d18323bf40a185030582379c5c4834301322ecc1aa8b211576298c5e48bc7043a0f341d6405b800230a475c800d014a3b944fd4059835a0eca029c0971671011e553885e804b0e74182804d176900560098122801f00e40048001001e00cc06340098072000408c8047001202f4008803901860004106801300ba0bec11d8059001e039c02d84690a5e)) (q (ReplayFast.packedGroup 6 0xc0f2800102de1f22009c00f0006005c184816b002a0c1c0178001071a00cc01885cd0bd2009401a801301620582009c003002e0c1c009801f82e22d62009c00f0006005c183830902d600540f2838d006600c42e785d90b9a17a4012803507c60cd40008755003e004c14780408027003c001838d06820acc1a2862d07be23bc19a81e514fa29dc0098a81029603ac15c899319fd00d600181e500022a840b78a96806700bc00187f900ee0d140b040258006079400883c9000a092400080d30132031a00bc00302e22d9200ac00303ca00141ad8c7680270d4c12e839301122a02007c0050006003c009817100f1004e00a800f8006004c095800f0826005c1c1816b1de602441c6889707be23bc7768df30dea00940198edb0a2a1ed2019c11f198d009656c8adf079a2a3200bc9690256005c178895a802f04ac00784410006104c009805500060c0c1718b630bfe3b7c083400f8006104c00980170026003c08f8214802f001408f81bd00060efc6684013800a00041074005800605c40028003002e0f9c0f08013004a225c3684025800a000c00b81e50c19005e001800501fa3b4c0024013800a000c08080010145001e0b88002800b001c08f80c3000a06bc24a8013071a12641384013800e030c00983c9000a005c60480f309aa34c411c4017800e047c0028013079204540794005800e004c08f80c3000600d40778037039e0714088803900660f7c0b5803d002e00941ab800480730f2440c4033806a00dc0198003000e04440e281cf01de06b4009811f0186005c01c816b004a0d5c01e800580920bc45a58a9900fe00141e840498186012201ec037038a030c003811f02320d2c659804c804b001c01b81c500260f2408f8119018600f4012804d9d7a012201ec007023e2de201cc1190002225c63788ef1a6236da01bc007023e00e43688007035a047c0618036806b001c0d6811f018600d401c86d1006f0f7c01b4039800e06b400983c9023e0bfc180814d03b900d600983c90006030c2098007023e04641e0803517be023c1ca88790bfe38340b5805100ae00e200ac10d0005004e003811f0256000c0f280c3035a0054009816b07be2fb401bcce9089d004e00a812b0006079408c80c3009200dc0098383129900de00381ad004300044b94015800e047c09581bb0346030c24a80150041008e3b183830ed5008640e8011028d005624c8b3c8027001c08f81190a2a2df410a8395035a125c01082230e79001e001802303ca04ac061800700260054001802303ca04bc01e8037009221bc4a740378882194c178803712a500f64a28d8b128500de16c8c388027004c01f40238186004c00a803f0046251409889428047004c01f80c3000e017400a804d004600dc02c895b12a60a3424787ff184200f448640598b3200041c1811d02d601641c6404d8002215c42a804d10b6047416c80a107061a4a02ec0c30026104c00140138026000c0c58011000e0054061812b0ece1dac32987628027000c0c58011002a030c0008013180a0c0402e8f77182217ea02ec0030316011606188f28027000c0098f5300220054001818b00260f040b5804516ca015e0018305078a2d62022c1d700270004001818b0022001c2cc80151eee3814009816b0bf60c2c6b783011b3628bc519834b0b360112009c01100060054779800103163ddc00385990186225c1ef829511de37cc0098ae30b3602e201ec011007901464a6838d02d205aa01ec0c30006000402580530f95001e00a8007025600f408c895e807b004402b803e800f00540018001000e00f408c895f10be255c3b7823d091e062c01f82d90d2900f645d87571172062c6c5803e800f001c08c88c2800f00540618119000203341e4895f129a217c4ab823d091e001c17a803f00860bc40288a98806f000c00dc01103ca01ca00ac03d0232000401b805d0706005471a874717363fbc29089f709f20b64096884c802b0464061803d00ba0e0c0b582950002005406c8119018600f402e838302d60a5401b8001003632045538b4a8037000c026816b00c20f7c08c800102c6269c092801b00c607fc0f2886b00762212031c003000223cc0388f971eee004404f81f280c3012c08488f319cd017601b85da809b00041c6833702d500de01e81af0232030c0018001009a265c7fa8973117e067c11e803700ab0e34486837d02d500de4b488bf0abe254c0b1804b12c2124401b835118ae0b0478d403780960f7c14a803705b200ec317812502560994144404d807a0464061800300020e0c0b5838d009a3fbc4398fed12ae058c4a881b3025600440f2805391e601c2026c0c301b200f41c1816b071a0cd408c829507be0a1c146828f000201343de88031902012c0b189a712ca0464391800315422d2c53f8b7d02a2087c289829d0c46189c2ec80550d0e01b476f8a30809b030c06c803d070605ac1ef828d051e0464000804d0f2a1d1c29089a708c61eda026c0c3007a0e0c0b58119052a00040268015982a00540d8404d818606bc06c838302d60e3408c8295050e0274025804d1156321c78681e3037232a467380a504a501361c6804b035e067c0b1804d006f00fc05f80c5006e3722026c03b00dd00f608c80c30002214c4a68a15050e250c4e8894911d200f41c6890506fe05aa01ec949013a) (ReplayFast.packedGroup 5 0xcc00280c30ee200dc7398034806f00cc00280110002001c08c80c3002e0c8c3cf858900861d6c3188e7301f500ce0088007002e3b4c061801d181200cc3b880350ea608a201ac1190186005c00880af01c22f02019c029003e005c4174031805e001c0088017002a3b4c014801f018617940188cbb105e1f3c3b14031802200bc01882d30186005c2f280070056008c00a8ed30052007c08c801d052e09a43d78e951db604ac5048f25184e1574417848d093a12ac715863b035205743ad40318186005c04f8a3a805f001c0158011002e00547698029003e0464061801d052a225c1c6807d04d21ebc01783c703f228fc41e882f0eb500be061838d002e179408c8011112e37cc00f83411d2a02bc052832a805700440038017002a3b4c014801f0232030c1da837b112e0e346f985e509c20d0441780af0656038408b87630db605ea014c01f0186005c0088013002a23cc60883b48047007c0088e5f0045009e0128515000e22fa012c001004a145442d4025851a145c28a8599004e0094014861d0d7a156c11e848f005604c401f402b98820944008812b187a31fc1e584430f02010c16983c70316060c3b1402995960092013c29312c21ffc68b8332804b0a3428a8953035a1ffa001c1030005008e1038002803f0754001401d8392000a00dc1d3000500660e18002802703640098017831e000a009c0030302005c0618187002602dc5a38017035e004c0d685e51f9a006200bc003002606b400080450186061c08c8007010630147218017027e039436f8dff05d6006c00e8f3101a100765698dff0dbe06bc24e80270a9e3d8c014802a803700046ff81af065a12746138b46803301140d78ce115a5005e0618e43030e295462b82c10186000c0d781cd168e37240b38201184d00560c080028027000c0618013030223ca009c0011786030c4b9838313a1003e1c088e0800f05140014005800628ec0cd801c800704640618005000e003c0098007000a07440028007037e005406c800f1112000c00c80171916095c6b9849d0d92377c05483e7168e05340bc4019800a000407181fb041d005e00281bd04b5005600280030fa20f745af401381b201e2007c0070006043400780050002004c008820e80271fdc002400f800a06f400184950342071426f80f2800f004c00780071461003e001800f03ca004400088f70006006c00740138026000c007840f000605ac185801f0006003c0b5801307ce07942328c05004a008a009c00f0026001400c800303ca004400080150dbe12147bb4015803e000a009c003001e005c183830902d6004c00f8015000600040588025805e))) (q (q (ReplayFast.packedGroup 4 0x3c00580110046001c45f8007050e2be4455802500520a4c0374029800a00fc6ac812b044e01ac1c18c5d0d863d3c3324025800a00fc01d887b070222ba011c00b0486001c14c40118016001c45b400b8016003e07780c3023225a44a6838304861f945cd800d000a04645cd8dff001e017c7b28a54801f001401f811912220b9416a8ba4801b0014029838c8017002c3088dae8017030c002803f048603bc01486f3025606ec0078e3f12e630540068011024a002c61380c680230014612803e801f001401f80290de604ac1438bdd0abe092412180ef00461d1c7fa80110076003c43d4011800a089c00b8011087608dc11a8be90b3a3e0c476850d002614c4038838c8047001401f80290de604ac1478bdd01de090c011802b02ea2f742af8c410b3a0a4c2868031004a00bc4ad4031900e2fa44ac802f83e2059a015c66117ba265c3db8511100e10ec21f80a70fb606b47f740238abe090c0118997044a1d642cf4029800a0a1c01f82430232252450a89d111d200a44a381ad02c6250c48282db077a192c30c8dae8053001414388e90486274450a866117ba157c01f8d51052606b46d789430c2e3d8432481df1b6605fa011c00503de1efc063401183761e4c06d4005803600440038017002a3b4c014801f0056008c0178031105e) (ReplayFast.packedGroup 3 0x3bc010800f002e00345c5400f800a0dec1198a55035a3d92004c005001604640008007000606b400482ad008e030c007801b05da0e341f6400f800a002c0008119000e002415680470186008400180ef0096006400e8e410026301400789030021008600280ce802308440d2400f8026215a004c0030232000400480071a2e0d2c2908cb2801300140f780ef10661efc0654003800a000443a8003000221cc0028001000603bc7b282d9002e2e9a001c001000a03bc00381a300160464010885f0186214c1c1804f030a0e3447983df02aa2fb409580750012215c47781c10426009c02d8afd01e2000c55f400b8186)) (q (ReplayFast.packedGroup 2 0x1d8c002803f0d9a3984332869100590026001876a800f000c3a681490007030c002811900160004004800d0006033c00380010526011c42c885b10be01bc002803f10a61d0401d884a801b0014077800702320034041800100060a5400780710195003e002800b00020464119804f10bd003600580010006) (ReplayFast.packedGroup 1 0xf8015000a06b4001800107ad0016001800107ae000c1ae800900061d94002800702321dbc0b182630ed100160018007001204d43b2875d0186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25745 : (runProg 6 (evenMask 217) (s25745,get4 s25745 0) p25745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h69 h74 h82 h84 h89 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s25745 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5245 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u69 69),(R Z6769 u28 28),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2272,Z3471⟩,⟨⟨(R u7 Z344 7),(R Z5387 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7000 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u128 Z2490 128),Z3801⟩,⟨⟨Z581,(R (R Z5599 u32 32) u96 96),Z581,Z581⟩,⟨(R Z1816 u100 100),(R Z7578 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2764,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z799,Z5752,Z799,Z799⟩,⟨Z2044,(R Z7774 u52 52),Z2044,Z2044⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5289 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6837 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2310,Z3579⟩,⟨⟨(R u1 Z404 1),(R Z5409 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1579,(R (R Z7255 u28 28) u52 52),Z1579,Z1579⟩,(R u121 Z2548 121),Z3840⟩,⟨⟨Z631,(R (R Z5615 u32 32) u96 96),Z631,Z631⟩,⟨Z1905,(R (R Z7628 u44 44) u52 52),Z1905,Z1905⟩,Z2864,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R u84 (R u82 Z892 82) 84),Z5788,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨(R u121 Z2112 121),(R Z7808 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,Z5325,Z269,Z269⟩,⟨Z1256,Z6862,Z1256,Z1256⟩,Z2407,Z3707⟩,⟨⟨(R u74 Z485 74),(R (R Z5441 u32 32) u96 96),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u65 Z1692 65),(R Z7322 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2635 u52 52),Z3884⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5631 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1951,(R Z7730 u52 52),Z1951,Z1951⟩,(R u57 Z2945 57),Z4666⟩,⟨⟨Z969,Z5841,Z969,Z969⟩,⟨(R u74 Z2166 74),(R Z7843 u44 44),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u128 (R (R Z3315 u96 96) u120 120) 128),Z5027⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5363,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1393 u89 89),(R Z6936 u28 28),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2448,Z3757⟩,⟨⟨Z535,(R (R Z5510 u32 32) u96 96),Z535,Z535⟩,⟨Z1746,(R (R Z7451 u28 28) u52 52),Z1746,Z1746⟩,Z2664,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),(R (R Z7750 u28 28) u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3032 57),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨Z1032,(R Z5861 u120 120),Z1032,Z1032⟩,Z2221,Z3382,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5261,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1090 30),Z6785,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2280,Z3524⟩,⟨⟨(R u71 Z364 71),Z5393,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7026,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u128 Z2500 128),Z3808⟩,⟨⟨(R u74 Z585 74),(R (R Z5603 u32 32) u96 96),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u36 Z1825 36),(R Z7591 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R Z808 u96 96),Z5760,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2058,(R Z7785 u52 52),Z2058,Z2058⟩,(R u128 Z3103 128),Z4892⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5296,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6842 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2319 u46 46) u61 61),Z3611⟩,⟨⟨(R u65 Z424 65),(R Z5416 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1594,Z7267,Z1594,Z1594⟩,Z2560,Z3860⟩,⟨⟨Z641,(R (R Z5619 u32 32) u96 96),Z641,Z641⟩,⟨Z1914,(R Z7658 u52 52),Z1914,Z1914⟩,(R Z2873 u120 120),Z4594⟩,⟨⟨(R u82 Z899 82),(R Z5799 u120 120),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u121 Z2121 121),(R Z7815 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3244 128),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,Z5338,Z289,Z289⟩,⟨Z1341,(R Z6874 u44 44),Z1341,Z1341⟩,Z2423,Z3713⟩,⟨⟨(R u74 (R Z491 u66 66) 74),Z5464,(R u74 (R Z491 u66 66) 74),(R u74 (R Z491 u66 66) 74)⟩,⟨(R u65 Z1700 65),(R Z7375 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2644,Z3955⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1972 u110 110),(R (R Z7737 u28 28) u44 44),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2955 121),Z4719⟩,⟨⟨(R u84 Z1005 84),Z5846,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2189,(R (R Z7851 u44 44) u52 52),Z2189,Z2189⟩,Z3339,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5371,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1428 84),Z6965,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2452,Z3761⟩,⟨⟨Z543,(R (R Z5514 u32 32) u96 96),Z543,Z543⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z7466 u52 52),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u84 Z2701 84),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5651 u32 32) u96 96) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2010 71),(R Z7754 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3046 121),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨Z1053,(R Z5867 u120 120),Z1053,Z1053⟩,Z2225,Z3422,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5277,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6791 u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z2289 u100 100),Z3563⟩,⟨⟨(R u71 Z368 71),Z5399,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7217 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u57 Z2512 57),Z3827⟩,⟨⟨Z590,(R (R Z5607 u32 32) u96 96),Z590,Z590⟩,⟨Z1871,(R (R Z7595 u28 28) u52 52),Z1871,Z1871⟩,Z2827,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z5779,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2080 u120 120),(R (R Z7792 u44 44) u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u128 Z3115 128),(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5309,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),(R (R Z6846 u28 28) u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2342 u110 110) u125 125),Z3651⟩,⟨⟨(R u74 Z469 74),(R (R Z5433 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1603 u96 96),(R Z7276 u52 52),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),Z3864⟩,⟨⟨(R Z649 u69 69),(R (R Z5623 u32 32) u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1922 u69 69),(R (R Z7693 u28 28) u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2888,Z4614⟩,⟨⟨(R u82 (R Z915 u66 66) 82),(R Z5814 u120 120),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨(R u121 Z2128 121),(R Z7827 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3254,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5344 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1364 u28 28),(R Z6878 u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2431,Z3722⟩,⟨⟨Z515,Z5479,Z515,Z515⟩,⟨Z1706,(R Z7413 u28 28),Z1706,Z1706⟩,Z2655,Z4010⟩,⟨⟨(R u7 Z722 7),(R (R Z5639 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7742 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3018,(R Z4781 u120 120)⟩,⟨⟨(R u84 (R u82 Z1009 82) 84),(R Z5851 u120 120),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R Z2210 u44 44),Z3353,Z5202⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5376,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1435 84),(R Z6982 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3776⟩,⟨⟨Z551,(R (R (R Z5518 u32 32) u96 96) u120 120),Z551,Z551⟩,⟨(R u36 Z1773 36),(R Z7477 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2735,Z4286⟩,⟨⟨Z776,Z5723,Z776,Z776⟩,⟨(R u71 Z2018 71),(R (R Z7761 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3056 121),Z4852⟩,⟨⟨Z1060,(R Z5872 u120 120),Z1060,Z1060⟩,Z2236,Z3430,(R (R Z5237 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5285,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R Z6814 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2293 u100 100),Z3570⟩,⟨⟨Z387,Z5403,Z387,Z387⟩,⟨Z1572,(R Z7250 u28 28),Z1572,Z1572⟩,(R u121 Z2541 121),Z3833⟩,⟨⟨Z620,(R (R Z5611 u32 32) u96 96),Z620,Z620⟩,⟨Z1899,(R Z7614 u44 44),Z1899,Z1899⟩,Z2838,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z5784,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z7799 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5314 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1220 84),(R Z6854 u52 52),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2347 u125 125),Z3671⟩,⟨⟨(R u74 Z476 74),(R (R Z5437 u32 32) u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u1 Z1672 1),(R Z7287 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2607 u118 118) u122 122),Z3880⟩,⟨⟨(R u74 Z679 74),(R (R Z5627 u32 32) u96 96),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1931,(R Z7723 u44 44),Z1931,Z1931⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4647⟩,⟨⟨(R u84 Z947 84),Z5826,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),(R Z7832 u52 52),(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,(R Z3263 u125 125),(R (R (R Z4988 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5348 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1388 u89 89),(R Z6883 u52 52),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2439,Z3738⟩,⟨⟨Z522,Z5498,Z522,Z522⟩,⟨(R u36 Z1726 36),(R Z7446 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2660,Z4030⟩,⟨⟨(R u71 Z736 71),(R (R Z5643 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1987 7),(R (R Z7746 u28 28) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57),Z4811⟩,⟨⟨(R u84 Z1014 84),(R Z5857 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z2216,Z3373,(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5381,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R Z6996 u28 28),Z1461,Z1461⟩,(R u128 Z2486 128),Z3784⟩,⟨⟨(R u74 Z573 74),(R Z5539 u120 120),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1805,(R Z7483 u44 44),Z1805,Z1805⟩,(R (R Z2744 u54 54) u61 61),Z4330⟩,⟨⟨Z788,Z5741,Z788,Z788⟩,⟨(R u71 Z2023 71),(R (R Z7766 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121),Z4869⟩,⟨⟨(R Z1070 u69 69),Z6756,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2240,Z3446,(R (R Z5241 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5246 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z6775 u44 44),Z1076,Z1076⟩,Z2274,Z3501⟩,⟨⟨(R u71 Z361 71),Z5388,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z7003,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R u128 Z2497 128),Z3803⟩,⟨⟨Z582,(R (R Z5600 u32 32) u96 96),Z582,Z582⟩,⟨Z1817,(R Z7588 u28 28),Z1817,Z1817⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z802,Z5753,Z802,Z802⟩,⟨(R u36 Z2047 36),Z7777,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5290,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6839 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2313,Z3608⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5412 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1590,(R Z7256 u28 28),Z1590,Z1590⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨Z632,(R (R Z5616 u32 32) u96 96),Z632,Z632⟩,⟨Z1908,(R Z7630 u52 52),Z1908,Z1908⟩,Z2865,(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z5790,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨(R u121 Z2115 121),Z7809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3235 u61 61) u64 64),Z4964⟩⟩,⟨⟨⟨Z270,(R (R Z5327 u32 32) u96 96),Z270,Z270⟩,⟨Z1288,(R Z6865 u44 44),Z1288,Z1288⟩,Z2413,Z3708⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R (R Z5442 u32 32) u96 96),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u65 Z1694 65),(R Z7354 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2637 u52 52),Z3885⟩,⟨⟨Z705,(R (R Z5632 u32 32) u96 96),Z705,Z705⟩,⟨Z1957,(R Z7733 u28 28),Z1957,Z1957⟩,(R u57 Z2946 57),Z4670⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5842,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u74 Z2171 74),(R (R Z7844 u44 44) u52 52),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3333,Z5043⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5366,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1422 84),(R Z6942 u44 44),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2449,Z3758⟩,⟨⟨Z538,(R (R Z5511 u32 32) u96 96),Z538,Z538⟩,⟨Z1755,(R Z7452 u28 28),Z1755,Z1755⟩,Z2665,Z4094⟩,⟨⟨(R u71 Z746 71),(R (R Z5648 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),(R Z7751 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨Z1044,Z5864,Z1044,Z1044⟩,Z2222,Z3385,(R Z5219 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5265 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1103 82),Z6786,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2281,Z3545⟩,⟨⟨(R u71 Z365 71),(R Z5394 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z7032 u44 44) u52 52),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R Z2502 u110 110),Z3823⟩,⟨⟨(R u74 Z586 74),(R (R Z5604 u32 32) u96 96),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u36 Z1831 36),(R Z7592 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2771 u125 125),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R Z809 u96 96),Z5766,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2071,(R Z7787 u44 44),Z2071,Z2071⟩,(R u128 Z3104 128),Z4893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5304 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6843 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2320 u46 46) u61 61),Z3613⟩,⟨⟨(R u65 Z428 65),(R (R Z5418 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1595,(R Z7270 u52 52),Z1595,Z1595⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3861⟩,⟨⟨Z644,(R (R Z5620 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1919 u69 69),(R (R Z7683 u44 44) u52 52),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2874 u120 120),Z4602⟩,⟨⟨(R u84 (R u82 Z901 82) 84),Z5800,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R u121 Z2123 121),(R Z7823 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3245 128),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,(R (R Z5341 u32 32) u96 96),Z293,Z293⟩,⟨Z1355,Z6875,Z1355,Z1355⟩,Z2428,Z3715⟩,⟨⟨(R u74 (R Z492 u66 66) 74),Z5471,(R u74 (R Z492 u66 66) 74),(R u74 (R Z492 u66 66) 74)⟩,⟨(R u65 Z1701 65),(R Z7388 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2645,Z3990⟩,⟨⟨(R u7 Z714 7),(R (R Z5636 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1973 u118 118),(R (R Z7739 u28 28) u52 52),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2956 121),(R Z4727 u120 120)⟩,⟨⟨(R u84 Z1006 84),(R Z5847 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2202,(R Z7852 u52 52),Z2202,Z2202⟩,Z3341,Z5193⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5373,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1429 84),(R Z6972 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2453,Z3762⟩,⟨⟨Z544,(R (R Z5515 u32 32) u96 96),Z544,Z544⟩,⟨(R Z1763 u66 66),Z7469,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u84 Z2707 84),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨Z758,(R (R Z5652 u32 32) u96 96),Z758,Z758⟩,⟨(R u71 Z2012 71),(R (R Z7757 u28 28) u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3047 121),(R (R (R Z4835 u32 32) u96 96) u120 120)⟩,⟨⟨Z1054,Z5868,Z1054,Z1054⟩,Z2226,Z3424,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5279,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R Z6808 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2290 u100 100),Z3564⟩,⟨⟨(R u71 Z369 71),(R Z5400 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,(R Z7238 u28 28),Z1553,Z1553⟩,(R u57 Z2518 57),Z3828⟩,⟨⟨Z591,(R (R Z5608 u32 32) u96 96),Z591,Z591⟩,⟨Z1879,(R Z7596 u28 28),Z1879,Z1879⟩,Z2828,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5781,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7793 u44 44),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u128 Z3116 128),Z4903⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5310 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1182,(R Z6847 u28 28),Z1182,Z1182⟩,(R (R Z2344 u110 110) u125 125),Z3653⟩,⟨⟨(R u74 Z470 74),(R (R Z5434 u32 32) u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1604 u96 96),(R Z7283 u44 44),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2589,Z3866⟩,⟨⟨(R Z651 u69 69),(R (R Z5624 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1923 u69 69),(R (R Z7695 u28 28) u52 52),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4618⟩,⟨⟨(R Z938 u20 20),(R Z5815 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2131,(R (R Z7828 u44 44) u52 52),Z2131,Z2131⟩,Z3255,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5345 u32 32) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1372,(R (R Z6879 u44 44) u52 52),Z1372,Z1372⟩,Z2432,Z3733⟩,⟨⟨Z517,Z5480,Z517,Z517⟩,⟨Z1712,Z7437,Z1712,Z1712⟩,Z2656,Z4014⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1977,(R Z7743 u28 28),Z1977,Z1977⟩,(R u57 Z3019 57),Z4783⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),Z5853,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,(R Z2212 u44 44),Z3357,Z5203⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5378,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1440 84),Z6987,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3778⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z5519 u32 32) u96 96),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1791,(R Z7479 u44 44),Z1791,Z1791⟩,(R (R Z2740 u54 54) u61 61),Z4306⟩,⟨⟨(R Z779 u32 32),(R Z5729 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u71 Z2019 71),(R (R Z7763 u28 28) u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3057 121),(R Z4856 u120 120)⟩,⟨⟨Z1062,(R Z6727 u44 44),Z1062,Z1062⟩,Z2237,Z3437,(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z6816 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2294 u100 100),Z3572⟩,⟨⟨(R u1 Z398 1),(R Z5405 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u32 32),(R Z7252 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2542 121),Z3835⟩,⟨⟨Z626,(R (R Z5612 u32 32) u96 96),Z626,Z626⟩,⟨Z1900,(R Z7623 u44 44),Z1900,Z1900⟩,Z2851,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),Z5785,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z7800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3231,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5318,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6859 u44 44),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2401,Z3672⟩,⟨⟨(R u74 Z478 74),(R (R Z5438 u32 32) u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u1 Z1674 1),(R (R Z7288 u44 44) u52 52),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2632,Z3881⟩,⟨⟨Z680,(R (R Z5628 u32 32) u96 96),Z680,Z680⟩,⟨Z1937,Z7724,Z1937,Z1937⟩,(R u57 Z2939 57),Z4650⟩,⟨⟨(R u84 Z948 84),(R Z5832 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7834,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,(R u128 (R u126 Z3291 126) 128),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1389 u89 89),Z6920,(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z2440,Z3739⟩,⟨⟨Z525,Z5502,Z525,Z525⟩,⟨Z1729,(R Z7448 u28 28),Z1729,Z1729⟩,Z2661,(R Z4038 u120 120)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1990 7),(R Z7747 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R u84 Z1016 84),Z5858,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2217,Z3375,Z5214⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5382,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,(R (R Z6997 u28 28) u44 44),Z1487,Z1487⟩,Z2487,Z3786⟩,⟨⟨(R u74 Z574 74),Z5557,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1813 u100 100),(R (R Z7484 u44 44) u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2757,Z4334⟩,⟨⟨Z791,Z5742,Z791,Z791⟩,⟨Z2030,(R Z7767 u28 28),Z2030,Z2030⟩,Z3069,(R Z4873 u120 120)⟩,⟨⟨(R Z1072 u69 69),Z6759,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2241,Z3447,(R (R Z5242 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5258,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1078 30),(R Z6777 u52 52),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2275,Z3505⟩,⟨⟨(R u71 Z362 71),Z5389,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7024,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2498,Z3805⟩,⟨⟨(R u74 Z583 74),(R (R Z5601 u32 32) u96 96),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u36 Z1819 36),(R Z7589 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R Z805 u96 96),Z5757,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z2048 36),(R Z7778 u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5291,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6840 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2316 u46 46) u61 61),Z3609⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5413,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1591,(R Z7261 u44 44),Z1591,Z1591⟩,(R u121 Z2551 121),Z3858⟩,⟨⟨Z635,(R (R Z5617 u32 32) u96 96),Z635,Z635⟩,⟨Z1909,(R (R Z7648 u28 28) u44 44),Z1909,Z1909⟩,Z2866,(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u82 Z895 82),Z5794,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u121 Z2117 121),(R Z7810 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 Z3242 128),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,Z5335,Z287,Z287⟩,⟨(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R Z6867 u52 52),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58)⟩,Z2415,Z3710⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z5462,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,⟨(R u65 Z1695 65),(R Z7355 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2640,Z3939⟩,⟨⟨(R u7 Z707 7),(R (R Z5633 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1963,(R Z7734 u28 28),Z1963,Z1963⟩,(R u57 Z2947 57),Z4691⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5843,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u74 Z2177 74),(R Z7846 u52 52),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3335,Z5045⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5367,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1423,(R Z6944 u52 52),Z1423,Z1423⟩,Z2450,Z3759⟩,⟨⟨Z540,(R (R Z5512 u32 32) u96 96),Z540,Z540⟩,⟨(R (R Z1760 u66 66) u100 100),Z7461,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2694,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R (R Z5649 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),(R (R Z7752 u28 28) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3034 57),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨Z1049,Z5865,Z1049,Z1049⟩,Z2223,Z3386,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5266,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1108 82),Z6788,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2284,Z3546⟩,⟨⟨(R u71 Z366 71),Z5395,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7192 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2507,Z3824⟩,⟨⟨(R u74 Z587 74),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z7593 u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2825,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),Z5775,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7789 u52 52),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3105,Z4897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5307 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z6844 u28 28) u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2336,Z3620⟩,⟨⟨(R u65 Z431 65),Z5429,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1601 u96 96),Z7273,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z3862⟩,⟨⟨(R Z646 u69 69),(R (R Z5621 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1920 u69 69),(R Z7688 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2875 u120 120),Z4607⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z5810,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u121 Z2125 121),Z7824,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3246 128),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5342 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1358,(R Z6876 u52 52),Z1358,Z1358⟩,Z2429,Z3716⟩,⟨⟨Z503,Z5474,Z503,Z503⟩,⟨(R u65 Z1703 65),(R Z7390 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2647,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u7 Z716 7),(R (R Z5637 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7740 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z2961 121),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R u84 (R u82 Z1007 82) 84),Z5848,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,Z2207,Z3351,(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,Z5374,Z334,Z334⟩,⟨Z1430,Z6976,Z1430,Z1430⟩,Z2454,Z3763⟩,⟨⟨Z545,(R (R Z5516 u32 32) u96 96),Z545,Z545⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z7470 u44 44),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R (R Z2713 u100 100) u120 120),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z765,Z5715,Z765,Z765⟩,⟨(R u71 Z2013 71),(R (R Z7759 u28 28) u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3048 121),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨Z1056,(R Z5869 u120 120),Z1056,Z1056⟩,Z2232,Z3425,Z5234⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5282 u120 120),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u7 Z1135 7),Z6810,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2291,Z3568⟩,⟨⟨(R u71 Z370 71),Z5401,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1566,(R Z7248 u28 28),Z1566,Z1566⟩,(R u121 Z2535 121),Z3829⟩,⟨⟨Z597,(R (R Z5609 u32 32) u96 96),Z597,Z597⟩,⟨Z1894,(R Z7603 u52 52),Z1894,Z1894⟩,Z2830,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5782,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7796 u52 52),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3117,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5311 u120 120),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6848,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R (R Z2345 u110 110) u125 125),Z3656⟩,⟨⟨(R u74 Z472 74),(R (R Z5435 u32 32) u96 96),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1605,Z7284,Z1605,Z1605⟩,(R u82 Z2596 82),Z3868⟩,⟨⟨Z652,(R (R Z5625 u32 32) u96 96),Z652,Z652⟩,⟨Z1924,Z7713,Z1924,Z1924⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4619⟩,⟨⟨(R u84 Z944 84),Z5816,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7829 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3256,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5346 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,(R Z6880 u44 44),Z1374,Z1374⟩,Z2434,Z3735⟩,⟨⟨Z518,Z5489,Z518,Z518⟩,⟨(R u36 Z1723 36),(R Z7444 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2658,Z4018⟩,⟨⟨(R u7 Z725 7),(R (R Z5641 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1984 7),(R (R Z7744 u28 28) u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3020 57),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),(R Z5854 u120 120),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,(R Z2213 u44 44),Z3359,Z5206⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5379 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1443 u96 96),(R Z6992 u28 28),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3780⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z5520 u32 32) u96 96),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1802,Z7480,Z1802,Z1802⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z780,Z5736,Z780,Z780⟩,⟨(R u71 Z2021 71),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3058 121),Z4867⟩,⟨⟨Z1064,Z6749,Z1064,Z1064⟩,Z2238,Z3439,(R (R Z5239 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z5287,Z88,Z88⟩,⟨(R u7 Z1148 7),Z6831,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2295,Z3574⟩,⟨⟨(R u1 Z401 1),Z5406,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1577 u32 32),(R (R Z7253 u28 28) u44 44),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u121 Z2544 121),Z3837⟩,⟨⟨Z628,(R (R Z5613 u32 32) u96 96),Z628,Z628⟩,⟨Z1902,Z7624,Z1902,Z1902⟩,Z2862,(R (R (R Z4458 u32 32) u96 96) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5786 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2093 57),(R Z7801 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3232 u61 61) u64 64),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5320,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z6860,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2402,Z3674⟩,⟨⟨(R u74 Z479 74),(R (R Z5439 u32 32) u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u1 Z1675 1),(R Z7290 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2633,Z3882⟩,⟨⟨(R u74 Z683 74),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7727 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2940 57),Z4654⟩,⟨⟨(R u84 Z950 84),Z5833,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R Z7835 u52 52),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,(R u128 (R u126 Z3293 126) 128),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5350 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1390 u89 89),(R Z6922 u28 28),(R Z1390 u89 89),(R Z1390 u89 89)⟩,Z2441,Z3754⟩,⟨⟨Z526,(R Z5506 u120 120),Z526,Z526⟩,⟨Z1743,(R (R Z7449 u28 28) u44 44),Z1743,Z1743⟩,Z2662,Z4042⟩,⟨⟨(R u71 Z740 71),(R (R Z5645 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1992 7),(R Z7748 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3030 57),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u84 Z1021 84),Z5859,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2219,Z3376,Z5215⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5383,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z6998 u28 28),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u128 Z2488 128),Z3787⟩,⟨⟨(R u74 Z576 74),Z5575,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R Z1814 u100 100),(R Z7488 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2758,Z4342⟩,⟨⟨Z795,(R Z5750 u120 120),Z795,Z795⟩,⟨(R u36 Z2041 36),(R (R Z7768 u28 28) u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3071,Z4875⟩,⟨⟨(R Z1073 u69 69),(R Z6760 u44 44),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2269,Z3469,(R (R Z5243 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R Z6783 u28 28),Z1079,Z1079⟩,Z2278,Z3519⟩,⟨⟨(R u71 Z363 71),Z5390,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7025 u52 52),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u128 Z2499 128),Z3806⟩,⟨⟨(R u74 Z584 74),(R (R Z5602 u32 32) u96 96),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u36 Z1822 36),(R Z7590 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R Z807 u96 96),Z5759,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z2049 36),(R Z7780 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u128 Z3102 128),Z4888⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5294,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z6841 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2318 u46 46) u61 61),Z3610⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5414,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1592,Z7265,Z1592,Z1592⟩,Z2556,Z3859⟩,⟨⟨Z638,(R (R Z5618 u32 32) u96 96),Z638,Z638⟩,⟨Z1911,(R (R Z7650 u28 28) u52 52),Z1911,Z1911⟩,(R Z2872 u120 120),Z4562⟩,⟨⟨(R u82 Z897 82),Z5796,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u121 Z2119 121),(R (R Z7813 u44 44) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 Z3243 128),(R Z4976 u120 120)⟩⟩,⟨⟨⟨Z288,(R Z5337 u120 120),Z288,Z288⟩,⟨(R u82 (R u74 Z1328 74) 82),(R Z6872 u52 52),(R u82 (R u74 Z1328 74) 82),(R u82 (R u74 Z1328 74) 82)⟩,Z2417,Z3712⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z5463,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨(R u65 Z1698 65),(R (R Z7358 u28 28) u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2642,Z3947⟩,⟨⟨(R u7 Z710 7),(R (R Z5634 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7736 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4702⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R Z5844 u120 120),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z7849 u44 44) u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3337,Z5052⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5370 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1424,(R Z6961 u28 28),Z1424,Z1424⟩,Z2451,Z3760⟩,⟨⟨Z541,(R (R Z5513 u32 32) u96 96),Z541,Z541⟩,⟨(R (R Z1761 u66 66) u100 100),Z7463,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u84 Z2696 84),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5650 u32 32) u96 96) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2007 71),(R Z7753 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3045 121),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨Z1051,(R Z5866 u120 120),Z1051,Z1051⟩,Z2224,Z3388,(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5267,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1114 82),(R Z6789 u44 44),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2287,Z3560⟩,⟨⟨(R u71 Z367 71),Z5396,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7200 u52 52),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u57 Z2509 57),Z3826⟩,⟨⟨(R u74 Z588 74),(R (R Z5606 u32 32) u96 96),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7594 u28 28),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z2826,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z811,Z5777,Z811,Z811⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7791 u44 44),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u128 Z3114 128),Z4899⟩⟩,⟨⟨⟨Z141,Z5308,Z141,Z141⟩,⟨(R u71 Z1174 71),(R Z6845 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2339,Z3645⟩,⟨⟨(R u74 Z467 74),(R (R Z5432 u32 32) u96 96),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R Z1602 u96 96),(R Z7274 u44 44),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R (R Z2585 u18 18) u54 54) u58 58),Z3863⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5622 u32 32) u96 96) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1921 u69 69),(R Z7692 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2876 u120 120),(R Z4610 u120 120)⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z5812,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u121 Z2126 121),(R Z7825 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3247 128),(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5343 u32 32) u96 96),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1361,Z6877,Z1361,Z1361⟩,Z2430,Z3719⟩,⟨⟨Z514,Z5476,Z514,Z514⟩,⟨(R u65 Z1704 65),(R (R Z7393 u44 44) u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2651,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R (R Z5638 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7741 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),(R Z5850 u120 120),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,Z2209,Z3352,Z5201⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5375,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1434 84),(R Z6978 u44 44),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2463,Z3775⟩,⟨⟨Z546,(R (R Z5517 u32 32) u96 96),Z546,Z546⟩,⟨(R u36 Z1771 36),(R Z7472 u52 52),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2719,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z771,Z5719,Z771,Z771⟩,⟨(R u71 Z2016 71),(R Z7760 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3055 121),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨Z1058,Z5871,Z1058,Z1058⟩,Z2234,Z3428,(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5284,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z6813,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2292 u100 100),Z3569⟩,⟨⟨Z386,Z5402,Z386,Z386⟩,⟨Z1571,(R Z7249 u28 28),Z1571,Z1571⟩,(R u121 Z2538 121),Z3830⟩,⟨⟨Z599,(R (R Z5610 u32 32) u96 96),Z599,Z599⟩,⟨Z1898,Z7613,Z1898,Z1898⟩,Z2836,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5783 u120 120),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2083,Z7798,Z2083,Z2083⟩,(R Z3121 u122 122),Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5313,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1209 84),(R Z6852 u44 44),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2346 u110 110) u125 125),Z3661⟩,⟨⟨(R u74 Z473 74),(R (R Z5436 u32 32) u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1659,(R Z7285 u52 52),Z1659,Z1659⟩,(R u82 Z2602 82),Z3875⟩,⟨⟨Z654,(R (R Z5626 u32 32) u96 96),Z654,Z654⟩,⟨Z1928,(R Z7714 u44 44),Z1928,Z1928⟩,(R (R Z2903 u52 52) u64 64),Z4635⟩,⟨⟨(R u84 Z945 84),Z5817,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z7830 u52 52),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,Z3257,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5347 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,(R Z6881 u52 52),Z1386,Z1386⟩,Z2438,Z3737⟩,⟨⟨Z519,Z5492,Z519,Z519⟩,⟨(R u36 Z1724 36),(R Z7445 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2659,Z4022⟩,⟨⟨(R u71 Z733 71),(R (R Z5642 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1986 7),(R Z7745 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3021 57),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),Z5856,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,(R Z2214 u44 44),Z3372,Z5208⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5380,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R Z6995 u28 28),Z1447,Z1447⟩,Z2485,Z3782⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z5532,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1803,(R Z7481 u52 52),Z1803,Z1803⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z785,Z5739,Z785,Z785⟩,⟨(R u71 Z2022 71),(R (R Z7765 u28 28) u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121),Z4868⟩,⟨⟨Z1067,(R Z6754 u28 28),Z1067,Z1067⟩,Z2239,Z3445,(R (R Z5240 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5288,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6835 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2306,Z3575⟩,⟨⟨(R u1 Z402 1),Z5408,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1578 u32 32),(R Z7254 u28 28),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u121 Z2547 121),Z3839⟩,⟨⟨Z629,(R (R (R Z5614 u32 32) u96 96) u120 120),Z629,Z629⟩,⟨Z1903,(R Z7627 u44 44),Z1903,Z1903⟩,Z2863,(R (R (R Z4459 u32 32) u96 96) u120 120)⟩,⟨⟨(R u84 (R u82 Z891 82) 84),(R Z5787 u120 120),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R u57 Z2095 57),(R Z7806 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3233 u61 61) u64 64),Z4950⟩⟩,⟨⟨⟨Z268,Z5323,Z268,Z268⟩,⟨(R u57 Z1248 57),(R Z6861 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2404,Z3675⟩,⟨⟨(R u74 Z482 74),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u65 Z1689 65),(R Z7292 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2634 u52 52),Z3883⟩,⟨⟨(R u74 Z689 74),(R (R Z5630 u32 32) u96 96),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7728 u44 44) u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2941 57),(R Z4662 u120 120)⟩,⟨⟨(R u84 Z952 84),(R Z5835 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2164,(R (R Z7838 u44 44) u52 52),Z2164,Z2164⟩,(R u128 (R u126 Z3302 126) 128),Z5010⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5351 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1391 u89 89),Z6926,(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2444,Z3756⟩,⟨⟨Z529,Z5508,Z529,Z529⟩,⟨Z1744,(R Z7450 u28 28),Z1744,Z1744⟩,Z2663,Z4046⟩,⟨⟨(R u71 Z742 71),(R (R Z5646 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),(R Z7749 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3031 57),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z5860 u120 120),Z1023,Z1023⟩,Z2220,Z3378,Z5216⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5384,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z6999 u28 28) u52 52),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2489,Z3789⟩,⟨⟨Z577,(R (R Z5598 u32 32) u96 96),Z577,Z577⟩,⟨(R Z1815 u100 100),(R Z7568 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2761,Z4350⟩,⟨⟨Z797,(R Z5751 u120 120),Z797,Z797⟩,⟨(R u36 Z2042 36),(R Z7772 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4876⟩,⟨⟨(R Z1074 u69 69),(R Z6762 u52 52),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2271,Z3470,(R (R (R Z5244 u32 32) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25745 ok25745)
