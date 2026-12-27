import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015862219309152) (lf 90117) (lf 90117)) (node (lf 810742502202319010) (lf 1117004865827602490) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912724033677) (lf 1130514568553513002) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957392) (lf 891820483057057840) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1663115) (lf 6715389554328785485864) (lf 1663115) (lf 1663115)) (node (lf 95119165653132) (lf 119860995244116) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569923) (lf 138004280361054) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 450613) (lf 16643981412) (lf 450613) (lf 450613)) (node (lf 121510733373595) (lf 7231844329804901122060) (lf 121510733373595) (lf 121510733373595)) (lf 3506497)) (node (node (lf 121506572181645) (lf 9150548929844295155764) (lf 121506572181645) (lf 121506572181645)) (node (lf 112163408068740) (lf 137999715434518) (lf 112163408068740) (lf 112163408068740)) (node (lf 128658095751330) (lf 7231844337501482516506) (lf 128658095751330) (lf 128658095751330)) (lf 3473785))) (node (node (node (lf 1204359) (lf 9150341751067296202780) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 1053965465221333050) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449731147) (lf 138004682096688) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 7969885257028256448574) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 819747495050919976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721043) (lf 7305658325498614562824) (lf 52232775721043) (lf 52232775721043)) (lf 3293453)) (node (node (lf 99516339626117) (lf 116559775957036) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 1130480481410842632) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 7969903243938975268876) (lf 14832803997) (lf 14832803997)) (lf 3490125)) (node (node (lf 6375858207) (lf 9150666023434607001652) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 1130494776270176282) (lf 5973352519) (lf 5973352519)) (node (lf 16644907176) (lf 7231979448788838760480) (lf 16644907176) (lf 16644907176)) (lf 1053934681110429736))) (node (node (node (lf 2483134469) (lf 8855247889082935050268) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 8634031101774372962380) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 1130514570298343492) (lf 7583965263) (lf 7583965263)) (node (lf 958517) (lf 7969885260326791331908) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 954855486825070632) (lf 1433739) (lf 1433739)) (node (lf 12282405043) (lf 1117010363385954390) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068102) (lf 7453376393276635529224) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3391773)) (node (node (lf 14496825492) (lf 7527091336166825705524) (lf 14496825492) (lf 14496825492)) (node (lf 4228358193) (lf 134705744773128) (lf 4228358193) (lf 4228358193)) (node (lf 122610245099679) (lf 8191210134026410508308) (lf 122610245099679) (lf 122610245099679)) (lf 3375457)) (node (node (lf 1008894837821505680) (lf 7896161326730020814902) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99739700883462732043010058) (lf 1130512368859136032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498218) (lf 7305793448880598712356) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 12080021515))) (node (node (node (lf 581639) (lf 9150503880653881835548) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1053954470105104460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 138004280164422) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708437736) (lf 1071984268219891786) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5435957257) (lf 9150638995239772962856) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1117015860944076896) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 6272559594774731063308) (lf 14564384981) (lf 14564384981)) (lf 3195179)) (node (node (lf 981871590655615114) (lf 918833286875807796) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235326147) (lf 1130525561656688652) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 999890383049900054) (lf 123710025212113) (lf 123710025212113)) (lf 3391851)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 1130496976098770982) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 1044953871946547238) (lf 132507192090799) (lf 132507192090799)) (lf 1008922874092453972)))) (node (node (node (node (lf 155659) (lf 131950724382822) (lf 155659) (lf 155659)) (node (lf 810742502202318980) (lf 116555078336570) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8117504253868195217548) (lf 138004279935018) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 972891874627551280) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 8633850937998068514856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129753983254668) (lf 123159530176596) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308436063486623812) (lf 5460866824533992112136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3416479)) (node (node (lf 46732801187861) (lf 94564845568044) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120623145) (lf 16107044966) (lf 8120623145) (lf 8120623145)) (node (lf 9224371956933029675162) (lf 7010510422517748121612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975)) (node (node (lf 990878240020267148) (lf 119858847760436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5839052867) (lf 104461859536918) (lf 5839052867) (lf 5839052867)) (node (lf 13134604253569890156580) (lf 127553683980314) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375485))) (node (node (node (lf 1335435) (lf 774704901707366428) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 136347495727162) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1130514569895690302) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 7969903271426765963326) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 8043600163634562908200) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 9150566962934502342742) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 936823494652854280) (lf 52232641470487) (lf 52232641470487)) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 8634085127377715462188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1130493675550572552) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034775) (lf 7010456383720266088468) (lf 53332690034775) (lf 53332690034775)) (lf 3391829)) (node (node (lf 12819095707) (lf 954863182198292534) (lf 12819095707) (lf 12819095707)) (node (lf 5436383241) (lf 1130511268944838682) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 8191210140623480274976) (lf 61030076604459) (lf 61030076604459)) (lf 94567328596012))) (node (node (node (lf 11074084997) (lf 7527091322972686172188) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 9150548943038434689100) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096337) (lf 1130522266879852612) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 1044949475913236548) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 8265105207707556298792) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 8781541966586139164680) (lf 53332287348821) (lf 53332287348821)) (lf 3211553)) (node (node (lf 1269787) (lf 8264961099116549947444) (lf 1269787) (lf 1269787)) (node (lf 4228259873) (lf 1130488178260787212) (lf 4228259873) (lf 4228259873)) (node (lf 1008928926708908190) (lf 8191327227616722354196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 2886000675) (lf 954863183406465078) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 134705744969760) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177963) (lf 1044957170347261988) (lf 16175177963) (lf 16175177963)) (lf 100064887078966))) (node (node (node (lf 1122313) (lf 9150593952646429409308) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9150639015030982262860) (lf 1417261) (lf 1417261)) (node (lf 1080987069898653840) (lf 1130525565817438282) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056315) (lf 1044957173836922968) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 7527082324569524437036) (lf 9731940489) (lf 9731940489)) (node (lf 7986405415) (lf 15033221216) (lf 7986405415) (lf 7986405415)) (node (lf 136904298930389) (lf 7305577262904345001996) (lf 136904298930389) (lf 136904298930389)) (lf 3457325)) (node (node (lf 18143888236565) (lf 7896161325630509187124) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1130491477332590612) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 118753161773078) (lf 123709890896033) (lf 123709890896033)) (lf 3375473)) (node (node (lf 55528894341157) (lf 1116992771199893558) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 1130511269750145062) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436039342) (lf 127554757722154) (lf 131957436039342) (lf 131957436039342)) (lf 1008923970718318603)))) (node (node (node (node (lf 548883) (lf 15704612970) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 14227767354) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 138001997414448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 7305793463174249873470) (lf 1007699) (lf 1007699))) (node (node (lf 112711552868493) (lf 7822230227550390878248) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 14227898452) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 855758700152012808) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 14295408787) (lf 7822338316140471222316) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399003) (lf 137998105485324) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305051) (lf 7674701295563557027852) (lf 15101305051) (lf 15101305051)) (lf 3408201)) (node (node (lf 2214846487) (lf 123157382692916) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 138002265882646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 1044939577489866778) (lf 61029808136231) (lf 61029808136231)) (lf 3473789))) (node (node (node (lf 1597603) (lf 774704904660156444) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 835642) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 972881981371777086) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 1044949475510583358) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 100066832859176) (lf 647215) (lf 647215)) (node (lf 3288703017) (lf 8634085150467459645526) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151126) (lf 7674701293364533772296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162391)) (node (node (lf 10256777044239291965446) (lf 11543543852) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341807) (lf 855758703843328008) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 7010483405318030360596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359063)) (node (node (lf 1318945) (lf 1116992771199549494) (lf 1318945) (lf 1318945)) (node (lf 1477229060987322376) (lf 1130525562596212762) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 131407546245347) (lf 1044953871543894048) (lf 131407546245347) (lf 131407546245347)) (lf 918833289358835764))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1008918473428697164) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 1130514570432561222) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 1071984267817238596) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 8634058103580927934504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4094074917) (lf 14630551642) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769431) (lf 8191327221019652587528) (lf 66526963769431) (lf 66526963769431)) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 100067638165556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441185969645944864) (lf 1130494775330652172) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690018385) (lf 720660604922314774) (lf 53332690018385) (lf 53332690018385)) (lf 3457381)) (node (node (lf 11476967587) (lf 963870382527004726) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 137999715532836) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177901) (lf 7231979452087373643814) (lf 16175177901) (lf 16175177901)) (lf 119855827861562))) (node (node (node (lf 756683911430455428) (lf 1053928081826037788) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898341) (lf 136353133035596) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 1130522267685158992) (lf 6107619411) (lf 6107619411)) (lf 2056427)) (node (node (lf 14026940553) (lf 810742497772208172) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 131956428636256) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570708) (lf 8191020978444014092300) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3424565)) (node (node (lf 10478020867438799962132) (lf 8855392017465150701620) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5704884293) (lf 137998641790996) (lf 5704884293) (lf 5704884293)) (node (lf 1013431976446263456) (lf 127556100014102) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3482023)) (node (node (lf 95119098552483) (lf 1116992771199909942) (lf 95119098552483) (lf 95119098552483)) (node (lf 1495239061920055308) (lf 1130522264866586662) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713616) (lf 1044939578563608618) (lf 202317723713616) (lf 202317723713616)) (lf 1117010364661170262)))) (node (node (node (node (lf 1204357) (lf 6346436651858344083484) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 1053962166686400570) (lf 100616656707747) (lf 100616656707747)) (node (lf 6376005711) (lf 138003608223792) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 8191237178713918963774) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552966797) (lf 810740298748952616) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 14227914836) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 7674539163777948139528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449)) (node (node (lf 14295474325) (lf 8265096202707324796972) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 16845283376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305045) (lf 8781505939988143390732) (lf 15101305045) (lf 15101305045)) (lf 3244363)) (node (node (lf 4228112411) (lf 1080962874132447284) (lf 4228112411) (lf 4228112411)) (node (lf 963883583311200390) (lf 16846225430) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 7010510433512864399392) (lf 136905372803241) (lf 136905372803241)) (lf 810733704162213916))) (node (node (node (lf 1409359877) (lf 7822230220953321111580) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 16643981370) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 138004280098878) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 8781623061066245931070) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 918826689671823400) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1080981565830103126) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 7305793433487435923464) (lf 135804250415303) (lf 135804250415303)) (lf 3293463)) (node (node (lf 14563844233) (lf 9150638997438796218412) (lf 14563844233) (lf 14563844233)) (node (lf 12819218590) (lf 1130517864806744072) (lf 12819218590) (lf 12819218590)) (node (lf 123710025195727) (lf 7010510426915794632724) (lf 123710025195727) (lf 123710025195727)) (lf 3359067)) (node (node (lf 15100813471) (lf 918834386387435574) (lf 15100813471) (lf 15100813471)) (node (lf 50033081294923) (lf 1130494776672829472) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962027) (lf 7231979450987862016036) (lf 131407411962027) (lf 131407411962027)) (lf 1008905281906409524))) (node (node (node (lf 7231862348606289805445) (lf 981870486714007580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 112157031956556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 972886379418288198) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 1044953874094030918) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 92365822656552) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751396) (lf 128657491050586) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120901717) (lf 5682263784414951669772) (lf 8120901717) (lf 8120901717)) (lf 3227943)) (node (node (lf 120407194837147) (lf 12080070708) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 999887084514967574) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408231)) (node (node (lf 12013854883) (lf 981884781036519478) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 1130517866685792292) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 1044939578295173158) (lf 62129856929895) (lf 62129856929895)) (lf 1105978))) (node (node (node (lf 614411) (lf 9150666010240467468316) (lf 614411) (lf 614411)) (node (lf 11068316686594672508964) (lf 9150548947436481200212) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916691) (lf 134705745428568) (lf 14295916691) (lf 14295916691)) (lf 2056413)) (node (node (lf 1812111379) (lf 819749694074175532) (lf 1812111379) (lf 1812111379)) (node (lf 135252682399922) (lf 835684) (lf 135252682399922) (lf 135252682399922)) (node (lf 50033349713947) (lf 7231817308207136849932) (lf 50033349713947) (lf 50033349713947)) (lf 3522875)) (node (node (lf 86322065875085) (lf 8265105214304626065460) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 1130517865612050452) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 972886377069330454) (lf 7181475939) (lf 7181475939)) (lf 3375481)) (node (node (lf 95119098552453) (lf 136351656640566) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886871749) (lf 855777395541000234) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192074449) (lf 891817184522125360) (lf 132507192074449) (lf 132507192074449)) (lf 1117012563684425818))))) (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 13690830906) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121510062301325) (lf 1130517867088445482) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506990739664) (lf 936856480001851440) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1155085) (lf 7822194198753371848744) (lf 1155085) (lf 1155085)) (node (lf 129753983303844) (lf 1008922871475208276) (lf 129753983303844) (lf 129753983303844)) (node (lf 14698569875) (lf 1130534363252768862) (lf 14698569875) (lf 14698569875)) (lf 3219847)) (node (node (lf 14161240211) (lf 918828887084318764) (lf 14161240211) (lf 14161240211)) (node (lf 3691421737) (lf 1117021358502264934) (lf 3691421737) (lf 3691421737)) (node (lf 122610245066907) (lf 7305631306099873546252) (lf 122610245066907) (lf 122610245066907)) (lf 3522881)) (node (node (lf 720662262378037388) (lf 117659824472116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561454579844) (lf 137999849668630) (lf 116561454579844) (lf 116561454579844)) (node (lf 55531981545509) (lf 7305631313796454940698) (lf 55531981545509) (lf 55531981545509)) (lf 3506553))) (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (node (lf 819750800968704134) (lf 1117015860944044090) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6375989319) (lf 882809988421550142) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 8191246185913173721150) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 7527091329569755938856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 7969741112153366380552) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 117108525670533) (lf 8855401020266358947884) (lf 117108525670533) (lf 117108525670533)) (node (lf 499765) (lf 1130484879457419272) (lf 499765) (lf 499765)) (node (lf 14832738461) (lf 1044953870201716748) (lf 14832738461) (lf 14832738461)) (lf 3178833)) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (node (lf 5436399625) (lf 1130496975293464602) (lf 5436399625) (lf 5436399625)) (node (lf 136355549880488) (lf 7305766425083811184672) (lf 136355549880488) (lf 136355549880488)) (lf 11275395112))) (node (node (node (lf 4630814725) (lf 9150395794262824747036) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 8855392030659290234956) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223437) (lf 936856482887630916) (lf 6510223437) (lf 6510223437)) (node (lf 2040053) (lf 1044943978355015748) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 8634031081983163662376) (lf 1695883) (lf 1695883)) (node (lf 12148170915) (lf 14362132566) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621101254) (lf 7674737322161552801800) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3490077)) (node (node (lf 14496727176) (lf 7822239241346715402292) (lf 14496727176) (lf 14496727176)) (node (lf 4228358177) (lf 1103463281961631756) (lf 4228358177) (lf 4228358177)) (node (lf 1008928926708973774) (lf 7969876226739257507860) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408225)) (node (node (lf 1335331) (lf 8043735279319965663286) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1130514567882424352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 7969876235535350530084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 12080734260))) (node (node (node (lf 1122439) (lf 8265096193911231774748) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438154) (lf 1080976068271980620) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1080978823360118928) (lf 1130534361642156102) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708437720) (lf 1044953874765119568) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 128654135607336) (lf 3288604689) (lf 3288604689)) (node (lf 4228309031) (lf 15033204832) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 666609713886167052) (lf 136904298930391) (lf 136904298930391)) (lf 3244331)) (node (node (lf 981870491076804746) (lf 8855355988668131672116) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624729795) (lf 134705744805900) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 127554489204758) (lf 123710025179345) (lf 123710025179345)) (lf 3441003)) (node (node (lf 29140078370853) (lf 100062404050998) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478159274122) (lf 137999849750566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436268750) (lf 1044957170481479718) (lf 131957436268750) (lf 131957436268750)) (lf 116557561512020)))) (node (node (node (node (lf 286731) (lf 136348770959462) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1053958868151468090) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1130534359763107882) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 127557845057584) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 9150359772062875484200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1053958868151599188) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 7969624018563054534664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3482023)) (node (node (lf 10182836931262867980292) (lf 1053936877918699564) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 434217) (lf 16643981414) (lf 434217) (lf 434217)) (node (lf 9224371956933029609626) (lf 7969759128750899150860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260743)) (node (node (lf 990879889489035404) (lf 1008905279289163828) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6912925767) (lf 138001460477974) (lf 6912925767) (lf 6912925767)) (node (lf 1603345245796859940) (lf 7231979445490303877146) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3391869))) (node (node (node (lf 1597579) (lf 7527046286976412385308) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 819258) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 936853183950094398) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 1044946176975650878) (lf 2023603) (lf 2023603))) (node (node (lf 253963) (lf 8264961092519480180776) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 972852292208689160) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 10256632915856606773254) (lf 9150593961442522431532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 53332690001999) (lf 7231817312605183361044) (lf 53332690001999) (lf 53332690001999)) (lf 3424597)) (node (node (lf 14966579355) (lf 981884780365168694) (lf 14966579355) (lf 14966579355)) (node (lf 5973254153) (lf 1130512368456482842) (lf 5973254153) (lf 5973254153)) (node (lf 58830516477995) (lf 1044939577892519968) (lf 58830516477995) (lf 58830516477995)) (lf 1053936880133685292))) (node (node (node (lf 13221568645) (lf 7822239228152575868956) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 117661435084876) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223377) (lf 1130525565414785092) (lf 6510223377) (lf 6510223377)) (node (lf 8121147495) (lf 8191327254005001420868) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 963862685945610280) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 7969903241739952013320) (lf 5973401685) (lf 5973401685)) (lf 3244321)) (node (node (lf 50031738724379) (lf 819754094939258932) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 1130491476795719692) (lf 499761) (lf 499761)) (node (lf 1008928926440472734) (lf 1044953870738587668) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375461)) (node (node (lf 3422871587) (lf 9150539923744552026166) (lf 3422871587) (lf 3422871587)) (node (lf 129206509478091) (lf 1130534359092019232) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 1071984265669754916) (lf 15906726093) (lf 15906726093)) (lf 12214919222))) (node (node (node (lf 9740061023700435124228) (lf 85768752889884) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 128656551526476) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 138004280197194) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 1071984269159415896) (lf 1007723) (lf 1007723))) (node (node (lf 10805715085) (lf 7896017206044386557996) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 8855491120846208843872) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 7453151215494289850380) (lf 15101272277) (lf 15101272277)) (lf 3522861)) (node (node (lf 18143888236557) (lf 8265096207105371308084) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1130493676355878932) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764496) (lf 891817184522125334) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408241)) (node (node (lf 88253503491431971867082756) (lf 12214632502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1130512369261789222) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344681134) (lf 7231979454286396899370) (lf 131407344681134) (lf 131407344681134)) (lf 1008923973604081750)))) (node (node (node (node (lf 548899) (lf 16107233392) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 1008923970718318650) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 138002265882672) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 7453367415764194721854) (lf 1007667) (lf 1007667))) (node (node (lf 95118293049477) (lf 7896017203845363302440) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1053958868151615572) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 891787497707847688) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 99516339626131) (lf 9150503889449974857772) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115739) (lf 16845283350) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853205) (lf 7969849200743446724620) (lf 14832853205) (lf 14832853205)) (lf 3457353)) (node (node (lf 4228128799) (lf 98962892423220) (lf 4228128799) (lf 4228128799)) (node (lf 113263053914246) (lf 138002668584982) (lf 113263053914246) (lf 113263053914246)) (node (lf 13208400242012121219142) (lf 7674728324857902694426) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 9150359765465805717532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1080992560946430010) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 1130522266477199422) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 8781587032269226901566) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1008898681950650408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703085) (lf 9150593984532266614870) (lf 7583703085) (lf 7583703085)) (node (lf 103367511405016791359471638) (lf 7969849198544423469064) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 1053936877919060012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732412989545260630046) (lf 1130507969201946632) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 7231844334202947633172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408215)) (node (node (lf 6509830173) (lf 12214288438) (lf 6509830173) (lf 6509830173)) (node (lf 1477229061658427400) (lf 138004279803930) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 131407546245291) (lf 1044957170078826528) (lf 131407546245291) (lf 131407546245291)) (lf 954862086377865268))) (node (node (node (lf 11074183301) (lf 918820090991296540) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1008918473562914892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595533) (lf 936857582399258694) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 7969930297422576746566) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 119858042454056) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 1117012562409209946) (lf 3557072917) (lf 3557072917)) (node (lf 8120901719) (lf 1044953869933281288) (lf 8120901719) (lf 8120901719)) (lf 3309861)) (node (node (lf 85232590831888008332066826) (lf 954862082686664756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 855768595756695574) (lf 53332690018337) (lf 53332690018337)) (lf 3506533)) (node (node (lf 12013838499) (lf 8855401025763917086774) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 1130507971080994852) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 7305766428382346068006) (lf 15906480301) (lf 15906480301)) (lf 119856096297018))) (node (node (node (lf 106507) (lf 1116978477548748828) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8265105231896812109908) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 1130525566220091472) (lf 14430150867) (lf 14430150867)) (lf 2056411)) (node (node (lf 14027071633) (lf 8633886968994110799916) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322663) (lf 136354475212896) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 1044916486805815308) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 10478020867438799962124) (lf 9150539922645040398388) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6778626117) (lf 1130507970007253012) (lf 6778626117) (lf 6778626117)) (node (lf 1013430876934635680) (lf 891820483057057814) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359091)) (node (node (lf 99517145063587) (lf 12214648886) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 1130525563401519142) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723713584) (lf 8781505956480817807402) (lf 202317723713584) (lf 202317723713584)) (lf 14362001419)))) (node (node (node (node (lf 1335429) (lf 6641584557038233780252) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 1080983764853276730) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449747535) (lf 16443572272) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 1044942878440718398) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 8855247895680004816936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 9150639019429028773972) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 7010483398720960593928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 12147925125) (lf 954857685714108460) (lf 12147925125) (lf 12147925125)) (node (lf 499771) (lf 138001997799494) (lf 499771) (lf 499771)) (node (lf 15101305037) (lf 7305793435686459179020) (lf 15101305037) (lf 15101305037)) (lf 3342667)) (node (node (lf 6375596059) (lf 1116991671688282164) (lf 6375596059) (lf 6375596059)) (node (lf 5436399685) (lf 138004682096662) (lf 5436399685) (lf 5436399685)) (node (lf 16644964585) (lf 855771894291759136) (lf 16644964585) (lf 16644964585)) (lf 1116978478823964700))) (node (node (node (lf 2483101701) (lf 7896017197248293535772) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 8265096220299510841420) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 1130534361105285182) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1044957172092092478) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 7896161319033439420456) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 1117010363385938006) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 7674728314962298044424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195163)) (node (node (lf 14563942537) (lf 128654404042796) (lf 14563942537) (lf 14563942537)) (node (lf 105015575691422) (lf 1103500665089097736) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162959) (lf 972858889278455828) (lf 123710025162959) (lf 123710025162959)) (lf 3391835)) (node (node (lf 10805813393) (lf 8855355989767643299894) (lf 10805813393) (lf 10805813393)) (node (lf 58829979623499) (lf 1130496975696117792) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 7674701308757696561188) (lf 131407411765419) (lf 131407411765419)) (lf 1080962875944468532))) (node (node (node (lf 73735) (lf 1080949679992553500) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 1053954470105088076) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178579089) (lf 1130522267014070342) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147481) (lf 8781623065464292442182) (lf 8121147481) (lf 8121147481))) (node (node (lf 5435957261) (lf 1116985074618499112) (lf 5435957261) (lf 5435957261)) (node (lf 134152566751380) (lf 131956025983066) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120967257) (lf 5903624713299868942348) (lf 8120967257) (lf 8120967257)) (lf 3260711)) (node (node (lf 120407194820755) (lf 7822338320538517733428) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 1130512367516958732) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 855775192826560534) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424615)) (node (node (lf 12013887651) (lf 119858981978166) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1130525563267301412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 7674728331454972461094) (lf 61030076833871) (lf 61030076833871)) (lf 1138746))) (node (node (node (lf 1155211) (lf 131951865233436) (lf 1155211) (lf 1155211)) (node (lf 11068316686594672508940) (lf 117661971955796) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698602707) (lf 127557845344344) (lf 14698602707) (lf 14698602707)) (lf 1941725)) (node (node (lf 1812127763) (lf 7896026213243641315372) (lf 1812127763) (lf 1812127763)) (node (lf 135252212596902) (lf 1117021358502264932) (lf 135252212596902) (lf 135252212596902)) (node (lf 12765696389844703002698) (lf 7305604284502109274124) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277119)) (node (node (lf 88521223348365) (lf 963869283015376948) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 1130525562193559572) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 127557845057558) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 99517145063557) (lf 954875276826345530) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713566560397) (lf 1130507971483648042) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 972881979022753840) (lf 132507057856721) (lf 132507057856721)) (lf 14630838362))))) (node (node (node (node (node (lf 286725) (lf 136348770959460) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 1008922871206674490) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793800333) (lf 1130522265135022122) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 972885277557686320) (lf 974965) (lf 974965))) (node (node (lf 42334217805837) (lf 7895981175048344272936) (lf 42334217805837) (lf 42334217805837)) (node (lf 129753983303820) (lf 8634085149367948017748) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972369477) (lf 130857453920366) (lf 48933972369477) (lf 48933972369477)) (lf 3252619)) (node (node (lf 945853788618653843) (lf 981879282807029804) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 450601) (lf 15704342630) (lf 450601) (lf 450601)) (node (lf 122610245001371) (lf 7969714092754625363980) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 990879889489084564) (lf 981883681524891700) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 116561924366468) (lf 138000118136854) (lf 116561924366468) (lf 116561924366468)) (node (lf 1603345245797105732) (lf 7969714100451206758426) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3187075))) (node (node (node (lf 1597575) (lf 6641602571436743295004) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 15033172026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 1130511271360757822) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1044943977952362558) (lf 2056439) (lf 2056439))) (node (node (lf 139271) (lf 7822239234749645635624) (lf 139271) (lf 139271)) (node (lf 16040452267) (lf 981902373222563926) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 882780298319101960) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 117110136348821) (lf 8634058105779951190060) (lf 117110136348821) (lf 117110136348821)) (node (lf 499757) (lf 137997836271624) (lf 499757) (lf 499757)) (node (lf 8265136760400524181660) (lf 1071984264059142156) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244369)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (node (lf 5973270537) (lf 137999044444186) (lf 5973270537) (lf 5973270537)) (node (lf 1925227) (lf 7674701306558673305632) (lf 1925227) (lf 1925227)) (lf 11274616843))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 9150539935839179931724) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965261) (lf 1130517868833275972) (lf 7583965261) (lf 7583965261)) (node (lf 2007253) (lf 8781541999571487998020) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 9150539916047970631720) (lf 1302663) (lf 1302663)) (node (lf 12148170899) (lf 9150639020528540401750) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 7969885227341442498568) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522845)) (node (node (lf 14496825480) (lf 7896026217641687826484) (lf 14496825480) (lf 14496825480)) (node (lf 516145) (lf 1130484879725854732) (lf 516145) (lf 516145)) (node (lf 8265145767599913156766) (lf 7969885233938512265236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440993)) (node (node (lf 2617548835) (lf 8265096208204882935862) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 1130517866417356832) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224435015574619766954) (lf 7969885242734605287460) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 954863185889493046))) (node (node (node (lf 1368199) (lf 9150539909450900865052) (lf 1368199) (lf 1368199)) (node (lf 1053936882281627786) (lf 1117004865827815500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8855446076609906966672) (lf 1130517869235929162) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1121531563521933528) (lf 1044957173300052048) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5436088337) (lf 9150666016837537234984) (lf 5436088337) (lf 5436088337)) (node (lf 4228309015) (lf 1053965465221382240) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 7010429357724455305228) (lf 15101272279) (lf 15101272279)) (lf 3260715)) (node (node (lf 981871590588432522) (lf 9150503893848021368884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 1130534357749841932) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 104457765781526) (lf 123710025179297) (lf 123710025179297)) (lf 3285391)) (node (node (lf 55528357437477) (lf 1053942375477182518) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 855775196920397862) (lf 1679437) (lf 1679437)) (node (lf 131957436268718) (lf 1071984265803972646) (lf 131957436268718) (lf 131957436268718)) (lf 1080980468130512980)))) (node (node (node (node (lf 548875) (lf 1106022) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 1080980466318344250) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854109071898132620) (lf 138001460478000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 127558247759920) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 94569274638376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 1080980466318475348) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 1044916486537379848) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3514795)) (node (node (lf 10537312403) (lf 1080958476085575724) (lf 10537312403) (lf 10537312403)) (node (lf 991285) (lf 136355146301546) (lf 991285) (lf 991285)) (node (lf 9224362949183415074970) (lf 972854491231944716) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293511)) (node (node (lf 1302559) (lf 1008905279423381556) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 138001863180310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365607) (lf 7969849208440028119066) (lf 61029808365607) (lf 61029808365607)) (lf 3416479))) (node (node (node (lf 1335443) (lf 7822194192156302082076) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 128649974825018) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 1130517868430622782) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 7969930293024530235454) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 819747497869492264) (lf 385055) (lf 385055)) (node (lf 1071961176664260774) (lf 1008923970986836054) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65427317907479) (lf 7231979435594699227144) (lf 65427317907479) (lf 65427317907479)) (lf 3326223)) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1130496974085505032) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 7305604288900155785236) (lf 53332690001951) (lf 53332690001951)) (lf 3473749)) (node (node (lf 14966841503) (lf 100062269489206) (lf 14966841503) (lf 14966841503)) (node (lf 5973352457) (lf 1130514567479771162) (lf 5973352457) (lf 5973352457)) (node (lf 13355992209000575549482) (lf 8781505950983259668512) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 7896026204447548293148) (lf 10000375941) (lf 10000375941)) (node (lf 127554691563656) (lf 9150566957436944203852) (lf 127554691563656) (lf 127554691563656)) (node (lf 7583965201) (lf 138004280148036) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 1044953873959813188) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 8855401018067335692328) (lf 1695903) (lf 1695903)) (node (lf 3557187621) (lf 123159932829786) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882133) (lf 7969930263337716285448) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 50031738740763) (lf 819754095073476660) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 738667312957390860) (lf 499745) (lf 499745)) (node (lf 1004422578034032798) (lf 1044957169273520148) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391845)) (node (node (lf 6644097059) (lf 116560447045686) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 1130494776941264932) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 855775192826642470) (lf 15906726061) (lf 15906726061)) (lf 12214255627))) (node (node (node (lf 11342520453) (lf 1080949679992897564) (lf 11342520453) (lf 11342520453)) (node (lf 33538393350187) (lf 9150666036628746534988) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 1130534361910591562) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 1071984269562069086) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 8043591158634331406380) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 128657893703776) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 7674512144379207122956) (lf 16711885013) (lf 16711885013)) (lf 3178801)) (node (node (lf 15944730714125) (lf 954862083760619572) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1130494775867523092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 972881979022753814) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3441009)) (node (node (lf 88255274378863047984037892) (lf 1053942375477198902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061920104516) (lf 1130514568285077542) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 7674701312056231444522) (lf 1974385) (lf 1974385)) (lf 117654589980683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644104312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1117010363385823290) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 138002668585008) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 7674728344649111994430) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 8043591156435308150824) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 1080980466318491732) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 972852292208476168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227913)) (node (node (lf 117110136283283) (lf 112161729380396) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 137999045009434) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 8191210129628363997196) (lf 14832853197) (lf 14832853197)) (lf 3490121)) (node (node (lf 6375612447) (lf 1080962874132430900) (lf 6375612447) (lf 6375612447)) (node (lf 117661100425350) (lf 138003205521430) (lf 117661100425350) (lf 117661100425350)) (node (lf 13208400242012121219110) (lf 7674737332057157451802) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539325))) (node (node (node (lf 1089541) (lf 6715425576528734748700) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 15704342586) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 1130525565012131902) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8191327250706466537534) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 11274764328) (lf 1187979) (lf 1187979)) (node (lf 7583703081) (lf 123159664394326) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 1044939576281907208) (lf 119311441748167) (lf 119311441748167)) (lf 3227927)) (node (node (lf 10805747849) (lf 1116987273641771052) (lf 10805747849) (lf 10805747849)) (node (lf 12819284142) (lf 882780302010253320) (lf 12819284142) (lf 12819284142)) (node (lf 12913148743045081579550) (lf 7305631310497920057364) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424599)) (node (node (lf 10625756950164884652048) (lf 7822338321638029361206) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1477229061658411016) (lf 1130534358689366042) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 130307900334283) (lf 7969759141945038684196) (lf 130307900334283) (lf 130307900334283)) (lf 963869285632622644))) (node (node (node (lf 13221666949) (lf 954848888547131420) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 9150593979034708475980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 1130517868967493702) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 1044949476047454278) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 9150593959243499175976) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 14630568026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288981) (lf 1071984263790706696) (lf 6510288981) (lf 6510288981)) (lf 3162407)) (node (node (lf 85232590957989897477251082) (lf 981883680853540916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 137998104920076) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 87964151709718) (lf 53332689952801) (lf 53332689952801)) (lf 3539301)) (node (node (lf 15235063971) (lf 9150548930943806783542) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 1130512369127571492) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080994218401956012) (lf 7969849215037097885734) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 131950724382778))) (node (node (node (lf 221195) (lf 10469818396) (lf 221195) (lf 221195)) (node (lf 33538393350181) (lf 963886875201421396) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 127557308473424) (lf 14698586323) (lf 14698586323)) (lf 208915397509180)) (node (node (lf 1204243) (lf 9150395803058917769260) (lf 1204243) (lf 1204243)) (node (lf 104465887019174) (lf 128649974825060) (lf 104465887019174) (lf 104465887019174)) (node (lf 52232909905947) (lf 8781316788803793485836) (lf 52232909905947) (lf 52232909905947)) (lf 3359035)) (node (node (lf 88521223397525) (lf 116560312827956) (lf 88521223397525) (lf 88521223397525)) (node (lf 6778691653) (lf 1130512368053829652) (lf 6778691653) (lf 6778691653)) (node (lf 1859683) (lf 936856480001851414) (lf 1859683) (lf 1859683)) (lf 3506547)) (node (node (lf 99517413499043) (lf 128655075131446) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301387) (lf 1130534359494672422) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317723467824) (lf 7674728333653995716650) (lf 202317723467824) (lf 202317723467824)) (lf 1053962168901124186)))) (node (node (node (node (lf 1597573) (lf 8264898035527627112476) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 1117012562409111610) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302214727) (lf 15570264112) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 8781532989073698357310) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 9150395800859894513704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 7969732104954111623176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195149)) (node (node (lf 14295408773) (lf 954857685848326188) (lf 14295408773) (lf 14295408773)) (node (lf 4094124085) (lf 138002266234954) (lf 4094124085) (lf 4094124085)) (node (lf 15101304989) (lf 7969876222341210996748) (lf 15101304989) (lf 15101304989)) (lf 3391821)) (node (node (lf 4228112407) (lf 12080431156) (lf 4228112407) (lf 4228112407)) (node (lf 5973270597) (lf 1130491477735243802) (lf 5973270597) (lf 5973270597)) (node (lf 136355549880488) (lf 891800691847594016) (lf 136355549880488) (lf 136355549880488)) (lf 774711504212951080))) (node (node (node (lf 4630585349) (lf 810733701544968220) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 954875277900152908) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 891820486613844036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958565) (lf 1071984267414585406) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 8265096200508301541416) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 14362116182) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176198) (lf 7969876220142187741192) (lf 999917878962176198) (lf 999917878962176198)) (lf 3244315)) (node (node (lf 10738630792) (lf 9150666019036560490540) (lf 10738630792) (lf 10738630792)) (node (lf 105015575691422) (lf 1130522262853320712) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162911) (lf 7231979442191768993812) (lf 123710025162911) (lf 123710025162911)) (lf 3277151)) (node (node (lf 15100813469) (lf 9150503894947532996662) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 137999447097376) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 7969849213937586257956) (lf 129207851638955) (lf 129207851638955)) (lf 1116991672963498036))) (node (node (node (lf 188423) (lf 1116978477548388380) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 1080976068271964236) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353681) (lf 1130525565549002822) (lf 132506252353681) (lf 132506252353681)) (node (lf 1693419988264583256) (lf 1044957172628963398) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 11275108392) (lf 2214731785) (lf 2214731785)) (node (lf 1098977826827436180) (lf 136354072559706) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 6051198665889813790732) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 711654513434574986) (lf 7896125296833490157620) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 1130517865075179532) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 891803990382395414) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457383)) (node (node (lf 15235113123) (lf 1008906378800791606) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 127554355683364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143398363182) (lf 7969876236634862157862) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1117004867103031372))) (node (node (node (lf 1269899) (lf 136349911810076) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8265123246295321624660) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 138004280311896) (lf 14430134467) (lf 14430134467)) (lf 137455329968348)) (node (node (lf 10403094675) (lf 819749696892747820) (lf 10403094675) (lf 10403094675)) (node (lf 135252682399910) (lf 15704342628) (lf 135252682399910) (lf 135252682399910)) (node (lf 12765696389844703002650) (lf 7969687071156861091852) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3350935)) (node (node (lf 121506840682645) (lf 963869283149594676) (lf 121506840682645) (lf 121506840682645)) (node (lf 116561924366530) (lf 137999044263958) (lf 116561924366530) (lf 116561924366530)) (node (lf 15772442819) (lf 130857453862934) (lf 15772442819) (lf 15772442819)) (lf 3424633)) (node (node (lf 99517413499013) (lf 981896874993221690) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301381) (lf 1130511270018580522) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507124990184) (lf 127556100014128) (lf 132507124990184) (lf 132507124990184)) (lf 123154631278688))))) (node (node (node (node (node (lf 548869) (lf 1106020) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 116554944118842) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 1130525563669954602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007735) (lf 972886377069330480) (lf 1007735) (lf 1007735))) (node (node (lf 80999653353768227677749252) (lf 774711501729923112) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 9150593983432754987092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 138004683096174) (lf 46734814781461) (lf 46734814781461)) (lf 3318163)) (node (node (lf 1220629) (lf 94564711350316) (lf 1220629) (lf 1220629)) (node (lf 991287) (lf 1117024657037197414) (lf 991287) (lf 991287)) (node (lf 9224371956933029675210) (lf 7969732107153134878732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591)) (node (node (lf 990879889489084556) (lf 981883681659109428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 16844718102) (lf 1630279) (lf 1630279)) (node (lf 1603345245797105700) (lf 7010510430214329516058) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3219847))) (node (node (node (lf 1204363) (lf 6715389547731715719196) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 131948912345146) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 1130512370872401982) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8781541996272953114686) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 7896026211044618059816) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8634058128869695373398) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 891787497708060680) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 117110136283269) (lf 1008900881376870444) (lf 117110136283269) (lf 117110136283269)) (node (lf 499741) (lf 1130491476527284232) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 855765297221779476) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 14966595743) (lf 918834384642457654) (lf 14966595743) (lf 14966595743)) (node (lf 5973352517) (lf 1130507970409906202) (lf 5973352517) (lf 5973352517)) (node (lf 61030076801099) (lf 7969849211738563002400) (lf 61030076801099) (lf 61030076801099)) (lf 810742500255236140))) (node (node (node (lf 10000343173) (lf 819740897981153308) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580068) (lf 116561923440716) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192781) (lf 972885279906660420) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 7969930296323065118788) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 116559507521576) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 128657222615126) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1044943974328483848) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 118757994430600) (lf 8043600170231632674868) (lf 118757994430600) (lf 118757994430600)) (node (lf 516129) (lf 137998104707084) (lf 516129) (lf 516129)) (node (lf 1008928926708973726) (lf 1044943975133790228) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490145)) (node (node (lf 2885984291) (lf 954863183272247350) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 1130525562998865952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444022773874507946) (lf 8191327236412815376420) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 963870384875814966))) (node (node (node (lf 1630343) (lf 9150548916650155622428) (lf 1630343) (lf 1630343)) (node (lf 1053937981793255562) (lf 13691043916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670224) (lf 1130522267282505802) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905574121688) (lf 1071984268622544976) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 5436219409) (lf 136350717116456) (lf 5436219409) (lf 5436219409)) (node (lf 3691307031) (lf 1117015860944093280) (lf 3691307031) (lf 3691307031)) (node (lf 16711885015) (lf 7231790286609372577804) (lf 16711885015) (lf 16711885015)) (lf 3309867)) (node (node (lf 1286173) (lf 112162266251316) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 137998641578004) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 108856349163542) (lf 123710025113761) (lf 123710025113761)) (lf 3309935)) (node (node (lf 55528894308389) (lf 1080963973644058678) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 1130507971215212582) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 972870983906361386) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1117009265149542484)))) (node (node (node (node (lf 286739) (lf 1117021359777448042) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1117009263874179130) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 138001863180336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007715) (lf 130857453862960) (lf 1007715) (lf 1007715))) (node (node (lf 95118293082253) (lf 6715425583125804515368) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 1117009263874310228) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486509076) (lf 74770012094472) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3383707)) (node (node (lf 12147925139) (lf 11543199788) (lf 12147925139) (lf 12147925139)) (node (lf 991273) (lf 136355548954736) (lf 991273) (lf 991273)) (node (lf 9224371956382669815962) (lf 7231979437793722482700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342663)) (node (node (lf 2214846491) (lf 9150593965840568942644) (lf 2214846491) (lf 2214846491)) (node (lf 118211393151171) (lf 138001997414422) (lf 118211393151171) (lf 118211393151171)) (node (lf 65428391780391) (lf 8191210137324945391642) (lf 65428391780391) (lf 65428391780391)) (lf 3441021))) (node (node (node (lf 1597587) (lf 774704904525938716) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 136347495743546) (lf 3288670247) (lf 3288670247)) (node (lf 16040730831) (lf 972881980969123902) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 8191291221909447508030) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 9150404808059149271080) (lf 647199) (lf 647199)) (node (lf 3288719401) (lf 1008923971121053782) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151174) (lf 7305766411889671651336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195157)) (node (node (lf 10256777044238822162438) (lf 1116987273641754668) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228341815) (lf 137997836484616) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 7969687075554907602964) (lf 52232909938767) (lf 52232909938767)) (lf 3490133)) (node (node (lf 999903581619609754) (lf 1053942375476838454) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1477229061658427460) (lf 1130517866014703642) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 13355992207350703931434) (lf 1044949473497317408) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 98965375107124))) (node (node (node (lf 11074117765) (lf 819740900799725596) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 1130534361507938372) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 8781623064364780814404) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 117659019165736) (lf 1695919) (lf 1695919)) (node (lf 3557187605) (lf 1080983764853358682) (lf 3557187605) (lf 3557187605)) (node (lf 6510288983) (lf 1044949471886704648) (lf 6510288983) (lf 6510288983)) (lf 3178789)) (node (node (lf 50031738707987) (lf 9150404814656219037748) (lf 50031738707987) (lf 50031738707987)) (node (lf 401441) (lf 1130493675819008012) (lf 401441) (lf 401441)) (node (lf 1843297) (lf 1071984264596013076) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 11208532131) (lf 8265105215404137693238) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 1130496975964553252) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 972868784883105830) (lf 16175177933) (lf 16175177933)) (lf 116557561364538))) (node (node (node (lf 11342585993) (lf 10469802012) (lf 11342585993) (lf 11342585993)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 972891876976427088) (lf 6107603027) (lf 6107603027)) (lf 1007675)) (node (node (lf 10805715081) (lf 810742497637990444) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 9150666047623862812768) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 7969660049559096819724) (lf 16711950553) (lf 16711950553)) (lf 3211569)) (node (node (lf 18143888187405) (lf 954862083894837300) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1130496974890811412) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 999903577189629974) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457393)) (node (node (lf 88255274414894044227608580) (lf 1080963973644075062) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1495239061920104460) (lf 1130517866820010022) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 7969849217236121141290) (lf 62129856716849) (lf 62129856716849)) (lf 1080981567642140758)))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 1138821) (lf 1138821)) (node (lf 96218610196643) (lf 14362001466) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436465223) (lf 138003205521456) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 7969876249829001691198) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 8264952085320225423400) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1117009263874326612) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 7305604282303086018568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260681)) (node (node (lf 12147990677) (lf 7896161321232462676012) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550665770) (lf 138000118751274) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853149) (lf 1044939576550342668) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 2080595991) (lf 12080414772) (lf 2080595991) (lf 2080595991)) (node (lf 117661570228358) (lf 138003608223766) (lf 117661570228358) (lf 117661570228358)) (node (lf 13208400238163494748198) (lf 7969885237237047148570) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3383707))) (node (node (node (lf 872488965) (lf 810733698726395932) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 16107044922) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 127556100513854) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1044953873557159998) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 7822338313941447966760) (lf 1187975) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 1053959967663226966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 8781505937789120135176) (lf 122610110881991) (lf 122610110881991)) (lf 3277079)) (node (node (lf 14563942549) (lf 11543560236) (lf 14563942549) (lf 14563942549)) (node (lf 12819284126) (lf 891787501265010696) (lf 12819284126) (lf 12819284126)) (node (lf 123710025195735) (lf 7969714097152671875092) (lf 123710025195735) (lf 123710025195735)) (lf 3490135)) (node (node (lf 10805829789) (lf 918834386253217846) (lf 10805829789) (lf 10805829789)) (node (lf 1663051) (lf 1130493677161185312) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 972867685371478052) (lf 131407411962059) (lf 131407411962059)) (lf 981883684142137396))) (node (node (node (lf 13221798021) (lf 963856087936090140) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 123158993305676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132506252353741) (lf 972886379015635014) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577650871) (lf 8191327255104513048646) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 8855491117547673960538) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 666609712141336588) (lf 66526963769429) (lf 66526963769429)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 1080962874132086836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 855760903269236748) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 855771894291628054) (lf 53332287299617) (lf 53332287299617)) (lf 3359079)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 1130514568150859812) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 8191210143922015158310) (lf 1957999) (lf 1957999)) (lf 136348770959418))) (node (node (node (lf 352267) (lf 128653330300956) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 8634040113371674230868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1130534362313244752) (lf 14295916739) (lf 14295916739)) (lf 2056429)) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 136347495743588) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 7010456379322219577356) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 88521223397517) (lf 8043744285419708792884) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1130514567077117972) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 972885277557686294) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 138000118186026) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107241) (lf 882809985133166640) (lf 132507192107241) (lf 132507192107241)) (lf 1080983766665396314)))) (node (node (node (node (lf 1138823) (lf 756690506016423964) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 14630469690) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6375989323) (lf 16846225456) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 7674737351848366751806) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 98967321215016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 9150666041026793046100) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 7010510420318724866056) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 14295670933) (lf 9150539918246993887276) (lf 14295670933) (lf 14295670933)) (node (lf 4094124077) (lf 138003608412254) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 7969885229540465754124) (lf 14832804045) (lf 14832804045)) (lf 3457357)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 1130493676758532122) (lf 4765294601) (lf 4765294601)) (node (lf 16108036264) (lf 972865486348222496) (lf 16108036264) (lf 16108036264)) (lf 810740301231980584))) (node (node (node (lf 1409392645) (lf 810733701679185948) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 954875278034370636) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 1130512371275055172) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 7674737355146901635140) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 954855486690852904) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 1080981565830119510) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621101266) (lf 1044942874816839688) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3293467)) (node (node (lf 118757994430600) (lf 136350985551916) (lf 118757994430600) (lf 118757994430600)) (node (lf 516157) (lf 1130525561388253192) (lf 516157) (lf 516157)) (node (lf 122610245099727) (lf 7969849205141493235732) (lf 122610245099727) (lf 122610245099727)) (lf 3318163)) (node (node (lf 15100813457) (lf 112162400469046) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607107) (lf 1130507970812559392) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234498250) (lf 1044939578160955428) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 12080701492))) (node (node (node (lf 319495) (lf 10469457948) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 13691027532) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069898670284) (lf 127556637384774) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905775456473) (lf 1071984267951456326) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473609) (lf 11275124776) (lf 3288473609) (lf 3288473609)) (node (lf 134152566636692) (lf 1080987063388242016) (lf 134152566636692) (lf 134152566636692)) (node (lf 136903762043093) (lf 6124985642184786214924) (lf 136903762043093) (lf 136903762043093)) (lf 3326247)) (node (node (lf 8043492070650799079562) (lf 8043699249423435006004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 1103500665357533196) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 972868784883023894) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 9150593966940080570422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 1130534359360454692) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090831) (lf 7969885243834116915238) (lf 132507192090831) (lf 132507192090831)) (lf 963886877818667092))) (node (node (node (lf 1400971) (lf 6641602578033813061672) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 9150566961834990714964) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1130534362850115672) (lf 14430134419) (lf 14430134419)) (lf 3187075)) (node (node (lf 14161191059) (lf 8633895976193365557292) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 16107044964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610379350219) (lf 7010483400919983849484) (lf 122610379350219) (lf 122610379350219)) (lf 3375425)) (node (node (lf 121506840682637) (lf 8855401024664405458996) (lf 121506840682637) (lf 121506840682637)) (node (lf 954875284410613892) (lf 137999446966294) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 7010483408616565243930) (lf 15772442787) (lf 15772442787)) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 1053954470104891450) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323589) (lf 1130512369530224682) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507124990160) (lf 1071961172301299760) (lf 132507124990160) (lf 132507124990160)) (lf 1080987065200279648))))))
set_option maxRecDepth 524288 in
private def p29647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcda78cc6730ce210842128b4998263b1c60846839d8e3172052c0a51e8e3c641538f1b0d062d4c7b18b489733017479d4b4997ee03640398293054e2eec19c818d035a06a45c28c0717322e8a341cf1b014a3d1c153807705323ccc7b9833506720b840c681ad03522d247af842701b209bc7b0805d053201dc05986a70d0a1ad4095868301f62ec2341c05d0ce619c40958131001e03ec255868317563b1c5d64b4996962d1c5b08b4901c601742138f589ee70a9c7b1467f80ba037c11d80b30d461a9c33f86850d221ad47b8c06b000604aa7b7c0491d393db602480709ed71a747b3c7870ddd3cce78d80a5054e2d547998f63834a0ce27acc0fb1e753cf6040842901a13cce14c8077054e2ef419c80d7031a06b40d48b8718322e945ccc42702d63cca052c0a5054e01ec7ac8f1b1e7a06340d681a9034a0cd41708f63047a08fc5cc8c81084e2dac02e8f67177a2e945fb8b2f01f60a6406e8f3a9ed33d740594f6796d60a4c1a7805d173a2c9c07d80df1e773cec0594f658eee1ad27b1c1cf043f019410f4f61869e2dfa7afc34f178d3d7635a8f5b8eee1a9a79dc6a91e233afc0954bb7844e087a5cfcb9f1762067c5be4b9f832e066c5cb4b6b80ea01dc5d140a5854e029419c492580f605ec78848d18f0a1ac2052c677054e01ec7ac828300ca3c6c05c818d035a06a40d2892500ee0a6446880a5044e3cec7ad48d197a22e045cf8bb717b6038c2138f3300f6059c0b4809b009a2daa052cf1b054e01ec7ac8925053201dc0d281a9035a063405c8677050619cc33880a5177a2e945c38c19084e3d3c5978045013e026c0b38f3301ca30541fb8c130b5213dc4688241183d3cce02e8f329e9f017401d80dd1e2701ac0598f130d21029678d82a700f63d6449281c7034a06a40d6818d019a19dc141826b014a0cd41708f4e814b01ec3398671014a038c0738683178a3c845e14f4f853201dc3398671069e2e745bf8bc701f60174213868301662f0c3538ec70d0a2f0435a84ab026524960d281a9035a06345fb8ba3170a301c5dd829300ea03ec02e842701c602cc35386850d6a3d3c19a4683853201dc3398671084216a449282550dc21a0c35280b301c62e7427b8bc69eb708d411c8b2e9eb319c40eb82669eaf0a8c19c4f55851e017c05986a70d0a0cd436c82e1041d3d4e17083349ea3089c10e8f4f85c204aa78dcf27034a3c6c5e54f4d832e04aa7a5c1771e713d2601c806a8dab1e1436a4f478cee19c4142828900fe0a8c7a14f4585123d0e0e882669e0b02e47824f418ce619c476383fb07ee318c627839b18ed3cfe3c386a49e7b0a9c19c4f3b808a01c279cc6731e6f01f40b04f0b8c62189403282fb1e153cd633f869100d53cce07d80b30d461a94353867f0d061a1436386bb0d6a06d40a9852902593cc60d48f009e5f083c796c6b70eca1b6a795c12b00d63ca635887850d213c9e19c8f25854e3c8e19b83349e3319c403f8f189e430fdc1ef4eb581023ad278fc05d02551a1e34386dc8ec31e343b04f1d8dba02cc34386aa9e370d3c6104f198546098a104c1bd0a910806100801b04113c5e0e4820e9e2b02cc3768f138f0a1a8a788c04d01353c3e33986710846107c786cc631d8e31b2785c0c5018e0cf2784c0b901760cf2783c065054e073c10f476f8be61a2e345876e9e0b02ec19c4f0380963a5a780c6731dff01f40b24efd8c5e18941c98395086e12fa19bc6310c4a0bea19ac33701960cd277dc671055617ac06683389df310bc2f544df8c8a137c3314ef789da3b32346c68d0f053bd6322867c9de7192c32e4ef1829605c2777c65d0c763bb6344877a9dd706ec0c54ee9822e3b7e3238ede9dcf03cc0e0468f8d1e3b963c486749dc73b642ac4ee18ca20e2c2574edf85820b6a769c1ad1daa0ce23c5c6750aba3b4c3c54edd8caa3b3276dc55b1db31d0c344c6890f1619d237fc68f0dfd3b5e321847309be049424b4ed5819e152a769c78d0e853b46322847309c2148408c84969d9f194c2738ecd8c86198a395c77f0e551ce63cb87388e4f12bc39387318f2e1cc2378c77f0de11606016802f0b013b2e151826088d3172c28a83d1080d117e22f80bd08d13b2631f84cb08da122268ecd1d04ee3812261c36309853b1e040843106c60f8a762c64705b13b0e36a87850dd93b061d08cc68e171c2c75fc7650d6d3af606180c900653aee31e858b1d7319d43a7877f0f1d074e0e981d50c713ade033843107213ad621983e29d6710ec0684eb18a361032757c6270c6612fa756c1a70a893aae20a844e9d53146c2084ea78ba619f2333c6430ccd3a962b38ea3885a119a750c0cb03813a7e3388a349d3b018c12180709d37043c0fa80328987020421883da897b130c31484bc8ad315a433e45618ac219f2748c08106ba3a4274cc42b0a8f019c1ad83928a87151c06685429d2f018c07880709d2b069c2b3842d0a913a4e031842b07253a461f9842907b53a3e21583909d1b148c33e4e8b8cda0eec27d86750e723a263cb87888b6716cc15282629d0f075c1304e858ef61d363c6874c9d0718bc31085d31d03146c33e4e7f8206057a73ec47708f200ca73dc2b30be939e633782bf065e0c6c18b4e7783ae0a841124e75899e110c7374e7389a6136c4e7465d8c761972738c44508922952737c38b075d) (ReplayFast.packedGroup 6 0x33405f86730ce23b1c1f18b8f06ba0e7c5c64f9b819a032c7e845db8352176c5c581a31eef2dfc1a48b868bb7068c03485db1ee303747cd8bbc8bb73fbc0d486310c4a082c17f814902c2068c0d5818d019a032c02d8f71046208b460c8bbd1e86176c3b28ffb1ffd3dc67f7818d20020a6c35c4f2b819602fc3388f17041e3ddc5dd46b980b61ae439f86dd041e003c0028f2a8d73016c34c86b91ee1400e2138f0e9eb73d6c10950019fde06a4318862504160bfc0d181ab00b619cc7f08bbf186a037403586970eca3fec4ed4fff8ce6276a7fecbc31d8e2f027fdc6cd0d6e063405f805b0ce604ac09880f50a52058c0b381b49fdf06a47fd82ed1fde08c46064ffb834606a45bf8b8b06923faa7fcc6730ce2107c2118b911d8e2e3a7f7c1a30352016c1768fe1177e037403586910d261e143c386a30d621a747f78ff7851e30327f7c1a903462efc06e81ab186a063402d86730ce23fbc5b980f7025a12ac6138ec7185201e47fac41f01653fbe0d481a3177e03740d58c35031a033405f805b0ce605e407e8b5902c601cc0b380b3083e10642118fbb18513fae60682ed170d176e14a81c900ee19c435486db016608542ed85eb1e1e320a7f3c1511e623d9435e46e78e7e1b9a7a1c67117a22fdc03f8f429fb32ed418a8c0a8e1f1bf43874f839f0602ca7eac6a50165042e7ec810a9f332fdc18a8c0c9ea701fc39d4f478d2a1a7a798c0fb025523fe18a825291e711c429484fc83ff06a417f4161860623cc0b088ff0c6218940d18f4b1e8e0be20b0c1ff1ea6058411d8bd083ff23cc03e8161044e0c0c30e86730c623e6479881ff1fde23fa798c6310c4a00b40e78f3105fd3e6603e86790ce60064029804f02c605940d1818a9ea708e40b04f3f8cee0a2239dc6710e7523fe18188f300d218c43128f3f02791bde3c686f691e70c0c0b08ba50c6218947ea8fe505f1238e1d18bae902318c431282f68f570e8c5d546a18e7e1a8239dc1d70542099a346c68d0e5d0c0e1818f9886131e3439d430382c219c4181830916190c0e33888110ce62b640b0861d0c6218941818663133e139c27782db158e150c576810f022e14a40b18bb08efb1dfc3be47298d5602ca0b0c67102c2238a357c78d0e5105863578fc91ea63f9c0b086ef977e0d3c60641618f563f9c5c5805d181a19cc33881a302ca05847a5802d005e03f40b38b5916e601cc06c803f010e1a743c386a50dde23cc13380cf05160a941f182b7187630a42f78421185a02cc74a819f186923ce30e86310c4a19dc338828505f20b6c47f830111e53fa61338bfa9fcf18c43128fdd85f21bfe37f8e9e8f5719dc338807f00f60a143d54f53974a3f241a28ba69747017c3388f17041e3ddc5d146ff865e3e6237ac6ff0de91abe3578e9e9e4b19dc3c4c4570bfd1abe3578f250f122c560d483388f133f9c37a87970f120c7c58a8fdc8d5f3fa47f58f530d5e0b847fa8ff185ce2e2a7f1cc29084230ea780c07d0ce23fc2357c2e11fea2e2c02e807d04d219c45f38f0117a608f40e78b3304ca30347f08bfb01be09bc0358b590d2605e43c38b730d5e03dc1808fe29e030b847fa807d04d219c47fc8f010196098c7fb4ff985c23fd403e82690ce200b41328ff797f609ac6064ff59e4a3fce0d4833c9ea73fac7a98ba69fe30994131802d01963c027f3cfeb1fcd3fbe16d81a301fa05927f6c34517493fae197832d1fd318c4312867105f227d27f3c31f0c3a18c431286690ce20c6415f82bd13ea267c16d8fe71e7f3cfc17c4fe78c6218945d382fb1fcb3bec0524fe380fa19cc0bc8b730216059c0b081630172006404d417980fa19cc0bc4fe180fa19cc01b803916b22dcc0bcc0fd02f2058a7efc2ab0671249607589248d1f1a3c37a4fdd8cd219d27edc671055610bc2fc85e69fb31abc3c386929faf2e8c2d48bac9fab08bc5d04fd3819a17aa7e8c6710bd53f3e146828f17c13f361d18c029f9710ec2a44fc99df60cda7e3c35900293ea6211841f1f513f1611b8bcc9f8703a44354f3f81fa3cc25e7c0b31e7e1b825a7cbcf169e2d4a7e0c56309813efe339867118023b1c5ff4f5583923d527dec07f054619c413381c31ea93eee339867107be3e741f28fb9806e02227dbc05f1e2e084c2c88bfe9f6b3d6c78b4fb38eee1b627d8c12b17093ebe06f80d916412f3e13b826f179d1a563bb86949e93017c1188f489f5b16a45f64fab8ce619c421084251f532fb47638bea9f4f01740598f5d02653e96339849f095615345f94fa381ce02ca7d0c7970de93e7e066833c9f3b19cc33880811d8e0f7c5ad83f718a93e6e07180df164d3d9e3708f67056d2d3e1358b4e9f3319c44fa4f5f8c6218940d28f5e9f2f2fb42c88c509f2b3dac0454f938f0e1a7278acf15056d3e461d18bee9d13186433a8e890ee53e3e75c85868f1f1e3c33a4f8d81da013c04d4f8b8f0e1b827adcf5b0db13e2602f8f749f0f0dcc75d4f85831e05ac05980891f071a8c3c2869a9f03036413b82b690d701ec022809a906320c441f81e910d53c862148f209eff10842128c508d0b1a147bec6a701653dee3bb87089ef3017c0308bea9eef070c1334f7583920842790c07b0ce619c47904f73841e3c4636d80fb1e213d861ac84ab07193d7e17d833c9e7700b41334f339e962ef219bc335014a)) (q (ReplayFast.packedGroup 6 0x2fa45a8803d02d6022236ec2ef05d63a22365c5a914310abe5d182af02f2063406580bf00b619c45be8b83172e01d43658ff9171a2e14133803103a22e041168f9b17360a7436e80cd018a16441c98b8e9e3b032c2f54f119e3a08425c6c2af019a032c3388b8d0bd62e6a36ec2110dba1cfc35580b301be2e1a5c6c2af17462e5c0bc8b7d0ce619c45c68b911e1f13dc5d8c5a915b12e8e15781ad1716069c7bb46cb819602fc33881c30392099c5c245db8ce619c421084251ff914be2d48bfa855f0abc0bc80cb0a5e176c5d38f5f17391a5e0d381ad177d176e2ed82330a5e176c34b82e70d96063402d8ff71ee51a5e2ed82af01963d7c19a82e10d2e0a3c5de469780b606347888f2a8a5f176c1578179031a18c4312832d05360bb417f852f0d2e2e8c5d88c19176f037c35c46a1810e1a8436e4bb1846230625d1c2ed0536063402d81a71e621adc3b286db1e5608c45de46979762069c5ce452f85da3ffc14d8bb702f2063406580bf00b61f347b8852f1e1e02cc35387770db21a5c5d14f718f9a149c0bc818d00b619cc31286710c5e275c2628ec7175a107c78780b31f4e1a9c00787770db21a5c1074f0f82f2037c5d24bb7865a05e429381af1ffe26cc0a581b710a1176e1578179019a032c05f86730c621894338862f17422ee47af81a705fe2f9c5f9840109ee2fb476383e317d6131401884ab04ce2f8418a8a16880319cc7ff832f143d0cc602d822d007601aa157c2af05c20cd419882ed0bb61002365c0cb017e19c40e181c91fd110060d88179035e19cc3658c2d080230941cf83ab184e30cc25b85630a851b2e1d183ad1ee2309c25b8c32880305e45d380fb00ea06c40d780dd031a033405c805b0d9604b435887850d361b1c5db81b50a9e11841f284011f722d625dbc0b9017e05a40b58b7316b20134200809c8d9703340628673093e150c2b18c33094e2edc61345db82f20b8419a82ed174e03ec0d881af01ba063406680c500b619cc0b385db036a1b2c3bb86b5025a127c2a18f71185a158c61984a707563c3a7b8c0cd018a0e8c1d48f0f984e30945dbc35b0721176e33c81b102f2061c170833505da06bc06680b90ce6153c2a185db186612dc613839f07463094616840108c1176e2a780cd0172155c61683ab08c210046124331855e0b8419a82e517cd0abe06e8179031a016c19885db174201d479886b10d6e1e143b286910d522edc05982af179a00ec11c806a855f037405c80bf00b60abc0358035006e2d4404d8be304fa3f3a157c2af17c52ede7d48bf3035a40345f346cd81ba08c414786b88bb703740c6805b0d9a01d479886b10d6e1e143b286910d522edc118822d031a033406586711e860a540598f190bd63082198c3310d9a01d402d818d0d9a3cc435887850d222edc11682310d6a1ddc35e80fb02ce032c2ed815302a213dc7a18c19049e06b47cc4bb781ba0634065805b0d7201ac147829500763d0a366c0dd02f2063434b86b9051e2e9234bc17904622e922edc16701ba05e40c6805b0ce619c42ed87650d6e1b347988131036a2eb424f854f1d8e150c5d584ab1761176e0d8817902ce03740c6805b0d2e2edc0358231174a176c07d8fe6976f1aa433c81b102f2061c06e818d019a032c05f805b0ce619c401e8bb71d8e0f7c79083fb013230fc6228263082e2ff414a80b2976f2edc1188c12976f03740c680cd019619c435c829b053a30a42f58f1a8bb719e40bc818700b601ac1188c13019a032c05f86730ce20f7c04c82631e463e62198c679036205e40c3816701ba063402d86730ce22e8403a80fb1e621adc35a87650eee1aa435e815102a60cc45f68ec71e423e445f5433180ea0634318862509ee2fcc0d682ff17ce1bfc19883bd016505e60d481a30bb6403c7f781a30356033406586711ea6404c3f48f0f02f11fa633c86730c4a19c4317807700e601e45dd8b5318023efc7638f21095613142b78c030aaa1fa20bcc179176d3d3e1488bf6976f068c7a98bbb03522fec1a48bf682f33dc47a78fef0352063402d817900063f8409582971ed105e67b88f4f1fde063406580c5017e016c339817902c600b407a812b0d621e143488bb700d53dc60d1869f80d23dc20bcc1a300d23dc40d48b6902ce404c7a7814902c2063402d80b30d5205e43b2869f0df609bc128833318192da614b828d181905e67a78fef034606a40c6805b0ce618c431286a70d521ddc3b286b5025603dc0bc8ffb05f2276a0bccb4b02f22da234fc0d520263d3c7f781a9031a0334062805b010e1a7c34e87770f0e1ad435281310166127c2558297072e309a809c1a3035606a461a8347178d40461f18c5d06ba0e7c6254f4f9fde06ac0d48f4f05ca30d27a7c5db034606a47a7900f97ce2ee4806c34917c52db601b803916a205e45b6500b873e2fa27d4c6730ce23ea27a7c0cd019619c47a78f0f884e17ac7875009853e302a803c11703153d3e1708fef03523d3c1729005819a032c06280bf0ce619c461483e300620892800c4ab142d3d3e7a98fef029205840d48f4f0b520b945fd4f4f85c240047a780cd0196031433882250bd6073c5ef4f4f80f23d4c7f781a30352063406680cb0ce217ac61d8bcb18160a5c7a750018196031411382229fdf176c0a4816117063d4c5c28b8d172216a47cd8b9a971b) (ReplayFast.packedGroup 6 0x2c74334867705461cec6148bed0bfe304c2f78a370bba0c4c188858d8b1e1634744443d89ee3194070801f18da400c0cd807502f2016c21e8bd718020a6405986a70eee1ad436e8c4d989a30a25ebc05b0ce201fc39d826717da008c01881c303a20a745eb822d1e220e4c7cb443d89ee3194070801f18da400c0cd807502f2016c21e8387029a300414c80b30d4e1ddc35a8c61202a313619e82e11899318627b86dd98da319433b83150bfe28dc2f78c128b570b8c5f6414d8186007c27b8c6d2006066c03a805b0ce21cec1338bed03a20a745eb80b3045a00ec79a401f8ce619c40a6801f01023b1c21a9010803f053400f842f0ce2178c2fc8c80803f053463484f9163e007c03a805b0cd219c463980e1082a3184067828b05520aac1528c1917e630d460382310392066405986a50d4e178c3c387770bda1b8436c8f1504b23c5c13685ab0db931867e8814d18e610e41d18c5c989b3cc480e4bdb987217e42f1414d829a31ac06780c109ee19cc3388bdb1d8e0f7c1f98f4f0bf231841cf8c4c9fbf016c211868517d13e0e06f80d516a92fa602d86d9073e2fa460781c9046208425d1c4f717452f6e0678bdb1e9f19c42f1414d98d60aac0a69015074630b20a6cc6b05520a2c06780c109ea13dc0cd801f00ea19cc338814d1f063b1c1f1835d1e9e0e8c7eec3a9187d3d3e7a78c549f8f08c47884f8380b619a43388b1d18ca304c5f680e10832072411880b31e221a8c35286a70f0a1e1c3bb85e30dda1b8436c85ed056e0964107826d0af61b720a6cc6b054a031c27b814c895b19cc33884ac9e9f0e7c6224c6b8ce217ac00f84f7087210d47fb8c50895b02041f1802509592f6e2fc8c6a855f19c403f826700460aba256c6730ce202047ee83de855f19dc338807f04c6099c06881d1200905367df8f4f055d007e0a6814f095a007c06382ab17b630d200fc179003e0ce461a401f8ce20c545ed8c070046007c13344ad8296053403a805b095a3f1c21f8fdf05160aac1528f9117f63dcc60680d5006e09bc7c180869f8f12b433c86730cee19c47e38081086a0f7c1f1835d0822020c7ef82ab1f220e8c80a4fdf9f8e10d47e84fc7895a13dc0bc8fdf18513e16146867e895b13dc3398671062a3e14011801f004a031c064826709592f6e03a81790cee19c418a8c0700fe1cec15282632002099c5f98c690386074414d8bdb00763f1c639842f20353f1e02d867101c2105405986a50bd61e1c21c86811f8e31727eec45b01a13e1627b83151f0a404c15290011fb9406e068900581da0a22800c07f0ce20a9413380310ce610d41f14fdd8ce2314421c85ea9f0b0c5427b814b029a01d40bc805b0ce619c421182af1e9e10fc079842f1f363004812808107be035401b80d107ca02241458f829e9f13dc0bc86790ce619dc338818d010210d41ef83e306ba104407583a301a20a9460142af884613dc03a805b0ce619c4157843f085e3e6c6008bbb204a02041ef80dd006e0f947a78f849f3710bc553c671054a17aa157c4f70cf219cc33b8671031a020421a83df07c600c41ae841101060e8c81282a504cd06361d18c6482f305e40c680df174a2a9c33982af143d1a7e24f812c855f1a7c0d282af031a037c7a98f98954f2a9c066818d01be03540708f9d18262a9c34f81a7019603341578fd120363d4c80981a5202a18c431285a91fb92a9e34f81a7034a063407080d5055e3d4c3398f9b2002401480f8aa6a01f320c2558b9a954f18bc3128387098a19cc3388c35171630ec6168b5909563c848078aa6a00b18bc3128387098a19cc80250018c5e1a7c0d38625070e13140d2818d01c2035406f82af1ea640948138f91062a4004814902d89ee3062800d00116c23c84639502b96ca3c8463b50299fee31a27c8cc35185a2d6427b8f90a04f40745a38f21172540966038b53180613dc7908c008d3f1a7c0c64bb1976230a2811c3bf1fdd4086339901f862a287a356c6ad01652dae18a867116d540765cb84f71721406e64184f71e1940665cd84211721405e7df8421181540367f4900c9e1b19cc3388f0ca02b19cc3388c27186a3b1c27b8c28a0273efc27b8c06a01f16a4614500d97f60a6461d5009873e0d746125005970a301c2558aaa9fff12ac0964ffd87ca0f7a7fdcf531f993fe602d812c9fef18bc2938625070e13143398a1f142e13dc2558b909faf05847eb8bb49fdf16a41e34fe9852e40227f3c39f17f93ee624f8f0f81f604b2256c3e318010636157818d095a30347cd80a4895b0abc7a9818d17ee05e45d28315019a032c3398671095a30447638c131fa230845b5c5a914690efe14b83150022004c0ab83bf04b112b60bc818d174a0abc7a98bf7062a12b434bc347177912b61c386250c5e069c5c384c5200230620c6c0cd019619c42f58179055e0d3c0528f531eee0d140c644a981f613dc2d381570a6a0c4c25684a91d1106367a98b6b0ce619c434b8ba718762fec61a8b8b01f63c3c0c68f730ce619c461490051d8e0b8461384ab1f4d3dfe7bf8c63083a31b27d4c6a301653e467908c289eef2da41488bfa9e6b3cd43514f738ce619c420f842318523b1c6134f719ee20a7414f8be69ee32fd414d8c3a9ebf0e7c62746838d0631a25d4c35d073e2ea2795c673180213dc56a4ba397fa0e7c7df4b8d80ea))) (q (q (ReplayFast.packedGroup 6 0x304c1188211000a01aa58fc07500b602cc0bc8673163e2f8c5c680cf0a920e941d18ba397e2158c5f74b8d80fe1a8c3c2869100b619c413381d1179a00ec11b806a963f0d6403f805b01661a9c3bb870902f219cc338859107460e3424f854d019e10b41338c1503863f1a588c29f00ea066402d80b30d4e1ddc38481790ce630045f08b1117fe10dc43d8b84962305e402d867306b216441c683a3093e300c216854c90ef007c2d3832d0c6218946058c6d00fe1cec43b83bd145b0bfc37f4877981601fc39d8bf5065a3dc40cc807502f219cc43b8c63086e2e6c43dc54d01f60bb424f8fa690ef05e433983a5074631fc63b842d0ac615222d3c6710876169c37dc2a90bd5169e21d819906262a9c5f08bf7170a163e11884f585da1ae2199c41d082e30047cd8c6486270a4414d8be285df19cc21d854d093e066403a8aa717c208345c242eb9806158c602429998023e6c0c6420d81f602361768fa6803f023400f814f8ce219cc7638c5d073e0e8c6258e9118e5007e046801f01be30620a6c5911459007e0468c69029a30d400f8336829b007c0468c83029a3d4c5b58c06829b02345f9801f1906108403a819900b60a7c05986a90eca1bec27c8b1f0cd23064118814d06663a7c17782eb0682169c744414d80ea066414f8313062216340e6408d803e0534046814f041a0a6406a80e1014a3e4214cc08d003e05340a7820d087a0a640409003033601d402d86730ce202cc35187850d3602946069015074630b42c78f90895b09bc256420d833601d418a84f5010219cc338820d019e0f8c1ae8031052e093c763900300b619dc05988770d521aac3b2873f0df61d9c43d833316223c84142890f174617745c682b318212e8e33b82e10ce228d403285d9044228dc2fe8599060e28e25c6c5dd05660e7c607420d849e19c43398ec702f219dc43b887b16223c84748820d050a28dc48782b3181e0e7c6084b11868a305243dc6710ce63b1c33b843f0bfe28dc2f783a3182121de1a28c208b1f09bc21484ad9ffa2c720a7c14d09ea007c0a6808d029e12b421e80810ce619c406783e306ba0a2c7639003033601d42c78fdf0dbb164480544ad849e0cb4156414f829a13d4046801f029e10f414c86710ce6053476380812006066c03a817900b602cc35186a70f0a1ddc34d86d90b1e0e8c2568f211d2210a41ef83e307ca00940688be901e616445c68bb88b1f309c5f586dd182112b614c817900b62fbc61681c90b220cf41708214829f007c0a6808d033601d418a814f0ce228d451885d9146e19dc0bc85ff041b10a4256414f829e0354070902a829f2fd414b900300b602cc35487650df60832046c01f011a053c7a980a517f5053e046814d010219cc338814f0b1e033c15183e3201240522c7c14f003e023421e814d10f6163c342c293053a2f8a2c7c6730ce20204133803107c20f941f1842904c609a47639003033601d402d80b30d461e1434d8b1d0b1e0fec43b443d9e3630ea0a7c08d0ce219cc0a68ec7003e400c0cd807500b6302c5f08bfb053a10f443d8685029d10f60a680810ce619c406783e306ba2e8a0a7c6d9053a05e419e82e104663eda046c14d010219cc338814f019e0f8c1ae808d1ea63f9c809408d829a02043398671029e033c1f18031051610f4132808d09eb037c0708f831e423052046c269003e18943388673029a3b1c04083e306ba0f7c27a9003033618bc5ad8877087e3c840468a351462176451b8457144a14a42628a16811b01d402d80b30d461e1434d8671010219cc1ef83e50cd2052c1898311011a3eec5a88b1116aa164411881cc90ef19e433b8671082217fc04c8877029628d451885d9146d21de338887696b73d7c631443d803e404c60583a3087a0354812414f829a19cc43d814f1ea6404c7fd8e911fcd21ee04081790ce2034c06f80d501c24094133802301a210a460a414f803e0cb47b886710ce6053476380812006066c03a805b0cee02cc35187850d36053c21e826304ce00c41f183e1085221ec0a58a35146217642ff8a36963b00dc045487b87ca09a402d80b30d461e1434d86770ce202342c780990bfe21de43d88770bb221d22c7cb5d07462d6a21ec01f200601d40cd832d1ee2016c05986a30f0a1a6c3388673029a02048098be10b2228c40a583a31806409421480371ffa02220a7c08100ea19cc3388c0b04c6099c134803103a20f845ef83e51e8200ec0458b64829b13dc00f9003033601d40a6814f180210f461482a70b1e31aa21ec4f717ad053e0a6828b0182007c27b9003033601d402d82a30e7630a45f68c1301be02cc35487650df6053c106c2e30665053e00f900300ea066c0a6828b00b613dc60980df01661a943c3868101821cec5f6823118da0a8c61480cf018e10f458e84f50cd2053c1898311039a3e5c74c8c41007a0e5c1c9849f06a600541068fa72039073605986a70eee1b647888213039a0bbc744414d803e13dc636814d18020a64801819b00ea016c626858f0165313627b819b02f2016c35387770d6a31345ebc3451825053600f84f718da400c0cd80750b1e05345eb458f81be304a21ec01f09ee13d4801819b00ea3194070843d0b1e30046308c29054e31ae5f68c130dbb08c47aa458fa00601d40cd8c6501c2016c14580b30d561cfc3b380c118da) (ReplayFast.packedGroup 6 0x53c6348b1786b23fba254c673143d0c467a980750ce619a43388a1f15b20c541888fbf162e12a45c24bf3984e407c5ff4bf18332066c61a4bd5803e4082566c55515992f0e7ad80b28feb0a5478b452f8ce619c403f852f0fe92c4e339841302f215247bf8c551d22158c61f83ab18b50ee674883b88e0f2fcc29a838b15a91b3e38386c78f0e1c5a1efc08107bd1a1633986710832105434141cb97ce10f40c6c59115a902960cc801f00ea00441ac8157062a0a6200fc01f039619c436786c7031a0a9c2f580a4831b1b1c7a986850d9e06343398671184e303476388771eee3f8c5e146c79e461b1c2eb8685031a19cc3388c2717aa3b1c7f146c78d9e063421e8b1f0d8d1b96155817906711b1e00f818d0d9e19cc0bc854d0a922c4c342854f093e01d43388be7184e30345888ec7154e3f3c0c78c2917162fec5e183bd01f607247fc86b10d6e1e143b286c70dca06d40a5825896271b3c0c68b1310ee10f420d80a5181a0a4c5e14be989ca1302589c18d162610f420d833717ab3dc45e1c01f0ce605e4367854d093e063403a805b171603ec0cb8bc181663d740964b138d9e2c4c58fc67116352c4e342801f0ce605e4367854d031a309c25b83ad18651a1600f867302f21b3c2a4818d07461a1443b80a5074a2c4a342c3a30d9e063400f807500b62c7c21e84250df61a1438487770d4e02cc0c78337162319cc5884ba38ce20a2c2f54b1f8746007c33981790d9e15240c68671074a2c4c58dc2ab0bd52c4e616856318652c466168e95177d28ce27285728df719cc0bc85490df60d4c1ac8341145b19cc33889ff81020f8a43dcf0b01a11bee212867302f2153424f854900b60e341d2859117451b3e0c6801f086e10ec3678337184d1b3e0c6801f087610b41d183371859063600f818d0397037406f80e10395095e2d489ae829b319463b85a90299072e3398bbd1d2a30520a6c671029a2fba0c6c1cb062a063412b86ce8dbb19c420d86fb1e191b3e04086730ce2007c21983e306ba3b1c61f824f029219e433b8c1107523e7462a808304de3a541428bc1030e05ac414425784ae007c0c6841703d70204339867108660f8c1ae817903d615221dcc563074a0e7c62442578ce6007c0bc818d08661524040867107c60d741ef83e51d8e072c14b819900ea016c05986a30f0a1a6c12b8c3f007a30441d48f9d04de022a12bc3a303d70e941cf8c490ac631120c6c1cb062a007c339818d082607ac12b887718da106c6328e9506632f0c1a48c1284af2e4419686310c4a2fb417f82ed136507ae00f81cb031a073433981790826152418a8297033201d43388421082a0ee41de89ff03d621dc36e8c770d6e115c3b28a330dca095c1598c2083d70cb431886251459073633981790826152420e8340831b072c14b8199003e01d40bc805b0ce602cc35387770d6a06340f58b6b18a210dc0e68b9083d706340e5829700ea066402d80b30d4e1ddc35a801f02f219cc198854d093e1b7443b81eb0d9e08345c848778ce21bea36ec67302f20cc42a6849f00b63c3c5cd46cf8ce6007c0bc83310a92153c2a6849f03960a5c03a819900b602cc35387770d6a1a943c386e10d461e1439183150ce207ac0e48259077608345cd85e30bda3aac5c98457140508360cc807504190cc621b843b18c506360e5801f02f219cc1988b6b031a15241a0c3a50746319c2b18c64831b072c1988b6b003e10b40c643318682007c0bc86730d9e033c1548549074a0e8c19843418396093c196801f02f219cc33883a305760d042a482ad074a178c36e85630bf231f236ecc1518e215941a48bc48d9f007c1d1834182f219cc33882bb0a920e942f5833198ee158c63f42bb885a10ec63b41cb8332007c03a86730ce2072c1db80811d8e10cc1ef83e307ca00c41ae833105d61cec800826504d20d047868beb182230fc20d8231007a3e747ca82ba868319c43398ec7084a2d6a198c67302f210cc2a6849f010219c41f1835d06a63b1c196805b05d61cec8008f7101661a9c3bb870916b60d041988bea8683016c36e838c85d710cc1db82eb1f7d072e0cc801f0ce6169c43b81cb084a106c210901718ca01fc39d90191d2a3eac1768bc30d9a304a0e5c877053e066400f807502f2016c33980b30d4e1ddc35a81cb1ea60d045ff8437039a2e121a0cf5306820bae0bc86730a920e941d182ea868310b47e641cb90ee0a7c03a819900b602cc35387770d6a007c0bc867316222c7c0f581cb18a210dc43d8b908397007c0cc829f00ea016c05986a70eee1ad40f584f9039507ae0bc805b0ce62fac21b8b83039b3ee42a641cb80fe0a7c02d80b30d4e1ddc36c86b50d461e14376832d02f219cc31886250cd219c40f580c7019e153424f8331096e0bfc2c682310d9e099413482b706821bfc2ec8f110426072c1768b1303991b3e0188efc8b1b016c7f58131170d0cc603f86a30f0a1bb43488671182208c415d826904ca07441988bd485770a7c33982b7069217bc5e08e9518a907ae03f81790cf219cc33b867104c6099c13480230386074414481eb086e15342a480d1055e12dc075857283d71a9c3bb86d90d461e14367829f00b619a458d8c1117aa08c401d81eb0422083c15d83230b192c7e14f80750332016c05986a70eee1b6435187850d220e1c58f8bed1f2e)) (q (ReplayFast.packedGroup 6 0x3e40b3825304d209bc1358ef916f22d745ec887700a602f404d414f85523d4c3388ef9180502960cd858d0a66007c03a805b0ce619c40528f7101661a8c35287850f0e1a4435d86e10e2e053c2548531185a309c21e8ec718523fbc1ab85359d323092298c01f0336093c61d8f710b1a01d43398671062a28640ab800f04a609bc7ce85311f5a2fd2298c19b0b1a01d400f831502ae000c02d823100d512a60a7819b0b1a01d402d80a51ee202cc35487650e7a1a943c38717003e05e433986710d0a30b46138c3f17f6019c76382af185202ec74c8c2506ae0f041d583e5072e30cc230849f096e153c2988c3483970d245dd414f8336163403a805b014a3dc405986a70eee1b64299814f03960c545f3843d046216447ba41cb803e12a20a7c0a5003e19cc0a781ca831b09941348f14829f007c0cd80a50b1a01d402d8f7101661aa43b2873d0d4e1ddc38485330ce6053c5fa8be1031a1bec383418d819e2e320a7c01f03360294355858d00ea016c7b880b30d4e1ddc36c853302f219c4118814f0a6a01fc15780bb031a17b478a82690802099417081c3041d063600f8673031a007c0cd86ab070e01d402d80b30d4a1e1c38b867316b63a4463683590bb914d6339818d1815053e00f819b014a1aac2c6807500b63dc405986a50f0e1c5c29986710186033c2168429029e14d4133414f9816053c2c88f2a8d5719cc5f7818d18ed02960cd858d0ce2029460286ab0d962f545ed46cb8336163403a805b0d562da405986a70eee1b64299801f17de30b411887671e2d1aae0cd858d014a30143428aa717f51a1600f82998c62189414c458d8332063c5888bf0814b02942c68b690a66007c03a805b0ce602cc35287870d761b843428be7062a1f4c0ab8155001e059c129826904de09ac5a88f8d17991a1635387770db210bc02d867104623c5c17085e30bf2100461c458d8336007c3188625185a0a6617b8400814b007c03a805b0ce619c42c6842f1f362e8c5fd819901661a941cf878718122ff435d87170bf23a4405285e7053202ec2eec3c107ca118a2c6c533033619c45f78c03185a0a6c03f82a504ce066429ac1c315b114ce29983370a66066c60a8fdb183d14ce0cd8c15003e01d402d8c0d03320efc610829f01661a9435386a90f0e1ddc3b286bb0dc21c5c35a873d0a66304418885351ea6408c5fb45358856019c6068199003e2f8c2c68c190a6a127c1cb4533877e007c6308f5318990efe0cd8c15085e007c3398c4a8337007c33986310c4a19c40cd8413082e106c20a86851e1a1b7458f85331d8e30a45f683bf0b4d14ce20b8415082619cc3388c5101020f8c1ae8fdc877f0bfc5c8831505da26aa188c6730ce22d220cdc19b066e10fc33b819b0bfe007c2998c4103360c447a9900d00ea016c00f83a3087e19dc2ff85330d96066405986a50f0e1c5c37086bb029219cc1df4311833614cc21f86770bfe007c633819b0a6610fc33b85ff003e19cc624819b1ee2007c1d1843f0cee17fc29985dd00ce0c445fa83a9189e0d6c1c8849f041a2e6a188c533087e19dc0cd85ff0746007c3558f53201a1b2c0cc83108d9719cc338843d184e2fec2f78ec718b50c4603a805b01661aa43b2873d0d4a1e1c38b86e10d763d4c21f8677033617fc1d1801f029219cc50d84370d960c441df4a1b8ce6318c5ff85ef062a286a355c533087e19dc0cd85ff0746007c2ee843717e219c4339801f0746066c21f86770bfe14cc2ee8ec71ee2033c061807500b61aac21e8be7185217bc1188ad71e2a16a4134826317f51aae00f819b087e19dc2ff80cf018619c4355826703862b646208bf495b301d402d80b30d4e1ddc36c801f0462083c3b3c2e108011aae03a805b01661a943c387170dc21aec21f8677033617fc1d1801f029219cc62083bf9e1a302c7ec83bf143611141e045dd9882318a299c43f0cee066c2ff801f00ea016c3398671181a30846268199053e01fc39d80b317c61a9c3bb86b515b6163460c8ad90a6516360bc86730a9a127c2c64533833201d402d829f01661aac39f87670d521d9439e801f0a6611242ee4adb80fe1cec5f1824f053e066400f807500b619cc33880cf04ce3d0c0e1822d1e222b6656c85d915b5066e1d18075029205e45f982ab067a0b84635819b1ea621dc21d8439173e2e3c7c28bfe833731ac58f817905560cf4170807500b610ec21c8beb18ba08c4147819b1f7a02cc7da8bfe98d7304421c8b1e97e70e8c00f867318d63d4c43b843917e531ae635819918e3065c5c54c6b874631ac638801f00ea016c339867118fa309c5f38ec7154e08c41478c2917f602cc35287870bd6178c35d8717018202ec2f68f1504d209bc1358b5917a6013c04f809b07ca059c1e2825102a931f600f8673203e0e8c6358c71154e2ffc03383a907260d6c5fe4c71803e01d402d86710186033c21d843917e22fac613829b046202cc35387770db217942f68f1504d2100413182e11e2e2ffa635c01f0ce6304421c8c4b954e312a633c43d188317bc6204c618ce62f8c0c68c2098b730a42d48ad6989b19cc625cf99143d31262f78ada988b30642558b86988319cc56d4c3b9876408461fcc2d0856309a61dcc0308562ffa602c42f08723152365c6730ce231746038c831d8e0c543658c68829f007c03a8c83180e) (ReplayFast.packedGroup 6 0x59407a8fe9003e058402d8079055e02cc35387770d6a032434f854c839b14c4339807d02f2059407a83871efe007c0b0805b039a01e405986a70eee1ad415783bf0b52403c09643bf80b63ffc60342af877e2e6a0e6c05b18022e44634807709562f020cdcc1317ee16a4610414f870e053c05080c90bb5053e00a8f71033619cc03e817902ca03d4016862503d60e1c31784ad039a00547b8819b00fa07ac339817902ca00b407a84ad070e3dfc02d82af01661a9c3bb86b50b1a00547b8819b055e19cc03e817902ca03d40f583871efe053c34042af8c5e18941c384c500f231b45c88c691f2e12ac3f6414f8462016c1578591029d1a066098feb170e311403c8fa6895b19c406782670959066e1c38f7f003e19cc33b8bb5174a2eb45d085910336064c0508b9d1d2a17fc5d785ef1611066e2c88079003e2e9411880df00b6053e1718bc281930e8c15d4015819221dc06481790ce600540ce81930142176c5bf854d096e3a545ca83ad17250056064814f00fa05e40f5867302ca3f4415280f50626016c0cd854d093e00545f08b8317da01dc09686b70eca1aa434180b2802b03243398179002a053c03e81eb02ca008401783130d020e4c60846838c62189417f801f02c20ef4200419b819200540a7807d02f219cc0b28021005e066c1c98bea8337032400a814f00fa05e40f5867302ca008407a802f0626066c340c231072613d45c7419b982630447f58b87033601e47d3849f0731163e2c78b8e829f0c4c00f8ba51742037c1188b7d033a13d200ac0c910ee03241c3814f0bb607ac1898fd1054a005460985dd97da163c5c845db82f219cc312862f033a064c0508b7f0a9a15242b284c083d705e406e80df1e663e0a00ac359083a01e4189867300fa05e40b280f500b602cc35186a50d4e1e143c387770d221a0435a86d903d600542c6cb831f4a04b200ac67300fa05e40b280fd01ea016c0e4801500722dc45b3823105da3c5a0f5c67300fa05e40b280fd17ee2dbc7a48be0839b15345f48548829f032400f86711766178c2fc88e2819305e402d86730ce2030c06480cf082610bc21d8439029e02842c68165005a03d407e82670b4e07346088c51171e2dd403c803901661a8c35387850eee1a4435a8f4900d604ac5f5822705c208720e6c0cf018619cc0bc858d02ca00b406481eb0399169e5b48f7717ed07360678671018619cc0bc858d02ca00b413380fd01ea10ec050842f029e104c02d8313039a01dc05986a30f0a1a441d1814f17de2de47a48c148b1b007c21784390f562eba29ac39318c514ce339807d02f2059407a801f02c2016c03c84210b522f845c282ed02561adc3b286a90166037406a8bbb1e962d4a157c67300fa05e40b280f501422e6c8078bf505da3e9c06e80d5055d14c600f8fd68a5f01dc7d342bb819e030c00f816102f219cc338842d057610cc5d78c6502ca16a40168267180512b6209801f02c2016c0e6807701661a9c3bb86b5095216a45f683b9172112a602d8b9b07722fd20e6c413019e030c02d81cd17c22e1403c82ed01663d747d843c5833a2e6c5c883bf8b522e121dcc2ed02550abe5e58f4b16c907ae318862505f20892052c01f02f219cc3388ba717f601f405241cd803e05e43398671175a3004052cf3b02c902860ce81a1172d007e0bc80a101a6037c070801f1f06305403d8337055610bc43d401f839a007c05080df01aa03840528c150ce619c40f58b59087a3c845d841eb803e40840e6c01f0142037c07080a5182a19cc7c18bf700f61cec63087fb182210ac74c8c0f072e2b441d58375182e138454040a58142037c00f8c0d080205e40e6842f0142038406f80a5181a0c5400f867301a63e0c03d87d101a20aa440841cd8142053e07080df182902860a78337029e02842098b1e8337304c20f8c18829f007c339814f203e02840e69003033619cc3388fe3087a30d4763842516250736050841310ee0abc1df80a1015e104c0bc805b0ce607343428f7317ce30d461382310a9a127c5c580fb1ff21ac43c2869100d600f429a41cd855e0efc0a780a1082605e4339841d0846073461a8c29077215220e6c0a1084610740cd801f062a0f140f581cc878b093c339867718d23c841428b6104de2412157c14f0142104c0cd801f0ce618c43128c2d10ee0c545f78b9305da0bfc4d5414f8142066c3398671029e400c0a982af0666109421083571d2a2c4c2ed8ec7069230a21abc6730ce21a0a199c673087a320c74a82eb86922f2a157c0a12006066c339867118ee31cc212842116263b1c63241539e3230820a7c0a1029e2fec0a98fbf083e169c603415388460ccc1758c06829f104c55340a5982a2fdc15282ae8143028419b86e5014314cc0cd801f00ea016c33986710b1a02947a98f7701661a943c386bb0dc21c5c0a7835709524084616843d184e3b1c614852f0b523fbc1e2801100260f940a9825502ce09a41378b5901da0282254c357029e066c2c6807500b614cc0528f531eee02cc35287870e2e1a8c3c2869b003e19cc33884a9185a10f458b8c2901023c8421484ad16b112a65ea83578a6602947a9834517f5053e0cd858d00ea016c29980a51ea63ddc05986a50f0e1b8435d86710552053c1ab8ef918590d5e154819b003e01d43398671062a1f4c0ab8155001e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4075802301a210ec0bcc345039903e61988671014a0a947e986770ce201fc152826304ce07441448023002a05e421d80d101d203e20bcc179002a19e43398b2f177a306407484f701a210bc2b78acd1829029633880a50623033478e40a597ae029417783450ce63a540e642ef868a1a5a0aac05f033201d433b8671050a07ac18a81c90d2e05541a48b4b04de03644858253077a2f3a15dc6a901650abe0e6817982f20a620e6c2091831054633c8677050a061c0f5831502a205540bcc4f706922f1a0aac673120a0d241378b4a82a319cc5de8b55183205ac27b8858829f005407cc179165d0296052834517c5036e1a48bb8814b0734339814f014a10ec2a4856501b603e40a8815484af10547d1415581de06f4435415183920c5402f831300ea1874318862504d2094c37182f70cc61ddc17186d91e2e0c3c4d840f986262fdc60180e701f1036e21d86730a9a127c18986790cee19c4142840d02a20c5406d8c1516ba09bc48589050776240a06dc41501b62d54073820d168d036e20a831501b60fa4106890304de2e1a0a8c31317ee2d4c60180d901f3105417740a580be0c4c0cc80a502aa0c540e4820918e6105407780751832039c05986a50f0e1aec370825304d221ac492816716f603e40a841558412301a052c6790ce619dc142840d014a0c5412b8155182a31cc13784f71209095e5b0820989ee0a620aac67307d2240c4fe826f205902963398b53180e300c27b80a4829f073418986790ce6053c0aa843b0a9228cc2a6415581d2017c0cc807503d60c540e482090d4a1e1c35d86e104a609a4435816702aa054407d901c8413082460a8bc518e6038c7fa4209882a02cc07380e5177907ae0e58bf6829f18c431282ff029d0736189819900ea00545958b39165a2cbc02f80e7082a0c540e480b30d4a1e1c35d86e104a609a4137826b16422ca403d804f031a24940758b23013603e40b38150831b00540bcc349164d05862d486fe829f19e433b840d030e05e418a814f031a0bb45f78bb902c22d420c6cb7f172605845a3417998062eec5f08b53170a0fa40b582ed109105860b583e910a5053e3398671135e26ac1dd89a6825b0c5412b40c9885a0342052c3e9149d02261138070803f0b8c1728b82802b3f2400f817900b619cc3388015174e2e2c03e816503d600b401780f5011230a476383e3184e033c2098435085210cc0528267201a30d403b819f039a02ca044c01f002a2e2c5d3867300fa05e40b280f5004200b40f58fe102c201e40448be71ea62fec2d385a9087a0aa406480a1033e30d421d88768143016c05080b28193104c43b40a180b61a8c35387850eee1a4435a8f5100d5022603c801f002a2e2c5d3867300fa05e40b280fd16e63ce40b381eb1fc230347a486930f0e1a74050819f032230d45df8b111e962d641f4808881430054606801f17162e9c339807d02f2059407e8b7303d63d2434887850d621a8c147807901ea016c059812d0826107c24f854d186900563398671002a3b1c0a78f530b4e063405086710ce63b1c04083b7003e05e402d86250cee18bc0648f0d06222eac7df80df02ca01dc01783e307c2104c214843307ca02cc62a85ff06ae131435185ef18821e1456487230a52113a064c6710ce602040bc805b019205940f5802f01ea0f8c209842908660734059807700e62e146038b531e961fa20e6c05b0d4e1ddc35a83a317263ffc639418d886a21da0a7c6710ce60054763814f0143028421985da829f0c4c3388673002a3b1c1db814f06222fac06f858e829f005433886731d8e02040bc86310c4a18bc064816505fe00bc1f183a3085210cc5c98bef18e6131417684ab13ad032600f80c9175228b2064c01f0852238a00ac01f02c200540a78f53078a00540a78f530a6219cc03e817902ca03f407a802f005a07ac7f480c900b601a40c68c5117222ddc600803900ee073405984130dba400c632820918d10736032805b0d461a9c3c287770d221ad4035812d0256089c24f82e10399063600a814f1ea614c4339807d02f2059407e80f5005e00b40f58fe90192016c0348079031a02cc2098f7f083e108420a8c8318ee08262a68e95096e04fa0c6c01f02c23d4c157806500b61a8c35387850eee1a4435a818d0b522ffc5b78fb100720b84035812d044e127c0e6c21d019e0e420c6c6a70eee1ad4032805b18c604b424f8394829f032400a81790ce63dc40a78f39031a06740c980a1171e2dfc21b8208831b00540648f71029e07ac0c685dd0621063600a8f710192053c03e81eb0ce605e40b2802d01ea12b4318862505fe06340e68153083e108420a833318ed0736780826900f219cc03e817902ca03d479c816703d6016c05986a30d4e1e143bb869b0d221ad425481cd05762db40438b5100d609f47e242bb80f2016c05986a70eee1b6435187850dda1a6c134801f02c208c415b85d908023c4410983bb000a0714176808b170209f45a341cd80b62e1c1dc8be2831b19cc03e817902ca00bc01085330a69053e00f8bb50a622e945d68ba100f210840a7819d16f9053e11880df00fe007c0b0805b0ce202cc35387770db22df41768bc3041e17640e1818c8193005400f8161029e3d4c29881eb078a14c433981791fd20e1c7bf81cd01920e8c1a082bb0a910326339807d02f2) (ReplayFast.packedGroup 6 0x852108c05f0421084e02f821282670174099412f80ba04ba098c05d02610f0603c83c085ab190416a448f8c7e123a246c63f0919122e31f848a878f01e41e343178cde0c5a27ec66d09f90c663378318891318fc244458b8c7a162a2c2c63d0b09161e31e85868b1f1dfc3ad458d8efe1cd229ac77f0e9d14ce3c6871c8a631e34360450f8f0a3ea2286c7050e05142e38286f88a131c1437545078e0a1b1227cc7490e8d13de3a4873689bf1d2439744ad8e921c82254c7490e2912763a486c289371dc43ae44998ee21c7a24bc7710e2512563b88750877f1e5c1df443d8f2e1d7a20dc7970ead100639f86d287c71e1c36843e18f2a19d21eec7930ce90f6e3c88674878b1dd430c43bf8ee618621dec05f0fe90ee607d805d1e990e6633688f2872f148476b43958ca6137a1c9c07f1d950e460338e8e86af03cc752434381020f6a051c07b0145027e03d809e85bb191c16e421d80ca08721a0c08107b90cfe33885c0844b0194112422180ca0882111c0650445099e03f826684c301fc130426380fe098a199c07f1d0d099603f82648663191424b43138ce61422181c6710b890bfe339850a85df19cc28642eb8ce6141a16fc07f0b650b6e0338392813b01ec04e409b80f6026a16cc64509390abe3228498855b191424a42998c8a126a13dc6710b85096633885c684af19c42df42538c8e0b6a106c64705bd0826321866083d7190c33241cd80fa39fa0afc07d02bd057603e815c82c701f40b141cb8ce6143a0cdc06707290636033839682f30d8c75b416581e23dba0b0c0651ced005600a8b3c82ab005459941538afa00ca0a8c5cb0cf9053e3b886e8829b174c141412d80ce0e6207cc231176d02ce2a4854b08f61432044c0f308c500fe0cb82e70d71008e37e871a803f007c60983451851007e01181490c62189417c830300fa19cc09681a302ca00b4010801f007e3d4c5fd85a9087a0aa4112403f804604b40d18f4b003e2d6479c817516e600fc5c5805d181a0054599816700f22f9c173822f011202cc5fd8f011e7e090c61c40b3851e036478b826f0d41022600f8c0d045e008c0a48b8b05ce0054599867300fa04b40d1816500323d2c318862505f20c0c07c88a90776228a00fc12d0046068c7a586310c4a0be433b80b3003e3d4c142814d029e022411e8b4f05ca2402044c023025a068c7a581490c62189417c8303029a02cc339807d02ca006407c82e50111053e011812d03463d2c0a486310c4a0be4181801f1ea6053405980ef0ce601f40b280210cf219dc0cd82e505520224068842f0819007e01181490c62189417c8303025a02cc33981a31e723d2c33c861d0cee18bc00f8089081a3a5409d8663097e06f40a683451832305c2528e7313a905361a28b86825b0bbc37740f98cf219dc74b840c816701e40d18f3902ea059c7a580150ce62cbc5928faf16422c8c148805d033a00fc07c80870d3a1e1c352825701662ce420f8e95167d03e600a826904de3c0459640db805e00641c1408981121002038c06300e1029607e803281130eec4df40238112008c06d80f901b6008c0528c0d1ea62fec61486310c4a19dc33882f9025a10f42d4814d17a60a0c13582351111053600a8b3301de01947b6412d981a3d4c5fd80650cee0aa410e81cf17a60a0c13582351119036e01180db025a09041a28c1e81b7008c7a986310c4a0be40a6834501b5053615480650c62189417c8222825b00541a28b2e81f30054599824118710296377833100463d4c3188625014a03e417c80db02c20baa095c1cf040503e67a981ea814b008c33882a91df2008c154814f1ea6019433b867110ee02f421d8151008a1794301824100e1008e01180899fda2e9a011c075004630a45f38c0d00be0a3c04481b101f22c4463880a504ad03e600a8b3301de2f9c30e86730c62189461a84f718720bdc7b7813517a60b645b982d31fe2251a052c6a70eee1ad45c580fb05ce04aa044c6ef004701d433981990626008c04480f91d2a02945f68c1318da319402f841b01ce02cc35387770d6a2e442d58f30814b022407c80a5068a093c33b86731d2a19e431886250cd22f8c58c82f705320b8c37f833f077619d43c887710dd226fc206808304f626cc0a68900814b008c1a280a481f305e45eb40898662022406580bf004619c41578527025a098c07c8153068a2ef20a9c3490c62189417f840109f22f8c58c8feb06861bfc74589b3029b10040a58851013226fa096c6310c4a0bfc33880db06922ee45dd8bcb16fe0bb409640db83361bfa044c3310046036c1a28313033201d400a8673165e2f8c5de81531842018c02f82091832053402280e90112153424f8155170e3fac03880fb044e3cbc099415580fe19c40e181c504ca09f45e8408980be00545978063177a01fc33880cf085a10dc1338c151822070c072859101123c420a6c67316aa035c07c80cf0a9a127c1068b8681f301fc33b86711e8a098a06dc0230626066403a82ad014a0abc0c6806301b601ec07480d1085a10dc7bc81cb062a03e412b86a50f0e1b840a681c916d62fd20a6c0e9008a094c12c826b0b522f7c74e8c8681b7008c05280db0626055207cc14d18a90296338819b1f3228d2011c0a500462f5a052c671014a0a947e940238cee19c4052807f054a098c13381d10512)) (q (ReplayFast.packedGroup 6 0x8922f1c5e3019e17925dbc05101352ed628f8298976711bc2444bb18d5e1d0c2af4baf88de1c8a5b4c1c516d12eb676c855e975713cc2a24ba98322038c12a4ba785c21bb25d2c16f02d233f25d1c375099639025d0ce43075239525cfc2ed0b59022e13b808a973b094473c468d8d1a1972287c0df04620a3c28782550d22000c0354b9b874a0e8c7314b97839217025cac2951f11151e32b8546802300440304b938ba219f25c8cfb304212da61148b68971f39541d68e58971b18cc31384c09717191c7464b87876a12a43c144f5853613d25c2ccdb1707064466b4b819702360c0b68d02970305bc0b48cfa96ff0f4412b4b7d8ba602642084877832e21da5bdc1e90b152de60d8813c96ef15dc2c24b758a2a1c2a5b9c65304112dc6236848882670854796813296df378c72e85911cd92db632a820896d7145c33e44f78ca213dc77047418e621d025b4c28f0b812d9e319863703bd2d9629082ac804b0074012802b006239f41574b619d7a0b6a5aec0bd017617aa281c5031dfd03ee0cb80fb02651ca602e819f0e512d6e05b80b506ba015401945b78c8e3a9a1b5c4350b6e0dac1a04b59861a25fa5aac77b0e9a16125a9c47707012d461ba8b4f8af216125a5c657168d2d2628e856e968f11ec175874909892cfe1b98584967b06943f64b3989aa2cce1ba872e890f185424383c2965f0f442074b2d895a1d4a595c3db09320fc2594c5d301320a12593c4eb0e692c9602880a28edb14d43b64b2381860304040807f0c4e2b5a590c4450be12c7e2bb863d1d112c766b782e71bad2c6606180b50bf2119a58bc0c3017e020403e86290a96072a589c4ef1d99138e27187369467146c5194aa7810201ec01580170b962a9a588c3770b090f161e28adb89be122256cc52308192b5e18182590b9217a2566c14b063128ce2e78a32954f0e0c20746f3892a1bca4d9c07b00fe26ca527c51909ba1c52519c08100f6115c2064a1b8af2161a50cc46f091527f6040807d0a2611d417749d5806e01aa4dfc3db0d1617c24d9c5d105091dbe3b783da93630f6c4d7c4950b0926ae0f28776934f01ec03f82848d1f19bc18f868e928f07dc14348b780f601f4454c8b7115234c40b68cfe916f22dc6bf410b81aa042c035492588ce1032481c07b00fa14740de818691ff1a3424546ff8dfe1e3a479c73b0911238e31d865d0ef622fe3a686890c1e161a45bcd2902de33da454c16902d63392451c16d1a09223645f8373116d151e23982ad097e130421b85468d1f094434741db83b6077431c46cf839e08fc10f43c7883a0d6403086cf078d22262b2854a90f710841ac859100c121de07d825490d736840b58d8a8ebb14543ae48598236083242ac1a501a10fe628d83f90cf9214e21c818c9093074413048118af20f0a3fdc3e907ce339a3fac0f301d633b2043cf47010d1fb603f82a301a11fa62e5833e8fa703dc07d8cd88fa3040477f425580ba2f020e3c28d038e09ac12a47ab819e02f43cbc21f003601c23cac4b70f2710dc0c6474988621d223c8c1911ed204c23c6c5230132062a3c3c4ef0ccd1e1619388548eff0b946af47778aee161a3bac46d0992122a3b9c41b0e951dc608b82528df3148437c47678c56047c12947658c56094a3afc51905591d7623d83128eb703f40ae475788ea0ab23a8c4e90e691d3e2e4867c8e930d8c16d47478c523b3239fc5350ec50e1602a838086fb0df400e83848e7b0f6c34585f48e77137c1ee47378ca63b3239ac51308ea0cc2397c6af0e9a161430a84888e471abc244472188ea0a6238fc6710cf91c7632b84c48e370b04386471788e60aba38ac47306611c4e16082dc8e1b195c17c470b8c8e19f2384c52706251c1e28a83d105d51c161b782ac8e07195c27084be8dff1cac24545078a0e0f8237ec1f70d69186e30d867c8df7049416e46f982320cc2377c125041905ce0d981728ddb0a8c7f946eb80be1c347bd86871efa002c10846e980f2108428746e58a2a0bba371c05101391b861ef89ff06ba3aa2355c0f30d551b760d380f30191107e02e84ab083e1c2c09946d98a3a062a369c04501391b4629f847b05d51b362e9840e8d470b9478f41b5810e1a8c0da46cb820205720bac0fd034605d40ae46c982ba3cdc08182ea8cc309ac0e386608d8b10e41b641538afe054a361c51f1de91b061b383650c711aee21582da8d6f10e416d46b585823b12358c5cb06051aae2b381c08d53069c0e046a78a3e19f234dc1ad0d351a962ef80d08d473e4c36446a1809201c234fc5c707051a3e34783168d3b0d6c096469b85563aca34bc5c906051a4e28f83308d0b10ac23046838bf619f2340c35b096e04b233ac031070119a6321867c8ccb12ac0994663855617a20e9c1d3040d19861468f6704a9187617383bd877a3cb41dc44f789ee0f1230cc0e900e117761ad83828bb70b8419d45c786c20d7c31c427f84fe19f22e2c06b1e520ee22e1c69500d50bf6079846085eb0bd431582fc8143019405045c180be3c422dfc11b1d3516ce03b88fe8b5f01e458b441f883e3d822d6c1910d9901ce0398b1c8b570eb4760406b80b601aa2d3c66b0b5d162633585ac89f719b427d43c38c7a1622107c05f041d022e039808a84ab01dc12a415780ea055a043c073010d0e3603c83c280c301841c6421580be) (ReplayFast.packedGroup 6 0x3d763158ecc9eb70d6c0cd4f599d563b127aac1e9127d301e2ec8c069ea325d418089cc9e9f175433e4f4d849e1d8a68ecd1d1b8513f627e8ee49e9702f42a64f4988de11c453c426d8bb209b222cc45908a203427a2c30d132d3d0e18389ea97ff0c345ff4f4189a625e279fc37905313cee02b83810062080a755c1f303f600ca634c3b709f52f9e1868be6989b0c1c4fa49bd86463aaa4c5c30d12e917ce4d2830113f11626186898a887b31a44c74271937a2592136c63d04da1a247728c4d0ed610f42f9826b0b1109b6136876b0e9a1d8450d82710b111d8e3b185889d0b19747428a1a9e731cc43bc4f0d9e1a2bc279ac4a90ea539de29a874491df148c73b473f864a23ba13ac23f041109b62bc85f304da09d439f858898db18f46364f33823213b419845898af21622798c48d18522d3a797c301136d36c61bb8db09e5b0c044e04f2b8d8204b2791c63d18993c86614858a9e3b12fc26084370a910fb622283ec9e3702f42a54f19819a11823a0c7410ab53c5e23e86388edf0acc3b744fd8e7213f278acef500a20622788c30113b53c3e15985f28ed3106c3b44f0d8bb22ba2785c66b16193c0621983408d1b19343468ec89dfb0dc47644ef98f02126c2ca43bb88de0eec26a8371088612241f684990e593bd60c2818901d6027a778c60b11e53b6e191832511e9223e183830f111d3b66327864b13913b5e26d8a8893bf13544ef4ecb9d96263c26a89729d97136c26c896a9cd313644e248af860222ba492c07b010202d406189249b6311b44794a7394e6135426d8eca9567398c6d885551cd129ce53984d9156529ce53984d3150d2ace2658ab29d97133c53c4ec18c9e192c4f94e8b8a4204642768e8b066123a619288e89d6f193c32689449d67262429489829d570c9447b4e2f834a06122abceab1c5e155c6d44eab8aa615446d24ea79b4e38b42aa8e349d4b01f403d81889d3f112473d48af861622ba620cc41081d39fe2908e7e9d3b01747ac4e9b861a31a273fc4ed1cfd3a3e0f483291d752d360428b4c9d1718a477b4e87809a026a73fc11905b139de2e786689cbb131c39a4de38602278230bc6f10c2e0b52449c30f1125362e19288f09b0b148408c82989b073a1432e4c6198c21e3a6afc51308ea357a0b9c08502e5357e1568735070b0d741c24d318a2611d402b805305312b6e56d87529a5311bc554c46d155120961938325104934161bb88f29a0713541ba848899f710a467d4b49837a2d22608c35d182133fe1bb872e859f0b3c7444c71865231c267ec30f113d33ee22b83de99ef135c4ee4c0d8cd6303263ec51b18f9318e631875291e718fc4794c838c7e0f6c24a8bf69903195c25f4c7f8caa31ca63ec4570ad53036606878e809f013c0514c778c560822639c599041131c60f48c4c98db15e433589b0929f0c344ad49439286253c4b94943861a250a635c579167d1bce37982d498d30c044ef48d5861a2352633c30d133d3196076809c98c7137c24749bd860226f2605c4291815318629a8b3e9563318426a8ab098c313245764c5d8c1e161239dc73b091d316e23686fe98ab0d8c218834098a338b4710839b1c2d253e18089ca91ab0c2c46a489d913a0c144a74c4f88da2a92626c66b0af23e3a625c4d30cb93126326864f13ad31162948eda988327fc2148410814b0204156833106ba02923b1c7630a6a2d3a448c30f112130fe00e820498770c2c46e4c3988fa00ca61ac48f09120b4c2434943860e250a619c46701e6061a616c48d1853137c3a9483f864e20fa610c0f308cd307e183894890870c9c4214c198aee26c260bc30b060222c260ac47f0c71304e1ba872f0ef5304602b8382981f06cc76d4c0d8a6a2d42605c4350bfd30262ec8a98980f0e2c2c94c058cba19344c14c0386ea3b225d8c4c9021206cc5d887749803190408486fe97ff0c1c4a54bfd861a2c023c8c05d0f212fee0d98bac9083210419089568e7f1cfc2c34bf786ea20425fac77b0cb920e61918327107105c60d9817097e7133c53a4bf1899e29da5f7c1d70542099a5f6c1a303812fae1ba83c297d3135c2648980906f0c9c18d883697cf0c1c4a841b58cd6267a06bc0d7036900fe119803e8a8f13842a3441f833e107a07cc28f01f12e3e21f8b8e97c70c84778408b8082022a597c515165d22260d388888d47067435145b3852e16ca2d7c41d0b5d206e0d5881a96fb148c5be4aa78a362a9a58bc653162d2f8615482248d57069c355407381aa01ca281c1ab0a051f6e33787da8c33011430c433385420cca5efc05707012f6e027820697b30f7c1a0847506ba0a625ebc43b054a0342340c4370d012f56223855897a713ac2b54bd18c8219bc18e83da979f13a47664bcd839e08825e5c63705f52f1e0e2822b041d2f1621d8bc3835a15225d2c05302511e1618d878491472e944518d84974314641984b9b8ca219345854b8f87462e822d5cb8f199e16ac6694b8f97362e3a5e0c65705f52efe1b98a66977b2a5c1bb8a64810f00dc04345038206140a369c0e90da52eee0e88202907b11d4189481f83561d6a1c8c35b0721021e06a808700d5037606e806a903710cc282854883cb172c2be83cf04ad078e40d81e3104a079c41741e383c6079441e481b9032207c0f4881a972714745c94bb98072037c03545e5839e))) (q (q (ReplayFast.packedGroup 6 0x5ec0268128a0d7012c0384d6186ba0e0a5fdc32717f52c766b08b1ca0d327341978a1082d7285c19789d681af05ac06b506787460e6c65f50659c620d1c6d75063803600c41c1479f861a1e7a5f1c1b317c51ec618687b0a0c30c343d9505f826a092a3d4c12520bd1e9e3d487af063e1e9a82fc5211d49417608b8ea4a0b70c343d35059810201fc34b5057a0ae133426b87eaa0af1f7c26887e09a5f11b4266848a928f01ec03f89469147228c69747a9863a0ca43d45055810201fc03e8fd7039619ec31983029faf19cc06180bf010201f47eb4e8d8ba63a32696c65503d52e065c08d2c8ecb1d941044b17810201f43148b170a220bba56bc0c30182020403f8ad6a0a707dc7bd4ea78c9a360a372c02f09021b9475382ea9b07360c5a7505183ee0a0a60dc24302792f2660d834f17913d1e1bb8b4e80e73d1c039504f889225fa826c5051d592cb61f88b2d0b15412e263814087ef0fdc076842908c541262608a72812302441445047844a0912822c4d914f5410e18687b4a0832a3c26a8ae0a07f136426d8a82a07b06f40a041d9843a0764762503b8c7a3ae240fc6e5103e0baa6f3c31f1bcd1cbe3978bf48ceb006c33a5039809a028a81bc3a91c09305660a8032a06b11cc819c65709813f8627582d882bf144428e815e850b19ec1424045808a3f82818ca2d06ba007a381c4730e0540be527851909ba40b602a82ac8e4f2dc42368726a047148414c49df8c52277a6c0c2a504cd34de215818c9a6b147c16c4d338b32199a680c56b01e615b267cc63f0d1105a667c816d02d2340267cccf902de3602696cd2d19d134be6778d2f02d634da695cd2b02d634ca696cd3502d634b26b4cce7073a33a26b3c03b2045323e6b48c8f074a359a815c02b070140a60ed8260a04f13cc0af502586c20e020c9c1931aa5408e11b806aa04302e40668462a03f146427585729ba700646e9501d857e0c62753c1ab02b9374e01783808b830b9c6e945578aae3a9a009c1d705420872006c00d0026170280dc3d10dc92506183830d1281406602b82069f773e6c019810f04a53bae1608eeb1f75405e31e88e30c12181c7c750158c6e18ac25f476d8be21db42c25013823e0832808c37509b2302e6c1858a8bbf302c2ef8256a01f0f64175500d82c2091a805cfa106312dd63398b74a013015c6864c17982e0c2c182895093e327c4180899aa00b068c0ae479d80fe01ec140879ca007073c10e40c981e2018c0d680c8a00301fc15080d083bb098c13081dd04ad19960cf86648f17111c3c5483d8a2620f27ffc6af0e211a9e2e786a69ffb00dc2e24ffb876e095a1ccc14b07313fe6070855e9fef11b42574dd385ca374a6b0c2e505c635827fac6350c4e0bea799c2b9077d23fe47f865c906f0c8c41b4171864e05c2421c323108503e617380f88d9b026436648258a423cca06cc3231049022e06c808a965f172c59747578a261d5a205c65516251026205867b08113fce31e8688917f18f445f4ff183ee3b127f7c1e10b152e862758ba09fdb0c9415983508ab706cc2ad4feb80f602042074fe9962a0be27f3c4c11f6e12fa60acf9918293f8e314862b02093f86074809e9fbf04ec0c54d9f9b3e3a6e6fd834f1b4d307e74d8c1e9cd3145c7344fdd8c6a189c17c4fdb8432077a7e6c13904953dce0d683389cd33dcc17786d1035603424e5ce6913953c5e29081191d4911f623e836c9737195c78b489d97362272775c1cf1781379e12882789b6b0e2c5654a358cde19ac51a4a1f8cda19bc50f4d0d81023f32685c1171dd5341e6838de71a1a09cc6db4d079a0e09ac13b8d0a9a0f341c1378db49fb310b42a54fd781660bfa78cc0b91e313f4e6d58e310aaa38ea7e8c1d104c93f3e0d48efe9f9b0d740194fc595463f145794fc7819e09827bfcf7f14e13f165868a7107762b72516ca2d003d3efe1b483429f7b18dc1294e6989b639a27a5c0b91e953eee5e0870d1f730a9c10f4fb7886e0b6a7d1cfa3127d21de25588769f6b28e419789f89f63131c25e8a729e930c3c18388b095533d245548a7e96d719cc5b5415982b20c4a7d7cf9b0ee13eb61ad8b609f570d6c7cd4fa991620cbc45a4891861a22427d2cdfb1b7a09ac6f74fa3961a094451c4c158cae30527cec3030bc20982089c11300653e6e16182c500653e661638f989edb01940638f6c925724ac26a891e9f330b240194f97885a11827cac5eb0c013bee7af85fd0a1f3bec00f405f80be143a449c30d11253e4e221855e9ee311842ff48d591aa3dc27c8c159036e061267eccfd061a0c2c4734f8d8cae11fc16486389f13135426789689f0b0c347654189831606240db8efe9ef33de476bc4d91dad3e0e64084bd08fa0b6a7bfc37115452b6604c8ad89ef7045c10649df8c6e0bda4e5c9df13953de655184d515e53dde2228e6e9b3f0d141a38d9e94df110c5374f75834e152a67eccfd13491b3629186cc9ee7145c1754c17982e227a7b8c98f061e225a457c443115d3db6062833905e922763258ac2911f223c44e48af86e21354723471f8b9a1c7a44ec8af1139223e186888e9d6b134c4bf4c718c7a31c44d24eb19d621b841e48eb49ed30c344c44f2d9e5a25a27b3c4d909a6245a53bc4d909a629da2d3c24f0b4d3d567aa89a49ec318a41564f5f8a3a19f22d3c3b70b4d) (ReplayFast.packedGroup 6 0x33ac5f782250b7a0bcc31c41338dce33942188ce901ea335c09986651eca04c466f819f095602a466c810100ba00440168fa7052e338415082250e1a1fca098c13119c502c6016807700f233840588cea8263335c0cf843119d212ac00880f501c604c467a8255005a01dc03c8ce119d6055e2dd8d808263038c66b819f086233a425580110b224204006c6eb001a0182097c42310ed02a60e48ce5004e338c0ab8021034a04c406880a919be10c46748cd70456105c09787f51912336c2ed85ac845707246728ce302ae06942ed8ce301c61afa0e4cce30152337c66b82ed039104c61158cf5086233a421781308393055c07180a919be1afc2188ce919ae008401381a50826105c0688ced01e21fd46448b9f19b5055e071822b19ea02a466f81491fc6335c0cb843119d2004407a81a5019e0aac1528ce519c20bb418a81c90d7e055c211841709e633c4676854d1f9611fc7e0422b8152337c66b819700ea10c467480110b22109415d8ce301c608ac36b8c8905da171467242bb886233a40548cdf0b22335c20f82e70575107e66b80a919be0b9c36b42bb886233a466b80f50042009c0d280d301ca0344676842d085233c420f8cea81531b9c0a4872919ae02a415386b319c902a603a8cd7032e004402e81490e520aec75f843119d203d401681a5044a087c17082c901523e9c332810519da127c2538cf1090633bc21685630a891ca62188ce90042009c01681a5082610942118cf519e20aa411280d105920414241847f1e951b9e0718ce28daf10c467484250d7f335c03a81970d7b03d40088b988d67065c03a805d002203d415d8ebf02663c7a2e2c2a319c633840718231172d10c601782db08620b8466b802d019e08942d9c2e719bd10c62d9843719e2335c209819f085633b407280f5002210c46758079173116ce01782da8b4b33c425b83e283931afc37386bd1f66072417685b30562083a115c0e30b222da466e907f210633b20e3c22f19c504c68458cec816316ec13340a9814e4262008c28b005a1b5c11282c905c208ac67a872919d2071c2d286d7016202a4145802f00320084013802d168a2d0c10f822719c60a341488ce119ca16e42dd82f30c7233ac66b8e7d02060d6466c85c5191208f466e909300221acc67786c702620e0c1c687fb19d917162e2803b19ba1b3c6794729805e08ac35b8cf4838f0a2c0168267038e33821f1c3ad19dd003e671800f20f9039607080e507c51b5e8468cde8d47076c13341a5834a338a343c0cd0172119a071c0e301be0f8e66d800f191106961a7834519b6069467242b7847e33ca135c18d19d108ae1498ce2842b2de466d41ed8d22234435141c7851a338a0e2c3a319d104c60e28ce5001e336c0c881ed19be085436d8ebf02623c7c24f84ab038e1f4a10ad08d178d07b605382a701e21e5a0e3ccf10356158c7ec41c5801e0d1c66d413385ca335a008c4a7002103ee0998e92801f33cc07d8ce9001e00d207dc0ef01f6337c12090950267007403840fb81f600d601a8ce4801f421c67a813319be338c007842f20f633b2099c0ef0266029c0384133814e006c7dc40fb842a003a01ac34519c5003e0778f6f19ba07141058063034a2cf46708295006a089c007820f0db63afc0998ce9210e33d415580d1056e01f407d8cd88267018c0778b3d19c23dbc66e803519c60a540e2822704160694007820f0dae3e2c0e3813319ea16a43a48cea806b018c0778b3d19c20a547b78cdd038a04ec835807119de339c00e803519ae0b9c1158ce30502083c13586d71ad20f8c09681ed0e2e0dd44414215842a337c12087aa842b10c421584370826018c07781a5026633d4671829d01de3dbc675807919e233b411780e719ba0714105800f19ae083c343872882670aac35b843900560342007ccdf05ce335a005c19d00ba0bb40058f7d1f4e3ecc0078214801700240058132845317bc073828b054e0a8c66f8ce120fe420466e8b951d8608a284cc3a31911425e468816105c204c466b40fb81f6335a84ac7ab05b5424e17083b919ad42461d183a519da158c677429780ee0a5c7be508f8d3a0ea4673508d851e338a2e3c065168a2d0c6b3806b19ba00d40e7803d0066171c673508ba10a422666d834f19c541ee842907ca0df073c11e821e802308d4008412f884641ec67840c9a10a33b2008c01119be03241d28c8881930e84676839d19ce3c0c053c24119e5004614782e700222f1c67a86db0daa3afc34880fb20de04bc0988cd919b6000c053819d033e01f40358ce519e2421464482ab019233b2843c2b719ae338c0088cdf048204ec67780ef20d60e74673401185261094840859105ce084c36d86df1d7e1c3c008812e856f335c25382b6a10b0e8c1d08c89056f04ec677422984d608a415b4b9780ee2e5a841c16519e54206114823119e63374644907f02ca33b283fccf3074632247b780ef20fb0d3c66d507b883a105c6758ced0102032207cc0f919ad0d562c88355084a0182666c08f031532f66668cbd0746391a666c39b073e33325fecbfd132d41462e89050a0f328c419789f2897327ac1978a2a896b12e425a8638a0ef2404197890e8bcb179411150758aee165a2f2c5e5049941ce7cc870c82b3145c0ac50718a46101a5decbbd15ed41be0c884a7026141b607b8b9882f7)) (q (ReplayFast.packedGroup 6 0x2b400380d3017a02d40078c8900162d145a1816105e20bcc795849f0b8e425c3484001800e000484487f5001233a40078c89083202846784009800e003c20b87f5042900160078005191100060078c890002001611d8ce2800700345f74001804600040028cdf0042335c00380d3001e322402d8f13000600ec5cc8cdd05c20022010c00b034a2d145a1807700f201d46708ceb19b2075c1c98bef1dfe1734280867c800b071c0008021000a008e0038cd70322336c3fa819f19e2003c64483a919ce42141d68ce90d0233ba002cce3038e335c00380d3017a003c644805b1efa3c4c02f8fb3000a127c108838b04d5008666b800701a6003c644807700ea02ac6708cd9174e1ae2000cce30046003c6448001046e08c40308cdd039e337a000c00701a6003c6448cd719ca067400084f519bd0006011800f1912000401d8cdd0013073c00380bb0041000666b8ce5033a003c644805b000e034c789802319ca335c03b80010012338401a8cdd03a201840f6805c80c3001c05d800f1912089c118821d19bd017600380d3001e01ac644403599ca003c644800919ae067400380d305ca0182011cce50046337c01a805d19ce002c03b8ce103ae01e46758007016e402466e800905c2335c0ce80d3001e322467180619e3e3ca46b3405d99c6001c03087f500b9018600783a9191100d666b819d001e3224170867f19c5008e10582f480430adc10e4007800e33a40108023086e029a011c035004633b40038ce9001e423c64440358042008c676800719d2003c6448cd7033e1692011c023000e33a40078c8919c600d466f823101c63a64673803d00c2170c38c4061800e33a421582db06a602bc6758cf5034a019c07d80b10fda33842d48cf300c22d145a1838d07ca118c34285fb020633c40ca856919b5040e2b38b8481f7338c01a8cdf051e038c0578ceb00f2003c644805b00c2001c67482311d32339c01e8f12816333940ce8cd6815f001c3a48ce8814f335c0cf8cf0800f001c030c0af0041001e66b8007006a16ca003c03519be422c67680a7001e32246718231051e084c36a86910dbe1c3c01080e3074a33bc03580071706018466d849f19ae067c678842d1111029e2c8802319e90086671803519be003c0104035814e0a9c01a40a780ca338c0078c89034a02c46768f3d19d603ec674823b014d03ee0588ced00ca069421580d100561aea053c0b119da019467181a5076e029c678842d20020344670802319ea16a407d842d001e3224848846681f7008c6798ce101c617b42fd866104f6337411f87a0814f02c46768ce319e6008c67a80a70526038c0078c8900b61ba434886cf1ace3372058ccf30162338c071800f1912016c36780a119ba33c401d8237083203ec67a8293014e1d2467580791e2503ee0d28439019103e61f9846281eb14641be40e588021a62064c06701a200ac16d40b1a11633a2054c0f101f5029e0cf8cd681431e541f1402399e6338c2fc842f004617a2046c42f0bd1008e155834519c9008607c8c888023118c28d8466801b1734144400b834a009c010802f19ae10c467480a919b2002c20984250846107420b8cf519e233ac676850506863a5440d8cdb08b20aa41558cdf19c633940078b9f1911002e66b801101ea008401381a5020633c4050800b001a33d4058843b01a2008c3fa8cdb1752338a011c00b020633c40068cf5016203940508cd7002203d40118cdb03220952006c00d19c5008e218908519d100362188ce90046337c2c8810319e2002c07280a119ae00440108027210200340c880c919b5002e050802319be10c46748cd70022023437380a719ea16440058ce50546338c670908104522e5467686df0e1e21ec1aa8ceb1d22339a053c0a10046337c66b801101ea0aac1528ce519c20674176852e811b02840118cdf020633c40548cd919ae004407a850519d601e437380a719ea0aac672819d0119029e37380a919b2040c678850519d613cc050802319be10c46748cd70022164400583c719ca16a41518ce081431b9c2188ce919ae129c677849f020633c401080270142064466d80a701931b7406440a7819e2222050ccd70046337c173849f0142335c00880f51732040c67880a919b2008401381a500f233ac21985051e960342050c10319e202a466c81a5019e028403c8ceb0a0a1532050c6bd19ad008e0508ce3054e3394011805d8692336a011c0a10542338403b801119c6038c66b805d054e33940ce86ad00460aa467a80cf020633c40548cd9086233a4053849f094e33bc2b281331d5a33ac27985ae814f028467180e319ae0a9c672819d0542338403b813081430284644802d014e087a050c43119d20e8c050413388664132050c10319e203940548cd9086233a466b805d002203d40178021004e00b40d28ced0dba10b466d80d1032203c46448133093e129c67785630a8a13cc2828ceb00f20d647ea80a10d8e00f401d83c119ce33741f28bde8267040c67880a919b210c46748cd7002203d412a8079073e33ac67385051d2103960108027034a034c07280d1085a33b2081c6e701523364099810305c21bb4670807719ae067c2188ce9095604c600880f504a9040e0988cdf02660a9c66b819f086233a425580a919b2040c080801101ea00b45a28b430dce3e9c03b807919c2) (ReplayFast.packedGroup 6 0x17647874279917235ba053c099014d031e39680c58aee26ba033c1251f7a408a032c63f18b5018e7b68063102a0c1c3e540639eda1f1c3e580630b321fea031c7cb018e031419d8813100e203418087bf060a1e8c033806500c609140f081f70eee1eb43a587550e9a0c941598fa10a121dac13c85f50892200c3ec84ef065e1aec647861d1b991fee18287a28b8317046b547c7818e031419d82090ca620343e38b750f951f1e03387fb1c4a0e2c3e34b798ba21c2a5bac06505ca0b8c6b14b698aee3be25aac5190ad51fee03287fb1bb12d1628880ec968717046b582e31ab92cf62668b70965b22e46b64b2b8c7a30620e6c47503992bae7c38a7095b319ec1814a4386e6290a56acd8705ce354a559c4191c790c0e12b8303054a40a2547c3731815296652c8b8f20ce331a52ccccf1c920e7c72a4a438886021459649d583c2405a116c577045926ae29082d8930b38f471585a91be1000e001828092ab3acc4c8423d809208f403880bb20dd24f67268e590736398a03ac0751d39245e05f833891030c1c440462f8cae13045c6862f0c6e2342476c2b1056a24f2472c63d0c7e2a3a46dce7d053123465cd8c14825f01d409748b9917212ac2528e209173388c2538e34916f1a44157489d85820be244ac347069e3592241c483090200ca446c88d13d20c3c456488d860e0c1446d487b899a135c464487991ca0acc44540dd8472037243bc573034e15aa42dc66d183108b624a849709360f0c1d8822d0b2d117632a8ef684bf0dcc1f6419d88ba17fa0ccc66f1471064e0b08244832317342bf825f067d063e0c78197032206746bf418f8326063c0cc8d568327064c6a8485583ee0832428cf0d15d5210603f8bd6905306a436547d3947e0dd452c46b38d66217a36ac57d0afe1a42368c7d305b61d2413d867b0da1154e36a8eae8aa3154c6d7855115651fee1738d708aa7154c55947f5915e297a25fc47b097d1fce4c184cd12e91f4e2be83d904b11eae33d83028b6b18cc2da82ee8f43060c0c585171f9d1e6e17989188a0f141c0b8479786ee318c588476d894612946b5474f881a2edc203473b89963b247ff83ae8e5f15dc59f472984be15fc7ed44f7899e11c429484f68e2b0b24082470f84be15fc0ef47098cda19bc4aa46ff820e017a045c08b1ed63e0237ac47300be13842fd869106b60ab2376c5ff0b351bae07786a08dd3005c81546e785b61c72372c44917f50d0e21a83428dbf14f464046dd916e1e6a36bc02f003a04a2363c6570d8d1b567db8b8c8d9f130c7df84c08d8f130405082a70b591afe0f881f90065035606a89d48d7b11cc3af46bb865e4072359c32f10a105be67c87430c7e0dc422184d50526157c0b78b2a8d5b115c3014271928209c2353caef036621e2352c1490e111a8e31586230c6218dc351469f90820c74195885a8d330a4417741018202058a257c64d08e214a432e8f39095d1a5e32286a68d23044408e80328d030f34372467f8c9641d2332c4e70285177e2e485de8423187c10846618ba62dd2316c51f1e7d17ee27090348be7019480045db8cb222722e3c473205d17166138673003e19c476343c58c7e0f122e1c47b1cd116f62e48f9c8b6717441444173864a05ca136c66b04d90e4628b8f90850b05e41c8840c840b080410281d1050916be28d857287f701441ae83fb070103e621480f88b5b18a45e5407780ee32f41d283a1073a32ea03bc0770b5a0eac1d38cc28b5b38fc1d68cb880ef01dc72045a58a3213a42b542118c4e18d431682108acf0ddc26b872e8acb047c02f45598c761e3c77785350c122cfa27dc55909f610fc1db90708ac73bbc32e860f16a9151631f86fe8a771094601452f8232051a280c4eb0df113f60a584fc89eb0e6c21141b5836a3bba22cc1a91e6d10c631e8430887b066c72c44318aee3182212cc290b09108e2bb859280ef01dc729441f9a02118c2b5441d97ce17ca20ccb0b161e176458643d79cd20f5c06881598a820562201c30304ae0a942f444018a3e0ab216ac2bd063a0b521f1c2a704490f1e7ae8ec486b3052c80e4355808a04f21a4c1e11ef50bce26a854f09b624ac2678ecf122d04ae76f86b5023604aa178c37505250bb61b78ea68577054c34b42b786ea0dcc52142ab899e14a477142a1864a0c6c414429780ce3eaa149c63f0e750a460ae816303560baa12ac25511720a361b8888c84d7015434f425586ea2232118c05b04620a3c7894237816a02fc0e0422b98ba1e3a114c3a919a503fe07f8c38843f14ec2b8842b097908560268c648427013404e42118d82066a0f6cc1f087907268278978838f0cbc73c86f506a107162e58b7e834b00c41308265054a07920cfc57f001d06562018682826700b400c82028263173c74041038ba207e414440fb930a225447689ab130d03b6338874e81c7178435240d38c6a0b7205bc37b176902c6160811b05b902be30586070dfd02b63258ad481570b045e040a78ba60a22050c6290c6e0be203bccbd07523312035c5770ed901862e4902504ad017e270871480bb17642f8403586de3fba011c62b0ee100861928ff2801f0f44358400d81da026a005c5d315b100261558854800f014468640058bc617a421a83028003003c09e8005000e1fd40078c8919c60714000829119ca0a34670828f19be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251475b8c4a9acf25046358bfe9a1b0c8c4a84447888e39ea666c77b0efa1d341154b758b0a185424641218d9604822b2c51f0ac906ee0dd8ccc8d4b1394352413f89ca06f408b86d9008a04fa5a9c1bd16e925ae6b58b528d4b06f460a455b8c320a220b8c61d020e156c352817092d334344b484d112d52df61b7861c96a7191c2e8885503ee3fc4098811b05121a8c04e4501823e196442a90131ace2232049c1bd0a3a062c049878d0a0213ac5a989aa96f3078405340b7816e094a377c6730a222de201ac0350ddd248e5cb8ec485630ac44914af58886258a51eca3d088e2a0a005cb7d1732002a351c5d101761a8c1414835864e0c8c41a49f195261cbc520405d889201724f2c91d173a28224a6c38b15e920b619383251059211e193831b108d209e1938325104d23964f389e313ca15ec4e846fb83360d9415644f58bb213d402e40b78c6e02da297c4eb0a5d159e26b8566895f134425740dd8a421bea01dc03b01b916d633d85b48d031454340462d8c762392302c4770c5913f633784fc845718f411542ab8cda0aaa02dc05b1e2508c606f8230815f181405743d788f60f5a146c3e50519071e18d81c6903f145440f492b929a27c2409cd6f125515ee328857a8b4f204c2d386cc9ae3111473d4d6f89b2136c48c48578636215a485c3250636242a415c325064e20aa552c3711dfa2ecc55249c19dde0c1c26c84d3138102462e9809099770dcc5204cb59c4a32d41cf8e1a991f391c70285ef1c9d0d066478341019a1d6c65d4d6b8c623fc26b4c375136927ee1ba837313f5025604a805885db134c1764035806a019a53bcf2314ed359e0f08e84922f030448b4d659dde134c8224d63946a3bba5c7c11f1f7a2e8208ac115171e083205bc2c3022a02dc5cb47cb972e1f2a6aec32312fd354e191897092af0c6c19189569aa32a745088b9d12411f2e5cf802d0f9534c60fd88589a1b135c26689789a0b271c26689d0907f0c8c41f4aab943234bc5554d018126040a2f2c5e504952426192831b1211228618388a099d73404503464f8c16193c3258ed919d626e2680c9c715162e7448d4ceb9a0a278a40cc327064a20624a6c307061a2532090c75b04a5044e09081fb03e6044a090cec5041a04845cb473f99d61cfa089cb970226094a47cc325063623e267fd05103ee403267dcc8f0e6933e62e986c299eb2e5c08a8252921b0c6c192890c99e70c1c4e54cf18c221222677c30d128933b6288869894eb134c26c8a74920f0c6c192890686ab191c3b881170c620d5252ec37114b933ae18e8329120d33a6022818a99cf01bc1264cdd88fe33724a9c48305d507be5c68ce681cb03940f7456f8ade04dc2b5487b90f6254a673c69117412f4e28c843b17a533960dc813c99c7038c3004ce1864e208a66fc66f1421337632b8fe699b73c647734cd98a522ba222dc1430dd60502229c45b08a6034266bc0bd019a07025c9cb930ba219c4339860319f63bea417c325064e20ba600c3231b150cae1958c008b0316047c64cd3861a25f2663c30d1339330e288867c997b00c400e8202997720f42198c8e82b311ec0ac41dd83ba09ea65cc141028a011c74b4c8f88ea144c07ec69901fa0bba2a0c47b0a821c72644c86f1262021452f4c65817202f42a44c6181723c6a42bc32710ad254e45d84d11179049e18d8952814b316c0524115824e045235ec51f0d7a317619882ad06f21a4235ec51f08ee2e34348837b05b10a8619382a08b8f171c35e4c5ba05a0cc235ec3810d79303e1938c0e83a711d40e9452f837a14ba62ac0fd02c528b67938a2c801306fc0044115822a00ca622c2c905f5074e32286731a62074a61cc30d12f530a63358afc816307ec05845bf85823b7c2df8ec4984f0c344c94c1f88ae029c0058c1116f91ab62e786ac8a6f137435e44bf8a6e12fa60ac4570b5d2f2e1ec825686ab06f436c8b9302620d525c5c5cf1715140e28180991795301e28d85b683b7076c13249b18c7a26c25fdc05717192fd633d82888e27047c3894bdf823e3b7a5ebc0bb1d412f2e2908735066211e40c448db82a60962281c5210e6a0cc416c847908ee0e040288188835306a471741858a42140408c84eb037a15b4281818480c7018c46d484180c62102317c0630c5d120e031848291a3018c46848b780c622da36ac0630da91bd603186f48d7f018c35f469180c61a421ebc06307ad0aee03182ba81ff018c07f40e380c6038a5e3c0631e79001e0318006976f018c804400980c600225d4c06320e52e9e0318fae973f018c7dd45c380c6170a5ccc0631a192e5e0318f9a972b018c7cc4b8f80c63aaa052c06301491fb603187ec8d37018c34d45bf80c616fa068c06301a100ce0318032971b018c73e4b8583660c9c6224b8383c23c8a364cc5503950bfe36482fe91ff0ddc47f88b896ff2eb41a7873c96eb045c3c6456786ee159c47fc6090c162b6c2c248b999fe2fd240ac1070e25204e2e98099050d203618d8b2a863f0c7c59548078c8a03b2401c0630906403c01947fb8c72054e03181528fb3138439a47cb80c63d623e3c1c102891efe1bc84008227018c09081128af715ec60347ad8c0e184447f47a3864219bc2a2476386de3aea37dc1250df618dc198472184a21d8a29dc3750aee14ea35dc5250cf9187628987208a13) (ReplayFast.packedGroup 6 0x13c426382a1066a0df4057816d0f5212dc82a87cb10060d8c1c7867b080505b625c8c33020102be50f80ae822b191c4a285cb060502be31d86890ef6040432e80af152104062ac85b3148d015e19a811f2026094c0f981fb0c6e18ac16280571dee3ed436e81150c0a0f4c027810102da13844a68297098105b643185431b1e350468a816d10f90f4e302851315de1a641e98bd88dbb08dc36e4057823e094c1628637202607cc09f882f00ae131c27082a11059015e12986350c5618c431b86470662253433d8057060520be4fe8aef022920b66248a1f1ddd20ae417882b11fe20b2667c60f0c2a15dc2a28a989987032c8234cbf8c662b5c5c64ca99be237f41378d16994b4194631c39b1c3531367148def0b5238e2625ca9b0d1e283a619c7ad20d10546338815097ff19cc66149b58aee1614397837513f60cbc4da4bfb9c5a32cc1d18e2097e3408423180cf04c2236a5f3c2730ced2f8e341824c935726ac6594b9786e623f25c1c63d1f1d2d4e16d86b70e92033c0ee46c38ce21b0a2dec5c90b7a095a584c57d06da1ea41ea846095df00bc28983d90d312b76659839f1c412b560c68fc712812b3e50d877716052ade694854494c7162c3bb837714c51aee2ea86ba943b19b43378a1c95631a0428a8fd70065216e1bb885a924f0bcc4934a9fa0ae1f9c40084c90fe12a16130800495070f646764a5b94b6007a53eca1f05262a8a52ecad711a1296e33885e3066d29462be88f91d7a17a251dc3cf0d6128862be8258938b176457c449d950e2954570849d15cd26a65468a19159d24a60ac89a90b8524463378a2a90c72bcc56e852915951e5e023820c88fb0dd454443cd803a18d4315863708fa131440d85490a2e0f3477a46a394ba2a3233cca8306e2294233bc37306ea244229bca8b06e2296a18fc53712522b9418f8a208b8f0dcc1ba8a3a8a6f3c343cb86a289bb137429b835b0b8d0f7e33c86730cee19c400f903107bd052e4e28a7d10c6052c56a4a5980f6249404080b5018600442044a079e462c024eccec118150cf6153833c93870df452c49c19ce229b42218aee914322844e083ab075a380a4e0cca9074e3292450c8a1195526ae71683a91c2d1ea63d489ab073e0ea470f47a99c2a32b41d18e108d0f1724301422984521a1c1d583a7199d1a1e65f83ad1c9102de3d48125016d03764db837d0dd219d409280dd17f60cc2131c26303bd0fde343845f005e0f341fb83c91dfe30ca114ce4d0452398a4dbc5210a460df24d6c697070126ae657839b1961015e02b808106ba33d24a0c179128126a61e980d0929b3ef4157494581020f3c3e5494388ce030c21781e50f95236e231842f178e030c46d494190a60962457ce7114da2a7c4578aee92370f642924919977623e2002c005067d23f66b489b6854b0a9413048f9867e09ec0408152915b04d4106405580aa0e0a450d0371c110ff61fe837c84672284117823319552286651823b1b9d1dfe3bf82e705c635b23bfc77f1ba92236429836c8823167c33343df88220f7a425c2e71af5211e32c859a906b247c3cb892e806f00e401b8000904f0b0432a82fa80af015402b820c8c17182c0e547c9885a15b2248c491016f0de405b47c58c6a0db2128ca0704a2246a3cbc37518c62d423bec251123d1c860678f9e8d47246454187211409196e5588bf11509193e1ba8f2118050fd622f8d3707ea0db2305c79506d916ce31f83db092a0dd42c2861511e514066318b76890b111424244bf94b62adc4a6844506e21cea24ec5770f2d12161b8838b0e750fae32b84e5097d0f9e58489371ae2299a049c11901250bb63408b9482e70f9c1f58d20827f04fc626414f8d4602742d9413f860e27ac0b983070c7604fc60689cc827f053c2428be7060e04fc176864f104d04fe0a783070c9e04fc413448597ce31240b9866b060e12146828eef064a193c47e4485860e2f9c6248173029e19ac4e08847037a045c7bd81e120963a12176cb5311f105ce0a78b8f17fe0c1c0a78173106a19ac31d8c6d0d120dbc3bd8537128905ce2758ed1023233bc17689aa829f0c1c335863b0a02053c47c86890f1e1dec29a817316a21404183866b029e23e431d86890ef6196476c89cb0cb9053e2808be7029e0c1c335863b0c9e12743be89dd061e15e4636860b11563b94242865b1e663fc23bec307029e2f9c280864f093a196426b860b0f9222340b9885520a63fc43bd81070236213c4d6853117c62e5c34089d88c1719ac7918eef03c2182c10681070a891276335863b0f8a271418788a507ba21548298ff1093a041c08d884b13522f8c5cb86811385193e18d830f108e414c450450197ce053c183866b0c7615946248e730cba14043bd88f90d1105ce18389411de6278a0a7c30702e619ac0a788470cb2272c0f6c64f1ddd05ce31d866b060e07b40a788470f1e1df41ee849d0cb2047c4568943109e27744db88fd135a05cc4f1814b1de639744ec49439e46078480948ad823e21548098b831119053e0f683070cd618ec08b894307b6053c18787711ef60ae40f08f23135a22b442a88fd0d1e0d146f34943860e07b418d88f920a60c3c450494199ee271a0f6c66b060e18ec0f6883507b612546b341ed989619640f6894117fe159c4a14c4b860e19ac31d8ed11a1a1e3c3be8945861a)) (q (ReplayFast.packedGroup 6 0xcd4323820d1d8a046c31b8631057218ac05181db18e6117c09082b704be2bfc57184491b7638b46888ded04e60bca12fc45f146a18f415f825f05e21e3c1ed879b0a6a1a2c4f88aa10d1e017450442f1857e135412fca350c7a0f74256878f0a6a2bc42e3825f1a1e2ddc70a8c6d07d2298215fcdbd1a2637bc5f38e1682430104762862b18e6117c1618631041a015c1be8163146a0a8419a864709ce04e46618121056e1aec3d486350c6e05e4305819a856f12e483c903b1369058e020805702c604540f981fb093a251463986270b790456338820d1d8a046c31b862b0c6a04520b1c041066a0bc40b18d331d9e0adc0cd82bf03e607ec0278b9f096e01f403f802701822b5c27f85b514a10ade02081631d9e0bc402b837d066a00c400e857d01462b5425b82b7098613fe0f080411a66117c02b837d066a150c27f8077048607ac31582531c76386c09a85510cf113fe15084c18c7a1e3c29a8ebb0eee2efa15bc04102c60f1a12fc25f0b8e2ddc529416385e2010402b837d09ce0adc15f81f303f6013c5cf8027017e030c591854b025a41546398162856f010427382f100ae0df43238031005e00742be82b70146130456a816309870f64240836c82c7078422f833502c6130c3d481390276090c11e88a9194a170442744c3866a12dc22f82a10c7a1e3c29a87a90eee04e409d88a910e9130619a82f1003a028c25b864700ae0adc2be802f098e19c4150820d1d8a041c31b862b01ca1304261863f1521130e3c7872b135221bc3728ae289830cd400e80a3096e0a8418ccccf0c7a1e3c29a85b3167e291a178c057054212e431e9079136a1d4c24a84df07b619bc30890691a06289215fc20d1d8a043c08d863505862b5c01942b78afa00c42de891b01d909ee25c9079136a1d4c26f9069180605aa135ca9b14d236c456241ed945227a457d82bf0631010602081e100ae0a8413581ed04f50a5e5588681004e2e7a13dc1990c5a2c343c78b010a6a2fdc55141ed84d607b402081fb03e609ec4a285bd0afa205c5cf427b84d606647da805703da01040fd81f303c20a8419a827b05e2130a13dc04100ae0df40f685c904d63ed40fd81f3066a09ec31a857d04a62e7c5a98139016a030c23087a884f709ac0cc82a100ae0104316878f0a6a013c1be81ed0ce23ed40fd81f303c20cd432385bd20b21d243e5802f07b20f540b1852516020adc1c787770f52343c439813b10d509ae0f6804103f607cc0f0805705420cd4323813f0ce2172426089450b7a18cc31a86270afa094c1358b9f16a6207c03f807b017e0304061854904f6102411282971f622c647e68e36898307b409f8ec10b9201040f0805705420cd40278297096e130426186330c4e15f45a990491ddd130e027837d0ce207ec0f986470b7a41643a487cb07b20f5429282b70f52090c30085bb127a32a440944c1866a010402782a100ae078414b84b7098e12d225bc66f16ae217c5018085121d12d67608eee856f118434180bb00de17920f6c04103c20a840f682b7140e2c3215bc1ed1f6a010402b8335093a0df422f82b7115e38b470a838f20810ade1508057008207840f981fb03da066424e82f108be0df415b84f085e315d42be8b83100a2e7a15bc6711f6a0cd432382f1008219c47da805703f60cd431b862b058a0b5c0728b01056e0e3c1218e1a83db01040f0805705420cd409f8297093a07b425a8f79186112d622f837d19e6385c71681010d46112433c449d8ce207ec0f98647128a172c15286350c4e15f4129826b14b22e7a152c5cb0d620a9412b41ed80ae131c150804103c20a5c19a859b186e07b2178c253096a04e43d442b783f607cc3d484c3027a08dc66b8bd70f9609842f48a20852f12e47bc90168083010476282c30c6a18ac15c86310c6e083408d810f020e015c15082970c5a0adc7da8199093a05b458683191ef20bc224ecfb50236043c19a85bd022a03942618b9916020e3c8248e16871f0dcc1ba8a44856f0a8409f80e51d82287c6798eee852f010476286350c560ae43188637041a046c087810700ae0a5c0cc8fb5054218b415b816d0f1e14d45868b5116010ade31681991f6a0a8419a811506fa117c0518b01115e1a246dd8e2d1a2238543b5881304ee17d415b4297854204fc08a80e519e602ba072c64701ca02041ec87ca81cb2b6434c4041898e3b1416186350c560ae43188637041a046c0838057054213c414b862d00823ed40cc80e5022a2c340b682f1063328a4347892e82db312c48f40e580ae083476286370c6218ac31a82c309e20a5c02081991f6a18b409c82b90236041c15083350c8e0df41f0850b01ca05b418c814907a613143d4838f1f2e02d45cf43d3896e1b2218cc3191446141c42e438f898a0db43d484ff17c505b676282c3066a083431b862b0c6a04e402b84f1052e18c40208fb506fa3f14072c11b0b7a41643a487cb098a2c241ec8c64808304e4263811b021e041c1508335027e16f408a90590e922e643e584c507b231940b68b08807736946dd8d111bda32c401d804104e6039214bc057041a041c087811b1d8a18dc318862b0c6a0b0c09c82971f6a131c15c82a1066a18b41c78115161a2c0441a8c0d18950e3e278820d026e04e4263810706fa117c3d484b708be166c7e9849c852f04fc08a845f027e) (ReplayFast.packedGroup 6 0x117c1be833502aa0482043ccad1a1e21ac0434155946a055429b89c50d45055618c83750f09048665b8e1d075238ca06bc4ef078d028e31a86370b761b142f440858d6612e483490790c7a0dd45bb87530a6a137c2468611064e1e3a03ccdad069e37fa021c04100f23fc43188c0700f201047f882c303ee010c4b585d120a20a2412e86d3208d010e02081f720260df4021813f1efe166c20c85e31ca1010e02081f72026215408380a306fa01e42a78ff105860cd469885cd128e039462a82690b36339c1268dbf1b22386c10981350086345c6d5818f01ad01e60208855020e07dc8098ff1058618ac31b83351a62021414b8c55024241440518079027e2fbc133816f048a032c09c8f1c80f341442e981f7051234c44a387cb0122404c7f882c30c62215419a8647128a079412e80e3044a33fc1228195027204d40d78543093e3de46fd8e2d1c52369c6ea877f1ada039c1478079082a1e42090c0411fe202140fb901310aa041c19a80a3024204fc16181f702aa064e2cd8ab282df13c4539854310c638d20aac5d31b020a0a090c04103ee34c40428ff10ba6251c3e58635024228ea0a7c405051104862cd900c814712e47da906902020dd4247872d09be12543c1865d0c121612042c04103ee404c7f88855066a34c4027813f029e3ed41be845f1efe38544578e71026e1a9c6d0404f808207dc2e6804f20a20a243698192809f34c402085cd128e1f2c0fb90131fe218d42e686310e1614941ec82570c6e0df41b6843908050106020804f010a13bc6994085809e010419a8d310c8e0214519813108ae02bc2e787cb0ce6007c09f83c90dc23ed47e18154810b34c40208b8f06fa028c31682a1066a021409f8a35022a3ed41c78d0f04d60e3c61282a10c8e3b146dc8637057218ac0ed816d1bd609cc6068938810b0104027864701da02145c785110542287c5808a9109b212d2042c041009e191c0768d3101462e3c288862d0542287c3c7853502de0df419a8121071e2ddc6878a65126a02144394121943e12d426c8121139905be50f82b6822b04fc7da81ec81fb0e3c70d404f8082013c0578b8f01fa138c27783c703c23f44150833502de12e41288a3505421e3c1f0858f0a16239457e8a2b173a24c207eca35027e0a843168419127e1dbc58740af971e34c44a28aa7022a1f2c0f9857d0549013e0208b8f066a34c402784b9015e13bc1e386671d9a07cc121837d01fa30bc59883ab184503f607e864717fe2c5c07285d481fb0cd405184b9096e0a841f0850b13d621bc515835915a102be0278f431601013e0208b8f0542013c0578a3501fa0f1c135c1e102c718f43c78f231d7614d41ba89f081fb28d409f863d0f1e14d45868aa31e8e29c2072c7cb090600bc54140af809e34c402082a1015e0f1c76681e10c5218ac59182530f96043c5418a1f098102be0208b8f06fa013c69880a305420cd405781e101fa040425b8162815f166c0208b8f06fa013c69882a1066a08347628107021e18d416180e5049a287c057806f026a0adc5f88e1b074e4192027c041171e131c27284ef04d6013c2cd8d310c6a15f410882530f96043c09c807f016a02fc06088db138509ae150813f1e160e3c636826a82c73aec0b18b9681cb19c431b862b058a039207ec0fd0cde27ec62341639d760c1c1c74121860e2a8a080cfb509b241a2057c37d05420cd40578fb5071e385a027c04109de13ac26382a1009e078407e866f0c0e06644fd8c0a81fb040402bc38f1d75013e02084ef09d6131c33882a11a6208347628107021e18dc31580e5015e0e3c53e404185420cd402b804102c628d402780fd0b3234cc63985cf16e6131c312862b0cd2094c7628515020e07847e88121097209443c783e10e56142c67585451432313a090c2a1146a18f43c78535057d03f602b816301fa2bfc25c8d31009e04842f18a3505420cd41798fd104a22b8c1f0850b19d6135424e8e3885e712e451a82a1066a191c1068ec5020e043c31b86310c560b0c55881db04a22b8c3c783e10e56142c6758ad109aa286207ec05702c60bcc1508a350c7a0f84285878f0e5614d4106810701fa0dd45ba412180ae058c0908aff097228d4150833509863f4425f44c380ae058c0908aff097228d415083350c8e3b1431b86310c56076c25fcae3089212fc128c63f17f2094454544bf937e12764e28afc85e70784150816f946a18f43c785350eee2a645a88b048243058c1508a350c7a0f842858057098e16cc07ecd511399013e020816300ae28d4150833506fa04840f0804f1a66117c15b80fd15fe0bcc57183e10a161fd467540fd8c7a1e3c29a8b830eee15e44388ae513e205bc530404f8082127425c804f18e618ac12981390c52166427384c700ae0df40b1833501fa34dc65a40fd89720df4150833501fa0bc46118c2b07522cc224ec041009e131c090816300ae0a8451a8c730c7a1e3c29a862b04a6041c0f082be81fb1ea40bc885301fa19ec2ff42bf8eee333c5f58a98809f010427384c702c6048402781e100ae28d4150833508be0afc2f1849d15fe0bcc1f0850b19d62be425f85d91912346224ec2a104bd0bce31f8a3d18550bc651a878f07c21cac2858ceb154a297a12fca3504bd0afe51a84b904bf2e0c2bc8ebb0b6632ea090c04100ae0df40b18a350542))) (q (q (ReplayFast.packedGroup 6 0x60415b418b8e9a1dac3a58fa106ea11f45508a9d00ba09ba0c0c041007605bc29183f702db0cd40b6416f808200ec06e81e503ee05441b780fc82a3010406e803b03ca12e40fb806720d20dd407ec4b90c7a41e451a907716ee1254021863d07b609b44854043946a24341ed403b82a20d6c01d804100ce045401880dd008603f4829814b866a099470d8e3d130a14dc090c37502a903f682981ae8087117c0a8836706b600ec0208067022a007401880dd066a095c510867b0b9a09840b08ad50176092c04f81171d9e062c09d8043139605bc080830701f900ee0209053008203740a8811506b6052c018826500760cd402080dd0b36019c0d78195146a117c1e381e1048604841f081630a162b8c67584d5135504860be81208077010406e8151022a0d6c033814b0b361754018826508be0cd400f83870c8e089c263865f0f2a1b0433e8b6b057206bc0ca803b03c2090c0908ecf02fa097c178417d921a242c2ec890880770cd40338195146a0b2c106810702fa0604143890715fe2b8c1ed8449092e00ec03483b2850f28d41438e151c320c7c2aa8da0850f0dd44fd83730cee1a3c52041af946a06ba0a5c367003a00bc015803104ae28842cd867b0b9a098456a80bb0e6e027c0a58795100509be4e489e5153905460208287066a054400f82c30c8e09ba16fc0bb0bc90b0e0a88041056f07b43b8426f936e0df409288551e9d07b631b87c482a301041ae8067050e191c0a8905308be0cd42ea826f16d607b20b6c16d0f510a1e00e802f005600c406e80410afa0adc12b8a210cf6173413080bb0196033c04f814b0902200c1b6854b050e0e5c1be4287803a03742be82b704ae173451083330062098433d80410176027c2cd824704960a1c09d9006856f0544020835d00ce0f64829845f066a07b4137ce2518c638c20f6ca1f035f41dc19282b682a305440b6c04104863dea0a8c35d02a2117c0208067066a3b3c3d484b920d205ac29d907882a30d741b4804100ce117c2cd89c3010a13c409c877120a618ac0f640dd866a010406e8115003e0544291905d02260d6c0b68b8b0bc5054606e86b70082037408a803106b60d9c5f0806702a206bc1378d3318e616643158fcd04a509be0188d8120a204fc7da80311b020d6c00e83351efe384c6f58b5d0d0a027c70a8d0f1bee0fa41378912835f414c2de415181ba054421c8ecf031905462f18041022e0074829864701ba04541b38365066a007c3b8862b060619ec16f859b06b6019c0188be108be09ac0d7809f031604ec0218813020232a208ac08106c6044a06ec3350082037408a801f1716054215fc3db052623cc24a848683ef07dc053416d8b96148c7f586cd022615f40abc1a51475054602080dd0a46191c0a885e2822b037402082c3022a23bc3128c72822b010404081130062055c06e82c320a20f3c09f835d00ce0cd43238fb50ee23dec31882b90c5a05b408a82bf05e70dd470d42c38082020408983cf0bc5052e08b818881bb010406e814b0047008c639414b81ba052c0208d310ee2045c31b863505860b14412837d06da2e9c75e807f01823a943d585e684e7289419789e084d702ec05e85e883b7178c0a985b90b62030452840dd82960cd4020877120a63dec31a82c304d616f409f8fb504e603740ed82f284e701043b8863520a6052c161826b0b7a04fc7da83350ee218d482982c30b7a04fc7bd8117003e191c15f82f3136e09cc5f0824a85e7019c7bf8e1a857f17dc0ed89b70cf909ae0208f7b04d60a1e22f80dd02e509ee0cc8ebb160109ae2cd8041022e414c3b8814b04d626dc0d78273808a3f7a135c6350c6e0db40898ad70bc509462be85bc835f1794154824a829701043b8862b035e3b3402081af022e1d940d784e70082414c3b8862b18e63dec08b808102260d740338369003a00bc21a836b066a090c2f485e301760f6404f818904f6052a0d7c0411ef6045c040811306ba10d40d7817308c20bf40378146835f0104040811306ba019c27884c700823dec0f087710c56045c829808102260d740338369086a0cd40d781ed0f523c641e641ed808a04ec0c1881b0989076e2fc82430f5106be25c8fb520d20dd44ec41958c7a09420b9c077048602120b7d03f208105565508c091539053e03781bf0289035e3368a8081470c9c4194085927a021472483a11c8502161d3839d1ca9013e0c680bd019a1f1a021c37d127a398c7268de10e9205cc42588fc808301040fb8043078e01047f8862b008631cc0518d31009e174c4a387cb10aa07dc06b9013020e18c427381390b6e131c04282c30c6a18dc19a814f031a033c133814c829f174c0a7814b87ea1ea2042c4b920d20dd404240a39a62010402785d3128e1f2c42a8ff1058607dc02180d7052e315450f9013012218ac63981070c6a18dc19a89451476250c0f2825d0146100c0b0836f0bba335c21d84c5010e05bc2ab8e9b029618fc2658aaf02aa2ab20a5c14b140905be50f84b920d241e4042863d0996055642b8c18810f04e41224085897241a42809078809f01040fb8043078e01040fb901310aa041c7f8862b008631cc06b804f010a117c1be82c5058618dc19a81390f5204e409b84e7020e09a41138179031a033c05e8213010e099c33d8286810f131c042837d066a0a4404380850bc6) (ReplayFast.packedGroup 6 0x78400680350832178c01186fd0542166c64281990f1e14d45678b00806b06942e580230dfa062c087811b006a2b5c0ab87ca84a32194433877510d1092e53c8a7f07322a1a108ca0f142a1dd451141a583ee06920c3cb151ec6061a0fbcee90045069601181a5035f19540d78150834b003401186fd033a0664150815103c206920edca7108622c2a0d7c275104d069631683db04f612545de87771601067608f818a832b2cd462183a3187905a65608a9709922b9a000c1691a560002092c3c3102215dc58140ff927231b449740fd864e0c6c42e40e58aee03f2006c00d0dfa008a05bc0170339026e28d809b024a02da04dc1250135007e793801e801b008c5ef802301ca0034058c15103e6191c38d80ab043608f47b18fc9027a160405840e580463ba4006815103c20a84072800d0bb60a846b140b18cae0b0432380b10e36245c7b988d101fe00cc1b384c48327116417a410581c60cfa069c1fb03e63b7c0878945032a16f448b8fdc801b008c0698bdf0019034e160871b0156064c10d810f08fe2c54082400d801a05440f981fb034a178413080231dd20a840c5810f0bb6191c0698a1f0bb63592069c5c90cb22ffc0698a730fb63bba0d2c0231dd20a840c5810f02a2176c0fd81f3001a17240578a1f1ac9067601583831fd506560a981570065064e05886710582191c38d80ab122e08640a988d082df2c547b9831281a700cc1ec82ba815f23e403f8153179600ca006c02317be008c05880af0bc6003426382c10c8e05bc32b871b0156034c48b82190c5e00cc19b86c082df008c00680af1dd229d4150815103c229da072ca7714e9034e160810f02de0b72057c67100460b0432380b102a207cc0c5810f015e1c6c52e891702a502be0c5810f02a207cc0f080d3004602c4774800d098e3b5c05781930cf6039421f88770ad6065475e854c832b21dc2b5854d019e10ec1ea88491441064e76b81e1098e196401a8a850196033c10d854d01ca10fc2b8859b20bd062e76f802281cb0a8450f8a750c761e3c29a877701ca298c54a40e58c761a243b58e7b1ecd034e01180b1001a1964069815103e63b7c08780e500fa01fc06080c315ae16d42f488f881cb02c477480e514e505be622816d847a050a006c02317be00320a8c6b5004500360118ee90019052e2bb8594815b10ec201400d801a287c15080230c760f84777850b0c1a176c32580ad0e3628c443a832d15990036150802301a6176c32e877b0c761a240a5866f1456284400688b91405052e31d874d0d12183c337866b1852161c50581e1102a1eb2069c71b015611ec10d833306723dcc58a80cd0a8232043ae85e90da20f4a006c65d07a2238c66681e106de11a4597800d0036013406982a48293172c361413f9abe33ea092cb5d0339028e19280a28227145c3e840fd86ee30b458840dd8422250205bc4571d5235843a740358afe00d204fc0b7013e2b7205bce11195a0e9470b409f87560e7465740679b460d3c6fc4043997e0a62020cc51008238541d08e1080830e741d38e1e806b054c0ed807f11f1008e020802306aa00d201dcd5705ce366201ac0350046010408b84ef207900d601a85e3027e0cd47da8192806b01043b88023008218d456b8113003a414c08b81bd006a02bc36c809f008a0b7a01ac1171ef606f460d4023808200d4089807f002e009c06e905d0cf623e409f89470a46145c78b808100520dfc01d8043004606bc0a54043808200d40898f1720ba148c33d894700fe005c01380dd11f2030c05a846106fe06bc16d816c8077203c3fc87dd10020eec3f34035808600ec67f80410076008c06e8043016e04fc7da8a350056019c1b7835f02a226dc0928331092200d2033c13f066a019c0118fb516020bcc55140b799fe03f2021c03b01ba01042cc905301fa04fc51a814900860dbc05b81518c5a2c045858b7702fa3ae2021c03b0292173c02085230062414c06e80fd04ca04fc0218599066a191c0338b0102de2a8c1ba8c250d0641c41b18e110f5205442c882411ba105be70e8df306ea062a0a4c031008200ec82980dd01fa099409f80430b3205bc1be89b7024a00d61298f15057205245808a39006a1d2c805817d864a24fa0b7c13f066a019c580838f1f4637aa0a8c909020331b458140fd803a00bc01881e50b92094447c83d504c202ec7b840438b323ed483c84b9027e17242be825706ba019c080906918263bca01dc0dd008200ec0f281f7008605441b780fd02de05f40c0416f866a38f20a8c0dd00760104021815102dd060624e8afe82df0cd40f2813f032631dc3b841158aee164c3b98586808700ec02080dd03ca07dc0d28a35066a05bc08a80b7032a060406e803b03ca01040fb811506b602dc1b7816f034a0cd40be8e271ef60784121858b196e12543a6876b066a010a0beca3502fa0d2475d4043832a0e8c2f8804283172a6c3be8a0e822b0104033816f007603740f281f7034a28d419a8195022a06064838aff15c60f6c3458449093a17c208ac1810082045406e803b03ca07dc2cd806702de069451a83e506a60cd40c58e1d1bd6384c0be81550b5210841c687190d2a092c32d85b284970e1c2e28647044e194c3608f7b04860b5c6fb8cad177234f20c5c0dd007601040f2806703ee0dd47bd81e10316286c54e41818082)) (q (ReplayFast.packedGroup 6 0xae400580a7050620dc127898b06ea131438884970dee1e0418b8ef31461002e5e082c70c4618c432b8c4503f208dc2918683001508de32b800d047e090c17a8c45174a12fc09e415981060024047c51f0a8d020e00682370586020c00488470ba20edc32e877b0d5e0fbc1448283011e12dc137851702b22d2c29f87ed0be60bd2137c397061a09ba262c2f50b5a091415180691ee61c741c383b087db16145bb861507d912de00682c3076e22e44c543ef801a0b0c32e877b0d5e1d340f08a8f072e0f0c30a857707db122451f43b78c960fb21cbc375129d08de0418ed10011020e004800d0cb20c940f081f1047e090c04188370586405a041c4e105ea1c0c0a2813f178a1aac11b86f50cf61bb2004c0830012003432c839704be005460f8846802b0e5c1db809907ca089c13484f1002a3a345af807316750ede12180a6872f04643c681b7014e2ca411f836d9eae0bd20ddc373065d06a6290811903520bd2086c521023206ea041c009001a19642cd85d11a0212dc1cb84c5047e090410d821905060a24041808f04ce17447a98f5f0c3e1884261851d08720df44d985df031a17cc67282f9021a06b40198b4906da10fc1db825f05ae19743bd853307de0cba262c5d10986147421c82fa898718c43118f5e872f12dc006825f05ae0cbc45c8397024f0c8c09344b7801219642cd85d1030a148440384b5047e086c10c8267050512d6006826105ae319c6c1836f0b5a361223ec47b0d110fd61868c04879f18f41868eed18090026006800906bb097c16b865d0ef61abc18683f4820b0cbc08288b91071041612f901681db2e34156836f106e04fc23e40098cb2166c2e884b5020a28cc22b878909d616bc5e9800901da17ac0dac21b05e9041625a86590b36003416b8261061a19743bd8309096e041411f8241043608641e781b4820b00341ae824500de01b408281b5906e06d2260c757027218721aec00d0ba207841218e85133e0d7426044b793fa1ed43cc87b90f5e0e643db43cf86f2016604b811d06f601621bccb8d096e07b431382c900661a4438a813d19ae22240d187071e6d0b261bc81e5079e22320f6cb8d034a0b240888fe90e2906965c68645006606941bc81e5079e214c0f64105820a0b1c3874105971a12dc09c860505ea3fd40198105162a1c52260c1f10d2204f417a84bf97ae3d8a1aec51f06ba0de41e7827d081d12de28f8c5c896b19642cd800d064a07842488837093a0c34791899e893b1464403449184c20c940f082d7090f19743bd874d07b31ddc41f901686ef003441b83d9061a0dda241c30d12d112063148627055a077c1b78f4c88fb3aec23dc66d1ed111c60258382815b02b412b437f827204ec3c643378f1e185c5c14329866e0dac194837e88d3074412241dd8b96033c1e581dd08b3172c1e5842f20e110e6312861a886b00c461f435386a629aa1f6c3ed14cd108626c897481db191428d80ec880b38942c88dd887ef19c434b43f592ea300c4c143f18c7a1a2445f870903d2026a071c3270636217a057c0e3015d0fb6574856715310f8633a9018864b0f840068325061e23721f0c3251e890f4e10c8bc0864b0eec35a832483ff07fc1444325906e0f4c192421186ea0842197c30d12b60cbc4ae4325864a0f661868966864b0eec35a8324872f1964539838c864b0c94186839707190f26161838c864b0eec19283cd061a1c4c1e48982864b0f641dd86b5064a22421ecc30d07b10dde4ba87f306ed0f66006832512e90f564ba898910b626721e9c6b507750f3626e85fa87770eec7a443c989a60e321ddc6590767003420e41058b92032c1518104875307a45a6439789b626421c7c5cd05fd0dde1bb8210871b0dcc666865d0c0e15621bfd01703d20cda1b5c99112ea159c4b3432f86ea0cba1b4c4f518d625821b3c0f108c50d96015892886c711d4577402f805e33721afc00d1dd50d762be8a3a86b311dc3df43558cda13da190c32109f9065e337880c80eb065c03a435395da159c54e434986de018a19fc96106ee25ba19bc92d122a159c490432f89b21a32192c4d906e2084218fc30d12dd0c665cc8952860f285c5018f77146d0c0e3e4857285ff2c841f685d71ff50986186826085fb0c3c3cf42f38d221872178c5190a8d084631d82110ef619743038ef084231abc10842df89b220e216bc64d0c96334a161c6591f090ade26c8154854b13940a142a1861e21ea14cc65919f9048e6a782d31b95006629080190246062214bc5470a260a1e23984e10cae3c7213dc1432066012c7d64275888a0fc2137c95b1766257a136c66f11690996224844514ad098626d8f4081ab0f440e28515080610ec06682fe80e701cc06a425f861a1fca128c16b071641e2125c3d1038a100c135842f0e9d0846678868883ff0a0c10980bb04cd07ee0ff875a83ef115c2b741f3801a06be46384cd119d069633887fa833b23b443c418b89c21c5a0abc10f023600ca0a8c81d064222ca069c471163d02c63558602813719b43378904806b04cc48c4023864e2192006c00d035e008a006c1f70046003406980b0801b067401a80230dfa0a840068199034a034c0c5810702a207cc0fd862d013629cc3c78ee50e561ce414b821102ae094204dc5cf0135055e55b824a81a700d401186fd034a034c0a8403582a2) (ReplayFast.packedGroup 6 0x2d6418681c91cf623aa05bc00705ae19743bd87810e9a1a2c5bb80b1861a26344788e9f1331002e003800b01623ba4094832503c220ac80b40b18016001c12f832f137a0e32005c007001613ac28c80b1001a1c4c08f8f3b05b102c6005800701620c9428c84eb07c21d7c16c84770d22073c2d640b18a3206f408c8ce90a5d002e5ef826105ae02dc16b8261000e0c9408c865d00161dec600874d0eee1cbc16888e8801719743bd8ccd16fa0fc2003c0070d6a0d7c04186470016038c00680ed016207840824083801a020a082c1291d0a40440ac40ed8a361c7a071c0070d6a0d7c05881e1001a176c094865d0ef61d342c5830f04a902c60058b8f000d002e00585d30b9a038a005c0071dbe047c35a8107001a0d7c0588661001502c605880e3800e003435a81e11dd23b7c08f83531e460c3c67040b1934e001c0068edf023e043c35a805302a616fc16086470ce22e6c1508ee903c2038c80b407389be340a004c32501623052003c299000e01cc1f584e50cae00240a780ed0ba226cc2fe86ad0c0610bc3678f830a1e1a6c2b086230e1903b6003807309ca053c00480ed1da206f44818145043e01b47c1853d01a2086c13e86c705ea3fd40f083870e92177433187ed04b21b34663864b022a0adc0ad40ed800e01cc1f582f108f60934076864b020a3bcc3bd874d03dd041616f8b2a81db11ec41f831f09b216ca039c073053102c60588c7c80e7001c039800901da06f45e48b9281db001c00480730d5a0b5c19281e101da097c08240ed800e002403985d10c0611542fe849d0bd62c6c0da4073800e01cc04980ed16f207b2076c00700e6024c12f82d703760fd43bd874d16ee08dc45c831e80e70b5c003800900e6224c269865d0ef61abc07681730716093c44883751679093e2758359087905ce186830f113103b619280b783c2056a039c2d7000e0024134822701da0f942e9851b02e601ec04080b71fd61034275836f087e410c2698d230cba01cc5c3417381da0b5c0b9825f07ea1dec3a681ef049b0dd44c541ef96ee20fc2b141ed85ae40444c5417382e6061e0fc805882e7002400384eb06b207bc10c81f1048d052e2d6840081db001c19281f103f20ddc27580ed005602d406186e9025a118c0b940ed864a078400384eb0a3203b2003c659000e33f20a4cb290292086c15182f482930264291818703121c32003c227000e05247688657001209a40a583e501320b0c0c48bc105f23f947468c7916c60dfc0398b40831318c43118e8c8297001c0a48ed1058606240a585171fad062600381491da20b0c32b8009076e19743bd874d03120784673827d02960f5c28b85c3168e0d94780414b876e19743bd874d031218f423d868916660b444ba41498cb233f400381490052005c013802b00f6020405a80c3136620dc5b084670bf60e0c1e484090f6105260048007029605242e981ed04fa0934123828300da082c5f7824f0bae331c3258b691de509f610d8246849f06440f28ba9006611fc127425d82720932127c3391ee6033437341ed906e27540a4c00702920b0a0a5c00702920c940f082c3076e121a0a4c08f064a07c437a8513014f1c0c2fd843709c20a1c5e181a705ea08f40a24007800e01fc0538f171652052a053c0a71366001a053c2d70012052400382d704c219743bd874d014e174c28f8924800f001c14c40af85a22662053c24f0649001e16b8009000e120c05781ed014e078412e8e8518cd097659480990a46120c32c825d030e13c470583451c6d07b6003848300121964278837d037639320c4c58b0eee0c3419f414b861a0daa057c0070906002432c863d07ea02bc3bd41498906196432e877b0c7a02be41b868909e231ea003c2d70292046429081ed1a02098432e877b0e9a001c63384b5169e08641a44007829207b408681190012001c3c68b29036e09742298ce2800f05240f68d010ba2043408c80070c3a0e4433a8dd3015d001e2908d0103120b5c130865d0f02126c2e88009048e0a24105821900c6374c00380610bae052c66341899a0214840f880631ba62edc0c4827d057507b629081190c8a0b5c130865d0ef61e043bc874d0ec2126c345871f18ce19ac2bc8a1b169e07841b785a70c7a0dbc1b98583204611ac1df82cd133e0da44b1415b8cba1dec3a68777151e08da0a4c0090c7a09841fa877b0e9a052441b8c6714362d3c0f0836f049a130423e41498922147c0a4800903da11d480d83d10e0e0a440ad8c611fb2338a137c47b1fe50526130883702920b1c10c81f10e1e28d41e741498922098416b814900b207b434082f306de360c63385d301aa189c0d241ed906e098423d83ce834b07b40d2821b18890526130849105ae0784742814918cd01660368058849f07841ec4237861a25820f9c35f0d69056618788c282530c3c0f940919e0e0bea005c00b0107193418788ce80170a8432e877b0d5e2aac18788c6801319642d080090016211c2e884e5005e053c04882f101060c941418e830f1231f436f8840812313940de84c3028a09045e040838ba200340fc823f04862f0415284c30251002e006815901060024005820b047e090404880a70586262c1ba8cc71de61dec3c086af09361224247867f08d6041c1c3813d0d521c72005c0090106211c00681590586174c17a8bc1065a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fa05bc45f0b3601844e08c748143117405040b398da3aec60c899f03d224ca010c63d07b612543bb8021133502860048007001a02dc81c80a1016621f4579893f14e2078452140a181b2018600f8061014102de0038009001a036405b80c901f702c423984e1031600bc13d40c981b218f450e801900c318f41ed8495003e1ddc03083731225006600c8ae6816f18741b783e1164a007c059c87d134a24fc1d48a70812b166c00680d9012a007c1b7825d0ead02567aa8bdc803f18f400f8c19126901860f48583167e2592004c00900c6018203fc11909da140a031c1190a4219143c681b70ba619f421c81891e4e0be2030c00900c207c40fc8b8d023214840318dd3176e20940f08ed10c8a001c03f852100c60dbc0038807024a1d4c254836f15e62c2c5658e7514e101fe22f859b0e3e296c20c85e304fe399c7308d251ce20fa453640619d16002476885210c8a001c030854310c6025403f409b9c1a0d3c6d940958ba20a0c290880717de06a41b6407f8b361c7c20c85e31cd90186004810d02323b442908645001a001c30e84750722374c33a807f04fa05bc17a8061012a2692030c5d11a020a0c18c8b9917de210403040958e3e178c20c812280ff187433a8dd30a42166c2e88d010506201c18c8ed504cd00665698a651582110c15540098012001c00c809503c201fc00689bd143e24fc3b18e7e812b001c059893e8033001c004809b012a02dc31b8629001a0064060c21905f500665ed8019171902de50f800d137a078408c87631769025604a80b7017e2e3204ac11900da0dec04a40bf843216b205bc0b3143a003476d8119176a0dbc00f40878ce219140438638816713b441286bd04322d9c0d48f5713bd02ae2a188630b3637240f489a48137046400680070e6a1874276836f02fa066400f40878afe069200fc63d003d002e785808680130034003800b001201fc49f8e7f06de26f404d863d183224da03fc1190e6a13b449f400b801a07840058edb00fe2874575407f82320f8430e400b801a0f8473f40098232148400680070c7a002426382d90e6a0dbc0058c7f1db6287400f400b82321cd40038e8b1da2150c0068edb10c628747f9800b0ed626844c7844712c900260068007001231fc03f8a1d134a18f40068c7f1db60f6c24a8e8f03d21ddc050c37314c901fe63f800d1db6046431e861d06de066400fcc191d1e266a004ce8b1da2003400485431db6218c50e8ff30e86002c4d0898f17aa2592005c1e90b363722004c1190c7a1cd430e84ed06de3b6c0cc8e8f13420acc738873c800f001c004800b002e00a410186b505f9002e0038009002e00a40068207003e028483084d920c2416c00b8029040e01ec03f8903064a2a9c68384e5208619341ba800a8143240c192808f00f613ac006905b00fe341c2699042803f003400481150156418426b800d0156001c05b8009001a045405590610ace1ec429180fb2086020405f801f0186030405a807d067202cc05080c90e3903ee291864d0cba1dec3578d2f020e3a92055c009022a02fc4fe8f1701561dec08784d101f5045618687b8821f27f405f865d0c9a03ee14390428157001c06c826e810f3a3c4cf408383d2008631e83368013002400380210156003409540218cb233f400380090042020c06c830d010e0c3421040b785860c3406c80868107002404180070cb203ec05b41058e9a1abc61a40fb816213940a781bd0d4a087c0a2859b1f0601b429e820704fa034205bc009000e0084161830d000e26f4043c21112e9020e0038009061a021c04140b1858e0f4a043c3eb004218f44de83d512cd020e003800900420b0c00383288043023c7688bdf0cae0f3419281d3014d0026004800d0042020c18781ae8107001c004800d1dd20c3c40c808304da3bba010cbdf001300241ae400b8cba1dec3a68d8316f6267a004c007010e080400580b10b9e008432c80b709d6168400440b7810e224c32684d30cba1dec3a680210016001c32c88d502e60e2c25780b7061a03ea05bc51f08ea05cc32c88d50f0613e43bd85310e9a02dc3bb836f02e2078a043c0b10042002c003808701c7173c28f864509d6115c1ac8c1518fa21dc0df874f086628b4098408785ae098432e877b000e008406c863d016e0dbc23e826105ae008400580070c3a0474071808703c2081c74281d1033e319a071c2190d020bca043c757010e187205bc0d9199902c605888930c9a002c00386590b46134c05b824f071605ca05bc65d0f021a2c32c810f11a902c60058659016213ac35e82190b36091c00584eb0d7a07440ea81e1000e008406c901702960dbc003800b0b161d343b582f5016e1fa435883cb0cc502de186899f1d6a134c4be850911d502c6010826105ae19743c0868b09361dec3a6800701b218f4071810503c211f432c859b016215dc5bb838b06de165c3ab861d041604e41244021801602dc003818504c20b5c32e878309f21de4398877b022a0c340c2826102320dbc6c2861d08d60c242e78159025219b427d80210a5223aa094c979025226320acc977130e04a64aa8ee0822b19743bd874d16ee30042b1410f861a0c3c44d8e9f10fd02de0c28261016d04163bb80b0816f0b5c32e87790e621e04345818502320c3405b836f1b0a1874235800701c6255477080b081c7) (ReplayFast.packedGroup 6 0x10c29d80331569010e006803306462632019c449167213543a1834d0abd00860068d531d9e35742658b710e5a12543278b77015d002e017800300163b3c22f837d0066010c0108eba808709946214021801a18f43c7872b07b61a2c24c8495165631b42c285750c2a010c32d85cd008a12341698020808b0bfc51f40438b0a18542ba848907da0e3c549403388be0df40198c4314de2bc2019c63d07b61e3c24a872b16ee2afc7648a94805f117c001837d000e3dfc4e0859b1c91007e4c78be912e5006631e83db0f1e12543958b77152e30d44cd400b800e000c0058033001e003400f89bd005e117c1be800d016e34b4120823f0cca22840a2817b0032010c59a83ad1885010e31e83db18323aec24a8499124e2dec13b896104ea2662019c01f0162195c17a8bc10b5a3fd480a8f05072640cc34d874904b23b34028401f801e00344de80331a5a29cc63d801e80673b742cd40219f12263200cc63d188e34742d98c191239002e0018019000e003400584e71db602da005c4f116da131c0068241001e26f4199802101ba002a010c45f06fa18f40ca8c1907b616cc24a896f16f6247200cc0070006006401984f100422db2019c45f06fa089c17080b105ea2f04273839310523dfc4e08d751bb6364c1de8df48043000c00c800d01b2131c1be863d09e2197c01981391f8604ec17a82fb1052003c000802110622ddc60c87530cde12a418340338006006400680d9048a078400784c700410066001800d003201b409c8045027600cc1238b6d040e02c427840338066139c2cd403385ea13c432f8c450f4100660038003001a09140f0801909ce00cc0048777092a18f44de83db0cde27ea019c4c7137a00862c5874d0ed61d4c2548ebb0cde0c1c1f3401988be0df47bf8edb1382310c75d400f86ea0dcc523400b946a058c63680fe80130dcc3e94003800613ac004818500161af460a821901c607c405f8245026a2e82005c003081600340038185108606640ed40098006001c004800b030e13ac1ac8b950d7a0164058821903e2102c28c85e30832166c0cd8e5f1cd602fc5d08033090235f42538ac48017001c0018009081613ac28c800d0c7a024c1e6859b1086002c08e800f0d222e343af836f06c2006450e83dd0d12306463684ad0ed62994583838f16050066275813e801f00c433a8f610065002e2758519001a2e8459382d908ee28741b78f5b070204a46a3806d1a960e9464640098006001c0078185081613ac35e82190012041c0068edb0b36091c0f0814b06de002c50e80208017102c76d810d0015003e0038003081606140068edb09d604fc50e806080132c9c2058a1d09d6146416c836f001a3b6c00f4003812a010c63f800f000600640478111023a0024003805f10c63c2c31e810080bf0bb423a851f156207c410c80ab0c4e077c17a825b02dd00ce08e80330d21010e04a800f0006006408e800701aa13b432a83590d7a00ce5ca80c08033023c36a803308ee0b22001c00f012a002400380430006174400c82971e320c442ff4019800e31fc31e800d10863c2c3c786f10ba2041c4d28019068200c451c82d503c207fa001c00d18fe210c019811d00be17ec38184e1052e0d6c3ab80b9035a029c04e800305e9017e1b180188087001c0048095001e010c22e80518bc6117c2cd84191382399a021c5cd0daa00cc02185fb0e061d240564043801a20dc1b1845d003100ce088811d0d221afc5ca8728801f025402f85d100a2147c302800f008618745da8c4108f2025c05f803280870dbc003805f18fe003c004800d10860282007c0510c0a025402f80fb18fe0024003804306f62e54007854310c601640198b8d010e1c5479b81a30135021e07d8605172a003c0198b8d021e086c1208378801f11d4043800e80a3017c07d8c7f0012003400388430c7a014478580c90c3a218c080caf310fa2b2c2678c0e81933c2c31e836f18320402028c09500be03ec63f8009001a001c42180510c3a006631e8019143a18f4772873908620322028c00d10860dbc6e9867500a200cc1b181990c7a0492028c0510205017e04a80070246017c08a80d58bc6166c20c8c8719f1017e04a81230c0a010c1bd805f172a13b435e805983e21ca2021c6050a3e2ed431b84790d7e0164394804280bf001c04a81230a3e0664302805f0b360024006884306de0dec5ca80d50a86218c6a681298c7a3aec60c82d3133503562e9847501aa021e31380868247002407d800d000e117422f863d1086166c091836f0c3a150c50e8863003239946a685771ce22e0c16989a0824b306400c41238c7a066460c8b0a814331b45864095800e025463f800d01422c34638893e814302541fb80a0821f064c38a40ab85ee07ec769883c801f1c1c0e2800f203631840d58840812b02840038009011e003406c8095021e041c22e8a1d00420784055893e821f001c00480a1012a023c006810f022b13b434980bf0d79043e2a180d90c7a2874431859b003e0f6c6a6836f092a34d4263810f0eee21cc6078ae6821f078416980ab11e9025622e809481ff267c0f4893a812b03fc0868107001a0364785802103c20252086c51f0daa172c12540ff88ea023c00680d90e6a18145da84ed03360dbc2cd801f18be36d458540c994922954500886107322932005cc6d0016)) (q (ReplayFast.packedGroup 6 0xbe001892a80471db413c401f995e0e8465840198032221415988cc80330ad4158401584860a22003c63d0165000e0038015001a000c46e830f003d00560038655001a014435a4007800e000c00c40018002228c1ce8b80800f008c00340098d7e0a02003c003000e3b3c58040078006001c63f8bfc800f0024003800300ad0026001845d17f9001e003800308162ff2003c00315fe001c02f8009005e13c4001807300c2133c2e980150716309c57b402f80c6001a004c003157a000c571800700be000c03f80990ba600242248af9152200bc1c5803515fa1cec02e8ad080bf000c02f8bfc80e730e455d40618b122b8202fc00308ba017c56f8ab9151a2654436800908da04243d18a2680bf000c571886f157a265c54884491761001e0018f45000e102c00f4057957a2bfc5488a5f090a2be2022c66d1709001e0118006806b14a423786511dc20e2c399858d0e4e0c243a2836f09f5008e0018f44800f001c00fc0031601001e0018007003330ec4cb4007800611745718c7f00062bfc001873f1262001c48883db0d163a7a004c4d517e5001e31f864112d9000e00180450031000e02f81f300be3ba403080450006001c04381e1003e3b7c083811f006a015c3778aa900e63c2c7bf8009012a3cc401140738ba2146c21c805080af0114003805f00060184043801f006a3b7c08f8ee90bc610642ce81e10122015c11e8cd5047601ca02bc5e3083237941178072806b3b7c08f81e11dd2191c076819901fa002200fc08703c2017c7748061008a191c0018007197a028c047811b023e055c0ea801f1e16024c01a80bb1d0e015c78580090262115c0fb85cf0ce63ac201acf0b014600d42f5843b085e15bc02bc51b001100d60498f0b006a3c9409840358146002200fcbbb026632f40f08671003e17245a2813105760d0c01a401f814616740ce8c1d00ae146c2e5801f0fd2198c5c1807b0aee28ba04aca9b1606039453440919e1602444708c831189024e2ce819d00e5018602f86b506be017c35a8edf020e01140038ee9023e07840cc806081230c9c410406181fa0182039c5e300e5023e76f805e810f1ad402f407b9bfa37a418a8d890eb6032c0668fdd000a17a4039c4191c1d018631e8b830f1e18542bb872b152e05a4245405f8006011467e405d86de2cba022c40b008a1ad432a800300a1016626488c680a30b04048889c808b1954001845d1d9a3b3c2638051008900ae601838b0ca200aa028c05900a2195476684c71d9e0c2c4c1837518061cb44ce838b0ca208b202cc05108ba0162028c45d1d9e195476684c700a2000c170889f06ea041438887330eb2233c46f846d071619447fb85771cde0ec425984230b2e14b4225829d0d7101661858974808701cc02140518006231a022c0451512264455a81e70c9d011645988bd112e19bc18e85b2808723cc30a89b0806718f4047402b845a1cb2004cebb170615dc00440218de61dda00fc5cb017a0f2c228874e80171a4c1c082ae8007002c00680030f4e26cc003883712063c5c093801f06ea008200fc3230f79002e005840b0006006600388168017002c7678003016a030c0058c7f08ce020403d802b002e003400c803307061024021801f0fc214ec3f5401f803e15dc3d987df0f9e1944337844900bd010e3f187fd00120112019c45d0015006631e87bb0ffe20243f787d50aee19bc15e83550fee27f43f2837500b9002e0018007101600343de87d70cde002c0158027002e00a45b085fb00661f9a005c7f10ca215dc31e866f057a002c3fc89fd0fce2a7c021400b8ca2034a001c007001a002c2058019000e000c00580510816003402c405d8996025202cc375033218f460c899b0c7a3aec3c782d30a6a1cac5ba405188162a8a019c3750c7a30642d984d515cd007e1ba80448017001c006800b18fe00cc049800310863b6c00f814900b20c8c7658965069a1cbc73b8f92803f001c00680030066002c63f8051003e1cb40628058806700cc1ba805c8067001c0058c7f15e6001c001800b18fe00cc0308b0a806731fc55140158a46026400a80331cb10186006806113490176001800b18fe021a028c37500a1006619189a48017000c005801906ea0034093401980323b3c0058003001a01741ba8a8914f6112454c85770ca225d466f805e80bb002c1ba8003154100be017805c808711b416780648033002c001800706ea2a8a005c0191d9e002c001800d008600344ab400b80323b3c0058045012e2cac337853b1425025e55784cb1d9216cc396860f135d025623686510789011631e80730f1e1cac1ed84950b0a1854681403382f20a14207400b8032002c001803315121124636863d012a139c54c806b18322a742eb80d7008a071204ac449153229ec5bb84cf1e6a39ba022c57d0aa500ce54a8577001a25c42c2849517a2283200cc003001a001c00c804500a200cc049401f80a20c8c00f8b711301024e191898e811f0afc307861115b60f0a00cc003001a001c0438af300e6135400c4087800e2a8a039c60f0c221094681406189aa01845bb861100e61d4a030c63d05260b4c15f405f8c7a0f745c1873d09f20b341a7855d1d1212845d640598646266a028c32312e5011619189a08017000c007800a805f1da42bd400b805e000c005802180423b3c0068043824e) (ReplayFast.packedGroup 6 0x18a402580490702124c21a855b028500562cf80c5003a3b3431480490926148428f867b02861b4c00a401d818a007405b80a0803b031405b852101b2023c33685190a3e002c2cc8ecd0c52189c00e808300e600944298107009e0dcc0294083818a02dc29080d908ba023c336851f0e42198c027836f06e60abc083805392ce020c48a401d8cda2b8c4cb8aff10de297c0298641003901ce0628ecd0c5214642cc851f08be02dc29080d9011e19b4005863d024a3aec4d88b2b0c2a01cc4188321146104961b782af00ee04d4058c067073a367a027c08f0cda18f477287390a32002c33d800713622cac12b861500e631a2024c00b0ebe0ab45b28401009202c40628667009e1b4c1218bf481630314699845e80930ab420082af16ca012c02480c5042a19ec14480b704090126156875f055e2d940588048812f0cd404b40b1818a02dc0628ecd0caa002c047805f0cce013c7b781351e12025a040c0f90aad012606283c7055a19ec5b2875f00160124027c04f00ed013676680c48097316c025804d055d012e62d804b0161014e33680730a52292c2188abc809b014c0268bf480fb01f40404123835a04c208fc08f0145047608981468237032c76a40fb96e23ffc73740a38522041204ec46b021d01ce66c8ac2804303ec06b840680170e540108ed10146078404e800b0aca048c791811d0ce2046a010c0a3004200342b2811f00e500861ca80a303c2027409281270aee2e0c3368021011e1bfa051d0130145046e1ca8cf90015028e1ca80a2822b068c81340218c26046c0108114812f03e404b41599a3e0e8c645414b829636541d68c9682970e840a54157897206047138e33074238e204bc557012d052e1d28c988103020408240a9815215aa0a4c4cb00c9051e047810e827f0c044ce41338226023c1984045899e0112098c4f30a9900d61898034820b0bbc01a4103839600d206bc3d1006902a629c80348123141401a408f8a2600d2045c511006900fe006803e80f7000c04740478006378a00ec1b30f15005e27586bc800303c4781800301523a5c30c801b002e00740238105011602dc03d8e7f1a6a22dc0c58cdb08c23e5c78c81cd0e420004359802301ad022e7818003012202a409881651d2e006c08282210c3204cc01585ed027e0e2c04584cf0996220c544845704aa040a045cdc51c82377c7038d1f051a022a09fc8d9110e23041ba84cb1a3904ce7818003015204140158737119d041609d84ed09ce00ac19a8fa900ce04cc45d8105119504ce1c588de826303c410486670c5604e435082dd014102460788071002e007404880a0825705ac1289069174612e2094c417082a3302081c1031c01031606280a2813b027458040c5813a0312093c09d1615049604e8eda82470274421411d813a2c3208dc09d127d045604e89a4822711d401a40d5817a0352087c2eb0069043641e80348213265c00688dc820b0dd408040c5801a0312081cdc104ee346a080cdf7069e368207ac5af01ea15ca072c0e5026103fe07283f881fb03942b440db866a036c0b5827320f214a45b740fb8a2a00d207cc02b1f51022e147808a81db02bc4e340e58c86191c05140e3837a037636b8054818303044c840c7818e2dc206dc0231586101471e406780ce0d141a38d9c81af2134180883a81ab3c141ef402f805e41b2069c02f0461016e017805a819309ac2f1842f01f2100a062c02b11cd030e80181d88183112457a40bf81721dc40898d0a8123024449181f5173d02460fe885880e73cec0c5402b860a00ac113800300e6027404884e3162613bc05b89d70c562734265803f04a501ce001830b12a100ae001830b12a2000c03989e1016e273426a89f313d63b3c1ba802b13ad01ce04e8072816f1d9c77b40959b8e0b4c6a440498c320122019c1e9006500d600189db006a0c144694035801a26240018f10805f00bc01a87c1001a0c143d24035860200be00187cc801702fc5278ed1000611cc27087d9031603040a3804b00160d6c0178c65006a41aa017c4bb0c56094c05b8095005e287c2188bfc8183062c2708a4f1da211cc060804b01de002c0e0835b034e12f2060c4e1028502fe08f80a2816f0eec421402583363d6c01240b58b563d6c1144049851201241024027804e374a010c1e9004102ce17282e71c420f8c6ef40b18926050a057c94b0212213a055cc9519a212ac66240a78ba216643014027805a009c35e80da8147000c20e40a18006305a04ec0030775026e2178bd2813313bc65c8572812f025c00188ab0602225a04bc003060a0c2c4a44095800609c201fc335012e3ea401f8095196500fe19a808f012e3ea46ea8dfb1b3e037c14781751ada00fc6c64095866a025204bc335011e08cc04ac1351b3d024e4fb89f30bb227d2048c30513f1023e0478bcd078e305a047cbcd111e3dec0478013066a3ea47d28091043a02ec0498281029a084c10640939102222a048c79d003600c4491408f811e08ec11c8bcd1b6d023e04782210446006c05d8070811f32ac11a8bcd1939021e27989fe80ff2e6412b407b8a323f82039c00313f1018e1f98e9101f2117c33a837d1ba62d6c3a84061801a1bac456401f97f6018400f402380462cb2030c3ad074a387a02fc4f30a850176277841080af06b43f640518d0e3e5201ac0030765))) (q (q (ReplayFast.packedGroup 6 0x4aa019c077010a009412080450092178c0148033191e393c7208ddd0b2227bc18089988067178c1d08e011c8a17bc0aa84cb09aa214401d8093005b0c044bf40298bc60e6c1d380611cb5001e066815f022a02a2002c005017a029c05d80f100a201140408049000e02e403f8029203e152c04b4029814e02f4078808100fe3c2401882db08e2006a002c003017202ec19d8005014e03c405e803108e201fc16d801b82560102002c0a701e2001c05e80b9005a002c00a8573000a152c00d815d0219006e0028119026500160258675000a174c2e580a70176016c026862b0c4e167c121824104c5001605e8031014e03c400a804b0cea03a42068087000e15cc005812d00de006c014802d02a602f405c8bab017600cc2f4800500ae075c06d406f814e01bc2cf404b802a012c15640a7828a001e01880bd000e01fc096400781de03cc00380a7001602d2053d06300ed001e07980ef00ee418c07980ef00ee001c07580d50062006c4d6859e801b14a402340098602273a003c0eb005a00a401880a7017a002c09680ef01e602d403b801b0702011404080b700123c24135836f001a26f402686270fd228d40038156816f03bc0b08468814f03cc07780bd0062418c16d8076814341a41ba84b880c7018c062409996260312047c5a50189020e69980c481033b74062407f8e6e031203dc4ef018901c627380c480b7199c06240578caa0312022c599018900ce0f580c4805713b40624025804a00dc06284ed00b2002c0158301000201144c1899d030a0e2c02b8046805703140128003000200dc4a8800b09da005419189d700b227cc1c58c531ca6133c02389eb16262cac3148704804b0094180802b021200040128301133a0dd402d4025800600044a880250996000c4f9807113d5009600189d7018a0094191863f09c6139c02384d518de2dfa012c02b00060094019801d114d00ce0628003004a00cc00e8599014e274447d837518ea3a3a019c0c50006009476789d2804b000c01289f7018a029c2658323000627ac4808375006501ce00189e30602264a038c37501f500862e5802080cb133c023406182420602022c0451089006606680bd019e10b400c405d80020282023c001008e264202cc01500163d6c37d4057899e394a022c997133a01643e1800b130601140d881b3132203142768015060615b42b9800b01422c4c3c381450c56189c1c58d3700de0d9c7b782410d7a019c02b81de808b03142bb80591346002c4c1865109da005402289910816254458986290c4e0e2c3af8c5b06de009c2c2874b0eaa106c28685970b260b8c2eb85d91fda267c47b81910b9a01fa022c0c50c7a002c4c184ed002a016c1b782ad008a044a02dc19712b1016606284ed1a660282027c0c509d22d54031811c80971d1c062403f92c211144cc403d979e031201dc4e3018900e606280030002138c79640378002000c7a8403586ea031a012c02b000622c200ececf018900665e3811c8027324c1728cae8003000c0628ecf066a003400e800100f6004c09b8bcd0419004e015801d009200d4012805d027a326c08b80611aae032c067828b02360aa43ad8da91b3636b40c78d7f01be109c097805b1b4600f434e8da080030314006801d002600d4012805d098e00dc03080bb0196033c08d80390382155c6d48d9b1aae05140008465094a08f40a680188073045c0b68f7a806f0314006802b016e017446484cb151100d606281b1001a00ac136805d016e012409e8107022e00dc4648a8902a2052200ec025003a2e2401a803b006a06c40254035818a00d40068025016e00746ad803f1a4e355c01588b1116a233c46382e9099211b46b6813b192200e402787410961013e18d852d0a56034c1a881c70e020a5427c8ff900b500fe0628035003a00946ab800d005602dc09b803f00b2233a01ac02b001a017446b401d803a003401281b1006a0b9c5f2803b0097131c0248144807703140d8805d001a00ac05b8049027a041c08b803711922a240a88064806f00340d98822806b00ac458401d801a00ac45880c5006a007401580b7004a01743bf82e7007604ec64f813719ae083412988890c6e0b1458e804b009e040c60881791ba20e7c2e04035818a0074006802b016e009402e803500760314006805d005602dc01a8cd71eea2c7425288bb09aa232201ac8a711561324452401d801a045c7bd801d098e116a00ec00d005622c402e80250056045c00e80f70ee218dc0b382cb0efe0b9c01d813b193e00dc0bb817f006a017c0278dd6806f00dc0858d08803b007469c4061801a030a02ec025018a138c0248b1309de000c19a802b0c4a02dc006805d01ca0df412a8e17195a0e941d68e111a6e3852029c16b20d209442658726809f0034467800d0a52235a01ac105006a10cc7ba813c8097401409e4049801a0124078804a8093003430c80491ef6045c03086a1017e060a024c00d0092012e350879700e101260628ecf018a03bc05e80b9001a0124630813101160262024c0c5009203bc05b800d000615c4025804f151200ac01f84cb1191013e0018335001a0202025c0ef0282012607780b90272094c09c8003001a186419a86cb004a22a40158822804b000c00680f8803b0b9c0158003001a22c200ac0c50cce031428f867b016e007400a85991d9a) (ReplayFast.packedGroup 6 0x25d401a898280170dd40214009800204fc4f9400780f6001602e8003066a01fc0038025001603c469b800500ce367c0048083001e0034751842d0132118c314862700220ab403183ff015a004c00a84a7010a2af200ac895068a3552009c3ff019234dc03380790302021425388951aad00460028d9f000200e2007c007004a34dc00280b1002a0ff40958100801b001c01280051a6e019c6cf800d094e128c44a8d58801b0004024400b800a0512004c00101060032003c07f000610fc00280830002001c00885710ae61e4c00a808b00361c8409140078002020c21f800501ea000c00840058006001406780830012335c005836f000e178c0468459001e0092003c00b06de00140048cd70e42001c041801708560064030801301420e74713401988be10a436681dc802f002c002800919ae1c840038083004a0e9c00780170e920f2c014400f800e0024005801901060004060800f1e5d00661b884431511005e1b790710b96004e05080611c71002e00480830002002c008c047089200364d1830113ed002e00580050012335c0038083036200941ab842908be148c01b80470abe1d0c3578bb3013a1222005c007000201bc00e804880130134324803b000a1c8400380cf0002012401b806f0012002c013836f20c60df40a182250a36114403684710efe15ac5cc852708760794133872700a60e2c62689ec801706f4004800100b6001c01d804900de00dc002872100160dd41b8800d04821dfc0768d3b068a34fa006c005000e011403b845114bd002e00080070076012403780050e42385c1a28e048013000400380e3007604d40028721037a0114095809e800f001404180010016005402c800700061c84004803d0c520cc409a804904a2007c1ab80228013000c00287210012001c005805b00020034099814300be0904024877f09462c72006c11919ad00260018001000e002c03489f2800f016400a800b000a104c0008009001a10fc1d68011000601243908065007a06f404d862906620ab40138135000e007c6498cc902960a7c04080748023016c004800d075a016400282e10e422d0c1208012801b002402d8059001600140678083000200941ab800d05c21c845a18241044a004c1d580490046019417284510cea35ca006c005004a020c1ab80590016000c390800d0046275a006c003010627dc0028025003219b4000800313d6254431e800c8013016400280cd0106000462b8c5900061c847108033001227dc4a8800d86460d1439e400980b6016400180050e4238840058413001206f408c81430266090402f802e801310fc00180cd006635e43908e210826335c04c809b0c52396c5d0829f026a0444662800701c201d46cb40058106089c0008003005a004400a8059000a06f40dc8099029e18a43128ba1055a04d4004804f00fa1aac0688025001a35e40198cc501c2005c04883fb1b2e3ff40ac40179742044408f400d802a01f4156804f001601245d08135037a0e8c20b80690712012c0488ccb001a1b8c01f8c8b07d20c044dc400d8516089c1f280170782070c10b87191722328a004c00b002a04c40478041083d001602d801100b2002c0168003010600046108f75004a008472b8005001a2b240e484490011001600a8113021a047437c80a5000a2fb2010c05900160e8c034804900a202ac09a82430266003404a4011803a00b40018083000206340108031087e03cc6108357002206f40dc80990c52012401b838b006601541ba8e41075e018c3888baf021d015662c846d12960cac42740339af20b941738e21067a377a018c0210002000c016818d006201a46bc80b30002020c0018021004a01a4016818d00aa06f40198037026a015a034c38b0091015e6a28c591c0e02bc1a585b280ab27dc2248a89139e00d44ee4021805a020c0008ac300e600dc1ba8021184200945b8872d0e5612540288323045501464c884491331008656180010106016c001803700e60dd4016818d037a06e404c862900a200940188033026a090c02a851b0ad604c4010405586fa00fc6a182d31b8500ce000814301ba01da010c06d00aa00840194055804e2e640514051837a0004041803708da01cc1ba802d087e0d5c3918711076a01a40a186d700aa35dc72584ab075d00e60378048805b000c0418227000200b401283ad074200e424f84cb099e063401b801500ca06f40dc8099029e023c3148131174201f409a80d1166e324c145805100ae279c4f7869f086226ec35e81c3042e3284043820f00d61b6c0948ebf01220ee40a5408787420eb4040c0e7194d01ae1458227089e26ec39286bd1f66070c10b820f1941015e06880510516324c220844d00ea1d6c64b40519926004c17382a7194100e6024800b0076011c26a8036805b000c0418001087e03cc61083570112004401d81bd013218a43138081158600b40288085055a00e41ba806b00ae176408780d7158d0216561843f06de0ffc031806b0806176456340818106308404c86250c5203cc0088089099600dc02082ac80df132c01b40578cda2b0c0288837165501464e8830112f500b601689d280830ffc07e403180620b6c020404b820a03fc1c2404993ae0c044c1402f8efe395c6ef8d791c0e35140d0829b01ce00ba022c07f0002066c36b81428083418c19a804100fe)) (q (ReplayFast.packedGroup 1 0x14004800b00e22af2005c047098e00ac038800b14f50026002802b00120014263800d13d600d44e6400d860200060048005098e00044cb802b00e2) (ReplayFast.packedGroup 0 0xc0008323000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29647 : (runProg 6 (evenMask 217) (s29647,get4 s29647 0) p29647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h75 h76 h88 h93 h94 h100 h114 h115 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u114 114),(R Z5540 u93 93),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1963,Z6472,Z1963,Z1963⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7705 u88 88),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5058,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5767 u63 63) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2126 121),(R Z6704 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R (R Z5221 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2330,Z6938,Z2330,Z2330⟩,Z3618⟩,⟨⟨Z696,Z5388,Z696,Z696⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6180 u75 75),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7299,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4919,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u115 115),(R Z5568 u93 93),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u7 Z1993 7),(R Z6532 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z7778,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,(R Z5088 u93 93),Z297,Z297⟩,⟨(R u71 Z1167 71),(R (R Z5787 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2190,Z6811,Z2190,Z2190⟩,Z3378⟩,⟨⟨Z483,(R (R Z5276 u63 63) u127 127),Z483,Z483⟩,⟨(R u62 Z1510 62),Z5956,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z7023,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3677⟩,⟨⟨(R u7 Z725 7),Z5415,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),Z6244,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z7453,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4949,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,Z5713,Z1006,Z1006⟩,⟨(R u36 Z2036 36),Z6608,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7799,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5152 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1265 121),(R Z5809 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2239 u75 75),Z6863,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3452⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),Z5316,(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R u32 Z1608 32),(R Z6022 u52 52),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2440,Z7142,Z2440,Z2440⟩,Z3758⟩,⟨⟨(R Z808 u96 96),Z5464,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1893,Z6324,Z1893,Z1893⟩,⟨Z2767,Z7539,Z2767,Z2767⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5743 u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2078 u100 100),(R Z6648 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7842 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z5188,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5841 u114 114),Z1341,Z1341⟩,⟨(R u76 Z2272 76),Z6889,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3519⟩,⟨⟨(R Z649 u93 93),(R Z5368 u115 115),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1695 65),Z6092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,(R Z7224 u75 75),Z2482,Z2482⟩,Z3803⟩,⟨⟨Z864,(R (R Z5493 u63 63) u127 127),Z864,Z864⟩,⟨Z1922,Z6404,Z1922,Z1922⟩,⟨Z2855,(R Z7628 u52 52),Z2855,Z2855⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4700 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),(R (R Z5546 u93 93) u115 115),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1972,(R Z6488 u52 52),Z1972,Z1972⟩,⟨(R u57 Z2939 57),(R Z7723 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,Z5069,Z269,Z269⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5773 u63 63) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2157 u46 46),Z6713,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3331⟩,⟨⟨Z459,(R (R Z5230 u93 93) u115 115),Z459,Z459⟩,⟨(R u28 Z1403 28),(R (R (R Z5867 u63 63) u115 115) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2344,Z6962,Z2344,Z2344⟩,Z3645⟩,⟨⟨(R Z703 u94 94),(R (R Z5396 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1767 36),(R Z6199 u75 75),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2585 u54 54),(R (R Z7351 u52 52) u88 88),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4923 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z5575 u93 93) u114 114),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6580,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7783,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),Z5094,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5794,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,(R Z6834 u88 88),Z2202,Z2202⟩,Z3386⟩,⟨⟨Z491,Z5294,Z491,Z491⟩,⟨(R u62 Z1518 62),Z5976,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2402,Z7059,Z2402,Z2402⟩,Z3708⟩,⟨⟨(R u71 Z745 71),(R Z5421 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1831 36),Z6264,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z7458,Z2735,Z2735⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4955,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),Z5723,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2047 36),Z6616,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,(R Z7810 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),Z5158,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R Z5815 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z6868,Z2243,Z2243⟩,Z3470⟩,⟨⟨Z599,Z5320,Z599,Z599⟩,⟨(R u32 Z1614 32),Z6040,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2451 u127 127),Z7167,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),(R Z5468 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,(R Z6342 u52 52),Z1898,Z1898⟩,⟨(R u126 Z2800 126),(R Z7564 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨Z141,Z5040,Z141,Z141⟩,⟨Z1076,Z5748,Z1076,Z1076⟩,⟨(R Z2082 u100 100),Z6664,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3124,(R Z7849 u52 52),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z361 71),Z5197,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1350 28),(R (R (R Z5846 u63 63) u115 115) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2280,Z6894,Z2280,Z2280⟩,Z3531⟩,⟨⟨Z653,Z5373,Z653,Z653⟩,⟨(R u65 Z1703 65),Z6112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R (R Z7244 u75 75) u88 88),Z2495,Z2495⟩,Z3826⟩,⟨⟨Z882,(R Z5497 u114 114),Z882,Z882⟩,⟨Z1928,Z6420,Z1928,Z1928⟩,⟨(R (R Z2876 u115 115) u127 127),(R (R Z7641 u52 52) u88 88),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4720 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R (R Z5550 u63 63) u93 93) u127 127),Z940,Z940⟩,⟨Z1976,(R Z6508 u88 88),Z1976,Z1976⟩,⟨(R u57 Z2943 57),Z7769,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z289,Z5078,Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z6755 u75 75),Z2177,Z2177⟩,Z3351⟩,⟨⟨(R u76 Z470 76),Z5258,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1450,Z5878,Z1450,Z1450⟩,⟨(R u126 Z2377 126),Z7004,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3653⟩,⟨⟨(R u7 Z710 7),(R (R Z5402 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u100 100),(R Z6212 u75 75),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2632,(R Z7368 u52 52),Z2632,Z2632⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4932 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R (R (R Z5580 u63 63) u93 93) u115 115) u127 127),Z976,Z976⟩,⟨(R u71 Z2016 71),Z6587,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),(R Z7789 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5101 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u32 Z1193 32),Z5798,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2212,Z6851,Z2212,Z2212⟩,Z3422⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 Z1555 32),Z5993,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2423,Z7073,Z2423,Z2423⟩,Z3716⟩,⟨⟨Z758,(R Z5429 u93 93),Z758,Z758⟩,⟨(R (R u36 Z1842 36) u52 52),Z6284,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2746,(R Z7484 u52 52),Z2746,Z2746⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4965 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5732 u114 114),Z1032,Z1032⟩,⟨Z2058,Z6632,Z2058,Z2058⟩,⟨(R u57 Z3032 57),(R Z7817 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),Z5168,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1299 28),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2248,Z6878,Z2248,Z2248⟩,Z3489⟩,⟨⟨Z620,(R (R Z5326 u63 63) u127 127),Z620,Z620⟩,⟨(R (R u32 Z1630 32) u64 64),Z6052,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2459,(R Z7173 u75 75),Z2459,Z2459⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R Z5475 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,(R Z6360 u88 88),Z1905,Z1905⟩,⟨(R u126 Z2813 126),Z7597,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5047 u115 115),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1081,(R (R Z5752 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u57 Z2095 57),Z6676,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z367 71),(R Z5203 u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,(R (R Z5851 u63 63) u127 127),Z1378,Z1378⟩,⟨(R Z2289 u100 100),Z6898,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3566⟩,⟨⟨(R Z675 u46 46),Z5379,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u36 Z1723 36),(R Z6128 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2505 u128 128),(R (R Z7263 u52 52) u75 75),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3830⟩,⟨⟨Z891,(R Z5501 u115 115),Z891,Z891⟩,⟨(R (R Z1950 u46 46) u54 54),Z6436,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7658 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,(R Z5562 u93 93),Z945,Z945⟩,⟨(R u7 Z1986 7),(R Z6524 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),Z7773,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z293,(R Z5083 u115 115),Z293,Z293⟩,⟨(R u7 Z1145 7),(R (R (R Z5782 u63 63) u115 115) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z6774,Z2186,Z2186⟩,Z3357⟩,⟨⟨(R u76 Z479 76),Z5270,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1470,(R Z5910 u88 88),Z1470,Z1470⟩,⟨(R u126 Z2386 126),Z7008,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R Z5409 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u115 115),(R (R Z6228 u52 52) u75 75),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2710,Z7414,Z2710,Z2710⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4942,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z984 28),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2022 71),(R Z6596 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),Z7793,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5142 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5804 u114 114),Z1235,Z1235⟩,⟨Z2223,Z6856,Z2223,Z2223⟩,Z3428⟩,⟨⟨(R u76 Z587 76),Z5308,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6012,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2429,Z7098,Z2429,Z2429⟩,Z3733⟩,⟨⟨(R u76 Z791 76),(R Z5459 u115 115),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1873,Z6300,Z1873,Z1873⟩,⟨Z2758,Z7531,Z2758,Z2758⟩,Z4288⟩⟩,⟨⟨⟨Z87,(R Z4971 u93 93),Z87,Z87⟩,⟨Z1049,(R (R Z5738 u114 114) u115 115),Z1049,Z1049⟩,⟨Z2071,Z6639,Z2071,Z2071⟩,⟨Z3071,(R Z7828 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5178 u114 114) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5834 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2256 36),Z6885,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3501⟩,⟨⟨Z629,(R (R (R Z5339 u63 63) u93 93) u127 127),Z629,Z629⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7199 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5482 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z6384,Z1914,Z1914⟩,⟨Z2826,(R Z7603 u52 52),Z2826,Z2826⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5054,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u54 54),Z5759,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2119 121),(R Z6694 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z392 1),(R Z5208 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R (R Z5856 u63 63) u114 114) u115 115) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2313,Z6924,Z2313,Z2313⟩,Z3596⟩,⟨⟨Z683,Z5383,Z683,Z683⟩,⟨Z1743,Z6152,Z1743,Z1743⟩,⟨(R u57 Z2512 57),(R Z7274 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3858⟩,⟨⟨Z902,(R (R Z5508 u63 63) u127 127),Z902,Z902⟩,⟨Z1956,Z6457,Z1956,Z1956⟩,⟨Z2910,(R Z7698 u88 88),Z2910,Z2910⟩,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4670 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1965,Z6476,Z1965,Z1965⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7707 u88 88),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨Z247,Z5063,Z247,Z247⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5768 u114 114),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2128 121),Z6708,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3320⟩,⟨⟨(R u65 Z431 65),(R Z5224 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1396 28),(R Z5864 u115 115),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2334,Z6939,Z2334,Z2334⟩,Z3619⟩,⟨⟨(R Z699 u94 94),(R (R Z5389 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6184 u75 75),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2570,Z7300,Z2570,Z2570⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4920 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u115 115),(R Z5570 u93 93),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u7 Z1995 7),Z6569,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z7779,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,Z5091,Z298,Z298⟩,⟨(R u71 Z1169 71),(R (R Z5788 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6814,Z2194,Z2194⟩,Z3382⟩,⟨⟨Z484,Z5282,Z484,Z484⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5960,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u126 Z2394 126),(R Z7032 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3689⟩,⟨⟨(R u71 Z733 71),(R (R Z5416 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1825 36),Z6248,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7454,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4950,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1012,Z5714,Z1012,Z1012⟩,⟨(R u36 Z2041 36),Z6611,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7801 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5153,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5810 u63 63) u115 115) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u75 75),Z6864,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3456⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),Z5317,(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R u32 Z1609 32),Z6030,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2448 u127 127),Z7148,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3759⟩,⟨⟨Z811,Z5465,Z811,Z811⟩,⟨Z1894,Z6328,Z1894,Z1894⟩,⟨Z2769,Z7542,Z2769,Z2769⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5744 u115 115),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2079 u100 100),Z6652,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7844 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5189 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1346 28),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,(R Z6890 u88 88),Z2274,Z2274⟩,Z3521⟩,⟨⟨(R Z650 u93 93),Z5370,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1698 65),(R Z6094 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R (R Z7225 u52 52) u75 75),Z2485,Z2485⟩,Z3805⟩,⟨⟨Z875,(R (R Z5494 u114 114) u115 115),Z875,Z875⟩,⟨Z1923,(R Z6408 u88 88),Z1923,Z1923⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7630 u52 52),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩,(R Z4572 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4704 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5547 u93 93),Z917,Z917⟩,⟨Z1973,Z6492,Z1973,Z1973⟩,⟨(R u57 Z2940 57),(R (R Z7728 u52 52) u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,Z5071,Z270,Z270⟩,⟨Z1129,(R Z5775 u114 114),Z1129,Z1129⟩,⟨(R Z2159 u46 46),Z6727,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3335⟩,⟨⟨(R Z461 u12 12),(R Z5231 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R (R Z5868 u63 63) u115 115) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2345,Z6978,Z2345,Z2345⟩,Z3647⟩,⟨⟨(R Z704 u94 94),(R Z5397 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1773 36),(R Z6200 u75 75),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7362,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4926,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z972 28),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2010 71),Z6581,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z7785 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z308 7),Z5095,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z5795 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z6835 u88 88),Z2207,Z2207⟩,Z3388⟩,⟨⟨(R Z514 u12 12),Z5296,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1519 62),Z5980,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2406,Z7060,Z2406,Z2406⟩,Z3710⟩,⟨⟨(R u71 Z746 71),(R Z5423 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1833 36),Z6268,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2738,(R Z7459 u52 52),Z2738,Z2738⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4956,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5724 u63 63) u127 127),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2048 36),Z6620,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3020 57),Z7812,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5159 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,(R (R Z5816 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u36 Z2244 36),Z6870,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3471⟩,⟨⟨Z609,(R Z5321 u114 114),Z609,Z609⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6044,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2452 u127 127),(R Z7168 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3775⟩,⟨⟨(R u1 Z825 1),Z5471,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1900,Z6348,Z1900,Z1900⟩,⟨(R u126 Z2806 126),(R Z7566 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5042 u114 114) u115 115),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,(R (R Z5749 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2083,(R Z6668 u52 52),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7851 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z5199,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,Z5847,Z1352,Z1352⟩,⟨(R u76 Z2281 76),Z6895,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3534⟩,⟨⟨Z654,Z5375,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6116,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u128 128),(R Z7258 u75 75),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3827⟩,⟨⟨Z885,(R (R (R Z5498 u63 63) u114 114) u127 127),Z885,Z885⟩,⟨Z1937,Z6424,Z1937,Z1937⟩,⟨(R (R Z2877 u115 115) u127 127),Z7652,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4726 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z5552 u93 93),Z942,Z942⟩,⟨Z1977,(R Z6512 u88 88),Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z7770,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z290,Z5079,Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5779 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z6757 u75 75),Z2180,Z2180⟩,Z3352⟩,⟨⟨Z472,Z5266,Z472,Z472⟩,⟨Z1459,(R Z5886 u75 75),Z1459,Z1459⟩,⟨(R u126 Z2380 126),Z7005,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3656⟩,⟨⟨(R u7 Z713 7),(R (R Z5403 u114 114) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6216 u75 75),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R Z2634 u52 52),Z7372,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4935,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z978 28),(R Z5581 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),Z6588,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7790,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5108 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1197 32),Z5800,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2213,Z6852,Z2213,Z2213⟩,Z3424⟩,⟨⟨Z519,(R Z5303 u115 115),Z519,Z519⟩,⟨(R Z1579 u63 63),Z5996,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2425 u63 63),Z7074,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3718⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z6288 u52 52),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2749,(R Z7486 u52 52),Z2749,Z2749⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4968 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5733 u115 115),Z1044,Z1044⟩,⟨Z2059,Z6635,Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z7823,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,(R (R Z5171 u63 63) u127 127),Z334,Z334⟩,⟨(R u28 Z1302 28),(R Z5830 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2250 36),(R Z6879 u52 52),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3495⟩,⟨⟨Z621,(R Z5330 u93 93),Z621,Z621⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨Z2461,(R Z7179 u75 75),Z2461,Z2461⟩,Z3782⟩,⟨⟨(R u65 Z845 65),Z5478,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,Z6368,Z1908,Z1908⟩,⟨(R u126 Z2818 126),Z7598,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5049 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5754,Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z6680,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z369 71),Z5204,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1385,(R (R Z5852 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2295,(R Z6899 u52 52),Z2295,Z2295⟩,Z3568⟩,⟨⟨(R Z676 u46 46),Z5380,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u36 Z1724 36),Z6136,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2506 u128 128),(R Z7265 u75 75),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3833⟩,⟨⟨Z892,(R (R (R Z5502 u63 63) u115 115) u127 127),Z892,Z892⟩,⟨Z1951,Z6440,Z1951,Z1951⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7659,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4619 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4905,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R Z5563 u93 93),Z948,Z948⟩,⟨(R u7 Z1987 7),(R (R Z6526 u52 52) u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z7774 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,Z5085,Z294,Z294⟩,⟨(R u7 Z1146 7),Z5784,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6784,Z2187,Z2187⟩,Z3372⟩,⟨⟨(R u76 Z480 76),(R Z5271 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5926,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u126 Z2388 126),Z7009,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),(R Z5410 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1819 36),(R Z6232 u75 75),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z7435 u88 88),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4943,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z987 28),Z5710,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2023 71),Z6600,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7794 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z5148,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z5805 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z6858,Z2236,Z2236⟩,Z3443⟩,⟨⟨(R u76 Z590 76),(R (R Z5309 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6014,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2432,(R Z7124 u88 88),Z2432,Z2432⟩,Z3735⟩,⟨⟨(R u76 Z795 76),Z5461,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1879,Z6304,Z1879,Z1879⟩,⟨Z2761,Z7534,Z2761,Z2761⟩,Z4304⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4976 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R Z5739 u114 114),Z1050,Z1050⟩,⟨Z2072,Z6640,Z2072,Z2072⟩,⟨(R u28 Z3081 28),Z7829,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5181 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5836 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u36 Z2259 36),Z6886,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3503⟩,⟨⟨Z638,Z5363,Z638,Z638⟩,⟨(R u65 Z1689 65),Z6076,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7218 u75 75),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R (R Z5487 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z6392,Z1919,Z1919⟩,⟨Z2837,Z7607,Z2837,Z2837⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u54 54),(R (R Z5760 u63 63) u127 127),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2121 121),(R Z6695 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z398 1),Z5213,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5858 u114 114),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2316 u46 46),Z6925,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3610⟩,⟨⟨Z689,(R Z5384 u114 114),Z689,Z689⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨(R u57 Z2518 57),(R (R Z7288 u52 52) u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨Z904,(R Z5532 u93 93),Z904,Z904⟩,⟨Z1957,Z6460,Z1957,Z1957⟩,⟨Z2916,(R Z7701 u88 88),Z2916,Z2916⟩,(R (R Z4646 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4688 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),(R Z5544 u93 93),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1968,Z6480,Z1968,Z1968⟩,⟨(R u57 Z2933 57),(R Z7708 u88 88),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z267,Z5064,Z267,Z267⟩,⟨(R (R Z1126 u88 88) u94 94),Z5770,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2138,(R Z6709 u52 52),Z2138,Z2138⟩,Z3322⟩,⟨⟨(R Z436 u75 75),(R Z5227 u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R (R Z5865 u63 63) u115 115) u127 127),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2336,Z6942,Z2336,Z2336⟩,Z3620⟩,⟨⟨(R Z701 u94 94),(R Z5391 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6188 u75 75),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7303,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4921,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1996 7),Z6572,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R Z7780 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z303 7),Z5092,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1171 71),(R Z5790 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6831 u88 88),Z2196,Z2196⟩,Z3384⟩,⟨⟨Z485,Z5288,Z485,Z485⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5964 u75 75),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2396,(R Z7036 u52 52),Z2396,Z2396⟩,Z3691⟩,⟨⟨(R u71 Z739 71),(R (R Z5417 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1827 36),(R Z6252 u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2719,Z7456,Z2719,Z2719⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4951 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5715,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u36 Z2042 36),Z6612,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7802,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z5155,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1271 121),Z5812,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u75 75),Z6865,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3458⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),Z5318,(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6032,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2449,Z7154,Z2449,Z2449⟩,Z3760⟩,⟨⟨(R u1 Z814 1),Z5466,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z6332,Z1895,Z1895⟩,⟨Z2770,Z7548,Z2770,Z2770⟩,Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5019,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5745 u115 115),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2080,Z6656,Z2080,Z2080⟩,⟨(R Z3121 u92 92),(R Z7846 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z5190,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1347 28),(R Z5843 u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2275 76),Z6892,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3522⟩,⟨⟨(R Z651 u93 93),Z5371,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),Z6100,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R (R Z7239 u75 75) u88 88),Z2487,Z2487⟩,Z3823⟩,⟨⟨Z877,(R Z5495 u114 114),Z877,Z877⟩,⟨Z1924,Z6415,Z1924,Z1924⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z7632 u52 52),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4706 u63 63) u115 115) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z5548 u93 93),Z932,Z932⟩,⟨Z1974,(R Z6500 u88 88),Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R (R Z7730 u52 52) u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,(R (R Z5072 u63 63) u127 127),Z271,Z271⟩,⟨(R u7 Z1132 7),(R Z5776 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),(R Z6746 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3337⟩,⟨⟨(R u76 Z467 76),(R Z5232 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5871 u63 63) u127 127),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2346,(R Z6988 u88 88),Z2346,Z2346⟩,Z3649⟩,⟨⟨Z705,(R Z5398 u115 115),Z705,Z705⟩,⟨Z1791,(R Z6204 u75 75),Z1791,Z1791⟩,⟨Z2626,Z7366,Z2626,Z2626⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4927,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5577 u93 93) u115 115),Z973,Z973⟩,⟨(R u71 Z2012 71),Z6584,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),Z7787,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5096 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1177 u88 88),(R Z5796 u114 114),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2208,Z6848,Z2208,Z2208⟩,Z3390⟩,⟨⟨(R Z515 u12 12),(R (R Z5297 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,Z5984,Z1553,Z1553⟩,⟨Z2408,Z7061,Z2408,Z2408⟩,Z3712⟩,⟨⟨(R u71 Z751 71),(R (R Z5425 u93 93) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1836 36),Z6272,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2741 u54 54),Z7460,(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4957,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5730,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u36 Z2049 36),(R Z6624 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3021 57),(R Z7813 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),Z5162,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1290 28),(R (R Z5822 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2245,Z6874,Z2245,Z2245⟩,Z3472⟩,⟨⟨Z615,(R Z5322 u115 115),Z615,Z615⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6047,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R Z2453 u127 127),(R Z7170 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3776⟩,⟨⟨(R u1 Z827 1),(R (R Z5472 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,Z6352,Z1902,Z1902⟩,⟨(R u126 Z2807 126),(R Z7579 u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5044 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1078,Z5750,Z1078,Z1078⟩,⟨(R u57 Z2086 57),Z6672,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7852 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z5200,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R (R Z5849 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u76 Z2284 76),Z6896,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3545⟩,⟨⟨Z657,(R Z5376 u114 114),Z657,Z657⟩,⟨Z1706,Z6120,Z1706,Z1706⟩,⟨(R Z2503 u128 128),(R Z7261 u75 75),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3828⟩,⟨⟨Z887,(R Z5499 u115 115),Z887,Z887⟩,⟨(R (R Z1945 u46 46) u54 54),Z6428,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z7655,Z2878,Z2878⟩,(R Z4603 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4730 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5557 u93 93),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z6516 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z7771,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,Z5080,Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5780 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z6760 u75 75),Z2183,Z2183⟩,Z3353⟩,⟨⟨Z476,(R (R Z5267 u63 63) u127 127),Z476,Z476⟩,⟨Z1461,Z5890,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z7006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3658⟩,⟨⟨(R u7 Z714 7),(R Z5405 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6220 u75 75),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2635 u52 52),Z7378,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3879⟩⟩,⟨⟨⟨Z35,Z4937,Z35,Z35⟩,⟨(R u28 Z981 28),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z6592,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7791,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5114 u63 63) u93 93) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u32 Z1200 32),(R (R Z5801 u63 63) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2217,(R Z6854 u52 52),Z2217,Z2217⟩,Z3425⟩,⟨⟨(R u76 Z583 76),(R Z5305 u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5999,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2427 u63 63),Z7075,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3719⟩,⟨⟨(R Z780 u12 12),Z5454,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6292,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2751,Z7508,Z2751,Z2751⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4969 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5736,Z1046,Z1046⟩,⟨Z2064,Z6636,Z2064,Z2064⟩,⟨(R u121 Z3048 121),(R Z7825 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z5176,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1313,(R (R (R Z5831 u63 63) u115 115) u127 127),Z1313,Z1313⟩,⟨(R u36 Z2253 36),(R Z6883 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3498⟩,⟨⟨Z623,(R Z5332 u93 93),Z623,Z623⟩,⟨(R u1 Z1663 1),(R Z6060 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R (R Z7191 u75 75) u88 88),Z2463,Z2463⟩,Z3783⟩,⟨⟨(R u65 Z847 65),Z5479,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,Z6376,Z1909,Z1909⟩,⟨(R Z2821 u114 114),Z7601,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5050 u63 63) u115 115) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1087,(R Z5755 u114 114),Z1087,Z1087⟩,⟨(R u121 Z2115 121),(R Z6683 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z387,Z5206,Z387,Z387⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5853 u114 114) u115 115),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2308,Z6900,Z2308,Z2308⟩,Z3589⟩,⟨⟨Z679,(R (R Z5381 u63 63) u127 127),Z679,Z679⟩,⟨(R u36 Z1726 36),Z6144,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2507,(R Z7267 u75 75),Z2507,Z2507⟩,Z3840⟩,⟨⟨Z895,(R (R Z5505 u63 63) u127 127),Z895,Z895⟩,⟨Z1952,Z6448,Z1952,Z1952⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7662,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4914,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R Z5564 u93 93),Z964,Z964⟩,⟨(R u7 Z1990 7),(R (R Z6527 u52 52) u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z7775,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,Z5086,Z295,Z295⟩,⟨(R u7 Z1148 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z6802,Z2188,Z2188⟩,Z3373⟩,⟨⟨(R u76 Z481 76),(R Z5272 u115 115),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1507 62),Z5930,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2390 126),Z7012,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3672⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5411 u63 63) u115 115) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1820 36),Z6236,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2714 u114 114) u115 115),(R Z7437 u88 88),(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4946 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z5711 u114 114),Z999,Z999⟩,⟨Z2024,Z6603,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7796 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z5150,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u75 75),Z6859,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3445⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),Z5310,(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6016,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2434,Z7137,Z2434,Z2434⟩,Z3754⟩,⟨⟨(R u76 Z797 76),Z5462,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1885,(R Z6308 u88 88),Z1885,Z1885⟩,⟨Z2764,Z7535,Z2764,Z2764⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4977 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,(R Z5740 u114 114),Z1053,Z1053⟩,⟨Z2076,Z6644,Z2076,Z2076⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7830 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1339 u94 94),(R (R Z5837 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2269,Z6887,Z2269,Z2269⟩,Z3505⟩,⟨⟨(R Z646 u93 93),Z5364,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1692 65),Z6084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7220 u75 75),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R u65 Z856 65),(R Z5488 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R Z6395 u52 52),Z1920,Z1920⟩,⟨(R Z2850 u63 63),Z7608,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5761,Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z6696 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5216 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R Z5859 u63 63) u114 114) u127 127),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2318 u46 46),Z6928,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3613⟩,⟨⟨Z691,(R Z5385 u115 115),Z691,Z691⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6172 u75 75),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2550 121),(R (R Z7292 u52 52) u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3860⟩,⟨⟨Z907,(R Z5534 u93 93),Z907,Z907⟩,⟨Z1961,Z6464,Z1961,Z1961⟩,⟨(R (R Z2926 u88 88) u128 128),(R (R Z7703 u52 52) u88 88),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R Z4656 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),(R (R Z5545 u93 93) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1971,Z6484,Z1971,Z1971⟩,⟨(R u57 Z2938 57),(R Z7714 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z268,(R Z5068 u115 115),Z268,Z268⟩,⟨(R Z1127 u94 94),Z5772,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,(R Z6712 u52 52),Z2145,Z2145⟩,Z3326⟩,⟨⟨Z440,(R (R Z5229 u93 93) u114 114),Z440,Z440⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5866 u115 115),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2342,Z6955,Z2342,Z2342⟩,Z3644⟩,⟨⟨(R Z702 u94 94),(R Z5392 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1765,(R (R Z6192 u75 75) u88 88),Z1765,Z1765⟩,⟨(R (R Z2582 u52 52) u54 54),Z7323,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4922,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5574 u93 93) u114 114),Z970,Z970⟩,⟨(R u7 Z1997 7),Z6576,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7781,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),Z5093,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5792,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6832 u88 88),Z2198,Z2198⟩,Z3385⟩,⟨⟨Z486,(R Z5293 u115 115),Z486,Z486⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5972,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2401,(R Z7044 u75 75),Z2401,Z2401⟩,Z3707⟩,⟨⟨(R u71 Z740 71),(R Z5420 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1829 36),Z6260,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2731,Z7457,Z2731,Z2731⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4952 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5716 u63 63) u127 127),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2044,Z6615,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7808,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5156 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5813 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6867 u52 52),Z2242,Z2242⟩,Z3469⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5319,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6036 u75 75),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2450 u127 127),(R Z7156 u52 52),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3762⟩,⟨⟨(R u1 Z817 1),(R Z5467 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6340,Z1897,Z1897⟩,⟨Z2771,Z7561,Z2771,Z2771⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u93 93),(R (R (R Z5746 u63 63) u115 115) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2081 u100 100),Z6660,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7848 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5192 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1349 28),(R Z5845 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2278 76),Z6893,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3524⟩,⟨⟨Z652,(R (R Z5372 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z6104 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R (R Z7241 u75 75) u88 88),Z2489,Z2489⟩,Z3824⟩,⟨⟨Z879,(R Z5496 u114 114),Z879,Z879⟩,⟨Z1925,Z6416,Z1925,Z1925⟩,⟨(R Z2875 u127 127),(R Z7639 u88 88),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5549 u93 93),Z938,Z938⟩,⟨Z1975,(R Z6504 u88 88),Z1975,Z1975⟩,⟨(R u57 Z2942 57),(R (R Z7732 u52 52) u88 88),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z287,Z5073,Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5777 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2162 u46 46),(R (R Z6753 u75 75) u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3341⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5872 u63 63) u127 127),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2347,Z7001,Z2347,Z2347⟩,Z3651⟩,⟨⟨(R u7 Z707 7),Z5401,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1802,(R Z6208 u75 75),Z1802,Z1802⟩,⟨Z2631,Z7367,Z2631,Z2631⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4931 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z975 28),(R (R Z5579 u93 93) u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2013 71),Z6585,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z7788,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z5100,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u32 Z1187 32),(R Z5797 u115 115),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2210,Z6849,Z2210,Z2210⟩,Z3413⟩,⟨⟨(R Z517 u12 12),(R Z5301 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 Z1554 32),(R Z5988 u88 88),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z7064,Z2412,Z2412⟩,Z3713⟩,⟨⟨(R Z754 u75 75),(R Z5427 u93 93),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6276,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2744 u54 54),(R Z7481 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4960 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5731 u63 63) u127 127),Z1023,Z1023⟩,⟨Z2054,Z6628,Z2054,Z2054⟩,⟨(R u57 Z3022 57),Z7814,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5164 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1291 28),(R Z5825 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2247 36),(R Z6876 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3488⟩,⟨⟨Z618,Z5325,Z618,Z618⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6048,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2454,(R Z7172 u52 52),Z2454,Z2454⟩,Z3778⟩,⟨⟨(R u65 Z840 65),Z5474,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z6356,Z1903,Z1903⟩,⟨(R u126 Z2812 126),(R Z7584 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1079,(R (R Z5751 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6675,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z365 71),(R Z5202 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1359,Z5850,Z1359,Z1359⟩,⟨(R u76 Z2287 76),Z6897,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3546⟩,⟨⟨Z663,(R Z5377 u115 115),Z663,Z663⟩,⟨Z1712,Z6124,Z1712,Z1712⟩,⟨(R Z2504 u128 128),(R Z7262 u75 75),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3829⟩,⟨⟨Z890,(R Z5500 u115 115),Z890,Z890⟩,⟨(R (R Z1948 u46 46) u54 54),Z6432,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z7656,Z2888,Z2888⟩,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4732 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z944,(R (R (R Z5558 u63 63) u93 93) u127 127),Z944,Z944⟩,⟨(R u7 Z1984 7),(R Z6520 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z7772,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z5081,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5781 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z6772,Z2185,Z2185⟩,Z3355⟩,⟨⟨(R u76 Z478 76),Z5268,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1469,Z5906,Z1469,Z1469⟩,⟨(R u126 Z2384 126),(R Z7007 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6224 u75 75),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R Z2637 u52 52),Z7379,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4938 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R (R Z5585 u63 63) u93 93) u127 127),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z6595 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7792 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z5138,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1205,(R Z5803 u114 114),Z1205,Z1205⟩,⟨Z2220,Z6855,Z2220,Z2220⟩,Z3427⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6003,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2428,Z7078,Z2428,Z2428⟩,Z3722⟩,⟨⟨(R u76 Z785 76),(R Z5458 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1871,Z6296,Z1871,Z1871⟩,⟨Z2757,(R Z7518 u88 88),Z2757,Z2757⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4970 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z5737 u63 63) u127 127),Z1047,Z1047⟩,⟨Z2070,Z6637,Z2070,Z2070⟩,⟨(R u121 Z3060 121),Z7827,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5177 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1322,Z5832,Z1322,Z1322⟩,⟨Z2254,(R Z6884 u75 75),Z2254,Z2254⟩,Z3500⟩,⟨⟨Z625,(R Z5337 u93 93),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6067,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R Z7193 u75 75),Z2472,Z2472⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R (R Z5480 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z6380,Z1911,Z1911⟩,⟨Z2825,Z7602,Z2825,Z2825⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5053 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5757,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6688,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5207 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u92 92),(R (R Z5855 u114 114) u115 115),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z6923,Z2310,Z2310⟩,Z3591⟩,⟨⟨Z680,Z5382,Z680,Z680⟩,⟨Z1729,Z6148,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7268 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨Z901,(R (R Z5507 u63 63) u127 127),Z901,Z901⟩,⟨Z1954,(R Z6452 u88 88),Z1954,Z1954⟩,⟨Z2905,(R Z7697 u88 88),Z2905,Z2905⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4915 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u115 115),(R (R (R Z5565 u63 63) u93 93) u127 127),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u7 Z1992 7),(R (R Z6528 u52 52) u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z7777,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,(R (R Z5087 u63 63) u127 127),Z296,Z296⟩,⟨(R u7 Z1149 7),Z5786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,Z3375⟩,⟨⟨(R u76 Z482 76),Z5275,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1509 62),Z5942,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z7018,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3675⟩,⟨⟨(R u7 Z723 7),(R (R Z5414 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),Z6240,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z7440 u88 88),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4947 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,(R Z5712 u115 115),Z1000,Z1000⟩,⟨Z2030,Z6604,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7798,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5151 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5808 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2238 u75 75),(R Z6861 u52 52),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3447⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R (R Z5312 u63 63) u127 127),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6020,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2438,Z7141,Z2438,Z2438⟩,Z3756⟩,⟨⟨(R u76 Z802 76),(R (R Z5463 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1888,Z6316,Z1888,Z1888⟩,⟨Z2766,(R Z7537 u52 52),Z2766,Z2766⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1056,Z1056⟩,⟨(R Z2077 u100 100),(R Z6647 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3105,(R Z7832 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5186 u63 63) u115 115) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5840 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2271,Z6888,Z2271,Z2271⟩,Z3506⟩,⟨⟨Z647,Z5365,Z647,Z647⟩,⟨(R u65 Z1694 65),Z6086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7223 u75 75),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3801⟩,⟨⟨Z859,Z5492,Z859,Z859⟩,⟨Z1921,Z6400,Z1921,Z1921⟩,⟨Z2854,Z7614,Z2854,Z2854⟩,Z4556⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5057,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z5766,Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z6700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3318⟩,⟨⟨(R u65 Z422 65),Z5218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u75 75),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2323,Z6937,Z2323,Z2323⟩,Z3614⟩,⟨⟨Z693,Z5387,Z693,Z693⟩,⟨(R Z1760 u100 100),(R Z6176 u75 75),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z7298,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3861⟩,⟨⟨Z911,(R Z5538 u93 93),Z911,Z911⟩,⟨Z1962,Z6468,Z1962,Z1962⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7704 u88 88),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,Z4664⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29647 ok29647)
