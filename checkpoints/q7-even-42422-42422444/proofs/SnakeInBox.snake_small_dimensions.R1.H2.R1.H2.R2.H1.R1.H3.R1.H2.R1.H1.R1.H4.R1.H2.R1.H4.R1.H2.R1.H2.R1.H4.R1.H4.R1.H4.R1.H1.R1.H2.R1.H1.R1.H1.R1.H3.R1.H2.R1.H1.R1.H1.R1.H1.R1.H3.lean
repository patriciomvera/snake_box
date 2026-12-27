import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864776894657544220) (lf 57349) (lf 57349)) (node (lf 58827831894059) (lf 136347495776314) (lf 58827831894059) (lf 58827831894059)) (node (lf 990910679573217476) (lf 1130525562596212762) (lf 990910679573217476) (lf 990910679573217476)) (lf 14093884496544902398014)) (node (node (lf 9961448981879765155846) (lf 11543199788) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 1008927826794610844) (lf 1130531063375659082) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3391821)) (node (node (lf 117657945956498) (lf 8855301945472603127860) (lf 117657945956498) (lf 117657945956498)) (node (lf 12886466742) (lf 117654858448982) (lf 12886466742) (lf 12886466742)) (node (lf 7584161895) (lf 8560262102494514708488) (lf 7584161895) (lf 7584161895)) (lf 3383707)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085497268139327664) (lf 909818389160312864) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 8265006119719660945432))) (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 9150503900445091135552) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 1130507971080994852) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 10134659219) (lf 11543461932) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 15033417824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315872) (lf 7231754255613330292744) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391835)) (node (node (lf 2214797321) (lf 8855355988668131672116) (lf 2214797321) (lf 2214797321)) (node (lf 4765294659) (lf 123153758814298) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609002) (lf 747674506507845644) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 6641530511643681980440)) (node (node (lf 6644129827) (lf 1116992771199942710) (lf 6644129827) (lf 6644129827)) (node (lf 8707854109071898132620) (lf 1130494775330652172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 7969930278730879074340) (lf 1859795) (lf 1859795)) (lf 7822338305145354944536))) (node (node (node (lf 13221798021) (lf 954848891365916700) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 105561572720704) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 1130507971483648042) (lf 53332287332377) (lf 53332287332377)) (lf 3244315)) (node (node (lf 86321931657363) (lf 963864884297777196) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120705049) (lf 1008918473160212556) (lf 8120705049) (lf 8120705049)) (node (lf 15638225093) (lf 693629111553441800) (lf 15638225093) (lf 15638225093)) (lf 3391851)) (node (node (lf 50031738740763) (lf 1116991671688183860) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1080987064327864416) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 747678904554356756) (lf 1957999) (lf 1957999)) (lf 9150359763266782461976)) (node (node (lf 11611185285) (lf 15435874362) (lf 11611185285) (lf 11611185285)) (node (lf 1513262256791060496) (lf 1130496974890811412) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986798647) (lf 7969849220534656024624) (lf 7986798647) (lf 7986798647)) (lf 83571340165144))) (node (node (node (lf 614411) (lf 1080949680932519964) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962530456) (lf 1130512370872401982) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3391803)) (node (node (lf 6641530511650192507012) (lf 7527091336166825705524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575925) (lf 1117009263874228308) (lf 4362575925) (lf 4362575925)) (node (lf 108203214782563847118798918) (lf 8191102041038283653128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375481)) (node (node (lf 86322065875085) (lf 1008906378532044854) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036163) (lf 138000118751274) (lf 14430036163) (lf 14430036163)) (node (lf 62129856716849) (lf 8560036930209727168534) (lf 62129856716849) (lf 62129856716849)) (lf 100065759117336)) (node (node (lf 3288653833) (lf 117656200593466) (lf 3288653833) (lf 3288653833)) (node (lf 14430134467) (lf 1130514567211335702) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 8781695136252470034526) (lf 1040507) (lf 1040507)) (lf 9150359765465805717532)))) (node (node (node (node (lf 548883) (lf 1035913683047759900) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 112163071557696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990910679573102740) (lf 138000118136864) (lf 990910679573102740) (lf 990910679573102740)) (lf 3219847)) (node (node (lf 2214731785) (lf 1035922479140782124) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1130534362313244752) (lf 69825498701911) (lf 69825498701911)) (lf 3244369)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (node (lf 4362592317) (lf 8486511197877514797142) (lf 4362592317) (lf 4362592317)) (node (lf 16712016103) (lf 8781695088973470040072) (lf 16712016103) (lf 16712016103)) (lf 3506559)) (node (node (lf 53330676293661) (lf 12214845494) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535388872717) (lf 1130514566271811592) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 1071947978161569824) (lf 974899) (lf 974899)) (lf 9150449835259330035736))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 8486457142587358347328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 1130525563267301412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 10403111059) (lf 131952938975276) (lf 10403111059) (lf 10403111059)) (node (lf 532535) (lf 15436071014) (lf 532535) (lf 532535)) (node (lf 123709890961617) (lf 5534689829625983565832) (lf 123709890961617) (lf 123709890961617)) (lf 3277151)) (node (node (lf 119307280507029) (lf 8265096207105371308084) (lf 119307280507029) (lf 119307280507029)) (node (lf 6644359235) (lf 131948912394330) (lf 6644359235) (lf 6644359235)) (node (lf 7584194667) (lf 7231871351402665394188) (lf 7584194667) (lf 7584194667)) (lf 7526974227183351070744)) (node (node (lf 15235063971) (lf 954868679756480570) (lf 15235063971) (lf 15235063971)) (node (lf 1712327) (lf 1130507969470382092) (lf 1712327) (lf 1712327)) (node (lf 991349) (lf 8560054953404329705510) (lf 991349) (lf 991349)) (lf 7896161310237346398232))) (node (node (node (lf 319495) (lf 1008892084881145884) (lf 319495) (lf 319495)) (node (lf 4362477613) (lf 1008911878103760960) (lf 4362477613) (lf 4362477613)) (node (lf 136903762043093) (lf 972870985852846122) (lf 136903762043093) (lf 136903762043093)) (lf 3244321)) (node (node (lf 117108525670547) (lf 94565114265644) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064422427) (lf 1008918473831350348) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906414757) (lf 972852292208558088) (lf 15906414757) (lf 15906414757)) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 9150593965840568942644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295802051) (lf 9150666050922397696102) (lf 14295802051) (lf 14295802051)) (node (lf 69826438324327) (lf 7674638249566820237332) (lf 69826438324327) (lf 69826438324327)) (lf 98966247473176)) (node (node (lf 6912663591) (lf 1032250) (lf 6912663591) (lf 6912663591)) (node (lf 15101206733) (lf 1130514567077117972) (lf 15101206733) (lf 15101206733)) (node (lf 16712130743) (lf 7969903263730184568880) (lf 16712130743) (lf 16712130743)) (lf 1116976278525526040))) (node (node (node (lf 81000833945388945089052676) (lf 98967589650476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 13691076684) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 1130525565012131902) (lf 52232909905947) (lf 52232909905947)) (lf 3309887)) (node (node (lf 7822230220957683957892) (lf 954862082686664756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 1035944469642133588) (lf 4094074909) (lf 4094074909)) (node (lf 128108608413863) (lf 8560054936911655288840) (lf 128108608413863) (lf 128108608413863)) (lf 3473785)) (node (node (lf 120956816408716) (lf 105565330604086) (lf 120956816408716) (lf 120956816408716)) (node (lf 126458200121538) (lf 138002668888144) (lf 126458200121538) (lf 126458200121538)) (node (lf 13577312605488510795824) (lf 972862187813208090) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 10201022488)) (node (node (lf 7046750217) (lf 131948912263226) (lf 7046750217) (lf 7046750217)) (node (lf 12544308436063486623812) (lf 1130534358420930582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 892989) (lf 7822230220953321111580)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 1400994) (lf 123158187999296) (lf 1400994) (lf 1400994)) (node (lf 52232775720983) (lf 138002265882656) (lf 52232775720983) (lf 52232775720983)) (lf 3449251)) (node (node (lf 5436088337) (lf 7822284272944942678060) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 868442) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357382577635358) (lf 1130534363252768862) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3424597)) (node (node (lf 18143619768329) (lf 126455917625396) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362575905) (lf 1117010363385987158) (lf 4362575905) (lf 4362575905)) (node (lf 61030211084363) (lf 7453151215494289850380) (lf 61030211084363) (lf 61030211084363)) (lf 85769020735495)) (node (node (lf 87046201075363972919820312) (lf 963870382929657910) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 114912724082829) (lf 1130531058946473992) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 999903577189629984) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 8486421093999130017820) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 963875879414054976) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1130507971215212582) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 14161240211) (lf 918828888023990316) (lf 14161240211) (lf 14161240211)) (node (lf 532533) (lf 136355548954736) (lf 532533) (lf 532533)) (node (lf 123709958062288) (lf 7969660047360073564168) (lf 123709958062288) (lf 123709958062288)) (lf 3440993)) (node (node (lf 972861642219094152) (lf 9150539922645040398388) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624713411) (lf 136347898544218) (lf 13624713411) (lf 13624713411)) (node (lf 7584194605) (lf 8560262104693537964044) (lf 7584194605) (lf 7584194605)) (lf 9150287705672744402968)) (node (node (lf 12013887651) (lf 1035933474257109050) (lf 12013887651) (lf 12013887651)) (node (lf 1827019) (lf 1130525561656688652) (lf 1827019) (lf 1827019)) (node (lf 8523817079) (lf 8560199068592405823526) (lf 8523817079) (lf 8523817079)) (lf 9150539907251877609496))) (node (node (node (lf 10201669764) (lf 1008892085552283676) (lf 10201669764) (lf 10201669764)) (node (lf 132504104607917) (lf 1035933475868033088) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043033) (lf 1130507971886301232) (lf 136903762043033) (lf 136903762043033)) (lf 3195179)) (node (node (lf 117108525703317) (lf 1116987273641803820) (lf 117108525703317) (lf 117108525703317)) (node (lf 32439015923739) (lf 1117004865827848268) (lf 32439015923739) (lf 32439015923739)) (node (lf 129757540286628) (lf 8191093033839028895752) (lf 129757540286628) (lf 129757540286628)) (lf 3441009)) (node (node (lf 10470252690) (lf 9150666023434607001652) (lf 10470252690) (lf 10470252690)) (node (lf 14295801989) (lf 131949851967594) (lf 14295801989) (lf 14295801989)) (node (lf 13503584177088541540398) (lf 7674755343157132083220) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 810731501850624024)) (node (node (lf 15436406946) (lf 112158642372666) (lf 15436406946) (lf 15436406946)) (node (lf 131956429430988) (lf 1130488178931875862) (lf 131956429430988) (lf 131956429430988)) (node (lf 2039929) (lf 8781650074967428808752) (lf 2039929) (lf 2039929)) (lf 6641602571436743295004))) (node (node (node (lf 112711552835717) (lf 810742498040643628) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074901) (lf 117661971955796) (lf 4094074901) (lf 4094074901)) (node (lf 12765696389844703002650) (lf 1130525565414785092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162439)) (node (node (lf 84023517438318590189256710) (lf 105565196386356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 1080980466318524500) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266394310) (lf 7453367386077380771848) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375485)) (node (node (lf 2214846487) (lf 864791191127326774) (lf 2214846487) (lf 2214846487)) (node (lf 58829979607107) (lf 1130484879457419272) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507191877809) (lf 7674593216869081333786) (lf 132507191877809) (lf 132507191877809)) (lf 1008889885857628184)) (node (node (lf 7046733833) (lf 123152416636986) (lf 7046733833) (lf 7046733833)) (node (lf 119311307530437) (lf 1130496975293464602) (lf 119311307530437) (lf 119311307530437)) (lf 1941725) (lf 8486313007608072929308)))) (node (node (node (node (lf 1597603) (lf 9150449837458353291292) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 136352327729216) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 138004682096672) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 1812111379) (lf 9150449846254446313516) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 126458870415456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018385) (lf 5682227753418909384712) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 18143619751945) (lf 12080627764) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581246) (lf 1035951066443415642) (lf 1581246) (lf 1581246)) (node (lf 61030076801067) (lf 6125012663782550487052) (lf 61030076801067) (lf 61030076801067)) (lf 1008923970718318603)) (node (node (lf 1335331) (lf 100064014581814) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 1130488178260787212) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 8191102056431446442020) (lf 2023603) (lf 2023603)) (lf 10201415704))) (node (node (node (lf 11074117765) (lf 954848888949997596) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 963875881829974080) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1130522264866586662) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 46731190542357) (lf 9150503889449974857772) (lf 46731190542357) (lf 46731190542357)) (node (lf 991285) (lf 954875278302806092) (lf 991285) (lf 991285)) (node (lf 1859779) (lf 6124994647185017716744) (lf 1859779) (lf 1859779)) (lf 3408231)) (node (node (lf 118757524668552) (lf 9150548929844295155764) (lf 118757524668552) (lf 118757524668552)) (node (lf 15235342531) (lf 1080987063388291168) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 6051225691885624573972) (lf 16175177901) (lf 16175177901)) (lf 7084324427007554584600)) (node (node (lf 3557138469) (lf 105561572507706) (lf 3557138469) (lf 3557138469)) (node (lf 1958111) (lf 1130485979774369812) (lf 1958111) (lf 1958111)) (node (lf 8523800679) (lf 8560289140584953397286) (lf 8523800679) (lf 8523800679)) (lf 8486466127796380549144))) (node (node (node (lf 1245321) (lf 1035913684658733084) (lf 1245321) (lf 1245321)) (node (lf 16107700401) (lf 9150666030031676768320) (lf 16107700401) (lf 16107700401)) (node (lf 136904298930329) (lf 1130525564072607792) (lf 136904298930329) (lf 136904298930329)) (lf 3309873)) (node (node (lf 99516339626117) (lf 1116987274044571692) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575931) (lf 8265105231896812109908) (lf 4362575931) (lf 4362575931)) (node (lf 57731273252903) (lf 7305658325498614562824) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 18143888236557) (lf 918834384642457654) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468220762288046086) (lf 137999045009434) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1974385) (lf 8560262109091584475156) (lf 1974385) (lf 1974385)) (lf 8855247886883911794712)) (node (node (lf 3288653861) (lf 117653784674362) (lf 3288653861) (lf 3288653861)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 16712122584) (lf 8560262142076933308496) (lf 16712122584) (lf 16712122584)) (lf 7822194192156302082076))) (node (node (node (lf 112161729912964) (lf 7084369473998944649260) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148162724) (lf 131955623329876) (lf 12148162724) (lf 12148162724)) (node (lf 15101304989) (lf 1130525565549002822) (lf 15101304989) (lf 15101304989)) (lf 3342663)) (node (node (lf 118207768879251) (lf 864790090541957172) (lf 118207768879251) (lf 118207768879251)) (node (lf 96111964126363120197550110) (lf 1080980467258097748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870068535266164902) (lf 7969903241739952013320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473789)) (node (node (lf 4228112411) (lf 116560447045686) (lf 4228112411) (lf 4228112411)) (node (lf 12175328519691862294538) (lf 1130493675550572552) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1085498367919587536) (lf 1071946878649925664) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 7527136356769936703512)) (node (node (lf 860169) (lf 1080990361923141690) (lf 860169) (lf 860169)) (node (lf 121510599237829) (lf 1130512368456482842) (lf 121510599237829) (lf 121510599237829)) (lf 69826975096895) (lf 810733703289798684))))) (node (node (node (node (node (lf 155653) (lf 918820090991296540) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 8456585274) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990910679573217428) (lf 1130531060154433562) (lf 990910679573217428) (lf 990910679573217428)) (lf 14093884496544365527102)) (node (node (lf 1140957193) (lf 954857684640153644) (lf 1140957193) (lf 1140957193)) (node (lf 4228309031) (lf 126458199326806) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 963870386017198226) (lf 9150449850652492824628) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1573055) (lf 1080981565830021206) (lf 1573055) (lf 1573055)) (node (lf 8121032807) (lf 8781623031379431981064) (lf 8121032807) (lf 8121032807)) (lf 3408255)) (node (node (lf 35736342732825) (lf 12214681654) (lf 35736342732825) (lf 35736342732825)) (node (lf 59928820162635) (lf 1130507969201946632) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 936839987327189024) (lf 1007735) (lf 1007735)) (lf 8486367048604578218008))) (node (node (node (lf 2483101701) (lf 10469720092) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 7896161332227578953792) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 4362526773) (lf 15435907174) (lf 4362526773) (lf 4362526773)) (node (lf 1585320401054597152) (lf 7453115184498247565320) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440987)) (node (node (lf 5972959257) (lf 9150503893848021368884) (lf 5972959257) (lf 5972959257)) (node (lf 5033730115) (lf 126450951569498) (lf 5033730115) (lf 5033730115)) (node (lf 109412288167125515646877738) (lf 972854491231813644) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 702645108646051864)) (node (node (lf 11208532131) (lf 100064014712886) (lf 11208532131) (lf 11208532131)) (node (lf 8707854107422429315212) (lf 1130496974353940492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 8781623046772594769956) (lf 1859763) (lf 1859763)) (lf 7896125281440327368728))) (node (node (node (lf 7231862348606289805445) (lf 963856088204754972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 8486511185782886891584) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 1130512369530224682) (lf 66526426865689) (lf 66526426865689)) (lf 3522845)) (node (node (lf 99516071190675) (lf 9150548925446248644652) (lf 99516071190675) (lf 99516071190675)) (node (lf 991257) (lf 112157300310092) (lf 991257) (lf 991257)) (node (lf 15638225061) (lf 6125012661583527231496) (lf 15638225061) (lf 15638225061)) (lf 3441003)) (node (node (lf 50031738707987) (lf 98964502954036) (lf 50031738707987) (lf 50031738707987)) (node (lf 1459208065340948484) (lf 1117015861346893920) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 62129856929895) (lf 972858889278324756) (lf 62129856929895) (lf 62129856929895)) (lf 6715425574329711493144)) (node (node (lf 12148056197) (lf 868410) (lf 12148056197) (lf 12148056197)) (node (lf 1513271052884082704) (lf 1130500273425743892) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7986667575) (lf 8191210149419573297200) (lf 7986667575) (lf 7986667575)) (lf 9150593950447406153752))) (node (node (node (lf 1155085) (lf 1116978477951549468) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 13690945612) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570648) (lf 1130514569895690302) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3506491)) (node (node (lf 7822122132367603810436) (lf 8264961099116549947444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 8486511196778003169364) (lf 4362575917) (lf 4362575917)) (node (lf 108203214782563847118798886) (lf 8560036922513145774088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408249)) (node (node (lf 121506572181645) (lf 1035927976698921014) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503777987) (lf 138001460928574) (lf 15503777987) (lf 15503777987)) (node (lf 62129722499121) (lf 7969786155846221561878) (lf 62129722499121) (lf 62129722499121)) (lf 819738702179123224)) (node (node (lf 7046832167) (lf 123151745499194) (lf 7046832167) (lf 7046832167)) (node (lf 14430134419) (lf 1130517865746268182) (lf 14430134419) (lf 14430134419)) (lf 1007723) (lf 810733698726395932)))) (node (node (node (node (lf 548899) (lf 85769020981276) (lf 548899) (lf 548899)) (node (lf 11544125602) (lf 116561118134336) (lf 11544125602) (lf 11544125602)) (node (lf 1761367) (lf 138000520839200) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 3288473609) (lf 94565114003500) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 14362329174) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 999917872384557144) (lf 69825364451415) (lf 69825364451415)) (lf 3342673)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592305) (lf 8855446079352376918102) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803303) (lf 6051198665889813790732) (lf 136905372803303) (lf 136905372803303)) (lf 702645106632753159)) (node (node (lf 53328528744465) (lf 7896125297933001785398) (lf 53328528744465) (lf 53328528744465)) (node (lf 12249124496039062568972) (lf 1130517864806744072) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007699) (lf 972874282441244704) (lf 1007699) (lf 1007699)) (lf 864774699795087384))) (node (node (node (lf 4630618117) (lf 136349911810076) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 954868681233039424) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 1130534359360454692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244303)) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 450585) (lf 16107044970) (lf 450585) (lf 450585)) (node (lf 1013431976714764496) (lf 5682263782215928414216) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293535)) (node (node (lf 119307280507017) (lf 8486457135990288580660) (lf 119307280507017) (lf 119307280507017)) (node (lf 5570650179) (lf 136347495776346) (lf 5570650179) (lf 5570650179)) (node (lf 7315742797) (lf 8560036924712169029644) (lf 7315742797) (lf 7315742797)) (lf 7822122132363240767512)) (node (node (lf 11476983971) (lf 963875879145439290) (lf 11476983971) (lf 11476983971)) (node (lf 1827025) (lf 1130512367516958732) (lf 1827025) (lf 1827025)) (node (lf 958549) (lf 7969786164642314584102) (lf 958549) (lf 958549)) (lf 954846689926742040))) (node (node (node (lf 581639) (lf 1035913683048022044) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 1035933474525855808) (lf 7583703085) (lf 7583703085)) (node (lf 119311441764505) (lf 1130525563669954602) (lf 119311441764505) (lf 119311441764505)) (lf 3277089)) (node (node (lf 117110136283283) (lf 1008900881645305900) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576115755) (lf 9150593979034708475980) (lf 34638576115755) (lf 34638576115755)) (node (lf 129757943185604) (lf 1044909887320227848) (lf 129757943185604) (lf 129757943185604)) (lf 3309935)) (node (node (lf 85232590957989897410068490) (lf 9150620987438333214772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867589) (lf 1080990362862747750) (lf 14295867589) (lf 14295867589)) (node (lf 69826438324271) (lf 8781442893991406600212) (lf 69826438324271) (lf 69826438324271)) (lf 7527082313574408159256)) (node (node (lf 88859811120685952352403462) (lf 112156226453562) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948557) (lf 1130517865612050452) (lf 16174948557) (lf 16174948557)) (node (lf 16577781975) (lf 7969930285327948841008) (lf 16577781975) (lf 16577781975)) (lf 83571340296216))) (node (node (node (lf 81000834017446539126980612) (lf 7527082324569524437036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1130531062570352702) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 1008905279020417076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009373) (lf 8855473099850629562452) (lf 4094009373) (lf 4094009373)) (node (lf 131407143526567) (lf 8781415865796572561416) (lf 131407143526567) (lf 131407143526567)) (lf 3506553)) (node (node (lf 990878240020267148) (lf 864791190053584950) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 138003608412254) (lf 1663051) (lf 1663051)) (node (lf 13577312604388730732592) (lf 6272640667264605274138) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 918817891968040984)) (node (node (lf 3288637449) (lf 136347495645242) (lf 3288637449) (lf 3288637449)) (node (lf 12544308436063486623764) (lf 137999044313114) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1711434936395595836) (lf 7896017197248293535772)))) (node (node (node (node (lf 1597573) (lf 7822284264148849655836) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 126456722931776) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 138002668584992) (lf 48934106488855) (lf 48934106488855)) (lf 3482023)) (node (node (lf 5436219409) (lf 8265006130714777223212) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 16107044954) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321431) (lf 1130534363923857512) (lf 15101321431) (lf 15101321431)) (lf 3473749)) (node (node (lf 2214797335) (lf 12080463924) (lf 2214797335) (lf 2214797335)) (node (lf 4362477601) (lf 117656200757334) (lf 4362477601) (lf 4362477601)) (node (lf 61030211084331) (lf 7674512144379207122956) (lf 61030211084331) (lf 61030211084331)) (lf 123151745236999)) (node (node (lf 87046201075363972919820304) (lf 963870384271835190) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713566560397) (lf 1130534357481406472) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 999917870841004064) (lf 2056439) (lf 2056439)) (lf 10201284632))) (node (node (node (lf 11074084997) (lf 918820093004709916) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 8486466149786613104704) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 8265060173910305767468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362510361) (lf 16107159664) (lf 4362510361) (lf 4362510361)) (node (lf 123709823844560) (lf 8781316786604770230280) (lf 123709823844560) (lf 123709823844560)) (lf 3473761)) (node (node (lf 118757524684948) (lf 954862085505450036) (lf 118757524684948) (lf 118757524684948)) (node (lf 14161584323) (lf 1035951066711900256) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 8781650055176219508748) (lf 7315497005) (lf 7315497005)) (lf 702645113209454616)) (node (node (lf 15235113123) (lf 105560230330426) (lf 15235113123) (lf 15235113123)) (node (lf 1958091) (lf 1044912087216488460) (lf 1958091) (lf 1958091)) (node (lf 8121147495) (lf 8560226090190170095654) (lf 8121147495) (lf 8121147495)) (lf 954846692342661144))) (node (node (node (lf 10201669764) (lf 1008892086894460956) (lf 10201669764) (lf 10201669764)) (node (lf 12886352044) (lf 1080969471202246720) (lf 12886352044) (lf 12886352044)) (node (lf 136904298930389) (lf 1130512369932877872) (lf 136904298930389) (lf 136904298930389)) (lf 3244331)) (node (node (lf 99516071190661) (lf 94566456573996) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665770) (lf 112158642618444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 129757942939812) (lf 8560027915313891016712) (lf 129757942939812) (lf 129757942939812)) (lf 3457393)) (node (node (lf 1269906) (lf 1116991672091082804) (lf 1269906) (lf 1269906)) (node (lf 954875284410613892) (lf 136347898544234) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503584176538450182190) (lf 7969930269934786052116) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 8264952076524132401176)) (node (node (lf 126456052375714) (lf 1008922871206674490) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728595) (lf 137998775877654) (lf 1728595) (lf 1728595)) (node (lf 8121032793) (lf 8781695110963702595632) (lf 8121032793) (lf 8121032793)) (lf 6715389547731715719196))) (node (node (node (lf 112711552966797) (lf 8855247897879028072492) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557072917) (lf 123159530176596) (lf 3557072917) (lf 3557072917)) (node (lf 12765696388194831515674) (lf 1130534361507938372) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211591)) (node (node (lf 84023517546408279848181766) (lf 7527136372163099492404) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 1117009263874359380) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870068535266394278) (lf 7674728314962298044424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391869)) (node (node (lf 4228128799) (lf 9150449851752004452406) (lf 4228128799) (lf 4228128799)) (node (lf 12175256454401242972170) (lf 1130485978969063432) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132507057856689) (lf 8781397861293667696666) (lf 132507057856689) (lf 132507057856689)) (lf 83569997725720)) (node (node (lf 401417) (lf 1117015860944044090) (lf 401417) (lf 401417)) (node (lf 119311307530389) (lf 1130500273828397082) (lf 119311307530389) (lf 119311307530389)) (lf 16779149532) (lf 810733701947621404)))) (node (node (node (node (lf 106663500726404) (lf 864776898818342940) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 12885934144) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 1130494776941264932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 1812127763) (lf 112161729380396) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 15033253984) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332689952801) (lf 630578716770140168) (lf 53332689952801) (lf 53332689952801)) (lf 3424599)) (node (node (lf 2214797333) (lf 7822338320538517733428) (lf 2214797333) (lf 2214797333)) (node (lf 12953567408) (lf 123152416637018) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 7114276871)) (node (node (lf 2885984291) (lf 1035927976967716918) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132676) (lf 137998104789004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 8560036937906308562980) (lf 2056419) (lf 2056419)) (lf 131951596797976))) (node (node (node (lf 13221601413) (lf 8486457122796149047324) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 1008911876090445888) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 1130525563401519142) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 46732801155093) (lf 918828890439909420) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120606745) (lf 8855392030659290234956) (lf 8120606745) (lf 8120606745)) (node (lf 1859747) (lf 7674521149379438624776) (lf 1859747) (lf 1859747)) (lf 3424615)) (node (node (lf 1269787) (lf 963869284760207412) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1117015860944126048) (lf 14161633475) (lf 14161633475)) (node (lf 1941709) (lf 6125012668180596998164) (lf 1941709) (lf 1941709)) (lf 94568200896536)) (node (node (lf 11611185315) (lf 13690830906) (lf 11611185315) (lf 11611185315)) (node (lf 1071978771065159878) (lf 1130488178797658132) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523800663) (lf 8781650069469870669862) (lf 8523800663) (lf 8523800663)) (lf 9150548914451132366872))) (node (node (node (lf 106507) (lf 1080949679992946716) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1080969472141819968) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570708) (lf 1044931878425788464) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391797)) (node (node (lf 117108525670533) (lf 819754092120686644) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124085) (lf 8486466160781729382484) (lf 4094124085) (lf 4094124085)) (node (lf 61029808365639) (lf 7453232278088559411208) (lf 61029808365639) (lf 61029808365639)) (lf 3424627)) (node (node (lf 15944730714125) (lf 954863182198292534) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229558381068294) (lf 16845283360) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 62129856946257) (lf 6125012669280108625942) (lf 62129856946257) (lf 62129856946257)) (lf 9150395792063801491480)) (node (node (lf 319525) (lf 1008923970718318650) (lf 319525) (lf 319525)) (node (lf 14430150867) (lf 1130500273559961622) (lf 14430150867) (lf 14430150867)) (node (lf 136905708339416) (lf 8781650092559614853200) (lf 136905708339416) (lf 136905708339416)) (lf 774704903854850076))) (node (node (node (lf 112161730035853) (lf 100067101294636) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148162708) (lf 136353669906516) (lf 12148162708) (lf 12148162708)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 118209782161559) (lf 8265006135112823734324) (lf 118209782161559) (lf 118209782161559)) (node (lf 96114251527134608856825886) (lf 1117009264277127252) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870067985174806694) (lf 8560199052099731406856) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506557)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (node (lf 13758980291) (lf 747672312786239496) (lf 13758980291) (lf 13758980291)) (node (lf 1085498367919587504) (lf 765703198936973344) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 7822284261949826400280)) (node (node (lf 1400875) (lf 1117019159478976570) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 1130514567479771162) (lf 121510599237781) (lf 121510599237781)) (lf 69826438225983) (lf 819740897981153308))))) (node (node (node (node (node (lf 548869) (lf 85767947239452) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 131949851967546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972894631594852500) (lf 1130534358689366042) (lf 972894631594852500) (lf 972894631594852500)) (lf 3187075)) (node (node (lf 2214731789) (lf 94564040261676) (lf 2214731789) (lf 2214731789)) (node (lf 4228309015) (lf 14362165334) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034775) (lf 1130525566220091472) (lf 53332690034775) (lf 53332690034775)) (lf 3178833)) (node (node (lf 117659959230615) (lf 864790092957876276) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564854) (lf 1117010363385856086) (lf 1564854) (lf 1564854)) (node (lf 8121098345) (lf 8560289124092278980616) (lf 8121098345) (lf 8121098345)) (lf 3441023)) (node (node (lf 53328528777241) (lf 131953610063926) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921869) (lf 1130511267736879112) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 999890383049900064) (lf 974947) (lf 974947)) (lf 864774698452910104))) (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 954868680159297600) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631447) (lf 1130514568150859812) (lf 122609976631447) (lf 122609976631447)) (lf 3244301)) (node (node (lf 12013707411) (lf 126455380754476) (lf 12013707411) (lf 12013707411)) (node (lf 450613) (lf 131956831289446) (lf 450613) (lf 450613)) (node (lf 123710025212121) (lf 7674476113383164837896) (lf 123710025212121) (lf 123710025212121)) (lf 3473755)) (node (node (lf 5972893705) (lf 7896161325630509187124) (lf 5972893705) (lf 5972893705)) (node (lf 5033746499) (lf 1080990361923141722) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176132714901618730) (lf 8560027917512914272268) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 7084252369413516525592)) (node (node (lf 11476967587) (lf 1116992771602710582) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898083468) (lf 792710508083281932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 8560289139485441769508) (lf 1728691) (lf 1728691)) (lf 918817893981454360))) (node (node (node (lf 73735) (lf 8265105201110486532124) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 1008911876761583680) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1130514568553513002) (lf 66526963769369) (lf 66526963769369)) (lf 3178785)) (node (node (lf 117108257235091) (lf 963864886713696300) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638710399019) (lf 1080976068271882316) (lf 34638710399019) (lf 34638710399019)) (node (lf 15235326117) (lf 6272586614173472079880) (lf 15235326117) (lf 15235326117)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 8486511179185817124916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 1117019159479009382) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574827) (lf 1071938082556870676) (lf 69826572574827) (lf 69826572574827)) (lf 810731499703140376)) (node (node (lf 810742502000967812) (lf 16107044922) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12396716473473078755344) (lf 1130507970007253012) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712130791) (lf 7969876242132420296752) (lf 16712130791) (lf 16712130791)) (lf 1008889887871205400))) (node (node (node (lf 42334217805837) (lf 6715425585324827770924) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 123158993305676) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454554264) (lf 1130517868430622782) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244351)) (node (node (lf 7822230220957885309074) (lf 9150404814656219037748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575901) (lf 8855446078252865290324) (lf 4362575901) (lf 4362575901)) (node (lf 128108608643239) (lf 8781397851398063046664) (lf 128108608643239) (lf 128108608643239)) (lf 3424633)) (node (node (lf 86321998758028) (lf 100062672142390) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 138001997799494) (lf 127008023044291) (lf 127008023044291)) (node (lf 13577312605488510992464) (lf 738675003700281370) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9150404799263056248856)) (node (node (lf 319497) (lf 126450683035706) (lf 319497) (lf 319497)) (node (lf 963886882651390098) (lf 1130525562327777302) (lf 963886882651390098) (lf 963886882651390098)) (lf 1007707) (lf 7084360458003596869660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548388380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1409195) (lf 117660629778496) (lf 1409195) (lf 1409195)) (node (lf 52232775721043) (lf 138001460477984) (lf 52232775721043) (lf 52232775721043)) (lf 3318163)) (node (node (lf 5435957257) (lf 1116987273641410604) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 15033172058) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756520478) (lf 1130525566756962392) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3375445)) (node (node (lf 13745439023113) (lf 12080332852) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592289) (lf 9150593984532266614870) (lf 4362592289) (lf 4362592289)) (node (lf 16712081641) (lf 6124985642184786214924) (lf 16712081641) (lf 16712081641)) (lf 702645106632753163)) (node (node (lf 53330676293657) (lf 9150503894947532996662) (lf 53330676293657) (lf 53330676293657)) (node (lf 12249124497688531337228) (lf 1130522262853320712) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811091) (lf 999895880608120864) (lf 811091) (lf 811091)) (lf 112160387203096))) (node (node (node (lf 4630683653) (lf 10470015004) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 9150539929242110165056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 1130496976098770982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260687)) (node (node (lf 14161207443) (lf 11543756844) (lf 14161207443) (lf 14161207443)) (node (lf 991287) (lf 16643981418) (lf 991287) (lf 991287)) (node (lf 123709958095064) (lf 666607513789169672) (lf 123709958095064) (lf 123709958095064)) (lf 3318163)) (node (node (lf 119307280490633) (lf 954862084163272756) (lf 119307280490633) (lf 119307280490633)) (node (lf 6644392003) (lf 8456585306) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 8560081960708442816524) (lf 7315742765) (lf 7315742765)) (lf 8486204919017992585240)) (node (node (lf 12013854883) (lf 105559156588602) (lf 12013854883) (lf 12013854883)) (node (lf 1958097) (lf 1130514566540247052) (lf 1958097) (lf 1958097)) (node (lf 958517) (lf 8560081975002093977638) (lf 958517) (lf 958517)) (lf 8486457120597125791768))) (node (node (node (lf 1122313) (lf 85769021243420) (lf 1122313) (lf 1122313)) (node (lf 7583834161) (lf 8855473088855513284672) (lf 7583834161) (lf 7583834161)) (node (lf 136904298930391) (lf 1130531061228175402) (lf 136904298930391) (lf 136904298930391)) (lf 3211559)) (node (node (lf 86321931657349) (lf 9150593961442522431532) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638576115739) (lf 1035940072937799756) (lf 34638576115739) (lf 34638576115739)) (node (lf 129757943185572) (lf 6125057697579801018376) (lf 129757943185572) (lf 129757943185572)) (lf 3375473)) (node (node (lf 10470252690) (lf 1116991671688314932) (lf 10470252690) (lf 10470252690)) (node (lf 117111747289221) (lf 1117019159881777254) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503521126143666995246) (lf 7453367392674450538516) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 7822230218754297856024)) (node (node (lf 127005875298467) (lf 1035940071326974010) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079633) (lf 1130525562193559572) (lf 16175079633) (lf 16175079633)) (node (lf 16577781943) (lf 8191327243009885143088) (lf 16577781943) (lf 16577781943)) (lf 9150666008041444212760))) (node (node (node (lf 81000834017453136398098442) (lf 7822230229749414133804) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 1130534361105285182) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 1237015) (lf 1116991671687921716) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9150621005030519259220) (lf 1564735) (lf 1564735)) (node (lf 127008828350631) (lf 7969786148149640167432) (lf 127008828350631) (lf 127008828350631)) (lf 3187075)) (node (node (lf 120956816359564) (lf 8265006136212335362102) (lf 120956816359564) (lf 120956816359564)) (node (lf 50032947060803) (lf 138004682154094) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192107185) (lf 7231871359099246788634) (lf 132507192107185) (lf 132507192107185)) (lf 954846689523875864)) (node (node (lf 303113) (lf 8456454202) (lf 303113) (lf 303113)) (node (lf 12544308434414017740820) (lf 1130493676758532122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056429) (lf 810733700873879580)))) (node (node (node (node (lf 1335443) (lf 864776896402423836) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 12885770304) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470535) (lf 118755108257824) (lf 52232641470535) (lf 52232641470535)) (lf 3514795)) (node (node (lf 1204243) (lf 864785693569187884) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 16643981402) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212566) (lf 5460866824533992112136) (lf 15034212566) (lf 15034212566)) (lf 3490133)) (node (node (lf 1677910025) (lf 131953475846196) (lf 1677910025) (lf 1677910025)) (node (lf 12953567408) (lf 1080981566769725526) (lf 12953567408) (lf 12953567408)) (node (lf 59930564976683) (lf 7969660049559096819724) (lf 59930564976683) (lf 59930564976683)) (lf 7114014727)) (node (node (lf 87046201075363972919787536) (lf 1035927976699183158) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 121510062301381) (lf 1130484879725854732) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 1071978764487606304) (lf 2023651) (lf 2023651)) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 8855355975473992138780) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 963875880487796800) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 1130514568285077542) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)) (node (node (lf 1220629) (lf 918828889097732140) (lf 1220629) (lf 1220629)) (node (lf 8120705077) (lf 16644030584) (lf 8120705077) (lf 8120705077)) (node (lf 7181492323) (lf 5682272789415183171592) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 972861642219094152) (lf 963869282344288308) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 9150621011627589025888) (lf 15235326147) (lf 15235326147)) (node (lf 1974509) (lf 675621310113693716) (lf 1974509) (lf 1974509)) (lf 6641602569237720039448)) (node (node (lf 8338730055520019054755) (lf 1080969471201902650) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827015) (lf 1044912087619141644) (lf 1827015) (lf 1827015)) (node (lf 8121147479) (lf 8191327237512327004198) (lf 8121147479) (lf 8121147479)) (lf 963853889181499416))) (node (node (node (lf 1122436) (lf 1035913683316555804) (lf 1122436) (lf 1122436)) (node (lf 131954281685164) (lf 1116998268758081600) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709622493337) (lf 1130514568956166192) (lf 123709622493337) (lf 123709622493337)) (lf 3260715)) (node (node (lf 117108257235077) (lf 9150666019036560490540) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550665754) (lf 1117004866230616140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 6272640657369000624136) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 1286173) (lf 864791188308705334) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1117024657439916144) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 8781587009179482718228) (lf 16175194343) (lf 16175194343)) (lf 8486313005409049673752)) (node (node (lf 15436529831) (lf 1117009263874179130) (lf 15436529831) (lf 15436529831)) (node (lf 5839167571) (lf 1130493676490096662) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 8191327250706466537534) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 7084324429206577840156))) (node (node (node (lf 94568470126724) (lf 9150395803058917769260) (lf 94568470126724) (lf 94568470126724)) (node (lf 93091568025196665124454420) (lf 126458065109076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305045) (lf 1130514570432561222) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 7822284277342989189172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 116556689129556) (lf 69823216705591) (lf 69823216705591)) (node (lf 8781695141208057757862) (lf 8560181037701221892104) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3416479)) (node (node (lf 6375612447) (lf 864791192469504054) (lf 6375612447) (lf 6375612447)) (node (lf 12175328511995280900106) (lf 1130488177992351752) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057660081) (lf 7969786158045244817434) (lf 132507057660081) (lf 132507057660081)) (lf 1080947480969297944)) (node (node (lf 860209) (lf 123153758814266) (lf 860209) (lf 860209)) (node (lf 121510330785989) (lf 1130507970409906202) (lf 121510330785989) (lf 121510330785989)) (lf 69826975227999) (lf 8855247889082935050268)))) (node (node (node (node (lf 1089541) (lf 112160655638556) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 7822338327135587500096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 1130496975964553252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 3422773267) (lf 116559775957036) (lf 3422773267) (lf 3422773267)) (node (lf 1107986125593821334) (lf 131956428636256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287299617) (lf 6124949611188743929864) (lf 53332287299617) (lf 53332287299617)) (lf 3490135)) (node (node (lf 1677893641) (lf 8265060178308352278580) (lf 1677893641) (lf 1677893641)) (node (lf 1581232) (lf 1080987063388209242) (lf 1581232) (lf 1581232)) (node (lf 58830516477995) (lf 7969687071156861091852) (lf 58830516477995) (lf 58830516477995)) (lf 126452293746699)) (node (node (lf 2886000675) (lf 9150620988537844842550) (lf 2886000675) (lf 2886000675)) (node (lf 8117504253868195217548) (lf 738667312554737676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 7969759141945038684196) (lf 2056403) (lf 2056403)) (lf 136349643374616))) (node (node (node (lf 11074183301) (lf 8855392004271011168284) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 1035933474257322048) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 1130534359494672422) (lf 66526426882073) (lf 66526426882073)) (lf 3326231)) (node (node (lf 46732801187861) (lf 954857686116761644) (lf 46732801187861) (lf 46732801187861)) (node (lf 532505) (lf 9150539935839179931724) (lf 532505) (lf 532505)) (node (lf 15504007363) (lf 7969669054559328321544) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 50029725442067) (lf 1035926877187555380) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 123153758896224) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 7969687075554907602964) (lf 1941677) (lf 1941677)) (lf 774702705905336344)) (node (node (lf 12148056227) (lf 14227767354) (lf 12148056227) (lf 12148056227)) (node (lf 1712209) (lf 137998641659924) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 8781695105466144456742) (lf 8523800631) (lf 8523800631)) (lf 963853891597418520))) (node (node (node (lf 221195) (lf 1116978477548781596) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1116998269160849472) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905638552) (lf 1130534360165761072) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522869)) (node (node (lf 117110136348821) (lf 7084369478396991160372) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124077) (lf 9150548947436481200212) (lf 4094124077) (lf 4094124077)) (node (lf 65428391780423) (lf 7674593206973476683784) (lf 65428391780423) (lf 65428391780423)) (lf 3473779)) (node (node (lf 18143888187405) (lf 963870381587251254) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387742214) (lf 137999716098084) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 62129856946225) (lf 747680004065984534) (lf 62129856946225) (lf 62129856946225)) (lf 810731504266543128)) (node (node (lf 2617548809) (lf 117654858416186) (lf 2617548809) (lf 2617548809)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 16712007896) (lf 8560289168072744091736) (lf 16712007896) (lf 16712007896)) (lf 8486276978811053899804))) (node (node (node (lf 918828892453707908) (lf 819749698637578284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517749035156) (lf 14228111444) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832803997) (lf 1130517869235929162) (lf 14832803997) (lf 14832803997)) (lf 3244363)) (node (node (lf 118209782145171) (lf 8486367063997741006900) (lf 118209782145171) (lf 118209782145171)) (node (lf 96114251527134608588390430) (lf 1008923970718351446) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1908841) (lf 7969930263337716285448) (lf 1908841) (lf 1908841)) (lf 3539325)) (node (node (lf 4228112407) (lf 12214550582) (lf 4228112407) (lf 4228112407)) (node (lf 13691871426) (lf 1130494775062216712) (lf 13691871426) (lf 13691871426)) (node (lf 1085498367919390896) (lf 882796790993436704) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 7896071238244798824472)) (node (node (lf 58827026571307) (lf 126452293746746) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307415701) (lf 1130517866014703642) (lf 119311307415701) (lf 119311307415701)) (lf 14093884496544902529118) (lf 100066027552796))))) (node (node (node (node (node (lf 286739) (lf 1008892084880883740) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 136347898544186) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990909030104334484) (lf 137999849668640) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195139)) (node (node (lf 5435957261) (lf 1008900880973905964) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 131955757547606) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701915) (lf 1130531063778312272) (lf 69825498701915) (lf 69825498701915)) (lf 3211601)) (node (node (lf 117659959222418) (lf 112162266251316) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581121) (lf 117656200626262) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 8781650052977196253192) (lf 16175145191) (lf 16175145191)) (lf 3473791)) (node (node (lf 53328528777233) (lf 136351656640566) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1044926379994693664) (lf 974931) (lf 974931)) (lf 8855301930079440338968))) (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 8265096213702441074752) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 1130517866685792292) (lf 118211661586583) (lf 118211661586583)) (lf 3162383)) (node (node (lf 14161191059) (lf 11543593004) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 136354877866086) (lf 8120623157) (lf 8120623157)) (node (lf 123710025212113) (lf 8559919828922833928200) (lf 123710025212113) (lf 123710025212113)) (lf 3490139)) (node (node (lf 84122774184073) (lf 954862083089530932) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570617411) (lf 126452293746778) (lf 5570617411) (lf 5570617411)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613)) (lf 85772107743256)) (node (node (lf 12013838499) (lf 12885426234) (lf 12013838499) (lf 12013838499)) (node (lf 1712331) (lf 1130500272888872972) (lf 1712331) (lf 1712331)) (node (lf 1126035161941164210) (lf 7969759143044550311974) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 9150503878454858579992))) (node (node (node (lf 188423) (lf 9150548916650155622428) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 9150593972437638709312) (lf 7583703087) (lf 7583703087)) (node (lf 123709622509781) (lf 1130517867088445482) (lf 123709622509781) (lf 123709622509781)) (lf 3211553)) (node (node (lf 99516339626131) (lf 1035922479141044268) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638710399003) (lf 1117004865827717196) (lf 34638710399003) (lf 34638710399003)) (node (lf 15637979301) (lf 936823494652723208) (lf 15637979301) (lf 15637979301)) (lf 3211631)) (node (node (lf 85232590831888008332066826) (lf 1008905279691817012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13758931139) (lf 126452293779558) (lf 13758931139) (lf 13758931139)) (node (lf 69826572574823) (lf 8781388850795878055956) (lf 69826572574823) (lf 69826572574823)) (lf 7084360455804573614104)) (node (node (lf 6912532515) (lf 16643981370) (lf 6912532515) (lf 6912532515)) (node (lf 1513271053890756624) (lf 1130512368053829652) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712130775) (lf 7969885249331675054128) (lf 16712130775) (lf 16712130775)) (lf 1080947480969691160))) (node (node (node (lf 80999653353768227677749252) (lf 7084360466799689891884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 126457528238156) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905995) (lf 1130522266477199422) (lf 52232909905995) (lf 52232909905995)) (lf 3277119)) (node (node (lf 7822230218758660702340) (lf 12080070708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 9150593983432754987092) (lf 4094074925) (lf 4094074925)) (node (lf 131407277777063) (lf 7969759126551875895304) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 120956816408724) (lf 100064014319670) (lf 120956816408724) (lf 120956816408724)) (node (lf 15503909063) (lf 138002266234954) (lf 15503909063) (lf 15503909063)) (node (lf 13577312605488510992432) (lf 747682203089240090) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 819738703521300504)) (node (node (lf 860199) (lf 7114276922) (lf 860199) (lf 860199)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (lf 1007675) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 85770363158556) (lf 1204357) (lf 1204357)) (node (lf 11544125602) (lf 12885639232) (lf 11544125602) (lf 11544125602)) (node (lf 52232775721031) (lf 138001997414432) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 15435874394) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913288357932669026334) (lf 1130531064717836382) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3391829)) (node (node (lf 1677910037) (lf 123157382692916) (lf 1677910037) (lf 1677910037)) (node (lf 35738356162593) (lf 1035945570495938646) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355549880550) (lf 7231790286609372577804) (lf 136355549880550) (lf 136355549880550)) (lf 918820090991050759)) (node (node (lf 87045020344130017658339344) (lf 963870381855916086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912724082885) (lf 1130525561388253192) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 972881979022753824) (lf 679987) (lf 679987)) (lf 116558433779736))) (node (node (node (lf 9463472261) (lf 8265060165114212745244) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 954868682575216704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798001593970114710) (lf 1130500274633703462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455)) (node (node (lf 12013756563) (lf 7822338316140471222316) (lf 12013756563) (lf 12013756563)) (node (lf 8120623129) (lf 1032298) (lf 8120623129) (lf 8120623129)) (node (lf 123709958095056) (lf 7674512142180183867400) (lf 123709958095056) (lf 123709958095056)) (lf 3408225)) (node (node (lf 84122707067016) (lf 8855392017465150701620) (lf 84122707067016) (lf 84122707067016)) (node (lf 13356277955) (lf 131949851967578) (lf 13356277955) (lf 13356277955)) (node (lf 7584194637) (lf 8191327223218675843084) (lf 7584194637) (lf 7584194637)) (lf 8855139800492854706200)) (node (node (lf 15235080355) (lf 1008911876090232890) (lf 15235080355) (lf 15235080355)) (node (lf 1663175) (lf 1130517865075179532) (lf 1663175) (lf 1663175)) (node (lf 2023543) (lf 8560181054193896308774) (lf 2023543) (lf 2023543)) (lf 8855392002071987912728))) (node (node (node (lf 9739988966106397196292) (lf 1116978477548650524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91882494649641645491191824) (lf 9150620994035402981440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622509721) (lf 1130534359763107882) (lf 123709622509721) (lf 123709622509721)) (lf 3227943)) (node (node (lf 99516339658901) (lf 1080958476085968940) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 1080976068272013388) (lf 34638576050203) (lf 34638576050203)) (node (lf 127558517031076) (lf 7674584199774221926408) (lf 127558517031076) (lf 127558517031076)) (lf 3408241)) (node (node (lf 1278107) (lf 98964503085108) (lf 1278107) (lf 1278107)) (node (lf 13758931077) (lf 1117024657037197418) (lf 13758931077) (lf 13758931077)) (node (lf 13503584177088541573166) (lf 7674728321559367811092) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 7896017195049270280216)) (node (node (lf 12215181474) (lf 112157300195386) (lf 12215181474) (lf 12215181474)) (node (lf 132506252353741) (lf 1130534358286712852) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577650871) (lf 8560262124484747264048) (lf 16577650871) (lf 16577650871)) (lf 1116976278928293912))) (node (node (node (lf 95118293049477) (lf 8264952087519248678956) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187605) (lf 13691240524) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844703002698) (lf 1130512371275055172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195205)) (node (node (lf 84022336846697872777953286) (lf 98964502691892) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 1035944470984310868) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941351) (lf 8560081958509419560968) (lf 135805726941351) (lf 135805726941351)) (lf 3219847)) (node (node (lf 2214846491) (lf 8486367065097252634678) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192074417) (lf 7453232287984164061210) (lf 132507192074417) (lf 132507192074417)) (lf 83568923983896)) (node (node (lf 860197) (lf 1035951066443415610) (lf 860197) (lf 860197)) (node (lf 12544308436063486509076) (lf 1130494776270176282) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2056413) (lf 8264952078723155656732)))) (node (node (node (node (lf 1597587) (lf 864776897476165660) (lf 1597587) (lf 1597587)) (node (lf 33538393350187) (lf 131954281152576) (lf 33538393350187) (lf 33538393350187)) (node (lf 65427317907527) (lf 138003608223776) (lf 65427317907527) (lf 65427317907527)) (lf 3383707)) (node (node (lf 1543675923) (lf 8855301941074556616748) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 1032282) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 5972893719) (lf 136351522422836) (lf 5972893719) (lf 5972893719)) (node (lf 12953567408) (lf 1117010363788755030) (lf 12953567408) (lf 12953567408)) (node (lf 61030076801099) (lf 6051225687487578062860) (lf 61030076801099) (lf 61030076801099)) (lf 15435874315)) (node (node (lf 87046201075363972785569808) (lf 100062672404534) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 114912724033677) (lf 1130485979237498892) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 7674593222366639472676) (lf 2023635) (lf 2023635)) (lf 126454038577176))) (node (node (node (lf 10000375941) (lf 7896161312436369653788) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 9150548936441364922432) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 1130517866820010022) (lf 48934106603545) (lf 48934106603545)) (lf 3211543)) (node (node (lf 29139004497941) (lf 8855355984270085161004) (lf 29139004497941) (lf 29139004497941)) (node (lf 434201) (lf 8265096220299510841420) (lf 434201) (lf 434201)) (node (lf 1892579) (lf 675614713043927048) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 118757524684936) (lf 963869283418030132) (lf 118757524684936) (lf 118757524684936)) (node (lf 14161600707) (lf 1035951068054077536) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 7674521155976508391444) (lf 16175177933) (lf 16175177933)) (lf 774702702684110872)) (node (node (lf 1351717) (lf 1116998268757737530) (lf 1351717) (lf 1351717)) (node (lf 1958087) (lf 1130534357749841932) (lf 1958087) (lf 1958087)) (node (lf 8121147447) (lf 8560262118987189125158) (lf 8121147447) (lf 8121147447)) (lf 8265105198911463276568))) (node (node (node (lf 10201669764) (lf 8855473069064303984668) (lf 10201669764) (lf 10201669764)) (node (lf 16107577516) (lf 105561572851776) (lf 16107577516) (lf 16107577516)) (node (lf 136903762026649) (lf 1130517867491098672) (lf 136903762026649) (lf 136903762026649)) (lf 3457325)) (node (node (lf 117110136316053) (lf 1080958477025542188) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178115550791936065562) (lf 963886874530332756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 61029942616135) (lf 6494001586253917896712) (lf 61029942616135) (lf 61029942616135)) (lf 3506545)) (node (node (lf 18143888236565) (lf 12214288438) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687883331) (lf 137998105485324) (lf 56630687883331) (lf 56630687883331)) (node (lf 16108085478) (lf 8191327227616722354196) (lf 16108085478) (lf 16108085478)) (lf 810731502924365848)) (node (node (lf 126456052375714) (lf 116556688949306) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 16712122600) (lf 8191327260602071187536) (lf 16712122600) (lf 16712122600)) (lf 94568469331996))) (node (node (node (lf 112160656171140) (lf 819749694074175532) (lf 112160656171140) (lf 112160656171140)) (node (lf 99517816152213) (lf 14227947604) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 100615582834835) (lf 7896071253637961613364) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705583) (lf 9150666041026793046100) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 7674755336560062316552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441021)) (node (node (lf 2080595991) (lf 112162400469046) (lf 2080595991) (lf 2080595991)) (node (lf 12175328519691929477130) (lf 137997836353544) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 132506789224625) (lf 8191327230915257237530) (lf 132506789224625) (lf 132506789224625)) (lf 105563317338136)) (node (node (lf 7046832137) (lf 126450951569466) (lf 7046832137) (lf 7046832137)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (lf 69826975227967) (lf 9150395794262824747036)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 8265060184905422045248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311441748119) (lf 1130500274499485732) (lf 119311441748119) (lf 119311441748119)) (lf 3260681)) (node (node (lf 5570256915) (lf 117659287601196) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220062870) (lf 136354475212896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457315920) (lf 6493884492663606050824) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 5972893717) (lf 918833287144243252) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 1117015860944044122) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 738667307118886924) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 6346382606463792283672)) (node (node (lf 3422904355) (lf 1035927978309894198) (lf 3422904355) (lf 3422904355)) (node (lf 8707800064226900869260) (lf 1130493675819008012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 7969903257133114802212) (lf 2056371) (lf 2056371)) (lf 10201579544))) (node (node (node (lf 13221666949) (lf 9150539909450900865052) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 1116998268757950528) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1130500274902138922) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 83418980732527781374738436) (lf 9150539918246993887276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 991297) (lf 963882476483821644) (lf 991297) (lf 991297)) (node (lf 15504007331) (lf 8559964864919107715080) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 50031738724379) (lf 98963160776756) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 9150666047623862812768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 738671705165398036) (lf 15906480301) (lf 15906480301)) (lf 8855211858086892765208)) (node (node (lf 12148121765) (lf 737338) (lf 12148121765) (lf 12148121765)) (node (lf 62128917192781) (lf 1130494775867523092) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 8191327239711350259754) (lf 7986798679) (lf 7986798679)) (lf 1008889885857890328))) (node (node (node (lf 352267) (lf 85770363551772) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 116561923440716) (lf 3959857203) (lf 3959857203)) (node (lf 9150593986187843240088) (lf 1130511271360757822) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3359035)) (node (node (lf 117110136283269) (lf 100067638165556) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124061) (lf 1008922871206723668) (lf 4094124061) (lf 4094124061)) (node (lf 61029808136231) (lf 7969741112153366380552) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 10478020867438799912972) (lf 100061598400566) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12027736550504384708614) (lf 137999850315814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856913489) (lf 972859988789952534) (lf 62129856913489) (lf 62129856913489)) (lf 7084369463003828371480)) (node (node (lf 401447) (lf 1117010363385823290) (lf 401447) (lf 401447)) (node (lf 14295916691) (lf 1130512368188047382) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 8781695132953935151192) (lf 2056315) (lf 2056315)) (lf 774704904928591900))) (node (node (node (lf 253969) (lf 864785690750566444) (lf 253969) (lf 253969)) (node (lf 12148048020) (lf 14362034262) (lf 12148048020) (lf 12148048020)) (node (lf 14832738461) (lf 1130525565817438282) (lf 14832738461) (lf 14832738461)) (lf 3342667)) (node (node (lf 100065759912082) (lf 864790091615698996) (lf 100065759912082) (lf 100065759912082)) (node (lf 96114251522628260181950494) (lf 1035945568885227606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66528037642343) (lf 8191327221019652587528) (lf 66528037642343) (lf 66528037642343)) (lf 3359103)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 1130496974085505032) (lf 1679437) (lf 1679437)) (node (lf 1085498367650955440) (lf 891803990382395424) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 864774697379168280)) (node (node (lf 58827831877675) (lf 131948912394298) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 1130522264061280282) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902529086) (lf 819740901202378780))))))
set_option maxRecDepth 524288 in
private def p27519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c08d8bea9c9b167c13d4a5797ca17ec5f449918bd61b8c37a86f2928f0204726804e926f003c017816d02a10c061808a571db61d8e17683188c2b185434a4301860a0c043b18ed717e90c063b1899113460c045fa859f055624dc3c2894704f5268e182831893433b3c5f949478186033c0a849378b26177c15682ab054a1d5c49f894d0bb2114422c8937128e0f64245860108e21c0c350c6f50d4126464c882ad16a52646596859f0b260aac15285d90f96253c228845904f62c4c24a8b3d0186033c24281511801194e52d86528ec70c1c1808593057e0aa415e89a11346265c3b185d908a211644c88495091631a276ecbf51c9e2f7234ec69d0d6e1c22347c6f50d1d3b66067827a94af0c1c52b8ed914053b6e4d98a579db60bbc17a8a569db7268c17889709db30bcc4b246018b7612243004ed79c9e167c2c9829b063225c276ac28317dd058600f802117522f14051816102a12ef6088810d17791bc637885ea8dff1c0437f8e2c9da72fc428d8bfa9da3091471e4ecf83be2fba766cdf716e93b2e1df836f18f93a061188233185939460238c4b18863a040bf8e5083d707ac60d4ec98146054a5cacec91d962e540ab8b989d9705740ac8bba9d932ef45f5815b1735093e2ab8559049d3b1e608817117c13abe7578bd102de2f4a734cc0902de05c45f88e4f17b1196632c80490c5a020210dc205010239a43284215843608545d14ec58066015a761cc45075e310a760c19d09be072a75fcbd917822dfc75ec10d01dd086e10d821918393aee36f861c9d732e241d78b869d6f146c61a4eb5808e020473c80f48cbf1c0432f4e5b874e396a759c28713353ac6047808b16ed3abe0b8817717d5085610a8b9e9d5b30d426f8c749be31bbc31146d98b2217ac6f886d89d573a9c3004ea98b5238b4753c5eb1be21bfa37bc6f70bd53a9601c80749cbb397474e4e779cee193a751c16f02b202040348ea18c4e1bb43104e9f807601e274ec02f00e93a6e4fe854513ed215e59289f9027e215a72ec5ef1cba05ae2f7802f006205aa74cc6790c1f020430786309d2f18ac0404e9581020d6c3158e938dbe19d2748c049009630ca747c19904213a3608480529d170c9420c835e9d13054c00a82109d0f31541d78c529d0b0ebc63c4e838c7203ba740c0950136054c5f84e75813639d273fc00301dd1836049860c849f093c0404e7d8066015273dce79010139d673a808094b71b7c31c4a4d94b6294c2a48a4c9cf318e473bc6df0c5539d631686599c2203ba306c0810ac2093e317824f0c1a1962739c1f316e939c67378c0102fe2f42737c17702f62f92736c05d00be2fc272dc09301162e2a726ce4d0c31394620c80f48c0b06ac10840018c0a30ac00081ed1cb5185e73786058002185c1138c5d0c0a07cc5c9460982ee03ba302c00100720152000c6170bda39b4116861718322edc109830506060a041838e71000205540ac814f180900060428e5100b6063c32286470c0a182431a862300ce0004001801d004e007c0778bcf1726395c5f44e718212046c0908bcf172600f40284e6d8c2e39b41108211035639be61e81db185539b62f6822b1cd708bc305c1a504210e461bf83af07260e4463d8c7319120c8430583b1192119c637686708c17012c0bd80810c4e18ac302860b0d0a19d41e0848506b139a637786289c97023c7324617983239a472586169cd33064084811b02422f3c5c98e5f8062014230bc20d189e0c1430b8291187a08e40248c191ca2017c72f8e6786060c1c732c18f1cc70204730ce4d0c89397e30b8c190bde02140448bb7172600bc72780751cbb395c0b34617860a0a0460c8e5117d2011c0898303060e185c07786350c0a1914725818f010a02245db8e5b9726396601780549c9705540a78e4b1809395e09380509cab02446444617812a026c30b4e538e061b0637a86c09ca305bc0b88c0517d2393e05481529c9b1bb43134e4b82aa055c0ac8bcf176e392601b80749c8f31ec1d78c829c8b068c0e74e4383460742720c7070da7159c309c6130da538fe24184ae9c7738ec02a4e3d863a0c0a71dc5ed0b3600cc01a84d09c7316c42ff8de79bce175271bc0130032071271ac03500a9185e0a98c048c231bfc38286170c221b3435d856703be138a719c1d103461342718c5cf01f609a414d444988f610020d7c4490bb106b60d681af0b4d185630a86ea9c5f03ec14e4e2d8b62386a32dc6f50cb538ae0678e2984c609ea713c269003538962e485d89c4338842504e0f9c1e006a711c5c708a21762710c68f0dea1aba70fc0d102cd38761ed844b08fa03442014e1b8bc2180270cc0d704f51b6e36d85908d231b9c348450b8a161b962e285d68cc71a9c35b86628d3f1c0434f46998e021a62358c49f0dca1b9c3584e17899617c42004e15801e005c1a9420b834a082a709c6771c231b2431d4e0f834e06a42d34e0d87622e3a705c3b90af1382605383e49c0f11dc1d04e058b2a16842154e038b8a176a700c01706660cd407482770b4d37fe05080e29bfb11dc1d24dfb8a7e17ca6fcc5ef096537de5c4846b171d37d60e181bd003537ce2f2836f0a5611bc2f5869f1be31c043784def843a37b62f586570daa1be26f5c4770be537a62f2836f08e5379e3708de58e021bfa6f1c3dd07be006a2eac5a90ba9) (q (ReplayFast.packedGroup 6 0x31e4192808d1ee2017402281791e3a312c11d80810c4e18a431586ed0dde1b7c34286510cea0d6c26a85570ab231c61e1837f06de0e041c2820718e22ec41098e9e9f0730fc0f08c2c9eff1a141e14f77986e078462b4f7583c2314a7b7cf6f18a93cee1d68f3a9edf078461a4f3b9ee23dbc23585ef0b2616741db83b318ea3dd42178f5b1e76106424384af13b53dbe1d683b31ede08ec7bf846b02f63dc402e80451eb631f404d808d0102189c314862b0dda1bbc36f86850c7e194433a814518fa02341db8c751dee3ddc1014f7f875a3dfa5d6cbad045621fe10c887e9eff3dc47b7823b07663dfa7c0c08d008a0f1c242835c9eff01742358c7d011a05ec02280810c561b7c33a86290dde194431f86270dda1a1430c83b718ea3bdc1018f77028a0254004800306b2013c7bdc40b0212040277bc0450332002c0ce835b1dee30d27bbc1550bde17b41098f7700ea01ec01d839a9eef31f42f785ed07422eb403289d1090e0f02724c15502ae05645e48e4917593dc609f81431eee3dc45f28f7b18d20c141818281060e3ca460b4f7187663dc42358f77028604fc7ad8c63060a0c0c14083071e5230427bbcf771ef631a41828f7d8522079461d4f7b859e3de66258f1d8c0a084478e8c3a9eef3dc423583b31eeb318c18282911ee7079461a4f71859e3dbe23583b31edb31147b5c605042230d40d28f6983ba30927b3cc9108322fa27b2c59d0b260d542178c4117b2312c62784190bf62c1a7b1c3a719093d861d38c889e4731a4632846b1e453d7e6258c4708d60e9c6224f5d82aa05645d18ea503da307279fc2cf0bbe146c235846d1e62280c103820906ea2dac2fb82eb1e7d3d6e5f2846b17c13d5677d8f549eb3318463483af08d6318a7abcec308d6312a7aacc41047a31b27a9cbb11d4a07b46144a579cda3d4c4f6814b0136295a7a9ceeb059e2f6462585fb083212427a8cc0902ae2f027a7c10d009d3d361bf83c09e9704340784f49808a04440784f47882e1b627a2c4d51e8707541298281060e0be27a0c01103a13cfe0d0819f1e7b14cc36c4f3b8b3a120c2c98355085e27b44f0846b08322f8279cc68b1e6f3b4c6024f358a360de277dc23b1df53cce17586d89e6308ec16780090016052c1b882089e5f10642fd89e09e5b106475a4f2b8222026c741c6df1d053ca60888a2a9e4f04447394f258c4e0202791c3a718c521fe18782cf10fd3c8677f823518813c7e78f8241048630c278fcc3d047e31b2742ce8518fd3c760d281dd1851182e0ee860a9e372fbc0f08bf29e3308840ee8bec9e2f07745cf4f15882e105436c4f13988231142fd846b164d3c4628d89e69de33bc40404f0f822a39ca786c19d059e084c1014ef39de60bbc17989ec9e1725ac52082f513593c26616822118353c1e16782f89e0b102c24b8494983707b460d4f03989e0884615441388262fca780c045009d1c662f785930b3a017c0308c09188a3b0c1d783a7083210bc2578c4709361c6277fc23b0462314277ec49b0832276a77dc243189d3be61428c629def13540e84ef589360f1a779c99905e2257a778c62d1ddf1b243334e61810239840ca4eed8426094a60fc56f0aad182e60f860b187d3bae7758c04844306941104eeb859e313a33cc66b0cf13ba6111820c9dcf3a840404ee5807208940d281c49dc7053c7574edf987e0b3c62842218442083a325c045180e2e84044818f003e3b7c3254ee1807a068c0e24edb808a020c76d4edf809e1b2430f4edb80ce013c767cebb0c4939ce04d80ee9c9b0b3c1014bff87b212142384bbb80be080a589c5550b36164c2f68b129773054c051816c962713c41d485788d171a2c208804d146b393c764812e8cc31bd43304a2b808a02240b8818f01de1d5e52d86488233054c0518e4f02311a2e2088e4f1d921a2c08ccbbd177204645e9468b8b3e164c2088e4f06020a740a9801503a23b2413d875705721f2424ec5090bad104624e8bf31ce610443458e5f1775104624e8bf30d162eec1808beb14562c4c5ba812d024e0c745e88313082228d2589c49d03e62fca515c0fb0b3e164c428ce3d053512763458bbb093a1a260188054893b0c0414085930b3a2dd4022849d060e1a245f581ed03ca07e4044812117da2fbc60181a3052207445e88eaf09aa13a45fc8851180210bc20c80f3160218d437686451626121c0ca4851808a214420580f30c761b2433b835c90a302240228495092e0ec40ca8bfb0c920c9436f867506b51dce205849518011a2618c849d893a0c0c3b986888f97167c2c982988ee70af450a46898d162eec180859f0b262fd43b98129053512760fc8c0317fe011442887cb093a0494027449d8c3a1b7c34482590ab215dc5fe83c7093a2faa3e5c08d0f960962428c01f00462e64209cbed044e094a208cbff0822104c60083b517f11f2e2bb8bfc8d17393405a85ef0d160ac415c87cb02ce214418e8a55102e115c05e8a2a90a317bc05a8e4d0d160ae43e5816704e62fb4767845108b212546008ea5172a217c426848710a13b3e2f7816710ba2e54752c2271d491f2e05a85ef0b26167420185d915e602f40b3885c8d1702d42cf827b1225183e307868a8ee71f2c3b982f10f09393605a8e4d0b263b3c15b82b904e61f245f685d71d8a2dd40f28bef03463b5e28481d09d9f) (ReplayFast.packedGroup 6 0x146c167819d04110bee0368c3b18e2324402e8179008a090c04082fb03c231621b6c5170db10bee31486ef0c0e189c376862100da01740228ee9041a08445d882130332007c0c9c86100ce0db409ec13d001901b67b58c1b00da31c47b5885705f631b411e817b00ba011404086270c5618bc37686df0d5a1a1433a86cb032638f46288f591e460e461c8856113c2153a0c9cc7100ba05ec0368f6b10ae0bec636823d008a020431586df0c7219d431386ed0d0a19141d381931e8e319418289fd05020a447a6c1211ce62f8a7a3c3a7075e17bc7cc8a031f1a278602284690a863d82234c0451e99064e1d3805d02f608f402280810c4e1bb43228469027e0b44164819318ca0c0c4fe83071f15064e02280810c4e1bb432283af13c2011404086270dda1914342862b0dbe19d47a3819306523d861e383c3090a0dfc1ac831f06f90ca62a18aae8327011404086270dda1914342862b0dbe19d47a3862f0d5a1b2c2ef8f8106520d74183848503262d6a7a3c3a7090e3e64632830313fa0c1c0c942fb82f6017416782fb011a3e4c7b042fb84760bec7a38f938bf627227a6cf3b06ba0c7c2428f4d06f93d1e11d8045010218b436486670c561b7c33a86270dda1a141d78c7b18ba3d841c88f9285f70114040862f0d5a1b2c31686c90cce3e742fd82ff05f60a041838f9b1e8e15427cec3a7008a020431686c90cce18ac36f86750c4e1bb434283af18f632241c882ff05f60a041838f811f3713540ea4f81808a020431586df0cea189c37686851f023d1e2ac825890af3dac42b8c1b811202344fec3a7182527760f98c2e90af31c402e817b00da215c636823d008a020431586df0c9e19d431386ed0d0a19142c98f6b075e166c27d85ef074e306c7cc8f4713fa280c2a189dd1f1b303c2578f8c9e8f01740bd823d008a020431386ed0c8a11a409f82d105923d1c7ca4f99875e121c1c88c6106060c1c6078f978242065260dcc1b18ed3d1e31386ed0c8a3d1c4f0c9e10936303a7cacc3106060c1c6038f8b8242063a7a3c62f0d5a1b2c31586df0c9e19d411e80450bbe067426f832903962d8c78bc2810609306e11e8045186e31940ce84df060a0a040e549e198c20c0c1838193181d215e63885931ed60ebc2cd84fb00da05ec02e82cf0476215c2fd89fd074e27840468f4693c317ec02280810c4e18b437686c90d0a199c17f85fb0b260ebc2cd84fb13fa0e9c60d84df13c230da60dc28318652786501854313bb137c77a8c0690af215c0468f6090af30f411d80450102189c315862d0dda1b7c36486850cea199c1d78c7b1f163d841c8c0450916121c1ac83c1063e0dfc1be406d9ed60ebc638817b00ba164c2ce806d18da215c3028f5718820c14181839105020a441838bd9085e302404d84191e523ad409f89dd0a9627825a3cc3110b307846284857968e31c40368c6d1ed60e4410881a510ae090460d4857842200641be837f074e069410682130b260ebc2cd84fb02f6017402285ed0102189c37686210d0a218478b83931dd201cc2be8859090e215442b83c51e8f30dc26f8c7690ab15142a38e9b027e2152636c00118d92d1e0f28c2c90b317bc2f683a50afa01cc42c813f140627f42a18a048aa730f4291c1e118b901b67b58c71072201b43028f57074e11a423584db8c0a313c2fd89c90c0a311c02e817b008a3bec040862f0d5a1b2c31686c90cce18ac36f86750c4e1bb43428c4f0bf62d842ef85ed059a0b1c19484d509b613742c886dd0daa1b142a9857d187e15845a883c30a56148a2a9c1d503a20a0400c82fd06fa0c1c1bf82590ab20f0a194c553065215421c8c08b010602347af83a718ae3ba45d7406d98e20bb478f85931ed60ebc2cd84fb02f6017402285ed0102189c3768621072217ec5a3820d0422084c00c81a506fa0e9c1bf806d027e280c4fe8543140a15f47748f1710c3007c035406d86fe084c02280810c4e1bb431085930b3613ec2f6806d1e2e3ba4039857d10b3218442f854310b13c5e78b8ba0968f17ec638805d02f60bb478f8045010218bc35686cb0c561b7c33a85931ed60ebc2cd84fb08d2177c7ab8b61185a137c5a389fd0aa20b3416383298a52011479d835d06523d1a1c8c05d189e08341088213003206941be8c2b06fe0e44011806b176d3e4e18582fa9f170a0c17f4f6b98e211ac6418f6b188a08f40bd805d008a3e2c0408f91811230427c5cc7108d63dac6228f9102f6011431586df0c72135c7c58c6289af18bc35686cb0c5a1b243338c83047a05ec16785fb05f60c1c26b830b18a9135e1d48c75190609642ac85770aa2135c6404f6b88d63daa7c8c46b18fa02346388c8302f601740228f6b188a08f4040862b0dbe18e47b98f9118c60c1414082911eb63c9c6084f9199060b3c2fd8f8f98fa17bc2578c111f1b126c4fa4f8b860a0a040f28c3505223c3c7ad4f87850630d2638c3b3075a31c27c2c16f182d3df662c81e118753dc6022832506b53cee022835a98e33cec63f8c85076e31e47c28c69060a3c746258c711efa39ba638c3051e7631fc192808d1ee201740228f8706b613542ab855918e208c462c856f1f1307e46474c718102189c31486ed0dde1a143288c709f0f0a04046805d008a19d433b86df0d9218ac31d8081047230ec1488c171e4e3d6a7c2cf3b076e))) (q (q (ReplayFast.packedGroup 6 0x27345ef49d180da0ed4034885783ca30ca034c21700da0eac0348c65060a0a041dc8c6d00ba0114609816f0242215c3028291188e2f8c4e6c23d1ce9215e034806d075618d60f28c368c4b188c501854713fd050e31586df0cea189c3768685008a0c947b8835909be102c61784950ac23e2a034c21700da0ee46368069047a0ec402e813b008a18940a18c63060a0a441408eaf17c2045473a41438286085c03683b918da215c03441438c4a01b41d88217027e050c31a8c63060a0c0c1408291060e30447948be08c6b017410b806d077231b4034823d008a0504040862b0dbe19d431386ed0d0a0c947b883590816125424b83c70a8e0ca2312c06d00d20ec43128f7300da0ee410b885718d9189610b806d077231b4034823d076201740228141027e0204313862b0dda1b7c32286750c9e3e540ce84df1ee2072c78b8c6280d3085c03486250c0a38f4620462580da0ee41d585ed00d215f410b8c6d07620ed42cd859309f63e0c0c981410c46137c5028c2e8c473a6c4fc4193832604f611b8241185d01a603683b1042e01140348605188a3104192830506060a041488307181239a45ec811501363ca4077815502b23d4431a863b174600dc37686c900ee1a1433b837f173d01a610b806d077231b41d883b507560174022859b0b2613ec03486250c4604f47748c2d04823c8c7348e98827b04f40b78b9a8c4717bc2f68063070a0e843114625988a3ab4631820d1d360c0c12889f88c47273c4e88549139901a610b806d077231b402e8045028204fc3118069027a3ba46208c2d048230240908e66827b085c03683b918da0ec45d1813d1741188e10b806d077231b41d88c45186a04f6120813c80d3007c192838500d2189431186df0dde19d43438b9e9c930a2428d896496cf0eac1da8c76842f01b41d882168cdf31f4644851b0cdd2d5e6048ee91735270e5d78ee9188d085e10b808d0106022c03683ab1e0a31f462b8baf1dd2311c16788578a36270a0d0c63f0ca219ec0d0466f86aa166c2c98857186d085e03683b1042d186e30d83438dde19bc1a14523861e26ca10bc523047605e4036805d008a020431486ef0c7e194433d821716ae06845aec3b518e92d5e10b806d09bb0ed41dc8c7a842f148c11d805d02f2011404086290dde18fc328867b1eea06845b384dd0a8218ac36f86750c4e1bb434282cf00da120c1d58c7d1dee0824101821316ae315450282170ac20d6c1e183271be52d5e02e8179008a020431686c90cce18ac36f86750c521bbc31f8b571e8a3cea5abc05d001205147248c1083430b3c11d817900ba177c2368f310a360dd4104820714060dfc2998007033606840cf82130bee05140aa82eb00ca1b645ab8b5d16bf00e403e44dd9eea148c11d805d02f2011404086290dde19ec328863f1ee615042c983550b3613ec167823b02f201742ef846d1e62146c1ba820913ee081c2998007033a06840cf84dd028a2d7c7994f7580da3dd47c08f789f17125c1e34f818a4608ec02e8179008a020431586df0cea18a437786510c7e189c3768685059e01b47988f051ee22e7c26a837f06de0e147a0820704260ee403c8bb69eeb01b47ba8f798772320a7bac523047601740bc8045010218ac36f86750c521bbc328863f0c4e1bb434282cf00da3cc47828b9f06de08240ce83b918793c161d583b919112e7e02283591e0a0f02291c06d0762148c121817900da017402280810c4e18ac31686ed0dbe1b2434286750cce2e7c3028c451ec20bf63028045064a0eac17e8c47187e15847b5c3c71e0a0d6217ec3250c0a090c02283ab188e3dc41ac84d50816125424b81d5078e0a042ac854704b20c1c17e4b9f8a46090c0bc806d1ec604f45cf806d1ed60ed46194f6b876a3dd25cfc24302f2064e7b7805d032630bc10881a503d5064e02280810c561b7c33a8f22827b0174022808100da0884774820d0422084c0cc813d076a31d431486ef0c0e189c376862100ba01146118bab0046064a09ec05d008a020431486ef0c0e189c3768621173e008c0ee8c3517420c9409e4b9f8c521bbc30386270dda188402e8045184a2e7c192801f027b04f40334f63848601740bc8045010218ac36f8675188a30b47918f61876a310a791c4df1ee1148e03683b9189e181461e85231e07313c3028c3d03ba3c0a738c235047e30ba638c32506b10bee1448eb480db31c403682fb1ce23c8c17f8c691f0a3d1e648823d00ba0114040862b0dbe18e40f28c3b060a0a041488f3f982e3c9c5f242ff9e4601740bc82cf05fd3c8e0468f62940b17b41de85610afa28142a489fe85ff0ebc6488c79047a011404086270dda186431586df0cea193c791862d0d92199c31486ef0ca21a141d38c851e7e3cec26a81d103aa066414082090a920bfa79fc23d063e002c1be820906fe27242a283c29e47324411e8c79008a30ec0ce84df03960d6c1ae8281051200142058be5009e04240824e7180da3de217dc06d05f6022460b485789f6153e26f89f685f731c40368c9118fe017409d804505f631a478e8c4b047a079461d830505020a4460b81211ce239d47ad42fb98e201b4648805d008a05e412180810c521bbc31f86510cf60bec3028c4b0a360b3c79f8209000e051217dcc7100da324402e8179008a090c04086290dde194461d82fb1896) (ReplayFast.packedGroup 6 0x136a325c00b0c0a01a402e80450bbe0ee41d983b710ae192c6308b65188631e463a89ff859e08ec4f389ed0102145428e85f90c521bbc31f86510292052c003809f013a3ccc101485782f205ec634464b80ba01144ff80810016192c11d88570aae15bc73148578476139c731464b8016181432588568c3b0ef42f7849b095e1872325c60509ce192a4ffc3b30772002c302862700da1bb426a86850aae15642b783c71f120ecc03684d50aae15bc4ff8c391cc707e46354c3980d23a6c167848913d927fe1d9806d09aa215e2ab856f0c9707e46264635981a08ec604461d93c62c8458d820105ee3102036c62b0dbe19d431486ef0c7e3dc479d806d18c5002e31a800b02de27fc5df400b8c6a002c0f28c37075230ca005c6350016187400081e5186e0e9c61a832510ae08f478446358c6a192c0b78bbf076a303a325c635077a002c30e800106060c1c034805d008a17bc0f28c33180e0ed409084af1876126c5908b1b032a152c73146358c6a05bc0f28c068c6b164c30e859b06aa13ec005800106060c1c03481e5180e048431a83b1186a0c9442b823d185a3ba45d081590c95215e0058c0702421874000806900ba01140408e670c5205643778ba10cf63ba479a8c2c8c6b301c1de85ef095e30ec24d8b211636152458c461d875a18d41dc8bbf076e187442b4bbf82f63e1230ec3ad001617bc1dc84af0b26167c1818305053a0c1c034804503ca30ec603849b02421efc0ca80fb0c922bf436f840f0c3a30e4027812900422efa611cc091757126c7cb400b80162eac6328c2318df0eac6344c2382f6002c5d58c651862017402283a707520eb46318c611e3e31b419284df1d292eae0058bab00d2166c2c983ab076a0ee41d88f0516ce30dc63e84fb09be2c8c4f28b270a360bc42a28f63147a2c94128820c9757002c0348bab1e3e31bc61183a9190a30dc64485fb13da0b3c623822103ba309a637c0690b36164c1aa84fb18de30ec61e85fb152d31be0bc805d008a020431586df0c9e01a463784df13ca2c9c16782f50bf6312c74781ca98df05e402e8045010218a437786510c7e01a42ef8c9116da322478183a709ae0b3c0ce89e713da05240a582030a2a14742fc809f013a3cca5d5c179001601a402e804507660eb41db8c7d190a30dc63b8325047e0204314862b0dde1b7c31f86750c423a2c1af8be3173f102c77b462189aa13642ab856f190d002e3108c31001601a402e83b507720ec46308c6d18c6137c1928f711eea19cc52bc6ef0cf518860bc800b00d2017402283b507720ec478f80810c4e18a431586ed0dde1b7c342867b0cea18846198c35187a0c947918b9e8c4301740bc8045010218a4377867b0ca218fc2c983b90b360ed427d83b100d2188463a8c6f1e8a0dca310c05d02f20114040862b0dbe19d431486ef0c7e189c376861900d21884167814b13ca025400480030136137c1ac804f1ef62fa2310c05d02f20114040862b0dbe19d47818f6309be08847b88f688017295c034805d008a177c5d58c6916c631840bd83af076e318c78f8c6d0102189c31486ed0dde188431f86510cf63dd4002800900160cac196814b028e0b7c7bc8c4105a2146c596820506ee17d479e4f799dd208345d48213070a01aa7bacf3506e631041c28ee917512eae52b804500d22eac02e81791e3e020431686c90d5207947ba4c738c521bbc328863f02f201747238f031e6231ca7bac179187630f42fd848f0936301a639c6290dde19ec31f817900d201747238f0306e60b3c1bf8381070a05246398bb702aa3d4601d80769e1b17ec2484c2380d231e46198c7b0bf627b41678c22975705e402e83b3076e31d4619823f0102189c31486ed0dde188431f86510cf631bc1b980051e62310c774820d1756084c0354c6f847e01741bf8381070a31bc5d58ee90076310c78680789e8b05e402e8f311847310c0ee822118453c8e79a8385185a3ba45d04f17859e26fa5eac5fb164d295e1aa806900ba01142cd859314ae31a4618817b17aa31b478f84fb09be02045938b230c4e18ac2a286ed0dbe1a1433a83c709120d725eac06900ba01141d98c63064a2f547b884d509b2155c2b78c6a97ab19cc33a86ef0dbe19ec315837301020e1411c8ac197523ba46204a5786aa0ef402e804502f22b0478f83bb010218a4377863f1e2e102c52b80691ded295e02e8179008a020431686c90d5218a4377863f00d204ec52b8f1d044210645ea81dd17ad3c5e31586df0cea18a4377863f0c4e1bb4342861902f201a402e804506b20d7418f800500120df4027814b028e0dfc16783c11e06061426f8c069d370114314862b0dde1b7c31f867500da0d62560c3b302f20ef4034805d008a17bc2f684af1d36020411d823f1eda30ec6168c071dd2126c1d08ba1070a2b0274dc3b300d201142cf85930c5218ac37786df0c7e19d403683591e76102c26a85570ade3a6c5f3cbe709b230ec20c8bd697cf323c20c8be69def167c2c98e9b9d360a640834e9b82f2017400a8095014208440a58147059e3d42036c17900d20174004832502960b3c7b6406980da01a4044808d13ff0eac60949f9810239e407849d1827605bc7578c0d139b0a44182421783c230ca034c21700da0ed40348c61060a0a041dc8c6d00ba0114607816f0242274430282911886)) (q (ReplayFast.packedGroup 6 0x312c61f823505fd04f61aa83bd001601a42cd85930bda07ac2be84fb027a05e40bd8c6d028615846178c59065a137c1d88b230a363dba0a1cb2f16521524592413d801607ac09e805d008a02040c9862b0dbe193c0a183050c2e0a0476089dc8287002c0f5813d032607ec02e804501020d542c9859b09f60ef42f6857d00d208cc19581e1187630c461e83b1059e050c756862286570d542c9859b09f630bc76f8c5d09be2792119c00b00d208cc0f08c310a2e30f2119cc510a2e317209ecf1f027a185a0c9c00b03d63e0c108801900ba011404086270dda1a1419682330326078461e423386fa0dfc1e185610aa507ae00583b903d605ec7be41eb8772002c7be800b03d607ec1198e81047230ba119c1eb06560c0c18383b3001608cc7b9805d008a020431586df0cea18a4377867b0c4e1bb43428069064a3dc41bc835909aa102c2ab824f0ab207fc1e38497070508ce0f28c2e83d70cac005805d1f0608440d2854b0bea08cc0f545f580160cb22a5c303060e3e0c106821307660114040862b0dbe19d4196824f09aa07847b88c34865b182c617432b877201a41958c691e3a0cb2195c3b300162d1c005806900ba011473882ff8102189c0368e9b0dda135434285570ab20f1c17ec489152d002e0058c210656002c30282fd05fe0c14140829100ba011420a84d7047a020431586df0c72152c1d48a2a8a9701147a68c1285ff0bf4195800b0c0a01a45b382ff082a135c2a5851706ed152e63283a918c1145e16785fb13d9135e17f8c89075231ea20acc470752310a17fc3ad076e31da17ec2fd00160c14148828106561814034805d008a0bfc0008517082a192c1d583b1188e31f411e84d6882b0d542c9859d090610bc20a451785fa002c182829106561814034805d008a2f8c5ec83a7047a2f8426bc08116ca295c314441580ba026c20c8b01160e152c75a42ff86aa01742f785930b3a0ee41d68417095e10bc6238be30706026c20c8b0104023ad217ec32b0016181402e8045082a105c7aa808105fa31bc63242fd8c521bbc33d832b082e002c302806900ba0bf417f83ab07623c145b28c7c882f0ee41d68c84882b0cac005860500d2017402285f51eaa020431486ef0cf610546208c6518da0e9c5b28c62882b017402280810c521bbc328863f065601a42ef8415059e279c4f6814b029217ec2fc8007013e02745b68c89074e080c26b82eb0a5a147436c44158c5a1b24354832b0016181403485df1e06311c5b085fb1e1a0e9c4f68b2d082e105462282cd058e144628b85110db117d602e85df07660eb463e8c6516d227fc623437798f2312c64883af059e3c4463f42ff80d201746488c4b05fe2d9463f432d9e2e312a195c00b0c0a0174022832b05da0c0c18289d1060e0a04148832d06ee00042fa8e63047a020431586df0c721d5c1da8a2b97be3c9c6074757808a3cfa2fac05d008a1d5c11e80810c4e18ac37686df0c8a18e478785f48eaf01146118c0917b23cac3244377808a0ee41db8c7917be303c08a849b1ce61d5c0ca432d8656002c182829105020c0c18382ed13a21814034805d008a0ddc000832d0c960ec4515823d0102189c314862b0dda1bbc36f86450cf619d431c8afd0816125424b8b6518222f84088819496cb0c9479a4afd86b2002419280f517c128ae005830505220a0418183070c0a30245ec811101363d74515464b9e8e312a196c35500d2017402285930b3a120c196842f047a0204313862b0dda1b7c322867516ca10642facbab17a50dde195800b060a0a441408303060e0ee41bb8c1717ca044404d8a2b02aa05647a943778b3a0cac00583050522164c1aa83b9085e0ef42f784af05da2744302806900ba0114196837701020e0c10084db965a2c6c2448b00870727b44f1848913b10dde1d9832b00160c1414882ed13a2011431586df0c720ddc6088be10222026c20c80f086ef18ac36f86750c521bbc33d832b00160c14148830300d2017402283251ee20d641b984d508320dfc1c285571e822e5c1288078865b16742c98355085e0ef42f784af18122f6424d841915f90cae26d832b02f2215c1da8c608657136c00586050c963d54034805d008a177c04086290dde19ec6398b631882318463683af076a318c634851b1eea279c596837706560cb416882c90bea0e0c36c4c73801618143258f5500ba0114040862d0d921aa426d83bd00d217b4639848f1cc60b3c4f389ed0a3615142a489e913ca15e42748c79076231d2731cf611895123e30285fb13da123c167849b1811136e00584db184305e44e844db801618143258f5500d20174022808109b618a4377867b184231a463683b118c60c947ba4c21801618143258f5500ba0114040862d0d92199c31586df0cea18a437786510c7e136c03482fd059e052c00480071e76080c26a82131e850bf63028c4b076218b436486670c561b7c33a86270dda1a143028f0305fa311226dc64b001601a402e8045010218ac36f867509b631b47318e8f09aa07440d181ed18413a3e02280810c561b7c33a86270dda186479d81ed063e00141908c21009e317c0d18041023a006c0508bc49cc7120c1aa85930b3a10bc5ee841916cb2c041ae8549160d136e02e804501020ef41aa8483077601a478b862d0d921aa41b583bd001601a47818f0d082a) (ReplayFast.packedGroup 6 0x1aa44f089c91e1a0b141658f1485ef002c60283550d16166c2c984fb17de137c2348ed30762300417b8bd488d3002c78c42f7801630145f784df06aa164c2cd84fb048602341de804504660eec60085fb0e3a07c604086270c561bb436f86850cea11a2006c3ad065a00340058edd17ea054c0518bc5021a058402283b307720edc6318c6918c20c94311400d801a0eb4196800b0b2616741d983b9076e08cc2a981f117fa105c63e8e4f02a601845f1842f012a106458389d905ee18ea2a9c00b077208cc1db83ad065a01141bc8bf900be08ec727815301022f7c04a80a30c562f1c36f810d0c7203bc2a98289186507c600583b904660edc1d9800d075a0cb42c9859d03e23db45fd8c7f00be08ec727815317c210bc04a8419160e276431dc2f51d6907c6325860500160ee411983ad065a01140f88e4f02a6005404a80a303ae13547b880690cee08ec3648c4b17b22f0431d841388323d2a0ebc59f0b260a6c0eb41f18c96181400583b904660eb4196824517e208ec0c9806906fe0e041c284d517ee2e642ab803b00f215bc1288c0303e2104a325c00b077208cc1d983ad065a192c61a8f6d17f631fc11f805f0ce1192e00583b90466192c7278153002a08443ab823b0f9708fc6164757864a01841d6832d008a01a404084d50c56155c36f856f0cea2f9c1ac464b80160ee411983ad065a2fbc11f806909aa13642ab83778ade300a006c3ad065a00340058edd17ea054c0518bc5021a0584345804507660ee41db8c6318d2192c630400d875a0034196c089011a304a006c00b077208cc1db83b306ee08ec02f83ad008a020431586df0c7200342a9832d17fa105c727815317c60254051860788323d2c5e54553801601145fc8e4f02a62f7c00a809501462f1c08680ef06e30a040e7432d801601141968bfb18fe393c0a98be1012a028c20c8f4b179100361bb805f0476002c1dc8233008a020431486ef0c0e0edc1d983ad001a19f461b855318f9003602f800b0d1601145fc8c3318ea054c0ce8371012a028c0068021178d19f600583b904660ecc1968bfb18fe30d4338ce4f02a62f8404a85f585123cb21bbc3ad0bea0ddc302800b17e2393c5ec815301462f0408680210d1601141d983b9076e3db462583790c970dc4311c419009e0d64310c6710c31182e0058bf51d1231021bbc5f500160ecc1dc83b706ee0de47b68233047e154a2fac083011a270a2a9c06100160114040862b0dbe19d41968bfd082e18847278e8b17c50de60058bf91d12310a1bbc00b17de3a24616432d80161a2c1b78192846705f40c08be51c9e30020c9c061008a01a404084d50c4e155c37685591efd01a602280611d323dc2005c1931c7a064c005808d0106022403f806900ba01144fe8305182630445cd82811dd230241d483ad181e00045b2867d0dbe18e40f28c0705223c3c5e9419383260de41968c6d00d2002c0458083011a0ddc1d3823318c5123e6188c6d0b36164c27d8c61078f137c591419383260de6005808b0112302c005808301122d5a1bbcc5718ca32244e182cf0a2e279c642851b076231f2196c3ad00160234041808b18ae31940c989c286570c3c4d642ff8f9604f618b8ef31e15002e0f9800a80db3adc61e400b801638f4036800b18ae04f41d48c52827b002c628817905fe01b4034832b0c0a04f2195cc5707560caa17fc00b00da0eb462b413d827a30fa17ec2cf0512257a036c00b1c7a01b2119c51b152101b611983bd001617b41e3857d00da01a419686051eaa0bfc0bc82fc85ff31b46308c410ac20ebc17f42fd80ba0114040862d0d921aa431486ef0ca218fc30283bd001617b41e3857d00da01a409d8379076a0ddc2478c4f1dd60bf21bccc7b1886158416789e8865b08cc1bc806900da0f1c1de800b0bda15f419683b503c230f461d854b8ac217ec597432d8b36164c63d84fb065908ce1de800b0bda0f1c2be80690466002c3028c2f03f6182a1e3c06d001607cc1db8c5286f307846184193859e064a196c56102850cae1aa85930b3613ec6288c2f18ba3164193c5fb09be2c9a0c9c069137d04f602e804500163bfc040862b0dbe19d431486ef0c7e189c376861903f601a476f814b012a0024001809b06b2013c7bd8bda80db0ef400580690bda04f4302806d1c7a15f4119819302f2215c6368c410762158417fcc630a362ca20c9c069001604f4302806d1c7a0ef42f6857d04663d5402e80450bbe0204314862b0dde1b7c31f86510cea064c17e82cf05a20b246368b630ac22cbc59485190a26152479d835d0b760c9c36c42fd80d201740a589e9000e092c10142339dbe31744f389ed0a8a27a20c9c3bd0bda15f46208c3f189e15845978b290bf615246258f7107623112036c13d077201b442b89cd1cdd01b61d983b9027a18141aa800b00d201142c9859d00da0c141408291085e064c119823103d62c0410089d88467002c02e8045010218ac36f86750c722bf40f981eb98b210645ed419386aa312c6228bd9064a394420c863d0cf20d62036c3b3077204f4005806900ba01140c98eff0102189c314806d0dda1bbc26a86850c7e155c7a08559078e0f0c1bf81eb18fe31a41c282cf176205240aa807683d718ac36f867500d2011461c8c63064a0bf41ac419387660ee409e8605001601a402e80451882)))) (q (q (ReplayFast.packedGroup 6 0xecc01081730486393c5f54021875e0dac00580450b2617b42ce80211c8e3a1c5fc8ec30116393c0a9805f002e0df41d383b106fe020463b857d1d0a10bc31385610a9617ec3768b150d0a12141e24021875e01142c9859d027a01b40a7815302c2005c04a80a306fa0e9c1d8837f085e00840f582170102017c5ec87191895085e02286270c561bb436f86850c72085c5f186071909085e2b083c283d701146278be90aa62f3a010c15500161a2c62c8bdb03d62f0c61f8c5d0bf63cbc010810d00be07fc76d88c500e62e9a036c00b008a01b209ec00b008a393c036cbf31cda022c04086270c5618bc37686df0d5a1a1433a86cb001630145f9808b0bda0e9c1d88bfd0afa30041c8854a80d3003401183af06d601a410b8e8680d3003401183b3075e167c2c9859d00d2393c150806d074e0ec45f18c371912321421782890bf610644c9402380161a2c01182f70c0a07c4727851900460bdc30281f102a6028c04a8015001a05847278efb008a04f45f08bc90abe31121b8c08106d301142a8413d80460bdc30281f102a6028c04a8017002a00340b08e4f00161a2c1bc8efb027a0114030808100161a2c30283c1008a013431586df0c720da428d83711d7d0da631586df0c7201145e78c7b021a03c40fb840b192613a41b4413d80460034005868b05ee18140f88e4f02c20de428c81f102a6028c7278efb008a0eec09e8623188904f677d804500c2020431386ed0c8a1864005868b1c9e0f040a980a3029e05541d5813d0a362ef460c830f031d0eee0f8815301460254727800b0d1601141dd8061010218ac36f86390782104c28d8f671e962f3a209c0451782104c62543c187822fa21ddc045188a2f845e48c7f00be043420c89f886f3315461f851b18b90bde00680691c9e090c00680231e3e01a40a980a3012a005472781610422144a127c4670db1090e0be817317a50586044808b181501a60058f1a804700340058045075a0ee41db832d0466008c7278153002a02540518211032601a46298c7517be2f1c030810d010218ac36f863903c203bc1b88c3280d300340118153002a08440c980a31c9e002c1dc8233075a01a40eb84d509ce05820c9ceff1e4230fa0b0c63b190e07dc62b413d865a01145e0867117b101a600683ad1eee0034738800b077208cc1d6832d0046054c00a82111c9e0254051864b00be167c2c982a10cfa04f2011c00b077208cc1d6832d076e01145f98bfb17fa2fe411a8061032601a41bf8381070a13545fb8b99007601e4109830b049d0036005868b008a00340118bf51dba31b40a9816101462f14086824300be08f428d8c63074e0ec41968c6902fe251a121c0230c1507c60058f388047008c121800d0c0a0bdc7278153002a167c2c981f085f72f647948c0885ef002c3458bfd180a0e9c76942438016008c17b8233001a1a2c78f824309ae0bec7278153002a02540518211082a146c1bc83af074e31da1bcc513065a0ea463a42fb97fa0ea45fc42f780161a2c1d58f0507622ff463e81530a3600541088c468487164c006859b06aa13ec011800b0b3a090c1d38c8917fa30dc64284df1c9e17ec5f1842f08322c3a121c00b0466003478f868b0b3e164c1218e4f02a60a8400a809501460844289808905ee306428d8c1085ef164c2cd835509f6312c23482f68487002c3458c0517de3c647694023801a002c022808d04860de411982fb0c0a3bec0118e4f02a6005404a80a303ae0eec1b583af1d862f7c5e3855f80be04340408551839e18ac1408e82877713543028efb001608cc04683bd0d1601141dd84e90cb2017c04086270c5e1bb435686190d961c7428d8e85190217ec2af85508e3b02340228be9179e19c60108f4e8cb317b41de8579189e312c62685fb0abe2aca17dc00b04860de4119800d1e3e0bea1bcc00b0d1613741da83b106f2146c63a42fb811a01140118e4f02a6005404a80a30422144c1b583af1d8630cc5ef82fb178d144e005868b008a192c02f80810c561b7c31c86590a3630d45f08513179119660228be9179e144c61e464b808a01347b68c2d17b2018414480811cf23afa011c08d00161a2c0228bf9180a0ebc7698bfb04423ba4106806117da2e64109808100460e14750806a8c77023402280691eda188e5f08bc90aa7017c010810d128d090e2cf8593001a090c727806d02a600540f8c29b039d01b60a980150422028c04a8e4f00161a2c0f883b100da14660be8be917c20f0628d8bd880db3bec046800b0d1601141e0846900be020431586df0c7201b402284df17d22f3c289c2891d790f06046804500d230d47b68be105f62f220f8ce4f0b3e164c15083550b3613ec0a9801504223bec0518095002e02341de800b0d1601142ce8233077610bc1be837f0a2607c47b2805f0102189c376868507860f0424d85190a86306228ccb2709122bfa289c00b04663bec0228c4b18762f945e682fb80be0a24086865883e33bec046800b0d1601140f8846900be0204313862b0dda1b7c3428675078227842428be905f630f2234cc4f09be30b20f8c3550b26166c27d8efb011a011417b805f03e10bde6278c2d17b217ec144899e84870234005868b008a177c5ac8c0504860bdc3028e6d17e23b4c28c8513076208cc60080810bf6189c315862d0dda1b7c36486850cea) (q (ReplayFast.packedGroup 6 0x8341098ee904423a440b081eb8422061e008805482c3002c0358b88828300542cf85930b3a0a6407f8107025610a2035c00b16fa2e2c5bc8b6f047e00a41c28087009b3b9c035400d8b36164c0068021013e05e442b8c631862310463683b50a3613ec630848f09be05044fb402180422fd41dc823280430ee442b400d8b3e164c00682a10042027c0b0804d030e318c6188c6d17ba146c14381ea83e3002c5c183551eb20154018802f02d62e5442641eb80162e0c4b28997027e1ffc0b58054830f167c2c982a1059e061c61a8be119060a244b385fb076a31fa0c3c59f0b260a841aa8187050607f20c3c2cf12be2594235851b09ba3242026c1610042167c2c9800d0542166c27d804d18c630c46308c6d17ba137c28d8eb2809b164c010859b09f6058404f859f001a0a84167804d186a2f846418ead0512258a026c1610042027c2cf8593001a0a8402683ab059e061c0f881eb12bd07c62c9859b09f607c40fec28517ad07c61448bdf17d20f042a741eb8bde17b44b2836f12b239641d0418780162df45b98e491725013671d804c82c3008404f859f0b2600341508c41188a30b45ec8c4f051205841aa83b5030d062e60480851cb22e8a0c3cc4b1eae17ec4cc4161989e2d842cd85930bbe310c27d846912c626544cf899b027b0b34163846d0bee1442010c59f0b260034150802117ea2fec5f883b717de2f4414484110a3a14545ac85930bbe16741dc8bf9085e300420c899312ba263c2fc82c50596093a010c00d00420edc2cf85930542008c736859d077210bc09e8c63186231846348bdd083211ac143898e827b0ee41d682cf0b3a164c2178e910bde12bc0b08f5b027a026c61a8c7518fe02742fa416192be0e0c61d828917c904f62358f5b1876305c20b809b051202444b080810c5218ac37786df0c7e18e40a2818501dd01362cf85930542002c5be8b7317063b3417e40218b3e164c1508c41188a30b45ec8289076e2f642c9859d0772310c2178c4b083211ac4c7400d809a0034010809e823331a460685ef095e3194086c49b1635011664885ef0089008671d8020808b12bc0228c88813f3cdc2084045859e145c4f1849b18310086005859b0b262df45c18b8917260b3c28d89e71d9a0ed427d854f170d00361d68023001a2ff40228bea801b0eb402680231cda0ee41db800d011602740108c170122105a04ecc7d01223042010c2cf00da3a442f784af0b261674235802113da278c1c186ef091210a4339812b0ede062c6388c0e811731940488c0c8043194431f846b0bbe0b3c4f680210406278c104814b029217e4296851d013e0274175818716b61b62036c00b16ee02445c5404d809a2fc47368c09188a313c61680490046166c2c9806d01020244623841507560ea42348c4b09f63c4a036cc4f185a012431586df0cea01b4731832508d20d6a036c62d0d921aa431486ef0c7e31042fd846b173e1242026c3ad188e008c604804581220032011c023047608e461840238f963102006c3b71d220ee41d68e6d0102003418c804500463b545fa4023876e3a4404086290dde194431f86270dda1a141dc83ad04b2094c2ac821300460b3c6328c0d1dea31a2022c3b71d22020431586df0c9e01145f78bf9033a072c26c837704b101161db8e91010218ac36f864f0c521bbc328863f076e3a441dc825904a615bc1098023059e30c46308c6b033a13640e5402384060086003819d029630d42358c3a801b18b436486a90c521bbc31f8c41188a2fc46238c4b181211ac24d8b9f0919002e006802300420c0c182830705020a440058eaf07620112005c04d001a0084182829105020c0c183860500160114027c3b9000101360068021060a0a4475780228017008c005868b1cd2146c763404582a602540a781551c9e008c0228f2902fe305a022cbd302ea2f92011c00d0046306c010830505220a0418183070c0a01140a781530116055404a83b305f608f400040458046003460d8021074e0c1414882810c0a002c34580451cda2fc45e88115009a020411e8201021a3012026c0450c4e18ac37686df0c3218e473f804e80470034005868b004218141818305060e0a04148804d065a3e44011814f02a6055404a83ad05f6146c000404d801a0084182829106061814036831d027a054c04a814f02aa0034764830505020c0c183800b0d1601342f78119146a0bec0b6823d040207f4000876f0e6e0eb41dc807304a212bc3b587751d961dc209ec00b0d1607c45f88201075a04365fe8beb17a217bc2c9859d07720edc600842f095e3bf45fc406d804201b4045c153012a00540a78155001a0c14148828106060c1c302804502320bec02f8e6701020da45e9406d801a008418282910c0a002c0f88e6d17a20454006830505020c0c183800b008a0eb45f58bfd0102189c31586ed0dbe191431c819501e6125c24d877280d3393c14e8304804702240058bea80430034005859f0b260c1414e8e4f03ca2fba006c00b008a00340108bf518a23b74727815302c2005400b80950146008c63183af06fa31841d983a707620dfc30582111eaa31b4634805f02fe085c04040238016008476e8bf502a6028c5e2810d012a0054006816100c2008c6188605032601a40b88c0c80d301141b84023801a2164010c00d0016008c03486050326) (ReplayFast.packedGroup 6 0x311c0a58c43029215e40c384e903a1052e02583250102189c31586ed0dbe1a1433a81490ab23daa0a4c31904b105160bc86051eaa002c5c98b7f0a360b3c4f3871503421bbc3148081075601b209ec3b9000d024e0498c13010e2e6a049c091010a2eba022cf070502061c0e7402180162dfc0368b870476012c1928e94800f00343028e6d0016215c0038b8318c631046068c6908d600846368f550a361c6c0f88c6116ca19ec37786290102021472c8ba8804331a40058b83181a18141d683b718ca022c630861d0936012c19280810c5218b437786c90cf61aa41b9848d070210642078c5f17ba319c01a812b00a1001e0068605000e304463f8c45059e008464185fb06320c344dc402180162e2463f8c110bde164c2ce83ad076e12bc63e8f8f0936278c24589db085210bc0958051006200bc0b58b95100d001e0068605000e0c640108c1718960b3c1868044804311ac01082cf0a2e01141868c188043313c60485fb061a2902003c857001a18147368593075a0edc01080930632094c12c82130ab215bc2eb813d000e02446048c17059e11ac4f582bf135904f66098c85188e11ac167830d1359001e040862b0dbe19d431486ef0ca218fc31386ed0d0a164c2eb8007182e312c6478c79059e3cc418689b70a060d6a003c46b000e3bd46044007859e3934003814a812708ec31a8c4b188e11ac30e40218bde12bc0258c4318f231dc60782cf09361c4a006c00d00422682035c03500a500860108c31001a077c6284045935a26cc235851b19210086006831b004239c40bc805d008a30d462a8c8318220124187808f00d6024c63f82090289024e0058b891822320c0bc805d0bf6020452089b90c4e04fc376881b0c8a05ac746818e80d73154608830f00162e24641831b0bda311414282cf005e26cc4dc81490a8a0eac2be89b4808b003418d8021008a07ec035814501260c2c1da8c1916b6301c2cd85930bbe13ec60784df147a26c4528813d1495024e738830f03fa30f42cd85930bda0eac1da857d186e13ec04941fd861e05e402e81fd041301241d5820d0426089430681d9184d07f6106822503b230aa035c00d063600840358e5900162e4c5bb8ecd171e0c3c2fd8a4080d70c6c2f7816903fa01ac60b41fd8bbe0c3c0fe806b16d62ec4101c159102a200440d813d102d07f66488bb708d6056440a41fb80162e0472c81458bda39ac1064045801a0c6c01081fb028a396402240938ac22932022c00d00420c6c0fd85ef0bda08ac0b481fd058e01141d5800d00420c6c0fd85ef02d207f416785ed04560a0c022819d00920b3c738817900ba0ed410186ef0c52024c3378c7684070b3c02e86510342080c10c8bb683fb17b411585df189e2d846048ba3061e056440a87d51002206c40b846d0a5a0b7416685f706d905160058b9316fe2ddc28d82cf0a4501160068021063607f41048243046639c40a28045187507ee7388379185e30fc76f8c5d0e2a280c4f389b30bf60bcc0d08c590dde19341da8ec118a500860108211034a00340fd8c3518aa076461241fb801a008410881a507720c6c2f782f7075a12bc17d8c37180e07ec61d42fb80d6076461442f78bde302c62c846b075a12bc62b849b1476278c1788b20858f301c43f8ba0842f396412142098412085a0fec00d063630b410481fc804300342cf85930042315462282cf05320c5c7c3830b12a905264d689b900162e242f78c7f0916121c4d589af029212b2142cc4518aa17b45d64021875a0082127c30f134d0826024800d1ce205e402e824f050a0bfc2358c17061e023c040862d0d92199c104428580d63162127c3bd1ebe0bfa121c5ef0bda08ac0b48243059e093c141846b182e21fc5d84283935a221418782191735093e6058ba718b205642358804848730fc5d18c0918960564187846b102908ce0058b7f17022ddc76682cf0655085e0358c3a8043008461682cf001a30bc18d8c07061e26b423583b9187508261418f0680d711ac17f4021801a0084738831b00d60ee40a24149889e014a0a2c04902f201740fe82cf033a082431486ef0c7e194410182131d3a39740aa8149028a026c7ad42098126315c609808f0101024e04080930122302a0fec5ef095e30fc6048c4b188e07ee187846b093628ea035c00d063617bc2f683a102d20ee42f6822b0bde12bc0fd82cf00d611ac40289cb13c626b4442806503122e6a0fdc5ef095e30fc5d18c091896311c1c2830f0936287a010c00b16fe0b3c1dc80208283319463185ef0bda2ea41d08169070a0564419404588d6145c022406b9762305c6428159070a200a010c5ef095e002c7668b8f17162ddc24d89e2801b002c00682110022008402a8b748043003410880110016008402a8b82804301740068211041a084c774822102f200841d4818700162e240058b7d009201aa010c00d04220884774820d0426008402e8179030e3a440058b8900d60eac2c9859b09f6002c5be8b93170e3b341938b8e804300341088ee9001617bc2cf85930bda16741d683a107720edc0108c0117f22fd45fd8b7517de2ff45cc8141070a0a845e8842f051210644c54021801a0edc1dc85ed0bde3ba41d683a1042207ec00585930b3a00845c18c6318ca2b046348c6102820e142358bdd085e058620c8abe8043017401083ad001a))) (q (q (ReplayFast.packedGroup 6 0x51e02e814680cf016c033432b80c20dd2193c04b06b10c5e025835e861f012c1ae40f5808e03d2078c04701e103ce02380f284eb16b413a43018b560fba17fc5ab07d90bf62d583ea85f717842fe42d38bce0b4a17bc5e508e50b5e2f2847085ab179c16b42d18bce0b52166c5ab07d10b262f085fe858f178430142a18dce1b6a144c6e70d750a16373869a84031bd410042838dea1a02127c6df0c65090e3768f24847f19b432e42358cda190a119c6b70d69089635b86a684431adc34a42198daa1b1210bc6d50d79085636a868284131c0435f42078dfa17aa101c6fb0bd5080637985ea83fb1be42f541fb8dba16420f5c2cf02f208ec17c41d78136011c30441cb88fa387a0d7c5e517fd06862f08600833b171c0d7400d86d600320ccc00b1d71064e0058b928317002c5c7418780162e320bec00b171505ce0058b8882d7002c5c3414b80162e120a4c00b1701050e0058b7e8283002c5be413d80162de209dc00b16ed04660058b72821b002c5b8410b80162dba077c00b16e9027e0058b82813b002c5c840978a7617ca045c6d50cad020629f822880a700bc02940698d5a19a2006c0070b3e164c034800c80430204208400d800e0034182401d89122302006c00d03d6003400385930b3e0a7418182ed0bde166c2f68e59003a00841da83b909f600041d583a1011502060408625027e217c42a885a8117120c20885ef02d2167c2ef808b04f62e54405884d10be1fcc419885505b6216c12887df0a663aa442e8e2502560162040cb2d0286151c591402188222efc2f7816900c2167c045827b172a1fcc426871108d630ec60b8c4b176208e415b80851ccd007600385930bde166c2f68169003a0ed41dc84fb0002027c28d8c2d18122e8c621815909be212c1d5836f074220c200ec5ef02d200342c9859f053a17b400e8beb1802027c5cc83ad07422ff4257849b070a20bc0458b94803b001c5df8061003a301c60b8c091736012411c846b0a36185c1d683b70126304c6078081070a0c9431883730cd619fa00ec007177e003400e80070b26167c14e800d0bde05a403085ed0042146c30b83ad076e024c748808b172a20140ff82010fb6399c11681091d89022e0188e56804330b40ed8e7d183900765df806108d60dbc61d8c4b1762012411c8159010a3a8c733801d1d1900360058b7d001a08840ed8b78801b002c5be804916ea001c5bb816f050201845bf823900420034000808b07560ed40368b87010239dc760408b800e00040058b7d0b36164c766808b07522e1c27d83c68117002c5c78b770bde2e2c257810c8043002c5ba8b7702de002c5be8b7f0472146c0068b92800f002c2cf85930bda001c09d8e4f00420c5c14d830101162e246318c5517c23be41858955013a181462281ff012e3964115409d8042022c62a81df1869025e43c887705e221f2045c0070042022c0a480068117002c5c18b81046a393c0058b811d622dcc5bb817d061e3b245b8810b0016393c5b9804700c2053c0aa8e648047025c08580ee8043001c005802102922e0a010c023000e393c09d859f0b260a6c18081cf030e008c302800700162e245bf80210a362e4a010c00b16ee05cc03086051c9e0edc1d6802109aa023c0eb4023800e02746318e8900162e0c0a0805102120184606813b1dba05c46188e4f027a167c2c982a10602008c620851b18da0eb404580810c561b7c31c8287023203ba04ec0071c9e167c2c982a1013a052602a8141806217bc49b413d808e01245eb4119812a054a04ec13b0602393c0058b7d17122ddc5b9823f02e60a240068b930a363a245bf408f802a054a006c0610092002c1d6806d010218ac36f864f001a072c0cc819d04222dfa006c00b09aa155c2b783b7172213645c34007800e2fec0068605013e0edc5fc832517ea2fc411d8e6d075a2ff45f5804b02e6024404086270c561bb436f86850cea0d6c26a85570ab20ee477a8c00808b139c60f4007801a1814736800b0bda001c0228b8318c63144620808f18da146c02a8031006600bc0b58229042a2e543ef408f875a30340b78c51011e18140c983b718c2012c040862d0d921aa46208b630bde177c63283b9095e31a4235849b0232278c24685150a3a0b241688f14808b001c18d800d0c0a002c0228b89182239641424045801a001c18d8045013a04f40a0414581ee02ca0a0c31b0c0a30fc6278c09061e39646048b610bde177c0b48203174504f616780550bde17b4018802f02d600d45ca83a3100a202c1b78802813b0034003831b008a18141dc8216808b18140058b7f17022ddc167824e800f001c1d5804518c600343028c41027a31b428d800b1706303472c8140808b001c1d58007028a052c0058b89001a04f43028c4502f23d54736809d01020524022414b80962d72022c6290c5a1bbc36486510cce39340228eec82931814622800b1712066c73e8c24828b04f4003800d0c0a39b40a2814b03160eac16786051eaa05242ac81fb0a36279c0d086ef0d8e153426a81f083f7395460c418b8c0a062a0a5c0070756052a0f8c18703a1052e00686051cda001c09e814502f23d540a582cf03e20ed4040804b0e2a146c63d41f1859e18a431686ef0d921944333804504a6084c1038e4d03360154019851b185501160bc83070089052e3028f550bda) (ReplayFast.packedGroup 6 0xa86150835a92c3150c577435b896a15241ad485590aa2aaa4afc34f12bb070426842a185421b0a4acc5a90b5624c2337c5470cdd201e16d82e9100d03ce02380f292ab178410086e30d91251e21f8aac926f10fc2198a88918b10cc3c848c193de15244fa48859a86354c24d8d568d4b0b9416c87e28cf710fc48b451388f21a92002c08d000905fe225867a813305fc28940278132009a112c54504490dd62a0837486e3007c1b8471588fe1c5235fc5290d7d008e02380229007002c70644df80ba01845fd83af17f2017c5f8860517de0ecc602859b0b26137a38bc4e51005137e26f84fb0e2d21fe1df849e90fb091418d4879848a0c72430c1a303a50fbe08283ef027119fe01e80e88c83190433f8d6890bf1bd465e810f1961216623a840290af16fc2da85bb1699045e37a8117023e32a2194c85506522aa242ac5470a8a2a8a426c5cd096e13c2425c5050a022a9a418c83111e20aec3bb4831856a0b043a4482f817a18ba093c0310142049c071404d810e013240bc5a7066a205625f801a900b16c46f382fa835706ac107476b84a6096423c876a900716542cd85a1035b06b40e84801807601d23f9c437087610f457347df88fe05b23e5c3d7059912a625485f28eeb07142684067810a019a3b9c3e50b4d19060ae81571a3902fe23e8590804f009c0ad80be849f093c320476f8996183e2d08406878b183c1e2467b8b9e19ea3b5c5390be5003600681728ec733dc1c38ca48eaf12dc266471d8b42165421644f98a1e12dc268437980ba0de227ac4f90b2a13d238dc1711acd17ee1ed847b0bf51c662d882fa8e2b14fc03983a48e2705dc33847118e2232b464a815919551c463888c9b02b63302388c15d02ae3262380c5350995186e012861b1e011bfe1ea82cc8dfb045c65b46fb822632a237cccb7021e32b237ac121023a045469a429f9c360a7c38446f38b92175a377c53d037e182630482788cef14f4269461f896e13da002c61f0cee0c9c0028f008ddb004c00c8de308091b9e2748e42828f02640ad81468dbf06b40e746dd86a200f426846a582d23b24288421984321a9236dc3db0dab173c2d346cb88f212ba112c529090e08942c6858706aa394c17d46c58aae0002112c4870a52089436246c98b62175210ac2eb0429183626684cb0082183210ac53300ca07f410a838c8d8f173c21446c5890e0cb235fc543096a0d5235ec03b00f91aee22b85d88caf08f432b46998d32107235bc5c1096a1b621ddc3bf0775196612b831c8c071964250444d889a180a35acde505911ab62a082c88d53168c13c46a788ea111c2c846a39a7e0564685469787ae0bf211fc23f0d2d1a6e36981fc841308241ac46959d4e0b22345ce7d04fd1a1624382d686d3007c7808ecf06d1185630a82fc8ad309142b446838c2607f2292c5250ded1a0630382cc8cff056c691467d8356074233dc0fb07b610ae21583b5085919d62f0852d0a920804381866e85a714b40ff82d2836306c40d985a68ce70ccc1ed83528ce3026c32b466f8b720b22336c0170ca2378c071466b8cd633bc0f28dac8cd707d40ef81f319c519a637f86e08ccf0e141c08d0e8cbf159c30986e889bb1374193465d807a039a32cc2330405195e02389f88cab010400d4651897a18d62e685a68b0b134429d853d00f903ce0b88e7b01e5089611287090d4a08642a283550b0a0bea2fec47f0bf90c4618886348c9f379417d464d88b21772325c4750c41191e1d584b28c8711e4311463f8ec618ba31dc3d508660bf2317c3d50c5d18e61ea84330912388417e4635886612240d08633894218c611987088c5f10cc0d082fd0d221c12316c479095918ae23a85f28a3b11d420040eb8b921472072c0eb001e0392314c54505910536051814c8c4f168426546258ec60682311c53d0be5188625983ab0959187629a85808c3307f4309856a8c2f00ec1c9860d86620d4a305c50d0bb918262d184d08c0f088410146038b8e1762300c3d50d1e0b322ffc1bf04f917f6039816c8bf70d2c20345f981f617de2e7842e8aa7098c2a945f58b9e0a6a2f5c4cd0b3617ca2efc5a1099a132c020833306a516461ed84028ac3098c13e455f869613422a9c5cf01f60a6a2a8c5cf01f6112c215454f8976006a2a6c3d70a971a8c292c69105f9148e25d848e8413082437845218a6a17ca28fc2510639147628685d68a33094418d45179322175228ac2510af90fa61a084ca83f7003c0e2418f89c6085c0fd4067831e0fa40334513808e10647458e1301e9144623c816c89bb188478044d9805e01da26bc0a90299124629f83a2815f02bc0a6448f8972006a07fc0ff020e108409c44738a5e159a238c47d0be50ce619c83370b4d11be19a835288db0f6c200446984c609e220bc47f012d10562ba85f2882711ec2f9441181c603ac052827887df028408343ed80820d4a1f4cdf10c8d0b4e1f482d287d70a5414685a687d3197c37843c7872e01e219ac3350666169a1e0cea705f50eee101829f8466127a14bc2970b320a7a1c8c6551dde0be2026c05b00990e0e2f08eaa86f302147514377807e38021bac24514090dce2f08ea886e3016c76d402382e2008a1b6c1711e910da602d886086bf178471c435d801637da1adc5e30a490d662f1852086ab178c28f432d8bca11ba102c05f0409)) (q (ReplayFast.packedGroup 6 0x28b25e9c0fb052d2e4e067827e970f169414c45f988ca17e422d4adf9432282c21f8a1095b30c2c1868d8a918b23c415b87768f7f2b642458ade8f6f2e4c3df848b0f6d1f064628b868f7b1f0424287bc97a30ac449ac935121d25ce4b9830b062636424b9cdc3061a36323b2c97305520af43b2497392e60aac3c44767979e0ab44ba82c10ecd2f3e52e82a913492f36158893097932f244784bcb84fe235a335c66b03f207d40f38cd6814b029405385a697930ae450c4bc785620adc3c54bc582a605925e1c84b154a140c55843719a020dc46984bc185720ac450c4b518562284246ec5b3161d235e46e88d691cb2d4453148d791ae239246ec2b911b910de53d879d086e2a225dfc3b11c0d2ef644e84430e752ede53b84430f31227e44f843d0e75279e4f38a769763122c6f949db88f217ca4a6c9db12992ebe2cc85d8975b36746cf851b1b451ab62d886e30e061ab42ea44f38b9a13ca5d5c5b50a2d2ea62f085e315e92e9e1eb83d51461197e2a2865f0d912dfe5bf86f085f716ec20e82fa90f321e42b34ba389061b2a5d0c4590bb120561eb83d915b9086610c8de8855f0abc3a4469d8b96169c25e88148b1f12fc00d441d8d3a107216bc58f05ad2e7e07682968d331a643704b9b8b9e38ba5ccc62f15112e5e1f086508d6b1ad436646338c66386a581c48709122c0a00ec48700392e4e24384890f692c962438b248ebf0ac43af4b91896a17042a18b8f8392138a5c6c2ab0e8d2e2e10c83549713059c0b4803701cd22f645e84ca970f29c421d878e970b2a0421b879497070f846fa477985861de236bc6d7093d1b6635787030db12e06125856696f30f842d3491b855a25e2348c69112352bde576850715ed24b6186838292372de417e42259236249c496836f04492dfe34f82d696fb03640e1827c96f302d413d4b778bae17742e3845c8db316ec24486d896eb122449446d784661b5a5b9c3bf14f12dc617382e1111d2dbe124856696db151c2b34b6b89061c625b4c6e9042e138a594c4b7099d27f629a89e8923f14d426948e1855a238245ec041038922be45785330a5622f2457cab90a5a22ba438c9fd123e21c258dc01100320d4a31ac4b70c692b262f18b1a91972ca4295852d11611a161eb86849167232c295852d1165232e564853311952d9e2818a7496030d1c26849039602240c1718874888311043ce4b65887e110c3ca48dd855a0afc46e444188822a7a4c8cb1f07ae2b9a33dc90f0cf62422159c831122e1e741598a1891af0a9446b4117822e217a49bc99116c91fce5b2893716b61ec43f98adc96cb29cc54f84351501267e2d885b70b66267a5b1c47d01a2115c20185970d75253e1df8906927f253c243893e96c310e4485494390d20b8c4784935926a250c242893a926b1224243893491cb23944814b5d8a0a245248fc533123d2d6e22284390f212d663ca843d15011d7e15b82a50ebd2b4e2f285e31655235e158897291a727741d147198a8a1c62467c4570bb922ee467852b0a5a22ea467c8d30a662b4a45bc8cf0a5a14a446b48b5916a14ac2968529116d2d5e0238e7496a30efc5494acf877e2aaa468cacf0a5a14a446a48b991a214ac29688b891a323442998ad0968f142470145db8a12176a596c0d102d92ca6464853315852c962448a308ad315a418d44ff8a8e13fc2b24b23839a2c8627b83b709e52c6e2f085e516592b3e5a7853111a1233e5a8853111a522d645a8acf0a66233a586c33106f9193e37885b90a8e122432748b58a5e14c445a4b0785ce2552580c2e105ce226225fc5cd097e169a57ec48b090e2c32577c5a10b2e073427d45178b52145a575c4550c952ba629a84b70a0e132a566c5b10b662b3256bc5cb0b4d1b0e361828909c5281629a8a04867b14d419e45158a721452358c6b10d912b061eb87e587aa2c123bac7750fa20b8c3f247d585c20ba417387d4943f02ec17e46d985f6287c24f42b592320ad455a426f84de1b6255fc2b1147d2a4605c875c867b0df41d383b30a2a0cf2542c48905f529462e482988a9f134c266834f0a9d29362e6829c948311442e385da8d0316ac3404a3d81761c9a51dc2ed07051ce615b873894570f3c2bc4a1f877a15042bc4a058a1a15e2501c50713d213d44268e44867b0064009833c93ff12d42a4835493fb14b4295886a8d5b13f435685788eeb0bac1728866867b0cf4198877493f30d4c26849f7807201da4fac5f70d8e03ec23249ed8b2a132a4f4c4b70a0e13324f3c4351509181e303830093cb172c27846038912180a472c2a911c9278e2e584fa93c316ec245838293bb0e9c1d246638cc6239c16c88f08cc70b8416d89a685ab198c16a49db856229524ecc2b114b12746161875c93970f3c25749c387c2006a4dac5bd05e60b22150c5e3096a16e415041b38b2617ca0d2c211036606942664225924e089449649b3889e10a215ac2b5143526c621f8aa0935b10fc54d49ab887e2a72112c2251265268628486e4925316e42a382fa844b24bc112892893372bc42a38ae88abb158c2ae8d54933315142a48aa4932f15142a48aea932b121c2448ad6932702f405d8732918b11044624991926e29ec21c8a708937126c1e2498f87c6169a471c2ad11c5262e2458b0892cf028414e496387c603f42fb43ef87de04da1adc2c30ea5) (ReplayFast.packedGroup 6 0x1dc405a8277018e268c1f48ab50542123c29a85df156a0c6417684c50daa2a7c5cc8a7a854311942838a9f11562a5415082d287d306f417681c307d22052247c48f09952056161879e87d3015c2328535102a177c31a81d107d20ea41d5801b0d8e12e42658341110e2d9c1808bf50d19221e680886f83ca36da1f4c5350d5a15e4347854106be006c5b384b907d20c0240ac4fd0a0e1b241af86e11bca38b440a88b30706230240ac5a9090e232c4df88a105ba25523b8ce29060919c676c80cf04ce2f12047c47f015214d40fd86710cba03340e2801909760d4c57484cb09fa0c64176808e8ce302a40fd8061178907ee00a81fa815301840548617977205a22fcc3310035162615c89d0815302a42bfc4691345126e21f89bc870716a44aa82dd11450a862d58c49138e07fc579416386fa12e419884d0815311fc29a8061015227a418c82ed02c613f415041639592256404789b10cf6058c15c849a82c70ae445582d305ce251c570408f811e0f1455a408f92b2058c4598383167627cc466808f12910e0e1af895511820e0c4374163959225642bf88ab05a6058c48b457f8d920d7c3708de51c5a121c2fc88cb160e231a24dc8ab167627cc047c99115962cd458f81ff04be023a1c1c2e705b6221a178c011003227e2150c47f0a6a133426984b91c2a0d4c01f8bc482c727ac59582db17ed02a6128822e80c314d403082a1015211e44ed81630b3e00e40df8ed9102a1b2c6fc849308c10a8629a847d01ba17cc2ce859f080e2df413e834b037e01e2054c0611cb202a40de81bf007214d415085f30b3e04ec1078ed9028611940c38441177a2edc0ff81230ee210fc3b642a188fe01e2054c0610152058e29a85f30b3e09e2054c16304fd023e1b782a080c3018404782f10a6a11f42f9859b09a200ec2af8c04811f0bc429a806108fa17cc72c8ee50286017c01c85590276147c18e81c500f2068c047837f02820034077804904720e9c401816f02fa01b424d406185e2396429a8c0113d2018423c847f0a3e0c6418e82ed1d3e01e426884d30022004c2d1871709fa15bc107837d180615fc054867b05721102054cac912b202a430b8a9505a62f245fe8d9c85a722e44558487138e0b741c185890b720b4c5a2461796762ffc5d640a981520f1615c891881530d7c36486e11bca38b415c85f906b5018629a8c0113d20bc472c85590be6166c26884cd0076185c003817300c202a424b851f063a205403c820d0ade00340be806d06fe050c0c981d1139a08f404781191d5e011c1e240a98c2e001c2c9859d1cb202a40c38937063a00344e6842a8153185c0b980610b3e167422d84650152102c08481530276147c18e80ef02ce0f1c106856f02de04a403681430326046411e867098030bc401c8c0108fe301628f8078980300e41788e590a6a17cc600851f063a071440a81a30d960ec40064c0185e214d42f980391cb2300403c82510af605242838e4303be0502600c2f10a6a17cc01c8e5900e6071400a81a3011e30140c389370632167c6008b88980b167c22d84651736268a601c45b08ca30065cd830490df0b744374bff919a06e44a44bfd99ce07746d342058a3608125fdc5a504f52fe6080829c97ef097c1694bf59bca25bc7164b838daa29145c148c79192152446349598b5a256240ac3cf00f10bc640a82f10a6a24f4304803917c92fce0e88b9a97cf11940c34bc997ce2362389c4190e2525ae15689688dab098c36a4815902a14d4178896a92db0afc220496b802625b403c493f927e25aa4b6c47f12d925be16187b692db0f2c1bd839a92d72014156896e927f0ab44b5848712d9205617886ef12791f9640a87e515c124f65e482bf0562245a2fcc93f090e152449e457f82c604e22bdc581075a15ea178c57f04260f1c2fc85070a6a0bc22bfc57f17e52f966fa8be317c92fce44782bf115515fe2fc853513d206ec11385550afd2f662e6895797be169a2bfc5070afe0ea427a884d039d0bc6129858081f30bc44ab40a988b6119407c80c1015202ca5adc50315510ad65ec82b481ff03fc0974b5996b62d625f8c2cd07aa2fbe15f82b911ed251e4a38675154d2fb651682f113a92fae14e8be9815a169a5f3cb5303fe281a5f2c0c704f529162e7898e8d531aa426645f98bf229141c98e9e97c70994133801a948b14d45f1847f14892f7e1348bde97c717e474f496392c6389c36d43c780760f1a5f0c0f702612ef65de84408bf317e411384c7037639640e8866a97bf09ac00d4767997e106467a444596ca1e3c2228a728bf301cc58687670bf12f760c385f28ecf11f429a8a448bf317e401d80731cb214d41a9801917ba1d9c0e88bcb801a17ca3b3c03b00e60d4c00c8bca856b0ad42348766960b122458247bf932a1efa5eec16304fe0aca5edc2b9057e23c2220c44114f52f2e10882288bf314d42fc847d148b17cc4b8c303000d17e629a8971045200ec0398e5906a600640e8800d13b617cc01d807306a60ccc1978e5902c62f2c09c812f08b610842fc4a43948a1524521497192e22806068847d1cb2059c4f8c0a902a525c601d807306a60064108496f92e215244b748c1918227c24fdca010a9227ea5eccb93056902a6054812e97af173c1f1826b0b4d2f5623e8de30036032420149b1956a26c453e4bcd979a))))) (q (q (q (ReplayFast.packedGroup 6 0x14e629c82510b012e2e5f1827c881f103c23444bd897a0d942784b87807a00cc09a4b7d84c62e6a34dc5a90d352de629f822e96d311d4259483d802e004c07047f5907a02e405d87f4907b20f405b892e927302e405d87ec822b0adc49c410f821e34dc08e8cba821f043c08a8cae962b121458a4aff95fe122458c4b2f963a2c0c59749ff85721d622cbc5970b4a0a6a361c9ff096a1b0a308c931056e1ec2092c61102492a461ed8a0e94af112c2c849938a7a134241dc0c10bf91fe62d18595053111ae1c98b0c82c311ac0b044eb8a0e390a047c4eb011d081611e8204861f18f433c830e8fe30a3c2d38335015a378c1f2472d81562fa232ac3350ca9111629e84f88883111422046fd84f238a401e80e2824b049466481151abd049609286fc8df30cb43d9468797be17d2333c6671a9d0e1e3438d51070e344a343c389070234421e1c0fb08b50da6041836886570e041e1851b0d0e295c195454b807e03a21e1c381078507de33e8e43045907a60f48d9b03f233320f4c1ed03de338a0f1c72d107602ec3f841e183c207a464f81e3193907a60f481f71a4d078669681e1194d0cb64c98a910ff10bce1eb854b065903e617980f88deb0b8c17287d689ef1bd427b86f896cb1164228849495af0f6c56b4b0786822b6230ec3bd0c39128e1df84a2960b0f5421a82fc8d7314d431546418c821ae257ec36f0a562e2c19646a38d4634e20adcd1f1aca056c69f4ae182b6348256fccd50a3633922a7c53b0a9d2b6629d84ca8c1f11ec1a5860f073d257629e835112b92afe03b822c94ef12ec0dd839e949317c42bc48e38572238a3e2c4430e9100be01781388f7b20fc05d87f68f6f1edc3de87c48b8317045c746df89f61b7c14585a6843b0b7410e4a4584ca09e2521c53d037e1d5a518c53d0999283e23d834b080125be4b7801a93f305dc0b78cb6934b0f6c4afc5cf01f610b220ec5bb083a386a4a0c3d50b7606842448433083900be01780788aa30f6c2a8487d8d4e11d4223881b807e10023b8c0fb02691cce2d585ad0e991c6629d84d28e2f11f420346fb82ba055c68c46c18b2e2e1a35fc5ab04011aae3558d0c8d73345469e81591a851aae69d81591a81199615289a483c307846954611822604840918cbc8acf1cc415c872089ff053c077401f803e3c0227bc11b0dea1bea271c3490035138602f805d1a3512363a9874f09121d72233c4b70a121332207c263007a09ea206c40d14921e2c0c2881a881b103442981830f8910360c681890e650e4638b8e3286b30284081432781f604da17cc1cd03890b2e5f1801b018609ea162c4bd06ca13da123c2630ee22fca11dc0dd1c51085e2cc8278838f378c200419f842e1c1a0c0c2ed10f901a625a85450b62178c2d482ad057e18444a086290e32060403485670d9e1b4436082890d7e0d6427084e30476103c0e3819f03fe0be43328e93064d067e11d818104020b141c840698b62151425a86110c521c640c08941057e0ab42f185a90496091c0ef84e30d720a2436086d10d7e0d6427f8499033e063c2068467091a1aac03482f9058a08020cfc2cb033e0e461c88bba928312d42a285b10cbe17540ef8b6890f315142d8831905da18a4383861310f117e602085f8864f0c9419347d583ca36d20d7c13f035d1dd605e83008d6f168c2ca829c8c2b18542ea466d8a7a183c268455f8faa1dd226ec53f12bd0e7e29d855e873b14f44a0436d8b922e82088c0190cd900262f186b6800b0e7c2f8839c800704440028e1106da002400184dc93d700cc70749e9807e385407149e5807e0d4a4e9c26704f5216622a885893a3179c16f8200937f115425649ad935a29da334c6690d9126f616182b90e9926be07e842a931f03f414e496f97be29124b6c0f7053925ae1b3855513c9251e25c8349099513be56c8dc10626363a0d3c4d3099a12e41a9408f89de169a030c0610a6a023c0d381bf04f2099445e4941897606ec266493f807e039a479cafd160a2c7a169c4bb05a523761f0833e9197173c5bc48c781820512460c85711b922f6108822c9167015c0c348a183862f92047c061011e069c0b68169018e054a443c2b911e5205655f8940900b07143b8c1a317351d9615f8a308ca3098c328421d83fe087236ac503142519c62818a828937282c21a8a0c891f3b440a4438386920f7420342f18b96263a169c53505e10ad60a48ed1000d023e23c847d011e01840d382b505a619c422042d388fa11e415f8ade856b069c04782b514320af4154879d1c56261a15ac3830a6a0ad427e857a856b0e0c29a82b50a0e15ea15ac2bf056a14d423c847f070615ec26181a7011e17bc50d893f0d9238ac3758233091e0b4c402448f84c614d42a08a430afa0ef424f8b8312dd0ad60d3838308f211f4047853513d20ad456f8b9312d90ad623c857b09fa0ad45c984690eca0afc49f42d3891e0b4c4d7448f890e283a1f4c04109950e0e047825285a722cc1c142a18eca083e15f896a834f24f4047c0610a260184047847d0c2d023e030808f0c2d02a62d181a71179023e28f847f0152023c4d885e1041e11045de8b6505420c7416e85a9036e09145db88af03fe37ba150c49b13a5083e0478937086202a418c8e7d026e03ec182408f88fe17bc05480610a6a023c0de81c30ce20c64176820f1592) (q (ReplayFast.packedGroup 6 0x11545b44c21825e38d42034c1f8aaa0d9c2784c1d8f6e0aec49a44038b4e17bc2014c1b801a123a60ccde317b118063008702982f0d0437f485f9c12217c3db4c138b4a0a3c217411180260442608c2630202028413d4c058be2129c2bc4b7381be2dca1a2c47b180a100c200834516dd301623d83dd1bc62dbc1a68408977b17345904a2b8a6e28aa40dc81b08051bf65dd84068887110c3a6843d1249110e21a84430e9d18de37e87ad01fa18da5dcc533043d2dce065801a96e3122c1ec8299053a0bb4076841c92db09ac4b649a7844e144a17eca0317f108fe1ea80bd047e0bf2170c2e110220ba4478494396e2250a34ec3e10d3923165b98a5e84eb14dc13a47bd888e1ef2168c2df05a121061e78bb881ff03fc2574647828e121c2458a808c5b191c31642f5980a207a177c2ef12d20bbc17a89a685df210417780f91311098613082d583fe0b52424c849177a239a17bc8c505620af43a442d586de0f6409f82d505ed303e15682c30ec1303615589868ec7035c714438585da1fe21c0c3850ec60e041c48ca291030adc15588de90930b6c1738880878f034423e845502da12cc1e38848981710f45304c0984b208a2288c0530a2128f605c8a3c980f1eb413e4c05905610d44104c0385d21a961758868817302f405c874885c30b84352469187aa10d434846f58dea2044175888e848708f41214a1f8572243a05dc3d7017608fc50f42af855e0aec1538760855f0abc46f4bbd85ba0b6c434477785861dda5b9cb7314e520065de88008e5b14dc6fe4449868a1122279c1cd09e5162e3968100870b0e1465045838b06162c30a4c0187aa1492354c1bf0a7a1aa234fc53b1bd506be34f81ae8fab07b40f28d98832f1f5467f4191832e01fc0c84bff890217ca5fec5df0bed2de60398b788e2f03745fd871689c710d437f444b81ae09fc2718e291c32112c0558bf79cfa04ba429cda903ca33a2271c0d704fe38642d284050082099c42984e296af26ec1df89c490a7099470c476f8a760d2c23d876e8e3b0ba438e484988fa1022351c4bb034613320adc15b0d45211642488450916214a0aec2731269056e0ad815d02ae345a1f2c47507c9232e2288e028eeb38f4003416182c2358a38ec775017a08fa187c0fb0fe1017602e8b5681e30c3c07841619b8e37146e68dc91b9635d41c0816080cf00ac0ac80668c6f173c216871d0b3a16944654343868618da46ac249049a23524b7cde3080d0c861908bf69197232c4b7471380ba1c4a5fbc04b1d292fd62e68263053528961ec8a2490b70cec328483590b614ac41a4beb81420402027c04f000d2fa61fb8e0897cb12d42a18afc8a9719fc2a584d09793172435d47f785be0b6c3fb47678ece341238dc71b02de05dc6ae471b8e36356a4fcc9f9198205c465a4a8b890e1214545495b92b638123acc7f50e5e02f43ac49d193a20bac44141659c9e05925dec40b16b22a7c21d879c969b17c42594b45968a2d32578c477079e0e82400cb5915110e861d08801073508661ec813f04312ae650785a1073d295e135814493b30efc2b548c187b6295c22588c116de0cbc200484181f2272237ccaf10a562aea168c48705a10cb6294852b124102de19686f9108202dc4994017802e004c074455d8aba35242ad8d4a93af03f4059495b876a1c72168c13f05a123be05e82f28ff7236c3fd80bd12b5203e477880f017a275a480ce150a951ef61ed851c8e631cc43de80b9016e24c2398c7b10e6202f43ad48eb957214a455d488793b22542412c82512020adc3c3482585620af43ac4807857e221a13ac3cf0b0106363938811031a209211fc23f04e902ae05581068fdf201c3f7880705be23aa5ccc8f316612dbe06280d500352a362988b6e8cc30a943304a858b762a1210ec52d043929fe23b8b9894e3088c12b44bd8b9612f24d2c12d1cbd007e041801e9183112c4d242c58b960b12270c5d11181016e02d84e090fb0f6c43e4a0384d62faa4aac5a912a923062d888c0886f29c421b44bf84d212fa127c5351405051e53f8a9709122a32013c147049e009a5ddc03d1c1d2ee623b84b28d0b04fc3424b9383a2390c25d84cc96ff14bc5c94b55896e0ee427841b5839a06d2292c5ab0a49191e23c86468d331a642ea4b4f827e2dfa5a4c4b7073d1b4e18586d28def0bac37b49bf88ea26fa4e5c4771395253628486f28cbf14a432f48ff929a0ae415f88fe968b2d145a48549169d2d162a2854716892d365a68b550a862d4a5c2c2cb01a638a210fc2eb00ca37b410f4a71970a10f42218a70970b1e3c21a87908f831f045c28a728437017c10d4baf83f619fa5c8c50117212eb601f83fd1c2a039a5c6c25f05b609d251dca3b063106b60d6829c970f14d42664355975e09e210cc36f04320d52163c547058d2e0e1318b82900b03ec71b8b8717be20124bac24708d107a60f48bac8cc30aa45c642d792ea0aac3c542c79c820b1a168ce2d0e06198435082d705a1181e2d58606870b33cc1c28cf0925724ac3b082a90eed24ae15e82ab12d11eb6008801501c5078e0f187ad017202f43aa47ad8f5a02dc49542f585de0bd450d49c3814e270a2c7c2630ca2163a5dbc523037e264a5a1c8f3168507a60f381e8975b07a40f281db19a52e662c98dfa899f148c2674b93877e15925c7c5371bd5) (ReplayFast.packedGroup 6 0x9c29a84fd03c209d42ef82f516b62d9c28f83f90af20e140df822b06820edc1dc84c507da17842e8880711fe2fbc29583d505c21a02262c5d10b9e1312115c1e109fa14d40138385038206fc13a82f50a3e13f426585d104560aca1c2c02709fa14d41fc857903c209d417a8b5b16ce147c1ce81d10bbe134c26681a706820edc2d1803f077217fc28c83ed070a1ab43478bf08a3316542e884c593660aca1fcc3cd004d0fb65b384350ce10bd627e84b7020213f42e98ae884eb28ac13a83b304a225c45c741e189fa0fe425c87010032004c32a85d100c201f4013858f03a20bd471a850303c222945338065104d0bd617a831904a50bd62e880610a32009c2c78b5b0bc2195427e853507f2004c0d381b7048a0bd425c8701068200640e282ed0bc214d42d48e29016a0f34356868f07da0c042f489d1103d0fe629a84fd0af613f432a81010d7a0fe44f284c50ac10fe635e84fd004e163c32a8101123e070c1fc46bd89fa195408086bd06a6131401a84fd004e163c25d81d103d11af62e880610a32009c2c78b5b0bc2195427e8101048a247c0db82f50a6a12ec0e887f905da0f3435688490bc216a4438820085eb17442d489e705ea140c4528a670a5a087a32ac0270ba2018427e8c268b1f13f4574858f0ba70cbc2aa884c8b1f12dc27e81010aaa28aa28cc51901f6307c61745198ba20184013853509fa0f342bc83b70a6a309c2498bfc884728742998890884334bc6bb81591b250fe629a84fd18560f9a1f6c68f04020c04457435d81fa06b2168c1d10ff108ae27e83e701ee148a0abc0c117c104d60c380a50269049e2e789ae820314d438083ed099902c64fb822a804f02c401382bf0da900ce73e8136804f14d427e8033128e009c054c4691c52032c6fa40278ba201840588027170a049c01982d10a3e13f429a8c2916b602a42d185950976283c148810103f607a2080c4bb0b2a168c2cd853512ea19540ab40a98a6a1c042668351015207ec07081010b9e0f6c20142d18a6a13f44a38c29022e0f9c36e870117be0fe2019c4fd0ba201840198027024e14d461485d1088206360c38bfe824f13f429a8027185202c45ad80330ba2018423284630b9e14d427e89470a3e049c07e8421084625d46fa80a902ae0104262885f12c62c3460d829882af14d427e894712ea37d428f80a9099612ec50782ed0a062a64547882705a22702093c519031a098c05440278ba6009c27e85350ba20184058803306ba03dc09389751cfa147c0ab849516b6191c2c743ff8ba6061a093c0f709fa14d428f81570bbe24dc1ff840f1c52148c093818707d60c621ffc53509fa177c28f83ff1c6e2ebc35e83ed0e011af62cd859513d604e21ffc53509a6069c480803502710d7628f853509fa0d7422583e70e02133409980a907f30ffc0d9851887cf168c3f8435d89fa14d428f835d04c614642c98bfe86bb0d7426981a7120200d409a435d975e04ca013c4fd0a6a02c428f8157021200cc2e8806108b60f9c1fc80f7025604a426b897518620fc426286bd06320fac077813b021a042c24a8b0d02de0d740134c318ba213f429a80b10a3e055c22d844b07f203dc4ba80a916b600cc26585950976283c17688490c8e0dcc438c2b910e125d627e84d3099a0d4429143f9889614d40c680a90a32164c2ca870107f217ca0c6c4d3099a0fc42cd85a30b2a06b20abc975031a168c0ab4033806602c4617c2c3170930b627e85230caa1c02615c523014238a2614cec500d6134a5c2c5030f2d283e0e882988c4f0d2c3138a0e90bf14d45c947f18b2a14621cacdf509722e0a0d4c4fd09a60d1c2a7415781521332019c033068e0d3c5ef80b102ae174429a81a908b601841ca84c50fe203dc6fa854b1cfa174422d81388fe3015409b439589fa13342a785a10b3616541ca458f83f233fa29cc1bd170914665c9829c806702c427e8535099616542d1859b0b4200cc291839581ee06b2019c15709fa14d438c85d10352116c019830f807a04e20d4c4fd128e0d2c3b784cb09762dba0abc157068e0d3c5ef80b10a6a13f40c6cbf30d462e6a0abc4fd0a6a132c2d1871903522fcc058c5d100c214d427e85cd15d227f425b8041183e02c40ab846316b206344a38b21039a39f40c38c18831b307c2e8853500c22ba44fe80b102ae2d642318395008213f42ef8e1500ae061c2c782b282af010425b85cd09fa055c4a38b2117be073400d8de316de05160a7814482af010425b85cd09fa2c6c1a9845b126e0cbc30f8e7d030e0ddc18781348163307c2e8839515d227f402084b70b9a018427e834b068e116c49b8b2117be073473e801b030e125405286350fe202c428c885f1b26355c6bb81570319146657489fd00820d1c2e684fd096e307c59081cd003617441a5893708b639f40c380a50fe204d21cacae913fa010425b85cd0a6a13f460f8395128e2c840e68b1318310e561ca8ae913fa01042e6853509fa0d4c2ef8e1508b624dc197861f1cfa061c31a858f05161464054439595d227f402084b70b9a13f41a5834708b624dc59081cd1cfa006c0c380a51c52071429c83950a41307e25b85cd09fa307a179c48b05e5309e515853707662bc2612c2e9017a149220ec3d50912107431780b501da04ba319c30d0941062624481890c65308e344813696d3))) (q (q (ReplayFast.packedGroup 6 0x98c0de812903a20a72081c10304fd1b7642a8aae8cdb26ac53c460f8a462f7c36d40398c1e0d2c23d853b11a600e44b78a7700e9128e2d985b5146508de36e866c82eb0efc2978b7f094621fc2b5823702ea392a36ec1c112dd14fe0df853f01a6030c5db83470db914fe0df853f04fa1bf42d18b008dfb06fc13e8b8b0b4613722e0c4b50a92170237dc52b0a2d1be6485843512110d1653b83448b1b2e9c2c646f787f237d42a746f18a7613e438c46dd97c609e236ac4f909a51b0e38b834901b11af62968529112d1ab63ac87f50f5d02e605c8a3d0fcd1aae17282e30fb11a962cc8c128007022400140698a5201a22a7c3f90a9d1a8e1e7872c86670ccc5f445038bde185a1fcc4b907f102ae14680aa888b17b445e44118a921b0a1accae9088901a6281806881b3228406c4103807e104206ec35913a6040a05fc0dd017d1a4e25b8ad68d231a4444882dd13511a4617182d9110519c63478c168cab224417588128ca30ecc27d46278b4e0cd41fb89e48c3b0ebc30cc3b1085d174e06b8bfb10b116de1de86188b1b289451143ff8bce178c1ff8bb5101601944e7458187ba2dca03cc22700f115ee1ec848b169d15a61b788ee8ac31a943e882dd0fc5141629d8626898b04e40508136887f02f448943c78d561bec5708d66854f2bfc243898a843f087c3ee82df1111087e17582dd101108262f18ba9087e2cf2057c0af029a09ea06cc27904fe03645f141e184ca301a080c5030202009c1568980816302c4114410183c2040427e8a4283c3174401388d70202147c262410184120404013856103c20a9c0808027078e0aba0f0c21f09e616a4564884903fa184c3788de50a0a040427e853903c10a9e0808027054e15862258c0e854f16a410f84f315920f2c3788de50ac204042828027054e0abc489891512322dac4df4561959213f4080821f0a7216a41e584f303fa184c3788de50a0a07862db82a71226243c48a8919120e151431482ed03c11416013821f0a0a26122a8c551113614ac45345518a5a14cc534421f89fa16a401385d100c2040429c8ae9068227f40db82ad1592260c43d87fd12ee14b410f8215048a187229cc4b704e90c6e247831a8a332f8c5b9827a820314140138101055a2612279c4f3155614b445444f38a5214c445343cb98061f5c17387e682030404104c027041d0406013851f123613f401389fd020206f40e785d100c208241c28599055a260c43d852d0a31082627e802713fa06f40e784f2820327f425b802709fa38dc0808209086210fc42088e2841313f425b853513fa38dc0808ae9079615040db83410ba2018401382ad04110f2e1e58578847f0ba411f4209959214e42d482088a73259448985510ffd082629c852d041114e62b08876841314e4104856190ca1f4c2a8c25f0e39082616e81ff0d021634104453991b621dc3fd82e70c0d146656485a912f221ec4bd87fd0d221bda279c55506ce13d2264c4b709fa158426543ff8bce178c44543f9868e2b621f6c0a501c50cb6196891287bf23ac29786f8870b12dc59041ad8b4606b219bc3e3024d06a629d81a884eb0d2c56c422589720f7470b41e1877e15a2054c7c70a5a1cfa013c027044a009c054833703c209d42f6838504c618d41ee83df1bea16021c2c027066e02a41ff81e104ea14f429d84b70b9a16a42c08b5d1c6e13240fd853907a6141455988a915262a1c5558a6b05ce2ec213ac4b70b9a13f43ab8947099630a459081cd0af60e1452183ec83c31d8c22a81e10a7a12dc23a84fd0b022ef42648ee10811078623a84fd128e09d41fc8de303c10ffe23a83db088e1a9c43e82250a3a12dc1a48bd909e6397c1ff44f389fa23042a883b909e50cde0138225066e009c28282c30f350e1610581430a0a2aac4e281ff11510cde2e6851904c602a427e8469037a070c2e985ed0be218d4165833716aa0e1425745d38a0a009c05485190ba613f425b84cb068238ac5218ac914f222a44148a9305d60f5c54384350d0214b455545d388d2113c07d80328b1f0a4409740a9804e02a411243ed8a0a0ad616189fe844b17444258503154905863408224815313f4054802714861312054c5d1056a02a42318b590a32098c0b085811d8a06f40e181871bc618d20b0c51904c60ad40548b590ba2118c2e684691d8a061c31a8161066a2fa47144161815212dc28c84fd0ba20ad4234826316b2118c76281870c6a0fb40138ad904ae061c2e6858b092a38a40528e0906c6216c0a981f502c1160625b85cd09fa133459485ed0ac30d441a48b23183102a615a84b70ba213f428c82630ac22b5c2f689470151158625b8465088211a47628187170514e627e84cb0bda17c437e42b58b9a009c2e884fd056a17b42b0858104ae39f428c8263037a070c29c86510672378c30f893708b6163c14881368b1f0c642778505142d160615a85610bda12dc5c185188af712dc1a88c188ac311a428cc027098b0ae45ae42b5896e173401384fd0eae132c02082571cfa0fe40e282630a720cd419882b487f312dc2e686a309e60edc30f43ed89fa0e161d483ad10990bd610e808b0d25086625a821883c32dbc42c4027804e0fe40f084fd0a6a15e42c0847516d230a42aa8b9307662f2a13ac00f06a208ae4ba84fd128e132c2d0859b0b2a1bf20f0c5d100c2) (ReplayFast.packedGroup 6 0x1742cf87f104f1017600189a308d238a420782630b9e0174711819d0de60fb438b829d09ca390a02ec0031346173c131840f1c5211a402e817101c6091c1da846507da1c5c70240e38006268c2348e29081e01740b882630b9e0ce4071826307da1c5c276417184c61b6c065852280bb268c2078e2908d2000c0f2824702e2268c234800300ba38a20f2c0031346098c2078e2908d22e5c0f280e396fa030c07141e582e2098c34941e183c207b40f28d9683bb077421742198e2207941e341e1999e076c66e41dd825210a20b8c26308ca18da02ec5cf04c60f6c065805c82df05bc0b880ef1c9e046205fc0bf0882061a0e7cbc31bbd068e2ff81bf1025065e1fe89e88107020c388415b85e21a7400d40cf870e199c6a640258b961b7c217400380061a2c0124003804a000c0678e5e804b0094323413f956229b41df8a9e804b000c012813f0a6a143436185d716ee164c4ed413f80c2000a012c0cf004903ce286806081131e6c3c683bf0f29020e0ad81dd078d000e001844b0e32020a043c7d306621462041c57f000602240418087000611d4079851d0b3a1482079c083000603cc225845301bb303c06e879c81e7000c71480cb01e6000c71480cb04c6021c04184750896148457485930207390c5fc407f94da29bc03f866881e70d246fa40e38346006a06ecc0f181902be25b86350bda132a04dcea50639020e041857e81230efc2b540838006022404d80030896024423180828137024404385071c86000c2258463100212540a381968123021c3058087000602442eb85990b2a09ec1fe87008123143404340838106037c0de82250a31021e043831c811301040de83490a31021e12b8003037e14f413c8265117a09e413f80df0b460e7c03b40858eb21b72041cbfb080901fe5378a630916298202dcd0503ca36e200fc1db19c1000e00187190c8e007c02d8003003e01fc1aa843703c211a43238083039e20a2041c1030ae6182200fc0031d8a007a03fc00300fe191a00fc01f1c52268a03fc50d08c1007e3238003016a0c7406e851f063214d400f807f060a1bcc23083cd1c1612c203fc31d1d4a000c01e80e30146000c22e87c101ba04943db849508421c9a00fc245036e143423081250f321e443c7873b0f3a02243b440039012007c323800300b709e42d18b868007000c012c7f50631000e13b80c3007a007c323851f0632082c00185dd026e0fbc1488025126e1cfc2ee893700b62924259405b8f8e0e9c3e84025852a061c40381bd1859000e323831d1d4a0c6428f820b0186007c094802500fe020c0428541076e15b40a7805b0766191c043871d0a3e007c084800d15e217cc2a884a5000604044e38aa7155a2a244158a6d04322a52042c647063a009400f80c30a3e0c6403f8085010f15d425483a70019020e323801f0186147c18e8319004a01fc0418555010b14d42bc40838aea15c425484f5075e003203fc277007a391472182930a6a2ba42fc8af1162611ba012c02508b5000e03f81e51b6636bc6dc8d871ac21064001407f99c633a46658ca7197e1d9c11c8085050e03ca012c57b003f20242bf831d003e38a413d82671015007e057864704a2009409483ef06320a5413b84c70186082c2758ea50aee15bc42081090ab20c1c0418497096612c43518df9076201741f2831f003e07941c08a6d14d2297c53084350fc5007e03f801f0fba1f1c66f407f80fe021c0b78d811afa36246c1832b1af5021e6b78d6d1ae635ac1958d708107131c13b8ea50aee15cc49b81870be6017419d8df480bb169c25c8bba804b191c12884c7041613ac75285770ade21040848559060e04dc02e845b075e125c351802503ca0e04534889b1376207453181ff027e3312012c71b004a007e00f8d811afa36246908d831af60c8c041832a80bb191c12884c7041613ac75285770ade15cc4208109060e04dc22d86a3010e079424b805b00ba07242838aa3138222944138a8314ce087c1308a8e81130bd45824087892e0c1c0a085f3094a021c66a8ce5047a1c4a043c71b00b6007c6bf8d671aba36146c48d211af6026c20c80830cad00963ee838114d1007e04487d70c923aec00f8f01004a34a202ec04913f2212c0488853196e3304663808700b902464fc8c9b1932325c652809100b9214e0428e60909708e41208cea9083143432348299052077c0f28cec9053337c0f98daa8d1339f434447c793ce2ab239ec7c70a621cf2403c8071a01207e0df83549027168c518457b8de6268a16fc2df0af5202e0838bf68e6f0b7c39b48099cfa09fc0698054900f0a4443740dd81ba098c38b46898d1209fa16ac2eb05a91ffe19c801a8fa31ffc3e845f9837a17e23e8c7d103ce1f723ffc1f903ca214c6de851b1b61191e3f8857e828f191c0a38a8b15411fee0eb81188feb09ec055c0ab025d1fc618e81bf04ad0cee240833b00091c4e64e8cdd010e1c4a3f1cce71a06146c67c47139972330c66c871319c11d6619487588fbb2b7c66d47d7811206523e9c03f008209fa3e8ccfb19d2146c68447199cbe3b1413f46d78dae1c623d7c5a3067d1d664cc8ab28e7f0ee41d684b08e5b2c6c45e471d86da11641aa8e7d07dd1c665858b4109162cba36bcb03162a2cba2b5c6d70ad51b7e1dc86de8e2f09e413d803d1bfd13b6276829c8dfb)) (q (ReplayFast.packedGroup 6 0x154418e824508620fb408085d1039626b449b8171136203ec4ad82830cda14d403142838a8a1a6a0e5c04306460fb40f480d185721be2017c0d1005e0a9a031c4d11c6a10f2021c043063a0fb42e8806100c60a0c1e883c10a7a1b5471a83510692072c0d2822317be06c400a8bd508c603f4166869302fa0464044811302750b3628784b28363101400d8a31036a143a0d2c53d0daa38d411681b10a1e06920e5c0d113e2072a0b6c47d01b605b2153c47d16590a0e18e804300c611f419180d5078214f42f985eb02c6140c0b9800d044601140a181930a36081615c891280c717440218061063a09141f68281064604041e0853d0daa38d41a08b1b1c2a081403188bc83db33f40f68da080c7018c564832d059a0a0c48c82db13910a0e36486e305061a3c153865f07150cb615c832c840b14f4109847913b617ac09e8503042211ac0a1800702e600340cd8153008a27345c480ef0326046408482050ca6075a1e0c31d0ba2010c030825680870c741f68043096e0f044c98f511c6a10d40d8c53d045a12dc4c985cd117a18140b1800d07ea06c221ac3c10a7a010c25b899307ff3d4439643c3963608421e0c04313fa19620f4c0fb0782113c6114043863a1744021853d04a21b542878f5103d10d5617682d38cd21622021c35506460fb4021810102fe0ffa021c31d0ba2010c29e825109c6143c0f4c1a50459010e0f488b50646010c1e584ea83d30c8c1f681e9008603941e5807b0202174429a82d309a2074402c84b90d6e135c1e1404380860c8c1e5831d048a04042d48ac9086a22d44aa851703fa16cc5668613166e27645a5443583d20c8c1f681010a6a0b4c26885a317e60ffe2708ac9079601fe438851680870c7412b81e906460c7403d83ed020214d4169891f09a207442bb85a30b2a12e425187f912da0a74176807f025204ac021407f8ba212c42418669105a01fc53e8a97155e15a448c43c38786118407e8042878719042a88955105907a60f4835586460f2c0808871086907a60f4832312020fb42e882d99c6a0a5609c83c3025d07a61a081e9116a0c8c1e5807b020217441ff41e996360c8c480831d1c6a07441a0832307960fb40808ac9161a0b6445d800d086a0c641e0812f051a0a541aa84c103d10ffe28783ff059913ae0808434859b16a44aa82030a2e08842c382cd057224ca0dac2690369049e1ed85911036049a272c6a710fa0f6c2238127824e0382271c50f0daa00ec0d344b387ce1332251c0fb089e256a021c04300350f0622780fb02650b662d886c90dc61a3c16c83c10ac1090619182b9048111b6030850e87eb0fd42f9445388621104193893688970fac09b443d8862110449b89010ee110d64aa858888531c9c21e88208833302c3c6440f937a0f6615c87c4871b0ae41ec42e5937a162436486e30d1e1f2c180893905c90e2e2f4891307160b6c4e7438b8ab20e345678a9a854f19b4153838b071a103c1b788e51639103e5678b38854f0a9c56244058a7a12ec291806f11790f661ec88730a6624821f7c5290a5e20ca1e0c3c105d20b9c3e587da87db0c8c15c82ad11bd0f96156886487b314bc298886a81ab11d402c8e3500aa115406a8408878f0b0c3a543c187820ba417387d8878321b417587e8876f0edc17482e70e3d0ede39a82eb0e4109065b0890e809b090402643a58cfa30221d1c211157d0e7e2878e5f013a189a1cac1cd06061b0216cc51705b222bc3e588b10a562322034c2c3057e1e143c180690f0d0c8e234832287130afc161878a870f2af403288be815302a4294873c850f14ec14343818b6a1a621bcc1cd05f90d5629a82871c2a134217ac8d514b2235417a433b8186034c00d4339944229541b78a3e865727cc4ea843313bd0c8e001820e86370aa44ce42f584962262178c2f1106e0f6441c41d383a6218452242f187ae0f5442141758e5e1c340ba872885cb1ed427187aa85b322bc299852d0f962b0a160c4531c490a1e14384d0854f1f2c55d429386922dca143c3350ee501d603a86a284f3009c28b420b8a2e16cc2da84a305821ee20ffc1ff113207fc10541838f12060c40c426780e2010a130c7c90f9a15143e7424784c2091a0e3c43108da200206fc0df038d09961d383a284c30b7417189b6848f223416c8898847327ec503421f843e265c4cd42258b4a1eba10fcaf912c22bd2071c5e1078102fe07180be84170b943f042098d5619520ffc2eb05c620620c1c1850306291a0f2cac10a4905c62f0820881c70a9c5938485161d02fe1538b3681370dec19f407991e62d0c5cc8485162d00ae17582dd0e45000e34480030056268c234840f013611e418e861700f20f2424986ca8137000c4d1802b047638ac05f809b01d6191a05fc02b134638a40638003072a11a204dc465017d01762de81c9082100ae04d859f04f206fc4d1809b00ba000c226802b04ae0c6a04dc9a300ba000c04d80e3089e0c9a071c5cf04c6103c714846907da1c5c14e84b71c85026e223864a80bb000c02e85930b3e09ec4d1809b1c4606742eb87ad0e2e3b5c14e409b934601742cf827901c606fc015c31b0b3e09e410581430136042c27f813b02b200ac263809d004e21743f081ff101900ae08584ff02b217bc2cd85ed0296132c01585770ade05f41d2819307121c3c11e837881c7) (ReplayFast.packedGroup 6 0x2ad45538675155907c673e812b1c6a07c435b84d0887312645b4440f84d6103a125c6170c6508162238a9083030604102421d8bca121416841b9896a2bf20c2c45f0fe60394398863b030a350a08ac1150f75022e4a982b70f9d00be2a8893d0372022c0138a1f05860e441e2802f00c205fc34b86c90dc61a8415c87e71212239c342890c805f022c1e284f30116154449e81b905860e44424802712aa10c4402802f15720ae433d408b8aa224f40dc8a9f122e18cc4e3808b02fe018455a869714f620ac2a68a94837306e40fe8a1f0b6a009c21c85d50dc2379431283c483fb0ae448541b98aa22a7c4558917151216b4173808b05f22a9c42b8ab509122ab42a4852d01c5022e2a888ab122e0b9c0dc85ad15922ac4125853103fa022c4e3821d15590aee27088010baa1b846f285890d320aec48a890b16ea244234cc7910f362dd43cb435b85720d6a349c2b9125d09d634984bb04e90be62e68ae90a0e27f41c2804105f11a5e29a8431088203ec4ad83370a9604ca2b6c73101ca15b22a6c0bd0a9a1a12349c3f916de1dba341c7a7056e248a31cc63910e919b62c48c1d0d61154630b855101d616fa2a8c94d1592185c4a1866d0cbe1a0c158891910d2244429885010aa11a0e5648a1b111e284c29885010a8e1a0c5c0468b890e18c2344c4890c63127c31889288cdb2f24336467d8d7a22542988a528cdb185c17b41df810a051c6e881df1b75199e10c87268c2f03ac32c454588fe185a010c0e5021a1b1405b86ad0a8a008200fc147003d15ce1258b6c82cf393c5f58166803f15cc3ea801e8cbf16ac2d689088caf15ec10f87bf01c519561a3834f17bd194e2e4835107e20d244ab464f8f620af451641af948e28dc40c8a2d136e18ec34681af147d192e5a98af3162229541868b3a8c8f1e9c15e8a208c07226446688d911860c3445f443b857a291c52e8a37030610ec301463f91320af43a045198aae1462224c5cd089114665a28dd2865727cc19589b713be146450346398562226231bc951056e1f32319c917056e1e72317c949056e1f0a05dc25f0175181e30382b705621dea313cac90c5e189c49982b70f6518be3d582b7124d189e31382b70fd223a416f89248c4f1db439582df0f51183e30782b705621dfa307c8f9057a1d42305c6fd0bb10c36317830d0c710c2621983088c132d4448745e992160ac4506431192660ac451742718bd209c431f43098a320c24188460791ea0af43a6460185b6181a2ffc5cb057a1d522fec74f057a23da2fccbc70eba0af448245eb892a062a2f4c4890b7628ea2e5c783056e23f22dfc9150562285a2d9c5b3057a0ac439a45b38e72219a2c8c591057a0ac43a9459191f60adc3c045878f5a15fe0e8896717f1099613283d08af716e42dd8ada8aeb172400a81d11405046e6bc811b1a8d15ce3ea8cd0883f107c1f5457192622e344ea456f84d6263a0c2c7b115ce061441f456d80f2355a2b5c49500f20f4409f880108c6375a272c59b001a0ebc1d989e2886b0f2421a84ae881304fc6ec434d888e18b4272432d8b9216842d282fc84df16fc13740db865a2f541a680db081115a635a8a8c8ac31fdc47682e91019156649882db13a90b762ac887505ba23b22acc2e705b622322aac6011509148635787030a4109be1ea826f180115462dc854703fa1b4c34a4521891218cc0d045198b7612242f0892d0c0513d62f0864e89db009c18e831905da162424c8ba30cd113ae2f087450e9e1c8416f8750805700ac39b871e89c70ae41618734891b12343a9887f0e95128e013831505da0f2471f866889330f3412b42798b62178413c4449949a02845fc444384d210f60e68b9a886b0ec41d0442b804e068424482ed173e0e02208c20507b20602207c3e313ad101616182b90ea90fd64b6801a82db01bc0b6429b8b9a098c38b829b04b238f21f7c5b10b6a0afc51c43ed8d2e2c143b24005875a0ecc00243dd8606165a0b4c07308fe17f41ee816887cf11fc3ef81690182054a1eec0a3127d060636486e11bca16c431481810cbd0f062448842806f00dc45e43bb857e1de21cfc2bf05861c921c8c2b90e910e2e15c891c82bf0ae4470412397a638c40e8411f8246047c0af43738572110a1acc50906b10cb61ee84488043053c01043238a5e3a9a168c52f07750b3625b83e6820b304408242838b7210420e5c24b177106d617482db0e4506c61f78834835b0c8c0178bda834b16544b68522806f00dc1d14175857224ea0b8c5a10b3606b2080c70b02e9018e16884d0808714a429787a4805f010c21883ed0ba20c7403180610c5a00bc29e86d51c6a114c1a88349034a088c5ea8015036100be021843100c61744030862d07da040445a820d02e211f40178b59038e173c2c88351069203245ef8bd50a4606d41cf41718ba219b44d688791361018e18e80630ba2094429e86d51ea20fb40d2831d00c609442e8853d07fe1b52031c31d04ae0c8c1f68063008610c40e5817116b227f409385ef063a016429a85cf07b615441e5842b01fa090448f83910aee1624191831905da0dcc0f082b9058612643a9424186a20d2430741cb808605c41f6806302fe09020b8c063063a095c06a832307da2bac23a807b008610c429a81270852227c20c8065021617ca031c0430646103c19180430796)))) (q (q (ReplayFast.packedGroup 6 0x14f404681c10daa06b401a80ad827e07b2046c01b01ee04ca045c45b126e0c1c07282350116009c4de82b50b121b2437486eb0c2608cc16183d10112123408080bd1aa5018e00284b70b9a2534012802f126e116c031808d015a06ec13482791c6a061c14340ad804a0014031894d08b600bc29e84b7126e02342a584dd00360d1c1fc83591cfa04e2049c38103f9023625b85cd01ee04d473e8e350de1018e4a6845b126e12dc01784dd0b9a015c0c3808d17be0de4031408d846a03941bf831f07f213f424a81cb01ea15b46ab8cff0cda0474046861a80c7253422d8937096e00bc26e8057030e2f6400d80ad0b2e12540e582ed0ada009c16940338a7a132c269859503820fd200cc2790a7a018a002c093004a00bc01984b9002e00142878a311cfa0a52002c025006600bc29e8005003239f424a84810be6051c0c540198026006429e83a2800b00cc25c802f0a7a0d1c2688e7d005e14f401984b9068e13440498025002e3894097849506fe0424109812b063a089c0028147010a34cc1b48d0680ff121c1e0403381260094017853d00fe143c019817706a627b409341778a1e0e7429e81c10daa00ec45e40338a1e116c29e80fd01ee00cc25940fd873a006c0e0854e80ff024c012802f0b9203f4093801103820c640bb82ed0a7a07441e884d10cbe22f40b88e5901da078456488c5030a05fc3f78aa115022994191807e830b2a1c54e8941156505fe1df894f103a29844178a6e82ef14f400881c1007611145ff412786a605da07ec5c9005e01c407e80e9002a049a038c53d0022070403888bc81fb17240178bdf01fa05de13c815d8036049e0e8896c81fb125437984c71c6a03f408ac10d0316057409e40fd8de6130426385c90aea0a1a049c0250125022e11a87f308be2564072811515a6022c2b08731091206146ab868d04420eac6f282031aa62a142ad863681eb1fcc22f84950ada009c172409381ca11743e08e250a1e024c3988bc31ab1024e7128235004e0aea012c02f024e05fc0ce8257028a12dc1ed85cf004a2f7c0498403066e0382012c257096e0f6c41e8365070617bc18c83eb0049024e12b819d028a015c25b83db081614f41408bd917be17bc0a784df09fe0c9c1fe80e10daa09e4265809501fa030410885f50232139c71e8143008e05dc07a8193044e296c11e826501263a5a193c5fb081e0f4400d817d037606b409f4257833a081a125c5cf17be0d7400d42078a7a143c1ce8947028a006c0e880c0828b14f40e083510da9049e1038127005e14f412584b7028a095c36a827904ea10042f783191cfa112a12bc345161a095c1fb82f99c6a04e212bc4b712ba0d245ef85cd08062f645b781cd063a38d40064145805e092c25b895d0b9a12540938145002a06ec1348a7704f206b471a83f1102e01e40c54145824e081c125802f092a14f40a283fb025a095c16ec18b0be5026e1b1809a828b09d425b895d0a7a05141a4894707060d642f7831907d62fda0a2cbdf028a006a13cc53d097606ec26842758b4225746f1424b824e1254103850f04ea092c12bc079057224d2125c55707a2143c1258027168a04fc6ed424b8aae02146f04207824e00bc29e84950396081c2e68463100232342648ddd04962d240d6856a849712dc4ae84c70376306441e86ec840f049c0e58207092a143c40085051bba009c2b5423586b618ba103c12708c5072e60e807883431edc15b8934824f00bc29e84950b921aec4a6831900b2155c04281470d8a341c6ca841302420f440448dda823f155c24a818b03261b5c24280bf0a86136a068c529184903062e7856e80ff16ec0d0866f0c522cca017c0c117b6047c01781e9023e030401781270396081c11a80d10182174403083cb004e01fa11ac3c50181081e21c831c839700bc09380c10ba2018416e4127805e030401381270c5a0c7418c843105da1264365848302eb19a41e24127805e047c1e580c1004e2bac06881cb071a25540ba85b5024e145a0e5c02f08ee03040e58257094622da0e5c0c10796009c0e58ac9175605d20e5c3cb04f20302093c5e71752203c2c1411f818220c4060802f023e18b421884ec823f03040e5824b0b12138c013811f024e16c42f08517057214cc1e3411f8b12092c2f084e3004e16a403f8419085214cc0328207046a047c15c84ea80ff16c42f0807e8397072c01782dd88ee14d421a424b85860eda0e5c0c10496138c15a85310b1216c42f080270796145c0e581278862030401783d9137a11d409341cb8bc216a40d681b70832072c214424b805e03041e584e3056a14c42c485b10bc2009c1258205137a0f6428b424b805e03041e584e3056a14c42c4802705ba0dcc4aa40c189e6092c01782f9089a2b4c48182b30c72018422780fb100a387417a8887064e20540998959179a14c401883d7016a0304291820304420bfc1a084cf09a213f42db8b4c85f300bc17c836d049624f217cc24b056617e42d985c90bae03ac27e8509104a0be42a685510916183a2a8c5fd056e0ac43be454d8a8e14c449487070c262e02279c24b005e13cc1b6893c89e7157c15985f90b6617242eb82c101d6178427e85090c0e209429886bf0d9e15cc17cc5cb056217fa125c24b05f2196216ec53b08ea10d2125c02f04960c7421c861712b20b7418c82ed1156) (q (ReplayFast.packedGroup 6 0x173425b807f08b624dc04880c501261d5c26585df03820d4c1c2832f1cfa21340c38137051e023a049c005001600bc030853d012638d473e84f8812713f4002800b005e0184012807f08b624dc04880c507a212dc0c3813701da0c641f583d3092a051c6eb8093027d031603983e68123002c03f893708b600942e68005005e14f404880c51852177c1c281870c6a0a3c09280be818b00bc002800b00fe024449b84fd00c20c640e583550ad502fe1c8879c812324dc22d807100ae061c20b407f800a01fc50082a680ff0014005802f00c2200423181cb092a01fc1e8856b1bae0b0c044407f88fa29dc06d4025800a002c01780610a7a143c0bb839d004a116c49b807f0122069c0e8831d006638d4113850300c2143c29e80910bbe05dc0d3810902aa084c0ab81370a462f0c1f58371044e0c52048c3f9107603f203fc93708b60184287853d046a30a40c3841707a22f0c15d8408804b0184287839d02ee14f423e894704ea2f5400d8463018a03dc610400b805e14f4002894d01d61bcc71284fd0862002c5b1831d0632004412282ed03e20094550807f0b562a74532852f0122051c1634091961225144f78b1905b6278203fcae30f7e2adc572852f058d00960128ab3028e01fc5374025804a1074543814714c201fe2978090804b26542bd88c5053d002e712845d02da015c0d0800a802301cc2a2400b8bd611c2002c005001603ac49e400b801609a4017839d000a004401282b3087a143a012c5cf04d20e740dd853d0a120e940514011801609a400280110b9a07340514011801600bc1ce850f0b921764017800b073a143c13c84bb002200140128b1b1792194c2c88057023e1542012c02f00160e7413c8269037612ec00a801114ee03a428785c908ba38d45b28115050d002e01285cd000a002c2ed893c8017001403f800b08a224f203fc0250b9a01fc2ed8005127901fe03f8025129a116a03fc00b000a2f2449e40338a7a132c25c8032804b002c002802f0a7a009403f85cf01f62fcc0b8826b0a9624f407d8451026501fe002893d0b9201fc2ec408b8a7a22f203fc00b0b9202fc01780250a7a01fc0b884d10382057400b8bf680ff01fc04589f7005e001405f81d10a7a134418187f88117135c005812902560014017802500fe14f42408b6501a2204416e808b1089034629e8b950be502fe03f802f0016009448082f9005e002c012807f120202fc71a812e817f135c005812b000a0b84218802f004a01fc480834116ca2b2405f801301a201dc0e8821881a3204417881b10562058205fc02f0016009403f85c9024e07040e8801e80ff389403f86f2811b28545058a13141a23c429484b504dd022e15887eb090a1fb203fc00b0b92014c01780250a7a022c26e84d102ba005c5fb8005001617240178025011613740ae8053025610c45b2860909ae03b400b853d09a202fc146828f011a089c2df8219105a01fc410832905e20bea046c017011a0ea41bd8224811b2b24170808d01a21632046c557011903465e88972817f17240e880a386060a62046c5bf011a0c4441680f1184a2462046c11b011a02fc4b98a4b11fa0344514408d8cbe028c046411b902201fc4b940a3814603c6294843f0ab9028e27a8c25121502362a389950cae18c42b18dd08117014c25c8171098603dc095812904ce006a029c347069e0572012c53d04ea2f242878145128e006c5b7814f14ad002e17b8005805e147c0178025011a022c029808d000a0094017811b129a14f409086d51cfa03ec084894d0016005c14a400b838214f425b84cb09aa102c00d80bd012a03045eb80a30dce002c0b5811913f203c2090c901129a0b6208dc02501ca014c25b894d011a0014017853d08ca02b436a81c1017a0f841b286c707620cfa056c4650882173c017853d00d6385405681870382131c237801b0bbe0d94162828f085904065a282b5080a151c2c44053811a0094017808b011a0014012802f0a7a074406080531c4603ec2878177034e03a45fb4053805e14f4046802500a6015c18c802117fd014e072853d03a207042ab88bd00a603d4042811b020202e41398908820332cc0908d4481eb0f4404481e0817b006c0a7840e813716842cd84b9049502360028025005e02344a6809b088603ec084808d017a023425b84dd129a14f436a80f5002e015414a40f58a7a12dc07d84dd17be1a1c0ad85ef1c7a089c46940bd896e137426a85cf08160a041a386550036056c1f1861d00aa05cc27f811903ae0d9c31e816b0cf20c9418b409b805e12dc26e85cf01ca1104232823500ae061c5eb809b037609a40e684bf0352293414c8427084a2bbc1768541075a2214398835f016d026e25b8bd702b6006c2d28655013502360468e2300e2143c1ce83f917be2fca046c08d0a1e11941fc833701f902362e7853d1c4a01c402b8063097609a413c808d03ee294414e8021083d02361c983991bf60084003406380e20744060801b0a460d1c1bd836111b90016012802f00c60014045cb1b04f10016031802f000a253425b85cd004a14f449b845b0116023400b80bd0daa39f40028025129a116c0318937005e14f40c640bd8b9a0cbc1988133015a131c30f8291051e001c19a40ad87a206b471a80ac811b00bc29e808d13ca152c05286d51cfa061a046c3d1005e) (ReplayFast.packedGroup 6 0x14f43ab81c10d4e006406080e0802b00bc0008005089a0acc29e800b002a0c7418c89db00b213942ce849309d20a442fb401580160014000844d0a0e13f4017853d159212dc00a80e5004200cc13c84f903823b1405e83e106ca00e424986c68073039422682b30a7a10c401b810d0d5a1cc40c080b6806f17cc2528319083e17da019c9590682131c0d686370d061cc42b0852f0406088430882ff07ae2a52010c0e5056614f423b80710be6015c08686ad0e6202dc20889bc802b14f410287bd0d4e21f426380e1002a00da000c00b000a00bc00086f3056614f43ab8021004b269c18e4021800a0004379800b0b9a00bc29e84b709960e143ab81c1056630a400c843708c200840c3846f05160c6200cc53d0eae070425b84cb073a11d431589470a7209d4586859f029e006c00382910166065c310400180161734002802f0a120acc29e8507003211e4316831d0632276c289846101aa059c008813b0b3e089c14e8119022606b42738261000100660058509005e001429e8ac90a0e12dc2e68019086e11840728021004a09e427c81c11d8a061c0198a0300360d8c39f84fa8067141c27c8ec505660c641488077029e045c3208566804b25641a084c7035a18dc34187e50ac214bc3408626804314f423b8071116617ca00cc53d0a0e13f42e684d5050211d431581450b3a167c0a7805701de00640108abf0286131c28e8407086220f4070844906fa025405084e909ce05cc003811902d6000417680990a3601dc09d82d310ba056408540218b3e1814108801517f100662cf853d0b9a2d241a5803901c2234c050822710a1002e002802f0a7a002c22682b3069a00641ce8c290a3e07440bb80c10136006c0a984cb07c20cbc0108479171100861a685cf063200842f983eb085e12942164019889a0062005c02f0a7a00140058c290de60acc28f8025086e11840808557039d009631581010aae064a005c02f00160acc00cc51f0a1d002e01780050b920b0400586430b36167c17b853d08f20c7428981670022089c14e84d116360742005c2f7000a0b0407285c90bb210c4075802f0a7a2b24005827903a20c641768019004a06dc0e084c31d8a00842c5832d05fa12a412d8bdf09ee0c74399822700660ebc03180cf0d5a02dc0f180430b72151c34a81b509d5018e39487a30f4208fc3a54033867e0dac3c787930f3e1e4405c82f2804b09e429e84d10116168c03b800f17f1006607582c108ee37ec03880550041002e16080e50b9203ac035800b163638540e8815106322fe414684f71ea2199a005c2c108ee37ec0108318800b018c005802f006614f401280fb059a001400c8a31038239f41ce8e1d0b9e0a5403989c306ca2d544fa4063803224f40058025005e00cc1ce8bf30b4a00640028e1d0a7a03ec16684cb0b9e28c40e0815d065e014c1a0851f13ea120c4af8431036e03ec73e812f024602d4176806300de287c59a8b3f163e26445f28b3a80df0e2c565406380c601bc24f86af0d66196c3478613060215c4349821f07be009c2b2406f827e0efc01386691565018e536802702e900ce00c802f0a7a00cc283806309f200bc002800b004a12dc13c81c101f6173c039836500dd01ce5ef801b07c6231c73e8a3480c700cc0058005004a00640178e35098e0d0428384d51c3a173c14a8453016a0334008867306a606b41b28ad3027e07742418063159627cc59f8ae7129214bc300406392b2127c357868f06022bdc2ac82d1157900ce002801908d900960178025073a0064159851f001614f40028c29006612dc265807307a2018c0be8bd7048202b2039c53d096e132c29c816880670094017839d00320acc28f800b02ee081c2328441066e006c1fc83d100c62f0c6ec4025805e0064005853d000a018428784b7004a13e40e08ec500660f44031807302fa11942208bd719fa039c6a9811d017d01ce01780050a7a002c00c8061004a13e40e080331d8a09e428784b708fa08dc064801b06ca2374039815b0b9e19441d886a480e70f440be806381120b0c09f403380e611fc1328714804b0064002802f00c2143c25b800b098e01ac01281ad07a204fc0be8bd704822c6c05640258a7a11fc5a4846508822f7200cc00b0b9e175c0058e2305ee00bc00c8509000a002c01984c300c600943ca4063801600bc13c81d10182001401981c100360f840ce865d1d8a06dc0758e2500c60f44218808f02fa0c641f5810f0f361e7c3c9868b0f2d023e0448b5711ca231404682db017502364a7891480df0f8430c88dc806709e429e84d1011601bc04d401985ee002c002819d005e131c0088e1502a6142458d8e25175a01ac26080eb1712006418c4025856e243a00cc5ef03a2107c27b80f48017002c49e894d0016006449e401f873a074401940198de6001423685c90bb203ac0058259005e001401285c9003e006413c81d112da023472c812d17890236002808f01d6009400584570862197c56486090cc616fc04685e90562241c10e890c811f123c20b401f805e0014012845701d6002c29e84c704b22de41e18228803300142368025005e00142e4801f0bb20064075808f052e04a40b28b65044e155c0ef408f84f2074200fc025001600bc2638e351c4a03ac29e83a516ca007a03fc5470aa9009617b800b801600bc29e8005004a))) (q (q (ReplayFast.packedGroup 6 0x864c382a5122d007e29a8e7d1c6a134200ecaa7156a1524556401980be08f4190401780020a8200ac001041d002e1ea85b9091210cc542855505f61c0c38287090d1e0a14119863b08361284016802306ae0d0a002c2010a410006002800b002a166c000850712d500060008263000a173c00a84690b3609ec01e800b002e01442f781bd003a007c001849d003209540a482f5004e027414d80c701b20d940a980ef098e237472d816b009608340a1823100be0a04181809f061605e477881ea803f0a4c22380de803b0004002800b002a173c131827b08d200f400b849d00a200742208be6803b0004002800b002a173c131827b08d200f400b81bd0006127400c80510bde17b411d80cb0526071c11586f515d204ec12a840d02920bd4189867d12a9005e00183030aa500560058005000212dc5c184688017000400282630b9e000c2348e430145001600a80050a0e2c4c00a800104c600145748635066609ea002c00b000a000400c80150b9a005c00e849d08d2035c12a8e7d1c7a05245fa82f50252014c0c3401d802a17340008263002e002c0028635072a0cec0698e2b029a035c06180b50032095424e87ff003e0fe430f884d0bbe22d41d683b90be22b240d583dd06061bd409484ab126e00740138020803f001400080150b9a002c00b849d09fa098c31a80d71c56006412a86f5003e0c0c01283ef00a613bc33e8056804b2b244688ab510562a2453d8a95138e16ac16f402189de0794516401f82520f7200bc0150002002c002801904aa397c4a68017003e02740a4802705e9007e00a85cd096e0004131800b0892073400b8469007a00944a680b5000a18d405287ff0b020ccc42684cb075a0ee42f8801f09560afc01c4017804a000400a8263001611240e6894d1cbe001400c8255002e16742f781870eea10dc0438400802f000413180150016112427e8025039a2534002863507a6160456484371cbe02d400c8105024a02a400b83ef004218543484017848e005a012c00500020054131800b089207344a68e5f00320954218846104762dcc14983f3022202bc564814909fa0bd41f7802a803b2b2449b8021004900560008263002a38ac2348e29018e040c2e48061003a000400a80051c5601a41c4401d80020054715846904c638a406381030b92018400080151c5611a41318e29018e040c2e4823b086e000400a8e2b08d2098c71480c702061724002801904760bd412a84610a1e00ba00bcad303ca193a00ac001003200cc00580b50006007400a802709c2014c00b85d50dc61a3c1f6401784120afc2118955145d005600e80010006006400a8033036e005c5698a19009e29ea01cca9f156a2a241868a7a803b00040018019002a00cc5af800b037a005c13180d70afe164c01c83bb0712007435c8068803b000c06b8389004e200423184950bc20e7c37a814d04161084299801d057e224a01cc1bd04c6035c2bf85930006006403186b90a1e095417a803880c7000c0ff80d700dd00ae16180a90056145a019c00b000200540e181bd002e0064039803300c6030c19d86f7068e143c03a8001002a06f4005801700e600cc00183ef004e02d449b85d50dc61b843478de503a20fb415f8a27145e288c2c6842a80c7009c00180b504c61c5c21b84611d8a0e2436486e30d1e0afc092877b160a1df2019c001002e002c00a81bd038601cc00180b5003200cc061833b0dee0d1c28787e500ea2b4c0ff8603126e06bc32580670a5a1492019c003016a098c2c3871708c23b142c98063171e00ca039c53b04c6035c23d81b30afd01c6038801e80df2b4c31f880108c6191c299806f00e30af43ce406f8f12060c60a843a80cf2bb457d8ae715ba20fc5f685b90311018e32781250f861f3c3dd830d0f11015e28b89550bce26e2029c2bf0935013e2d58a6d006f20ac01b88aa80872b4c516883f157a22fc1c382491772094c5d240399786146201bc249177100ce287843704aa0bd4017cbc31b9d009624a80791172322c6df8d771baa0b3c195402187de145a00fc777143100660df8468802f000400585c9002e098c2c3860b08d1005e2e482630ec638a42bf81bd08d100562348000801738a4000400580060006002800106da24f4017853d000a000418c831d060e042424b82810016055428989db00223964113813b02c628d40c8800d01de19241488a5b0ff5002e017853d000a000418c8aeb029e002c2e684b7002a005c3ab84cb1cfa0e14480858e802f00bc0028001063214f40a7800b002a12dc2e682ed063a147c57581e9060e0db410984fd003209e427c81c11cfa089c00b80f705220a3400d836309f6150439f84310252007c1e2821910c5007e1af8219108e2dc44274017896e042409780170a96029c5ec84ff0276052c0858ee300cd006629e84c707fd005629e831d0a3e0c1c084849708ee01c41e4862300aa12bc26f813b00da0ec41da804f177e05bc0ca816b14e2191402582430285002e29e83190a3e2bac1b6850f172605dc00f839d034a015400585df120218340978c1b07d5002e53f805280030014017800b00021134159853d002a1d5c012800500021134017853d001600543ab81c10566147c614839d096e006407280bd07c20d9425e802107721b1a010c0e5089a14f415980370072043401387308033) (ReplayFast.packedGroup 6 0xce29a8033009f0eac7054033802a000c00581ad1cfa014c02783b900bd00760128051005100462a0853500ca15e42838063008e0044019801c80cb150403180470022129c20a40338a1a281460284148023150400583b1076a001c1d58a050606093c01280610472000c28a849300660042023c00b076206b40238e7d0019011e00581ad0ba201940df804680cb005429a804f075615e2027c00b035a000c29a89db1cfa01940d684a508ea2ebc0fd849300021744083804e80cb002c0d68577000607ec29a89db1cfa00041578b69175e03fa031c54100bf14d41e6857c80af0004332403384be22e40198ad516a62c5c598886305aa2362019c5ad159215245958b1105be2172008c9130a92254a005c9cb079e004403089cb079e11dc29a85f300160ec40194053867a003201bc061006d014645c8001179e0aa40e48a5506720a0a01bc015159229b4455882b143201941248ba5006d013e08b8131017d013618e893c808f094449e40338a6e0e82014c001130d005e00080470ec2011c0198727002e00a4023878c805300e423b85d70b26025a00bc017008e1aa4014851f0009005e023873b00a6178402781b7008e0a9400b85d7042e1d2200bc04d008e005c001875a809f01941bf8051009d014e15482a5008e00043ae800305ad0146019800100f62ecc5ce81e703f239147628b7a809f01941bf8033177207d40f9804f09b22d7c669404f9a4a39f4653404d8ba2005c00185d10093011c05f404580060112023c045000600044404045800224aa014c001005100fe00089a2806700e42eb85c5000200cc01585dd134a1442019c0390bae164c01983190ed500e600080dc80670004182402b83aa19aa014c75f0055006613b867e80230ee4502400b8b3614f40058a31099638d42cd8593001a0ebc1c783b30af213c40428192801b001c60d80011c89002e00c800b03760842005c0190c0a00442cf859b0b2616741bf853d0426002c71a84ff027a05040248033045e042c0068029071e0ecc401817d032605ec02640338c0a050411181d9029100662cd84dd002214f41098019045a1614040846b072e38d4003800d028605cc09e806d00720bb44e68045033631b408c851b047a011c10d40198bde14f4263801913ba124200cc03f002214f4019804f0bde131c1cd8019076639f40c940199d4a17bc263839b06d6014473e814b09fe050c04f817d00da066416783750031014673e8148809f3a9471e403f9cb200e60b7813a80673a941d38774804f06fc0d381a3007e19da012c027004a293a013c00312960004152899c804b000418d400b89a217b42d3400980060052002c005000600240138009000a000c01240099342001400180010016237c00484fd00662444440874900a2243c5d089190a8e013c01c886914fe0c74483824508e5013e001804f0da1014600280030016000444087491c4600b446f80330006244448c8b750e0a013e1448b911225002e005802d1c46012a005c9a1001500be00082a512fd002e0198009054a0adc27e800115921d844c089890a8e00bc38187070c2600e443d853d009e17642c9800b12fe190c315869f0ffa25e44bb82e90a5e1afa005c54716fe25dc005834512f1013e2a3845908ae25fc4bc8b7f001500be494848b12f9002601780090097000415b82a50ec100be00480050006000446f82ab0e91002600285d70b8e00b42ca85dd08621b940018033119e193400489191222242448785470d121554583808c8013193446785d70b8e00b42ca85dd08621b940008033001214f42658341005e1bfc3468de5054a26244c08b7512fd00be00082a512f100260028003119e197c32685d70b8e00b42d786e50066002453e8a7514e622742a384890a620b9c07140098006233c32f864d0bae171c01685950bba10c43728009005e149c29884cb114a228c1a0807e805f1b942eb85c7005a193400188cf0cbe00240178271153100be2eb85c7005a1b942d7864d0006233c32f80090a8e09c445182e7005d00261ea800113122aa4456825d0a620b9c0048aae800b0014025800105620a944b4404b91e2000415488de800b000402589890002012c029897f125600cc4b4820f130e013c43d80050a6213f42808981168e232c22b802d12f216ac184404f800225fc019853d0dde14fc0df8e3507a225dc23381d300a10016000804b00a625fc4b48033049a24ac1078987159221ec12a82e30a62013c4c08b470a1210c42288c5b000a00b2027c0010a8e16e402740538002012c4b480331256083c4c38459174226242ee85af0b8a13f44c0881f0a8e21ec027c0f90ad1012e15480011256083c50c803300962844027888f0a7a1bbc29f81bf14120f4423381d31c6a01461df81e0809f00041078a1912560144228802d0b86013c4d08a12809f013c50d40518002083c50c8a1b0b7a2d1c509804f8a8e140450d800100721b346f282ef0591012e000820f143224ac56484591342286c2ee85d9142613f42cc85471db2207c44786f5007214c436786bf0ba6282a01cc531170100ce00089850066285c00182a5122900ce01982a3122900ce0018a1700020aa44c2402f828e038a016c02d12160004152897a805b00040018a0d055225ea015c74305521d1a013c2b9004300040104025922e0ab4011c00111bd)) (q (ReplayFast.packedGroup 5 0x3e003850d12fe29040168489001900260048022801b0004285850d0bba07545b2800f03ce076c0068da4801f36e40f781f91b3239f4670400d9cfa016a005c049000601c2004c26d00020014003853505720a94010804b005e14342ee85d71482233c4c484310b2a00b44bc86d90ce21c02003c00d002a001c001891305720032003c0070016003428384fd00220024007801305d60ba40008bdb0a3e0f92009c5e30002057c4cf86fa80230044218800b001a06b400984b113ee001c2bb8535002e06ec10880b0802f06b40db850d063a00da004c0090019004e0798006801f001c28680610016141c27e881d0a5620b4411882706de0a0c0e480010ff90036003850d001e141c01284fd001a0004556852b152a0dbc02e8986801b003c003850d0a0e009427e800b15a200340018a21005215242e0819f13690036006800b000e143455e85ab158e0f5c2838025001e2b442a484b50b722b4c27e8923000226340e4825d031d003e003850d001e000c0008bce801f001c286805712a50036003850d002211d425684550071001e00b8001002611540058459089e14d40038595099a132c0188353001a083c3f28ad3068206dc2188061127a009c0ff88b900fa0072003c00b0a6a004c22a800f099a132c0188353000e0036001851f1c6d001e29a800f0996002c00984551c2a183426685df089e116400f800d000e169c0308019025e24f40058535099638541318106801b14d400784cb0016004c22a803106a6183426685df089e116400f8061001a169c1bb80aa801f004c22a800b0a6a003c0d384bb0036003c25d84b9002a004c22c8bc10026116416589168037000c28f81c4801f003c00d853509a600f4009844f003e04bc00081068037166c29a89db0026116425b800b008206b401d84b908aa279425d801f025e135c0e880831055004e00d8011002612b423a801f001600cc48f89e5027100ce00d801f061d00c61f484cc8037002c29a8011095a11d423c801f0036132c2ee8031001214d400d84cb068200442568475001611e425883bd003e2b4c018802714f620ac53688ab0b560852018c9010271006e00f84b90976131400d401f8022002c29a8059003e39f4266891f0b36168c2ca8035137e11ba00fce7d00aa007c01885a304fa14340198577009900ce0088059096204b413f800b0a1a06b4010401d8d02010a008c493009e141c02880110906002c29a83b90066011c00e84750fca014a00ec3b9003a0eac28a83b10606001c3114053804a2ab453681b91529007600e80518a1a013e29a804e80670ee41d5857c803b00fc0198535009e002c27e85070039) (ReplayFast.packedGroup 2 0x1400182a900020ab401f8a188003000401f800700060aa42868a41001a286c5928a10800300fc00182ad0002002c330850b0a1a175c35485950e0201ac129802a8007003c01482bf000225a40018008801f00440008989001e0012008c0450011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27519 : (runProg 6 (evenMask 217) (s27519,get4 s27519 0) p27519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s27519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4966 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,(R (R Z5582 u93 93) u117 117),Z1038,Z1038⟩,⟨(R Z2183 u122 122),Z6284,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1341,(R (R Z5673 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2396 u109 109),Z6668,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3672⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5349,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5792 u109 109) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u20 Z2673 20),Z6879,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3881⟩,⟨⟨(R u7 Z725 7),(R (R Z5449 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨(R Z2930 u128 128),(R Z7417 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4831⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4993 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,Z5606,Z1103,Z1103⟩,⟨Z2222,Z6368,Z2222,Z2222⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R (R (R Z5692 u36 36) u100 100) u127 127),Z1393,Z1393⟩,⟨(R (R Z2477 u46 46) u64 64),Z6723,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u28 Z563 28),Z5370,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1663 1),(R (R Z5822 u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2741,(R Z6933 u80 80),Z2741,Z2741⟩,Z4735⟩,⟨⟨(R u1 Z830 1),(R Z5504 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1974,Z6052,Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z7557,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4849⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5020 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z5631 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z6460,Z2255,Z2255⟩,Z3445⟩,⟨⟨Z467,(R Z5277 u109 109),Z467,Z467⟩,⟨(R u28 Z1413 28),(R Z5725 u109 109),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u114 Z2589 114),(R Z6764 u80 80),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3803⟩,⟨⟨Z615,(R Z5395 u109 109),Z615,Z615⟩,⟨Z1712,(R Z5851 u127 127),Z1712,Z1712⟩,⟨Z2825,(R Z7069 u80 80),Z2825,Z2825⟩,Z4782⟩,⟨⟨(R u114 Z909 114),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6124,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u57 Z3033 57),Z7701,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4882 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5055 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5654 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u100 100),Z6576,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3591⟩,⟨⟨Z487,Z5316,Z487,Z487⟩,⟨(R u62 Z1513 62),(R Z5766 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2634,Z6815,Z2634,Z2634⟩,Z3858⟩,⟨⟨Z683,(R Z5424 u93 93),Z683,Z683⟩,⟨(R u103 Z1802 103),Z5906,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2888,Z7225,Z2888,Z2888⟩,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨(R u20 Z976 20),(R (R Z5558 u93 93) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2123 121),Z6212,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7852,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4974 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R (R Z5587 u36 36) u100 100),Z1049,Z1049⟩,⟨(R Z2188 u122 122),(R Z6304 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3320⟩,⟨⟨(R u7 Z339 7),(R Z5230 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5678 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2407,Z6688,Z2407,Z2407⟩,Z3691⟩,⟨⟨Z546,(R (R Z5353 u36 36) u100 100),Z546,Z546⟩,⟨(R u28 Z1607 28),Z5797,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u114 Z2694 114),Z6883,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3885⟩,⟨⟨Z774,(R (R (R Z5453 u36 36) u100 100) u127 127),Z774,Z774⟩,⟨Z1937,Z6008,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z7422 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4836⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4999 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),Z5612,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2236,Z6392,Z2236,Z2236⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R (R Z5255 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R (R (R Z5701 u36 36) u100 100) u127 127),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2491,Z6731,Z2491,Z2491⟩,Z3754⟩,⟨⟨Z576,Z5375,Z576,Z576⟩,⟨(R u1 Z1675 1),(R (R Z5832 u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2774 62),Z6963,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4740⟩,⟨⟨(R u65 Z847 65),(R Z5511 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6068,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7576,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5637 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2271,Z6477,Z2271,Z2271⟩,Z3471⟩,⟨⟨Z473,(R (R Z5288 u109 109) u117 117),Z473,Z473⟩,⟨Z1455,(R Z5734 u117 117),Z1455,Z1455⟩,⟨(R u114 Z2605 114),(R Z6789 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3823⟩,⟨⟨Z623,Z5401,Z623,Z623⟩,⟨(R u114 Z1746 114),Z5866,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2836,Z7123,Z2836,Z2836⟩,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u20 Z926 20),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u103 Z2058 103),Z6148,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z3048 121),Z7719,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z269,(R (R Z5196 u36 36) u100 100),Z269,Z269⟩,⟨(R u121 Z1276 121),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z6592,Z2308,Z2308⟩,Z3611⟩,⟨⟨Z491,(R Z5330 u93 93),Z491,Z491⟩,⟨(R u62 Z1519 62),(R Z5779 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2649,Z6827,Z2649,Z2649⟩,Z3862⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5431 u36 36) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5934,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2902 u64 64),(R Z7303 u80 80),(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R (R (R Z4814 u36 36) u93 93) u100 100)⟩,⟨⟨(R u20 Z980 20),(R (R Z5563 u93 93) u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2157 u46 46),Z6232,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 Z3192 62),Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4979 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5591 u36 36) u100 100),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2196,(R Z6328 u80 80),Z2196,Z2196⟩,Z3333⟩,⟨⟨(R u7 Z343 7),Z5237,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1384,Z1384⟩,⟨(R Z2427 u39 39),Z6708,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3710⟩,⟨⟨Z551,(R (R Z5358 u36 36) u100 100),Z551,Z551⟩,⟨(R u28 Z1618 28),(R Z5812 u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2722,Z6895,Z2722,Z2722⟩,(R Z4105 u117 117)⟩,⟨⟨Z781,(R Z5477 u117 117),Z781,Z781⟩,⟨Z1954,Z6024,Z1954,Z1954⟩,⟨(R u57 Z2948 57),(R Z7458 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5007,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5617 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,Z3390⟩,⟨⟨(R u65 Z431 65),(R Z5260 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5705 u36 36) u100 100),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6744,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3760⟩,⟨⟨(R Z594 u80 80),Z5380,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5837 u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2787 62),Z7032,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4749⟩,⟨⟨(R u65 Z854 65),(R Z5516 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6092,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z3019 57),Z7621,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4866⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z5038 u117 117),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1223,(R Z5646 u127 127),Z1223,Z1223⟩,⟨Z2278,Z6500,Z2278,Z2278⟩,Z3519⟩,⟨⟨Z479,(R Z5308 u117 117),Z479,Z479⟩,⟨Z1464,(R Z5748 u117 117),Z1464,Z1464⟩,⟨(R (R u114 Z2611 114) u122 122),Z6803,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3828⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5415,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u114 Z1758 114),(R (R Z5870 u117 117) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2850 u39 39),Z7158,(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R Z4791 u109 109)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5541 u93 93) u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6172,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3071,Z7731,Z3071,Z3071⟩,Z4921⟩⟩,⟨⟨⟨Z292,(R Z5204 u117 117),Z292,Z292⟩,⟨(R u28 Z1300 28),(R (R Z5663 u36 36) u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2318 u46 46),Z6620,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3642⟩,⟨⟨Z515,(R (R Z5340 u36 36) u100 100),Z515,Z515⟩,⟨Z1557,(R Z5783 u117 117),Z1557,Z1557⟩,⟨Z2660,Z6857,Z2660,Z2660⟩,Z3873⟩,⟨⟨(R u7 Z710 7),(R Z5439 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1888,Z5960,Z1888,Z1888⟩,⟨Z2914,Z7327,Z2914,Z2914⟩,(R Z4819 u93 93)⟩,⟨⟨(R u20 Z986 20),(R (R Z5568 u93 93) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2164,Z6248,Z2164,Z2164⟩,(R u126 Z3207 126),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4989,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5596 u36 36) u100 100),Z1079,Z1079⟩,⟨Z2207,(R Z6348 u80 80),Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u1 Z392 1),Z5245,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),(R (R Z5688 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2459,Z6715,Z2459,Z2459⟩,Z3716⟩,⟨⟨Z557,(R (R (R Z5362 u36 36) u100 100) u127 127),Z557,Z557⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5818 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2732,Z6919,Z2732,Z2732⟩,Z4595⟩,⟨⟨Z811,(R (R Z5487 u109 109) u127 127),Z811,Z811⟩,⟨Z1968,Z6040,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z7498,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4845 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5013 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5624 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6436,Z2248,Z2248⟩,Z3425⟩,⟨⟨Z453,Z5266,Z453,Z453⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5713 u117 117),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6751,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3786⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5388,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1701 65),(R Z5847 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z7054,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4771⟩,⟨⟨(R u20 Z875 20),(R (R Z5520 u93 93) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6104,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z3029 57),Z7630,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4871⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R Z5050 u127 127),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),Z5650,(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2287,Z6524,Z2287,Z2287⟩,Z3550⟩,⟨⟨Z483,(R Z5312 u127 127),Z483,Z483⟩,⟨(R u62 Z1504 62),Z5754,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2623,Z6811,Z2623,Z2623⟩,Z3833⟩,⟨⟨Z654,(R Z5420 u93 93),Z654,Z654⟩,⟨(R (R Z1787 u36 36) u39 39),Z5890,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2878,Z7168,Z2878,Z2878⟩,Z4796⟩,⟨⟨(R u20 Z971 20),(R (R Z5551 u93 93) u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7844,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,Z4927⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5209,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5669 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),Z6644,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3651⟩,⟨⟨Z523,(R Z5344 u109 109),Z523,Z523⟩,⟨Z1574,(R Z5787 u127 127),Z1574,Z1574⟩,⟨Z2664,Z6870,Z2664,Z2664⟩,Z3877⟩,⟨⟨(R u7 Z719 7),(R (R Z5444 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1897 u39 39),Z5976,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R Z2925 u128 128),(R Z7410 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4827⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z5578 u93 93),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z2173,Z6268,Z2173,Z2173⟩,Z3230,(R Z4951 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4968 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1044,Z1044⟩,⟨(R Z2185 u122 122),Z6288,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z5225 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1346 28),(R (R Z5675 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,Z3675⟩,⟨⟨(R Z543 u67 67),Z5350,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5793 u109 109),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u20 Z2675 20),Z6880,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3882⟩,⟨⟨Z770,(R (R (R Z5450 u36 36) u100 100) u117 117),Z770,Z770⟩,⟨Z1927,Z5996,Z1927,Z1927⟩,⟨(R u57 Z2938 57),(R Z7418 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z5608,Z1105,Z1105⟩,⟨Z2224,Z6376,Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R (R Z5251 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1395 28),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6725,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R u28 Z565 28),Z5371,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1666 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2744,(R Z6942 u80 80),Z2744,Z2744⟩,(R Z4737 u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5505 u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1975,Z6056,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7563,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4850⟩⟩,⟨⟨⟨Z87,(R Z5021 u109 109),Z87,Z87⟩,⟨(R u7 Z1149 7),Z5633,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,Z6468,Z2258,Z2258⟩,Z3458⟩,⟨⟨Z469,Z5283,Z469,Z469⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5728 u109 109) u117 117),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u114 Z2590 114),Z6766,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3805⟩,⟨⟨Z618,(R (R Z5396 u109 109) u127 127),Z618,Z618⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5852 u127 127),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2826,(R Z7078 u80 80),Z2826,Z2826⟩,Z4784⟩,⟨⟨(R u114 Z910 114),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z2053 u36 36) u39 39),Z6128,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u57 Z3034 57),Z7702,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4887⟩⟩,⟨⟨⟨Z247,(R Z5056 u127 127),Z247,Z247⟩,⟨(R u121 Z1265 121),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2293 u100 100),Z6580,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3595⟩,⟨⟨Z488,Z5320,Z488,Z488⟩,⟨(R u62 Z1515 62),Z5769,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2635,Z6816,Z2635,Z2635⟩,Z3859⟩,⟨⟨Z696,(R Z5426 u93 93),Z696,Z696⟩,⟨(R u103 Z1803 103),Z5918,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2894,Z7244,Z2894,Z2894⟩,(R Z4809 u117 117)⟩,⟨⟨(R u20 Z977 20),(R (R Z5559 u93 93) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2125 121),Z6216,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4975 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5588 u36 36) u100 100),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2189,(R Z6308 u80 80),Z2189,Z2189⟩,Z3322⟩,⟨⟨(R u7 Z340 7),(R (R Z5231 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1378,Z1378⟩,⟨Z2413,Z6689,Z2413,Z2413⟩,Z3696⟩,⟨⟨Z547,(R (R Z5354 u36 36) u100 100),Z547,Z547⟩,⟨(R u28 Z1611 28),Z5799,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2697,Z6887,Z2697,Z2697⟩,Z3973⟩,⟨⟨Z776,Z5455,Z776,Z776⟩,⟨(R Z1949 u46 46),Z6012,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2943 57),(R Z7440 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5000 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R Z5613 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,Z6400,Z2238,Z2238⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R (R Z5256 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R Z2501 u128 128),Z6732,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3755⟩,⟨⟨Z581,Z5377,Z581,Z581⟩,⟨(R u1 Z1677 1),(R (R Z5833 u109 109) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2780 62),Z6969,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4741⟩,⟨⟨(R u65 Z849 65),(R Z5512 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6076,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7584,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4860 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5031 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z1195 20),(R Z5643 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2272,Z6484,Z2272,Z2272⟩,Z3472⟩,⟨⟨Z476,(R Z5294 u117 117),Z476,Z476⟩,⟨Z1458,Z5736,Z1458,Z1458⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6791 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3824⟩,⟨⟨Z625,Z5410,Z625,Z625⟩,⟨(R u114 Z1755 114),(R Z5867 u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2840,Z7127,Z2840,Z2840⟩,Z4788⟩,⟨⟨Z943,(R (R Z5534 u93 93) u109 109),Z943,Z943⟩,⟨(R u103 Z2059 103),Z6152,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z3058 121),Z7723,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨Z270,Z5197,Z270,Z270⟩,⟨(R u121 Z1277 121),(R (R Z5660 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6596,Z2310,Z2310⟩,Z3613⟩,⟨⟨Z492,(R Z5333 u93 93),Z492,Z492⟩,⟨(R u62 Z1520 62),Z5780,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2652,Z6828,Z2652,Z2652⟩,Z3863⟩,⟨⟨(R Z703 u94 94),(R Z5435 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,Z5942,Z1871,Z1871⟩,⟨(R Z2904 u64 64),Z7320,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R Z4815 u93 93)⟩,⟨⟨(R u20 Z982 20),(R (R Z5564 u93 93) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2159 u46 46),(R Z6236 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4981,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5593 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2198,(R Z6332 u80 80),Z2198,Z2198⟩,Z3335⟩,⟨⟨(R u7 Z344 7),Z5240,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1385,Z1385⟩,⟨(R u103 Z2432 103),Z6712,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3712⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1623 28),(R (R Z5813 u117 117) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2723,Z6896,Z2723,Z2723⟩,(R Z4393 u93 93)⟩,⟨⟨Z782,(R Z5480 u127 127),Z782,Z782⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z7483 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4841 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5008 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z5620,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z6424,Z2243,Z2243⟩,Z3415⟩,⟨⟨Z436,Z5261,Z436,Z436⟩,⟨(R u28 Z1406 28),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6747,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3761⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5381 u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5843 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),Z7035,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4750 u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5517 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6093,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3020 57),Z7625,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5041 u127 127),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5647 u117 117),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2280,Z6508,Z2280,Z2280⟩,Z3521⟩,⟨⟨Z480,(R (R Z5309 u117 117) u127 127),Z480,Z480⟩,⟨Z1469,(R (R Z5749 u117 117) u127 127),Z1469,Z1469⟩,⟨(R (R u114 Z2612 114) u122 122),Z6804,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3829⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5417 u127 127),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R Z1760 u100 100),(R (R Z5871 u117 117) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2851 u39 39),Z7163,(R Z2851 u39 39),(R Z2851 u39 39)⟩,Z4792⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5544 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2083,(R Z6176 u80 80),Z2083,Z2083⟩,⟨(R u28 Z3091 28),Z7732,(R u28 Z3091 28),(R u28 Z3091 28)⟩,Z4922⟩⟩,⟨⟨⟨Z293,Z5205,Z293,Z293⟩,⟨(R u28 Z1302 28),(R (R Z5665 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2320 u46 46),Z6628,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3644⟩,⟨⟨Z518,Z5341,Z518,Z518⟩,⟨Z1560,(R Z5784 u117 117),Z1560,Z1560⟩,⟨Z2661,Z6858,Z2661,Z2661⟩,Z3874⟩,⟨⟨(R u7 Z713 7),Z5441,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1893 u39 39),Z5964,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2917,Z7331,Z2917,Z2917⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z5570 u93 93),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z2166,Z6252,Z2166,Z2166⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4990 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1088,Z1088⟩,⟨Z2210,Z6352,Z2210,Z2210⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R (R Z5247 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2463,(R Z6716 u80 80),Z2463,Z2463⟩,Z3719⟩,⟨⟨(R u28 Z558 28),Z5363,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5819 u109 109) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5499 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1971,(R Z6044 u80 80),Z1971,Z1971⟩,⟨(R u121 Z2958 121),Z7499,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5625 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z6440,Z2249,Z2249⟩,Z3427⟩,⟨⟨Z456,(R Z5267 u127 127),Z456,Z456⟩,⟨(R u28 Z1410 28),Z5714,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6759,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3787⟩,⟨⟨Z599,(R Z5389 u127 127),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z5848 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7055,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u114 Z897 114),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 Z2024 103),Z6108,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3030 57),Z7631,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5051 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5651 u127 127),Z1235,Z1235⟩,⟨(R Z2289 u100 100),Z6525,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3564⟩,⟨⟨Z484,(R Z5313 u93 93),Z484,Z484⟩,⟨(R u62 Z1507 62),Z5756,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2625,Z6812,Z2625,Z2625⟩,Z3837⟩,⟨⟨Z657,(R Z5421 u93 93),Z657,Z657⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5894 u80 80),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2881,Z7175,Z2881,Z2881⟩,Z4797⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R Z5552 u93 93),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u121 Z2112 121),Z6192,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7847,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5210 u36 36) u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5670 u36 36) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z6652,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663⟩,⟨⟨Z529,Z5345,Z529,Z529⟩,⟨Z1577,(R Z5788 u127 127),Z1577,Z1577⟩,⟨Z2665,Z6872,Z2665,Z2665⟩,Z3878⟩,⟨⟨(R u7 Z720 7),(R (R Z5445 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z1898 103),Z5977,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R Z2926 u128 128),(R Z7411 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4828⟩,⟨⟨Z1023,(R Z5579 u93 93),Z1023,Z1023⟩,⟨Z2175,Z6272,Z2175,Z2175⟩,Z3231,(R Z4952 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4971 u93 93) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R Z5585 u93 93) u127 127),Z1046,Z1046⟩,⟨(R Z2186 u122 122),Z6292,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3318⟩,⟨⟨(R u7 Z336 7),(R (R Z5227 u93 93) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1347 28),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2402,Z6680,Z2402,Z2402⟩,Z3689⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5351 u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5794 u109 109),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u20 Z2684 20),Z6881,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3883⟩,⟨⟨Z771,(R (R Z5451 u36 36) u100 100),Z771,Z771⟩,⟨Z1928,Z6000,Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7420 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4995 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5609 u109 109),Z1108,Z1108⟩,⟨Z2228,Z6380,Z2228,Z2228⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R (R Z5253 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z5699 u36 36) u100 100),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2481,Z6726,Z2481,Z2481⟩,Z3738⟩,⟨⟨(R u28 Z566 28),Z5373,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1672 1),(R Z5829 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2745,Z6957,Z2745,Z2745⟩,Z4738⟩,⟨⟨(R u65 Z843 65),(R Z5508 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1976,Z6057,Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z7564,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z5634 u117 117),Z1182,Z1182⟩,⟨Z2261,Z6472,Z2261,Z2261⟩,Z3469⟩,⟨⟨Z470,(R Z5284 u127 127),Z470,Z470⟩,⟨Z1449,(R Z5729 u109 109),Z1449,Z1449⟩,⟨(R u114 Z2596 114),Z6767,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3806⟩,⟨⟨Z620,Z5398,Z620,Z620⟩,⟨Z1743,(R Z5864 u117 117),Z1743,Z1743⟩,⟨Z2827,(R Z7081 u80 80),Z2827,Z2827⟩,(R Z4785 u93 93)⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2054 u39 39),Z6136,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z3046 121),Z7708,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4888 u127 127)⟩⟩,⟨⟨⟨Z267,Z5193,Z267,Z267⟩,⟨(R u121 Z1270 121),(R (R Z5656 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2294 u100 100),Z6584,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3609⟩,⟨⟨Z489,Z5325,Z489,Z489⟩,⟨(R u62 Z1516 62),Z5771,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2643,Z6817,Z2643,Z2643⟩,Z3860⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5427 u93 93) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,Z5926,Z1805,Z1805⟩,⟨(R Z2899 u64 64),(R Z7293 u80 80),(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4811⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R (R Z5561 u93 93) u109 109),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z2131 u109 109),Z6224,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u62 (R u57 Z3130 57) 62),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4977 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5589 u36 36) u100 100),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2190,(R Z6316 u80 80),Z2190,Z2190⟩,Z3326⟩,⟨⟨(R u7 Z341 7),(R Z5233 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1379,Z1379⟩,⟨(R Z2423 u39 39),Z6692,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3707⟩,⟨⟨Z548,(R (R (R Z5355 u36 36) u100 100) u109 109),Z548,Z548⟩,⟨(R u28 Z1612 28),Z5800,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u114 Z2703 114),Z6888,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3975⟩,⟨⟨Z777,Z5462,Z777,Z777⟩,⟨(R Z1950 u46 46),Z6016,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2945 57),(R Z7441 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5001 u36 36) u100 100) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),Z5615,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,Z6404,Z2239,Z2239⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5257 u36 36) u100 100) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6733 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3756⟩,⟨⟨Z587,(R Z5378 u117 117),Z587,Z587⟩,⟨(R u1 Z1678 1),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),Z6990,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4746⟩,⟨⟨(R u65 Z851 65),(R (R Z5513 u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6080,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7586,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4863⟩⟩,⟨⟨⟨Z141,(R (R Z5032 u109 109) u117 117),Z141,Z141⟩,⟨(R u20 Z1200 20),Z5644,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2274,Z6488,Z2274,Z2274⟩,Z3500⟩,⟨⟨Z477,Z5296,Z477,Z477⟩,⟨Z1459,(R Z5746 u127 127),Z1459,Z1459⟩,⟨(R (R u114 Z2608 114) u122 122),Z6793,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3826⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5413 u117 117),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1756,(R Z5868 u127 127),Z1756,Z1756⟩,⟨(R Z2848 u39 39),Z7146,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4789⟩,⟨⟨Z958,(R Z5537 u93 93),Z958,Z958⟩,⟨(R u103 Z2064 103),Z6160,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z3059 121),Z7727,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4901⟩⟩,⟨⟨⟨Z271,Z5198,Z271,Z271⟩,⟨Z1288,(R (R Z5661 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2313,Z6600,Z2313,Z2313⟩,Z3620⟩,⟨⟨Z493,(R Z5338 u93 93),Z493,Z493⟩,⟨Z1553,Z5781,Z1553,Z1553⟩,⟨Z2655,Z6835,Z2655,Z2655⟩,Z3866⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5436,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1876,Z5950,Z1876,Z1876⟩,⟨Z2908,Z7324,Z2908,Z2908⟩,(R Z4816 u93 93)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R Z2161 u46 46),Z6240,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 Z3197 126),(R Z4944 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4983 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1077,Z1077⟩,⟨Z2200,(R Z6333 u80 80),Z2200,Z2200⟩,Z3337⟩,⟨⟨Z387,(R Z5243 u117 117),Z387,Z387⟩,⟨Z1386,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1386,Z1386⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6713,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R u28 Z554 28),(R (R Z5360 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5815 u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2729,Z6897,Z2729,Z2729⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z783,(R Z5483 u109 109),Z783,Z783⟩,⟨Z1961,Z6032,Z1961,Z1961⟩,⟨(R u121 Z2955 121),(R Z7487 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5009,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5621 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z6428,Z2245,Z2245⟩,Z3422⟩,⟨⟨Z440,(R Z5264 u117 117),Z440,Z440⟩,⟨(R u28 Z1407 28),(R (R (R Z5707 u36 36) u100 100) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2518 57),Z6748,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨(R Z596 u92 92),(R Z5382 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1695 65),Z5845,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7038 u80 80),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z4768⟩,⟨⟨Z859,(R Z5518 u93 93),Z859,Z859⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6095,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z3021 57),Z7627,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5047 u117 117),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5648 u117 117),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2281,Z6512,Z2281,Z2281⟩,Z3522⟩,⟨⟨Z481,Z5310,Z481,Z481⟩,⟨Z1470,(R Z5752 u127 127),Z1470,Z1470⟩,⟨Z2613,Z6806,Z2613,Z2613⟩,Z3830⟩,⟨⟨Z652,(R Z5418 u93 93),Z652,Z652⟩,⟨Z1765,(R Z5872 u127 127),Z1765,Z1765⟩,⟨(R u103 Z2857 103),Z7166,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4794⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5549 u93 93),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2086 57),Z6180,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z7791,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4924⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5206,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1313,(R (R Z5667 u36 36) u100 100),Z1313,Z1313⟩,⟨(R u126 Z2386 126),Z6632,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨Z519,Z5342,Z519,Z519⟩,⟨Z1566,(R (R Z5785 u117 117) u127 127),Z1566,Z1566⟩,⟨Z2662,Z6867,Z2662,Z2662⟩,Z3875⟩,⟨⟨(R u7 Z714 7),(R Z5442 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1894 u39 39),Z5968,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2920,Z7349,Z2920,Z2920⟩,(R Z4823 u93 93)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R (R Z5571 u93 93) u127 127),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z2167,Z6260,Z2167,Z2167⟩,Z3228,Z4949⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4991 u36 36) u100 100),Z35,Z35⟩,⟨Z1098,Z5598,Z1098,Z1098⟩,⟨Z2212,Z6356,Z2212,Z2212⟩,Z3353⟩,⟨⟨(R u1 Z404 1),(R (R Z5248 u36 36) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1391 u92 92),(R (R Z5690 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2472,Z6718,Z2472,Z2472⟩,Z3722⟩,⟨⟨(R u28 Z560 28),Z5366,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5820 u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2738,Z6928,Z2738,Z2738⟩,(R Z4707 u127 127)⟩,⟨⟨(R u1 Z823 1),Z5501,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1972,Z6045,Z1972,Z1972⟩,⟨(R u121 Z2959 121),Z7508,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5018,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z5627 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,Z6448,Z2252,Z2252⟩,Z3430⟩,⟨⟨Z459,(R Z5273 u117 117),Z459,Z459⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5715,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u121 Z2547 121),Z6760,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨Z606,(R Z5392 u109 109),Z606,Z606⟩,⟨(R u65 Z1704 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7064,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u114 Z899 114),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z2030,(R Z6112 u80 80),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z7632,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5652 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2290 u100 100),Z6532,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3570⟩,⟨⟨Z485,Z5314,Z485,Z485⟩,⟨(R u62 Z1509 62),Z5759,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2630,Z6813,Z2630,Z2630⟩,Z3839⟩,⟨⟨Z663,(R Z5422 u93 93),Z663,Z663⟩,⟨(R (R Z1790 u36 36) u39 39),Z5898,(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨Z2882,(R Z7189 u80 80),Z2882,Z2882⟩,(R Z4798 u127 127)⟩,⟨⟨(R u20 Z973 20),(R (R Z5555 u93 93) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7849,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,Z4932⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5221 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5671 u36 36) u100 100) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 Z2393 126),Z6656,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3665⟩,⟨⟨Z535,Z5347,Z535,Z535⟩,⟨Z1578,(R Z5789 u109 109),Z1578,Z1578⟩,⟨Z2666,Z6874,Z2666,Z2666⟩,Z3879⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5980,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R Z2928 u128 128),(R Z7415 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4829⟩,⟨⟨Z1027,(R (R Z5580 u93 93) u127 127),Z1027,Z1027⟩,⟨Z2177,Z6276,Z2177,Z2177⟩,(R Z3232 u64 64),(R (R Z4954 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4972 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1047,(R (R Z5586 u93 93) u127 127),Z1047,Z1047⟩,⟨(R Z2187 u122 122),(R Z6300 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R Z5228 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),(R (R Z5677 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2404,Z6684,Z2404,Z2404⟩,Z3690⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5352 u36 36) u100 100),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1606,(R (R Z5795 u109 109) u127 127),Z1606,Z1606⟩,⟨(R u114 Z2693 114),Z6882,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3884⟩,⟨⟨Z773,(R (R Z5452 u36 36) u100 100),Z773,Z773⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z7421 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4997 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5610,Z1114,Z1114⟩,⟨Z2230,Z6384,Z2230,Z2230⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),(R (R Z5700 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2482,Z6729,Z2482,Z2482⟩,Z3739⟩,⟨⟨Z574,(R Z5374 u109 109),Z574,Z574⟩,⟨(R u1 Z1674 1),(R (R Z5831 u109 109) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2772,Z6960,Z2772,Z2772⟩,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6060,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7574,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4857⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1189 20),Z5636,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2269,Z6476,Z2269,Z2269⟩,Z3470⟩,⟨⟨Z472,(R Z5287 u109 109),Z472,Z472⟩,⟨Z1450,(R Z5730 u109 109),Z1450,Z1450⟩,⟨(R u114 Z2602 114),(R Z6788 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3820⟩,⟨⟨Z621,(R Z5399 u117 117),Z621,Z621⟩,⟨(R u114 Z1744 114),(R (R Z5865 u117 117) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2830,Z7094,Z2830,Z2830⟩,Z4786⟩,⟨⟨(R u20 Z921 20),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z2055 u36 36) u39 39),Z6144,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u121 Z3047 121),Z7714,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4898 u117 117)⟩⟩,⟨⟨⟨Z268,Z5195,Z268,Z268⟩,⟨(R u121 Z1271 121),(R (R Z5658 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2306,Z6588,Z2306,Z2306⟩,Z3610⟩,⟨⟨Z490,(R (R (R Z5328 u36 36) u93 93) u100 100),Z490,Z490⟩,⟨(R u62 Z1518 62),Z5772,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2646,Z6825,Z2646,Z2646⟩,Z3861⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5430 u93 93) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u103 Z1808 103),Z5930,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2900 u64 64),(R Z7294 u80 80),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4812 u127 127)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4940 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4978 u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2194,(R Z6324 u80 80),Z2194,Z2194⟩,Z3328⟩,⟨⟨(R u7 Z342 7),(R (R Z5235 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1381,Z1381⟩,⟨(R Z2425 u39 39),Z6704,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3708⟩,⟨⟨(R u28 Z549 28),(R (R Z5356 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1614,(R Z5810 u127 127),Z1614,Z1614⟩,⟨(R (R Z2717 u84 84) u100 100),Z6893,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4077⟩,⟨⟨Z779,(R Z5473 u109 109),Z779,Z779⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7457 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5005,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5616 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,Z3388⟩,⟨⟨(R u65 Z430 65),Z5258,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1404 28),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6743,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3759⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5379,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),(R (R Z5836 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2786 62),Z7031,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4748⟩,⟨⟨(R u65 Z853 65),(R Z5514 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6084,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z3018,Z7616,Z3018,Z3018⟩,Z4865⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5034 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1206,Z5645,Z1206,Z1206⟩,⟨Z2275,Z6492,Z2275,Z2275⟩,Z3501⟩,⟨⟨Z478,(R Z5307 u117 117),Z478,Z478⟩,⟨Z1461,(R Z5747 u117 117),Z1461,Z1461⟩,⟨(R (R u114 Z2610 114) u122 122),Z6801,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3827⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5414 u117 117) u127 127),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u114 Z1757 114),(R Z5869 u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2849 u39 39),Z7147,(R Z2849 u39 39),(R Z2849 u39 39)⟩,Z4790⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5538 u93 93) u117 117),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2070,Z6168,Z2070,Z2070⟩,⟨(R u121 Z3060 121),Z7728,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4903 u127 127)⟩⟩,⟨⟨⟨Z290,Z5201,Z290,Z290⟩,⟨(R u28 Z1291 28),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2316 u46 46),Z6604,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3633⟩,⟨⟨Z514,(R (R Z5339 u93 93) u127 127),Z514,Z514⟩,⟨Z1554,(R Z5782 u127 127),Z1554,Z1554⟩,⟨Z2657,Z6837,Z2657,Z2657⟩,Z3868⟩,⟨⟨(R u7 Z707 7),Z5438,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨Z2911,Z7326,Z2911,Z2911⟩,(R (R Z4818 u93 93) u109 109)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R Z5567 u93 93),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z2162 u46 46),Z6244,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 Z3198 126),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4987 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1078,(R (R Z5595 u36 36) u100 100),Z1078,Z1078⟩,⟨Z2206,(R Z6340 u80 80),Z2206,Z2206⟩,Z3341⟩,⟨⟨(R u1 Z389 1),Z5244,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u28 Z556 28),(R (R Z5361 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5816 u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2731,Z6918,Z2731,Z2731⟩,(R (R Z4495 u36 36) u100 100)⟩,⟨⟨Z784,(R (R Z5484 u109 109) u117 117),Z784,Z784⟩,⟨Z1963,Z6036,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z7496,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5623,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,Z6432,Z2246,Z2246⟩,Z3424⟩,⟨⟨Z452,Z5265,Z452,Z452⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5710,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6749 u80 80),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3763⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5386 u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1700 65),(R Z5846 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),Z7048,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4770 u93 93)⟩,⟨⟨Z864,(R Z5519 u93 93),Z864,Z864⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6100,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z3022 57),Z7628,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4869⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5048,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5649 u117 117) u127 127),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2284,Z6516,Z2284,Z2284⟩,Z3531⟩,⟨⟨Z482,(R Z5311 u127 127),Z482,Z482⟩,⟨Z1472,(R Z5753 u109 109),Z1472,Z1472⟩,⟨Z2619,Z6807,Z2619,Z2619⟩,Z3831⟩,⟨⟨Z653,(R (R (R Z5419 u36 36) u93 93) u100 100),Z653,Z653⟩,⟨Z1779,Z5878,Z1779,Z1779⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7167,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4795 u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5550 u93 93) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7843,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5208 u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1322,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z6636,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨Z522,Z5343,Z522,Z522⟩,⟨Z1568,Z5786,Z1568,Z1568⟩,⟨Z2663,Z6869,Z2663,Z2663⟩,Z3876⟩,⟨⟨(R u7 Z716 7),(R (R Z5443 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1895 u39 39),(R Z5972 u80 80),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2923,Z7392,Z2923,Z2923⟩,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R u20 Z989 20),(R (R Z5577 u93 93) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,Z3229,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4992 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,Z5601,Z1102,Z1102⟩,⟨Z2219,Z6360,Z2219,Z2219⟩,Z3355⟩,⟨⟨(R u1 Z405 1),(R (R Z5249 u36 36) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u92 92),(R (R Z5691 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6720,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R u28 Z562 28),(R Z5369 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1659,(R Z5821 u109 109),Z1659,Z1659⟩,⟨Z2740,(R Z6932 u80 80),Z2740,Z2740⟩,Z4734⟩,⟨⟨(R u1 Z828 1),(R Z5502 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1973,Z6048,Z1973,Z1973⟩,⟨(R u121 Z2960 121),Z7553,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4848 u36 36) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5019,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5630 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6452,Z2254,Z2254⟩,Z3443⟩,⟨⟨Z462,Z5275,Z462,Z462⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5717 u109 109),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u121 Z2548 121),Z6762,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨Z609,(R (R Z5393 u109 109) u117 117),Z609,Z609⟩,⟨Z1706,Z5850,Z1706,Z1706⟩,⟨(R u126 Z2818 126),(R Z7068 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4781⟩,⟨⟨(R u114 Z908 114),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨(R u57 Z3032 57),Z7682,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5053 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5653 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2291,Z6572,Z2291,Z2291⟩,Z3589⟩,⟨⟨Z486,(R (R Z5315 u36 36) u100 100),Z486,Z486⟩,⟨(R u62 Z1510 62),(R Z5761 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2632,Z6814,Z2632,Z2632⟩,Z3854⟩,⟨⟨(R Z678 u46 46),(R (R Z5423 u93 93) u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1791 u39 39),Z5902,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2884,(R Z7198 u80 80),Z2884,Z2884⟩,Z4800⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R Z5557 u93 93),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u121 Z2119 121),Z6208,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,Z7851,Z3124,Z3124⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5222 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z5672 u36 36) u100 100) u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),Z6664,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3670⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5348 u117 117),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1579,(R Z5791 u109 109),Z1579,Z1579⟩,⟨Z2671,Z6878,Z2671,Z2671⟩,Z3880⟩,⟨⟨(R u7 Z723 7),(R (R Z5447 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z5984,Z1924,Z1924⟩,⟨(R Z2929 u128 128),(R Z7416 u80 80),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4830 u109 109)⟩,⟨⟨Z1032,(R (R Z5581 u93 93) u117 117),Z1032,Z1032⟩,⟨Z2180,Z6280,Z2180,Z2180⟩,(R Z3233 u64 64),(R Z4962 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27519 ok27519)
