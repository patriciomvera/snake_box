import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s36856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 1144040757645852683) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 981894675970048072) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 7453376395475658784780) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 80999653353768227677749252) (lf 3440973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 1008889886126374936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 1117015860944044118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093896) (lf 5903651740395191353366) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 7527109346167288709164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448841) (lf 909811795379175450) (lf 5436448841) (lf 5436448841)) (node (lf 1007667) (lf 8560226083593100328986) (lf 1007667) (lf 1007667))) (node (node (lf 18143888236565) (lf 1008911876090232843) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 1035930175722389562) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449651839000) (lf 7674512144379207122956) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 140204310388959) (lf 936849888971980842) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 9150359763266782461976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115943859833552900) (lf 1144024264971419720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134568226422340206628) (lf 7674521155976508391444) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 139271) (lf 3277145) (lf 139271) (lf 139271)) (node (lf 11068532859376786292748) (lf 7379535384781250838556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 9372063002007264231514) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723052202) (lf 7674638250666331865110) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 85772108734610) (lf 864774695634010123) (lf 85772108734610) (lf 85772108734610)) (node (lf 12550824083) (lf 900814490185564204) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 1103489671851704356) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040053) (lf 909828290536620064) (lf 2040053) (lf 2040053))) (node (node (lf 121506572230797) (lf 1035940071326973963) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 9150620990736868098106) (lf 12953575611) (lf 12953575611)) (node (lf 120410684874907) (lf 828747003226963980) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 15235080355) (lf 864774697110732824) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 1008918473428697164) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777063) (lf 7674566191972782178324) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695883) (lf 3539297) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 8043681221830785957916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1103478675124649996) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 7305631313796454940698) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910037) (lf 1116978478823964700) (lf 1677910037) (lf 1677910037)) (node (lf 12819161239) (lf 981879283478380588) (lf 12819161239) (lf 12819161239)) (node (lf 1531270608053633044) (lf 1103509463866605616) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775456441) (lf 7231916400593078714404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375612447) (lf 119852807929867) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751483038) (lf 1144019866924777536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451415) (lf 7453205258689818394636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 1071971072872398928) (lf 3162383) (lf 3162383)))) (node (node (node (lf 109961364504708) (lf 3195205) (lf 109961364504708) (lf 109961364504708)) (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1117012562409111636) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274597) (lf 8560081965106489327636) (lf 7047274597) (lf 7047274597))) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 1008892084881113116) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 1103490770289606676) (lf 6375989319) (lf 6375989319)) (node (lf 7449747505) (lf 7453277323980437848090) (lf 7449747505) (lf 7449747505))) (node (node (lf 85232590957989897410068490) (lf 900822189384204346) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 900822185693216826) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885321) (lf 1103503968455868496) (lf 8120885321) (lf 8120885321)) (node (lf 2007277) (lf 828759099599880230) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 1117012562409111563) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 9150620994035402981440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1144037465621479582) (lf 7674611223571009454092) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 8560289163674697580624) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 548871) (lf 548871)) (node (lf 106113677893785) (lf 7379400274593406222360) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161633475) (lf 1117002666804428872) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214430625952) (lf 7674755338759085572108) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234467) (lf 1116976278525476888) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 139646433263702) (lf 13893214411) (lf 13893214411)) (node (lf 136355080093896) (lf 7674539171474529533974) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 9150422824656682041388) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436416017) (lf 792721503602212896) (lf 5436416017) (lf 5436416017)) (node (lf 13651140118577370775602) (lf 8191093047033168429088) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10477894764999764770828) (lf 1144019866924613643) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559197) (lf 102261292974138) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844703002650) (lf 6272568601973985820684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153061708850118846) (lf 7674755355251759988778) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1597587) (lf 3440941) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 7527109335172172431384) (lf 2617548835) (lf 2617548835)) (node (lf 112163609419970) (lf 981896874993287244) (lf 112163609419970) (lf 112163609419970)) (node (lf 1892455) (lf 828747003763834900) (lf 1892455) (lf 1892455))) (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 7527136358968959959068) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 9371981940512506298464) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893029) (lf 1044936278686892054) (lf 893029) (lf 893029))) (node (node (lf 1237015) (lf 1143997876691730443) (lf 1237015) (lf 1237015)) (node (lf 169328146415636) (lf 9371864818334892130348) (lf 169328146415636) (lf 169328146415636)) (node (lf 5839167571) (lf 1044925281758674980) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 7453340377673756033056) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682637) (lf 5772050443) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 8043681241621995257920) (lf 12953575599) (lf 12953575599)) (node (lf 990912328639266970) (lf 7453178237092054122508) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 1044942878038360132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 9150449835259330035736) (lf 303139) (lf 303139)) (node (lf 1035941177416278210) (lf 1144026463994675276) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 127008828350631) (lf 828752501322055700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837191354318986) (lf 3457381) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228259887) (lf 918820091662532636) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 1071933685383413772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 6272640667264605274138) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893333) (lf 918828887084204043) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287270054) (lf 9371954890327439704108) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 7986667591) (lf 134704134553680) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315284664) (lf 891813892295540772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4228112407) (lf 9328951382) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 1035933474257289280) (lf 175926223028256) (lf 175926223028256)) (node (lf 105784551419033653416149022) (lf 7231862344203410636812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 8560172060188781084734) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 83569595285528) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147973) (lf 1117015860944044116) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 999900282278887444) (lf 7047274569) (lf 7047274569))) (node (node (lf 14027071633) (lf 3424627) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 1103509461987557396) (lf 14027448519) (lf 14027448519)) (node (lf 7047094321) (lf 936849887898239002) (lf 7047094321) (lf 7047094321))) (node (node (lf 102814874558611) (lf 102260353220619) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751532957843482) (lf 900822186766958650) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967253) (lf 5534689831825006821388) (lf 8120967253) (lf 8120967253)) (node (lf 1941693) (lf 909828290939273254) (lf 1941693) (lf 1941693))) (node (node (lf 53328528777233) (lf 123152013983755) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933327044768) (lf 8043699260418551283784) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1843297) (lf 828759097855049740) (lf 1843297) (lf 1843297)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 702645111464624152) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 8486484168583169130568) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 8191291194421656813580) (lf 1892579) (lf 1892579))) (node (node (lf 112710479093893) (lf 3342673) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 7084324429206577840156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 1008926170010091610) (lf 13893198019) (lf 13893198019)) (node (lf 16040960171) (lf 6493992586751244533782) (lf 16040960171) (lf 16040960171))) (node (node (lf 5704458261) (lf 3441023) (lf 5704458261) (lf 5704458261)) (node (lf 417827) (lf 8043645201829859950636) (lf 417827) (lf 417827)) (node (lf 123709085573321) (lf 1103490771094913056) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007219) (lf 8191120068630932701216) (lf 2007219) (lf 2007219))) (node (node (lf 1279039888305586188) (lf 981894675969933323) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244527) (lf 9150566947541339553850) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350227) (lf 7674521151578461880332) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249067257) (lf 909828291610361904) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 8264979098121896673304) (lf 6644097059) (lf 6644097059)) (node (lf 112163609419908) (lf 1144026463994544204) (lf 112163609419908) (lf 112163609419908)) (node (lf 56631493189671) (lf 6051252713483388846100) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3162463) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 8265006121918684200988) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 1144050653250650212) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 7674755344256643710998) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777031044749778950) (lf 918820090991050763) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416606359) (lf 94564711563308) (lf 12416606359) (lf 12416606359)) (node (lf 5839151171) (lf 1103478677137915946) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 8560289137286418513952) (lf 17114800375) (lf 17114800375))) (node (node (lf 8117414157133615939732) (lf 123151745449995) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200686117023) (lf 918839883811356736) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853149) (lf 8781343810401557757964) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 999907981276201030) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3375425) (lf 188423) (lf 188423)) (node (lf 6778363941) (lf 900803494129762328) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 123151745466452) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 828753600833699860) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 85767679016988) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 720657312494387220) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 828755800259641370) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805780629) (lf 1008900880973791243) (lf 10805780629) (lf 10805780629)) (node (lf 1107989973884518550) (lf 9150620983040286703660) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038389123694614) (lf 1103509464806129726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 7305793448880598712356) (lf 1007707) (lf 1007707))) (node (node (lf 10805829783) (lf 136348770959446) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 8486484164185122619456) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862875) (lf 6272640659568023879692) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 8560199085085080240196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 614411) (lf 3293511) (lf 614411) (lf 614411)) (node (lf 7046832167) (lf 1008889885857857560) (lf 7046832167) (lf 7046832167)) (node (lf 15638012103) (lf 139646433263700) (lf 15638012103) (lf 15638012103)) (node (lf 7047258185) (lf 7453367392674450538516) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 1008892085149630492) (lf 4362477615) (lf 4362477615)) (node (lf 14966972619) (lf 1103472078725873686) (lf 14966972619) (lf 14966972619)) (node (lf 1657385142991847472) (lf 7453340374375221149722) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 120409073901723) (lf 1116994970222805003) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 918836584202731578) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120868889) (lf 6124985642184786214924) (lf 8120868889) (lf 8120868889)) (node (lf 69826438225983) (lf 1071957877524906022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87046200935750735069642768) (lf 1144037459110920203) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 9150503904843137646664) (lf 5033730115) (lf 5033730115)) (node (lf 6510223393) (lf 8560081960708442816524) (lf 6510223393) (lf 6510223393)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 7084324427007554584600) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412128261) (lf 9150593976835685220424) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859747) (lf 5682272796012252938260) (lf 1859747) (lf 1859747))) (node (node (lf 7526974222789667537028) (lf 3408215) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1117012562409193562) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 828753600967917590) (lf 16040681643) (lf 16040681643))) (node (node (lf 86321931657363) (lf 85771235328007) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 9371810775139363586092) (lf 1532083) (lf 1532083)) (node (lf 123709085524113) (lf 1103475378200330276) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859795) (lf 7674638256163890004000) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 981896874993221643) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823350956063) (lf 9150593969139103825978) (lf 69823350956063) (lf 69823350956063)) (node (lf 121510733373595) (lf 6051225687487578062860) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 1071957878195994672) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 9371783742546483036184) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1117004865827684428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 828750302298767380) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433745) (lf 3342687) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 9371810766343270563868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1103463281961631756) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 6272613645666841002010) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671546515) (lf 1008892084880637963) (lf 10671546515) (lf 10671546515)) (node (lf 12416508055) (lf 94564711579692) (lf 12416508055) (lf 12416508055)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 7231889378995314442276) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 126450682986507) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 1008911876090396736) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 6493974566855176880140) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1044946176573243466) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490069637) (lf 3506497) (lf 13490069637) (lf 13490069637)) (node (lf 94569074278532) (lf 9150485864056349065240) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416071) (lf 139646433149012) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 7010555462912068419604) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187981) (lf 3375473) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 1035913683047972892) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1103478675661520916) (lf 7449747535) (lf 7449747535)) (node (lf 7449976913) (lf 7674611231267590848538) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269787) (lf 1116987273641295883) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 864793389747929146) (lf 136902151184537) (lf 136902151184537)) (node (lf 5839167513) (lf 1103496271203270726) (lf 5839167513) (lf 5839167513)) (node (lf 2105589) (lf 8560226089090658467876) (lf 2105589) (lf 2105589))) (node (node (lf 12819095707) (lf 1008926172627337306) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 9371954901322555981888) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202699612367) (lf 828755799320117260) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 7674755370644922777670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1663115) (lf 3244363) (lf 1663115) (lf 1663115)) (node (lf 162734700625956) (lf 1143997876692238360) (lf 162734700625956) (lf 162734700625956)) (node (lf 15638077641) (lf 1035947767908483158) (lf 15638077641) (lf 15638077641)) (node (lf 8121032777) (lf 8191291198819703324692) (lf 8121032777) (lf 8121032777))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 532529) (lf 1144000075715608604) (lf 532529) (lf 532529)) (node (lf 16040845519) (lf 1103496267982045206) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7674737332057157451802) (lf 974931) (lf 974931))) (node (node (lf 8043618172539944263818) (lf 105558753935371) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 102260353433658) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120770585) (lf 7010429357724455305228) (lf 8120770585) (lf 8120770585)) (node (lf 14093884496544365527102) (lf 7453277332776530870314) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87046201075363972785569808) (lf 136348770959460) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 6644359235) (lf 109957874352200) (lf 6644359235) (lf 6644359235)) (node (lf 141302345490641) (lf 7305766414088694906892) (lf 141302345490641) (lf 141302345490641)) (lf 3490077))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 1144050653250650123) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 1008916274136924232) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564941984) (lf 7674737324360576057356) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 9150593950447406153752) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 1144037459110920278) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16644907238) (lf 6272586621870053474326) (lf 16644907238) (lf 16644907238))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 837764094328520748) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 1103509462390210586) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 8781587012478017601562) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 105559827677195) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 1116994970223018042) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 999900283755282474) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624741008) (lf 9371720692151699734552) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115943860034904068) (lf 9150620998433449492552) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134550210374361710628) (lf 5903651739295679725588) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253969) (lf 3342681) (lf 253969) (lf 253969)) (node (lf 11068532857727317475340) (lf 8043618171436002656284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 1117015860944076896) (lf 44535388872717) (lf 44535388872717)) (node (lf 129757540335786) (lf 8560081966206000955414) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 83572884127876) (lf 83568521052171) (lf 83572884127876) (lf 83572884127876)) (node (lf 3422855189) (lf 8486403088396713525292) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322158224) (lf 1103490771363348516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 936849888300892192) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 1117004865827602443) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 9372062984415078187066) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867210) (lf 7010456379322219577356) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195139) (lf 891820490707484740) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (node (lf 12013887651) (lf 8043645190834743672856) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 9150593979034708475980) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 8560009907512451268628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 3375461) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 900805694092541980) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 134702523580428) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 7453205266386399789082) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 1144000075715018763) (lf 2214797335) (lf 2214797335)) (node (lf 16577454247) (lf 9150566939844758159404) (lf 16577454247) (lf 16577454247)) (node (lf 5839151175) (lf 1044931878828441648) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 7305703376888051138596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595991) (lf 123151745466379) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 981890277923536960) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 7674566187574735667212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 1044957171689521246) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13422952580) (lf 3227973) (lf 13422952580) (lf 13422952580)) (node (lf 6912532515) (lf 9371864807339775852568) (lf 6912532515) (lf 6912532515)) (node (lf 7047028805) (lf 1144034160575987796) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8781442893991406600212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1450129) (lf 3506545) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 85768618557468) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1103492969312894996) (lf 7449731143) (lf 7449731143)) (node (lf 7315726417) (lf 7674638252865355120666) (lf 7315726417) (lf 7315726417))) (node (node (lf 87421711769747) (lf 918836583665713163) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 900822185827434554) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839069209) (lf 1103509466014089296) (lf 5839069209) (lf 5839069209)) (node (lf 2007261) (lf 855785095410728998) (lf 2007261) (lf 2007261))) (node (node (lf 1318945) (lf 1117012563684425818) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 9372062987713613070400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9371954918371161129118) (lf 8191120057635816423436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326231) (lf 8781695136252470034526) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 155659) (lf 155659)) (node (lf 123705863938201) (lf 702645110390882328) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 1144024264971305032) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 8191264172823892541452) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550774955) (lf 1143997876692353048) (lf 12550774955) (lf 12550774955)) (node (lf 120410282221763) (lf 1117019159478976598) (lf 120410282221763) (lf 120410282221763)) (node (lf 16644907208) (lf 7010483406417541988374) (lf 16644907208) (lf 16644907208))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 9371783753541599313964) (lf 105564995944592) (lf 105564995944592)) (node (lf 101553310987325458780586000) (lf 134702523744288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 8560027928508030550048) (lf 2023669) (lf 2023669))) (node (node (lf 1279039888305635348) (lf 918844280247222279) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 1035930175722405946) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844702937114) (lf 6493929530858903093260) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1153061708849987774) (lf 855785096081817648) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 837753099212242968) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 1008918473160163404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 7231817312605183361044) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253963) (lf 3473755) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 864776895999770652) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 9372063005305799114848) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893005) (lf 1071957876451164182) (lf 893005) (lf 893005))) (node (node (lf 10256524826167014998022) (lf 774704900767711243) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 20669825044) (lf 94563772039212) (lf 20669825044) (lf 20669825044)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8781505950983259668512) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914386137229) (lf 9328836692) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 8265042170506912530496) (lf 12953575583) (lf 12953575583)) (node (lf 999919527894007962) (lf 7674539165976971395084) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326211) (lf 1071964475802632260) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (node (lf 6778298403) (lf 9371810764144247308312) (lf 6778298403) (lf 6778298403)) (node (lf 126457260597442) (lf 9150621000632472748108) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726941383) (lf 7231862348601457147924) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8043699236229295472668) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132620) (lf 1103464382010146836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 828753601236353050) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780631) (lf 94563637493771) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974287270038) (lf 1035922479141126188) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5839052823) (lf 134705074077790) (lf 5839052823) (lf 5839052823)) (node (lf 1121531563521933496) (lf 936849888569327652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596055) (lf 126450683002891) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 1116998268757917760) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424395685918) (lf 7453223273088327909388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 8560289153779092930622) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 126455515504802) (lf 1035911484024717336) (lf 126455515504802) (lf 126455515504802)) (node (lf 13490512069) (lf 1144037459110920276) (lf 13490512069) (lf 13490512069)) (node (lf 860263) (lf 1044936278552674324) (lf 860263) (lf 860263))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 981870487385358364) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 1044916485665652756) (lf 14966989007) (lf 14966989007)) (node (lf 1657385143260479568) (lf 999900282681540634) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 120407060603027) (lf 981886979388424203) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104749883086422042) (lf 8486403096093294919738) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510256153) (lf 5682263784414951669772) (lf 6510256153) (lf 6510256153)) (node (lf 1810621) (lf 936849888703545382) (lf 1810621) (lf 1810621))) (node (node (lf 53330676293661) (lf 1035951066443415563) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602263833815416992) (lf 8265060189303468556360) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510338129) (lf 7453277316283856453644) (lf 6510338129) (lf 6510338129)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3424553) (lf 548883) (lf 548883)) (node (lf 106113677861009) (lf 8486204919017992585240) (lf 106113677861009) (lf 106113677861009)) (node (lf 55530505183301) (lf 9150566955237920948296) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 8781587004781436207116) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 8486511200076538052698) (lf 14698537163) (lf 14698537163)) (node (lf 15906463915) (lf 7231862349700968775702) (lf 15906463915) (lf 15906463915))) (node (node (lf 5704491029) (lf 3473791) (lf 5704491029) (lf 5704491029)) (node (lf 417811) (lf 8265006130714777223212) (lf 417811) (lf 417811)) (node (lf 123709085556937) (lf 1103496268653133856) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 828759099197227040) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 981894679258415176) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244511) (lf 9371927876426256826426) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350219) (lf 8191029985643268849676) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249067233) (lf 936849889374634032) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 3422904355) (lf 837753100285984792) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1008918473160179788) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 6125039689778361270292) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81605370723245044590002182) (lf 3211615) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 864776897073512476) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 9372063008604333998182) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 8191291199919214952470) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777031044682629126) (lf 85767544340491) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308711) (lf 1035922479140995116) (lf 12819308711) (lf 12819308711)) (node (lf 5839151123) (lf 909820591472197674) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414157133615939724) (lf 123154631229524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 8486421113790339317824) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 6051252709085342334988) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 1044943977549987910) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3408193) (lf 319495) (lf 319495)) (node (lf 827429) (lf 8043681219631762702360) (lf 827429) (lf 827429)) (node (lf 44535120453701) (lf 6711590996) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 7674593213570546450452) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 981870486714220572) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1103472078591655956) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 7010528444612839030810) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393365) (lf 94564711235591) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 9372062976718496792620) (lf 12953526425) (lf 12953526425)) (node (lf 6510272597) (lf 1103490773510832196) (lf 6510272597) (lf 6510272597)) (node (lf 1007675) (lf 7674728330355460833316) (lf 1007675) (lf 1007675))) (node (node (lf 12819112095) (lf 139646433148939) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 9150566950839874437184) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195679) (lf 828753600296828940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 8560226106682844512324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155211) (lf 3342663) (lf 1155211) (lf 1155211)) (node (lf 7046832165) (lf 83569595301912) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035269) (lf 1117019159478976596) (lf 128107132035269) (lf 128107132035269)) (node (lf 860261) (lf 7674728321559367811092) (lf 860261) (lf 860261))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 9150593952646429409308) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (node (lf 1657384043480219696) (lf 7674701303260138422298) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 120409073868947) (lf 1144016568389681163) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 8265060181606887161914) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967241) (lf 6272559594774731063308) (lf 8120967241) (lf 8120967241)) (node (lf 14093884496544902529118) (lf 8191246172719034187814) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87046201075363972919820312) (lf 126450683117579) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5570601027) (lf 109956934828104) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457250336) (lf 909828289194442764) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 774702704428941336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 97926090784102505085681668) (lf 9371954905720602493000) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 5903633724897170210836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3178841) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 774704904525938716) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1144034160576069722) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 828759098526138390) (lf 15235375275) (lf 15235375275))) (node (node (lf 86321931657349) (lf 702645106632753163) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466531) (lf 7527172396562072010796) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 1103478676735262756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 8560081971703559094304) (lf 1859763) (lf 1859763))) (node (node (lf 86322065875085) (lf 1008918473160097803) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705567) (lf 1035930175722520634) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066955) (lf 6125012663782550487052) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248821441) (lf 8560289146082511536176) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 7379562404179991855128) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 1144026463994560588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643239) (lf 7010483405318030360596) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 7527172387765978988572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 666609718919331852) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 828750302701420570) (lf 1957999) (lf 1957999))) (node (node (lf 86871620378770) (lf 85768618082311) (lf 86871620378770) (lf 86871620378770)) (node (lf 16577405095) (lf 1035922479141011500) (lf 16577405095) (lf 16577405095)) (node (lf 14698569875) (lf 882802292242808880) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 7674611236765148987428) (lf 2023655) (lf 2023655))) (node (node (lf 2214846491) (lf 136347495596043) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866527) (lf 105559827841088) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034775) (lf 828750301761896460) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 1071967774337515594) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490135173) (lf 3522881) (lf 13490135173) (lf 13490135173)) (node (lf 11544076450) (lf 9371846792941266337816) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874311) (lf 1008926169741606996) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 7231916391796985692180) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3408241) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 1116978477548601372) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 792714906532446228) (lf 5302214727) (lf 5302214727)) (node (lf 7449976881) (lf 8191120065332397817882) (lf 7449976881) (lf 7449976881))) (node (node (lf 50031738724379) (lf 1144008871808172043) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261784) (lf 8486367067296275890234) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510272585) (lf 1103503967784779846) (lf 6510272585) (lf 6510272585)) (node (lf 2105581) (lf 8560289139485441769508) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 119853479051275) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 1035933474257403968) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612319) (lf 7010528436916257636364) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 8560226107782356140102) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 981868288362102808) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 1117012562409111638) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 991337) (lf 8560226080294565445652) (lf 991337) (lf 991337))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 401425) (lf 9150620974244193681436) (lf 401425) (lf 401425)) (node (lf 8781650092566125297862) (lf 1103503964563554326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 8191246166121964421146) (lf 974899) (lf 974899))) (node (node (lf 8043618171440365453450) (lf 105558888153099) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844155546) (lf 981886979388637242) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691792315561036808216) (lf 7231790286609372577804) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304358887647) (lf 8560081977201117233194) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88521357631641) (lf 139646433263627) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277955) (lf 1035937872303784008) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 7453340366678639755276) (lf 123710025113761) (lf 123710025113761)) (lf 3522845))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 6346382606463792283672) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 109957874368584) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005126304) (lf 8191246158425383026700) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 9371954879332323426328) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 126450683117654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638249672) (lf 828747003898052630) (lf 15638249672) (lf 15638249672))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 8043618180232095678508) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436448785) (lf 1103472079396962336) (lf 5436448785) (lf 5436448785)) (node (lf 811059) (lf 8781650062872800903194) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1144016568389894202) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 8559955859918876213260) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 1044936280029069354) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 8265006124671490523280) (lf 7084387477402337886232) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 112713432342723) (lf 9372062992111659581512) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134568224772871192612) (lf 6051225691885624573972) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 11068532859376786243596) (lf 837755299309240348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551661581) (lf 1144037459110953056) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857051963562) (lf 936849887629803542) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 85771907383428) (lf 1008889885857349643) (lf 85771907383428) (lf 85771907383428)) (node (lf 20669939748) (lf 918828888695078956) (lf 20669939748) (lf 20669939748)) (node (lf 1008921229187940496) (lf 1103496268921569316) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 999900283084193824) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914654638229) (lf 1144026463994478603) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405471) (lf 900825484228100160) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867162) (lf 7231817308207136849932) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 8265006119719660945432) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 1035940071327170636) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 8781370836397368541204) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 3391845) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8486403079600620503068) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 909804098797781004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538181550126) (lf 7674566195271317061658) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214797333) (lf 837764092583575563) (lf 2214797333) (lf 2214797333)) (node (lf 16577454231) (lf 1008900881242652716) (lf 16577454231) (lf 16577454231)) (node (lf 6376054855) (lf 134703329247300) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315284712) (lf 7674638258362913259556) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228112411) (lf 123154631229526) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1008911876090413120) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418639) (lf 6272631652368769122316) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 1071978769453793374) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13423018116) (lf 3260741) (lf 13423018116) (lf 13423018116)) (node (lf 10847144907794593103878) (lf 83568655761432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094345) (lf 123152013983828) (lf 7047094345) (lf 7047094345)) (node (lf 7047274597) (lf 891813891221798932) (lf 7047274597) (lf 7047274597))) (node (node (lf 1712273) (lf 3539313) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 1035913683047989276) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1103496267847827476) (lf 7449862223) (lf 7449862223)) (node (lf 7315726385) (lf 8191147086930162090010) (lf 7315726385) (lf 7315726385))) (node (node (lf 102815008792731) (lf 102260219002891) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909034) (lf 8043681238323460374586) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120885273) (lf 1103509466953613406) (lf 8120885273) (lf 8120885273)) (node (lf 2007229) (lf 882806693175001126) (lf 2007229) (lf 2007229))) (node (node (lf 35736342732825) (lf 1144034160575987723) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545760) (lf 918844280784126024) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1144037465621381278) (lf 8560054939110678544396) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3162395)))) (node (node (node (node (lf 286731) (lf 3309863) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 702645110525100056) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 8560199054298754662412) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550791339) (lf 9150620972045170425880) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1144040757645852758) (lf 13758980291) (lf 13758980291)) (node (lf 16040960227) (lf 7674566193072293806102) (lf 16040960227) (lf 16040960227))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 864785692092792876) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 101165808181280) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007267) (lf 828753601639006240) (lf 2007267) (lf 2007267))) (node (node (lf 1279039888305635340) (lf 109956800512007) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864795044787617948) (lf 1116994970223034426) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696388194831515674) (lf 7010438364923710062604) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153061708313116862) (lf 882806693846089776) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 873787397950750852) (lf 3506477) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2886000675) (lf 837753099346460696) (lf 2886000675) (lf 2886000675)) (node (lf 109964384813188) (lf 112156897607756) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029942616103) (lf 7305604288900155785236) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385035) (lf 3490139) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 864776896133988380) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531337228) (lf 1117019159478976612) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892973) (lf 7674737329858134196246) (lf 892973) (lf 892973))) (node (node (lf 84023517438318590189256710) (lf 837755296490422283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308723) (lf 981879282807242796) (lf 12819308723) (lf 12819308723)) (node (lf 5704933443) (lf 101166210834470) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 8560226086891635212320) (lf 8523800663) (lf 8523800663))) (node (node (lf 6936696433977169445004) (lf 119852807913479) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114341567) (lf 900825485301841984) (lf 17114341567) (lf 17114341567)) (node (lf 15101305051) (lf 8191048000041778364428) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 909835988728627270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3309887) (lf 13221666949) (lf 13221666949)) (node (lf 6778298403) (lf 7527172385566955733016) (lf 6778298403) (lf 6778298403)) (node (lf 126457663258823) (lf 9372062994310682837068) (lf 126457663258823) (lf 126457663258823)) (node (lf 135805726941351) (lf 7674584206371291693076) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 3539301) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 918820092602056732) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1103466581033435156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 7453232287984164061210) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715631349911) (lf 94563771711499) (lf 101715631349911) (lf 101715631349911)) (node (lf 1107986675349635222) (lf 1116987273641754668) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641372183) (lf 134705745166440) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410180968632) (lf 999900283352629284) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6375858207) (lf 126453166162006) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 8265123235300205346880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658223678075989245982) (lf 7674584201973245181964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424531) (lf 7674737355146901635140) (lf 3424531) (lf 3424531)))) (node (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 3288653861) (lf 1116976278525345816) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035271) (lf 126450683117652) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 1071957876316946452) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8486484144393913319452) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 1103512760522489876) (lf 16040730831) (lf 16040730831)) (node (lf 1657385143260479536) (lf 1044936278955327514) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 120409073885339) (lf 102261292744715) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559979) (lf 9150485882748046737466) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120868937) (lf 5903624713299868942348) (lf 8120868937) (lf 8120868937)) (node (lf 1153055660864929980) (lf 999900283486847014) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 53330676293657) (lf 1117015860944044039) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 918844281857867848) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 7674638245168773726220) (lf 6510338081) (lf 6510338081)) (lf 3293467)))) (node (node (node (node (lf 548899) (lf 3457321) (lf 548899) (lf 548899)) (node (lf 123705863905425) (lf 9150287705672744402968) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042054213) (lf 1008916274405441608) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8560289126291302236172) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 774704903452196892) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 9150593986731289870426) (lf 14698504387) (lf 14698504387)) (node (lf 16040878283) (lf 7674584207470803320854) (lf 16040878283) (lf 16040878283))) (node (node (lf 5704425477) (lf 3506559) (lf 5704425477) (lf 5704425477)) (node (lf 3959840803) (lf 864785693166534700) (lf 3959840803) (lf 3959840803)) (node (lf 114912724066449) (lf 1103503965234642976) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023635) (lf 7231916398394055458848) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 112155823800331) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 1008908577824047162) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350171) (lf 8781325796003048243212) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067201) (lf 999900284157935664) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 8486340027006813945880) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 112156897624140) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 6272613642368306118676) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 3277151) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 8486367050803601473564) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 134701583917098) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 6051252716781923729434) (lf 1941709) (lf 1941709))) (node (node (lf 10268893331) (lf 85767678558219) (lf 10268893331) (lf 10268893331)) (node (lf 12819308695) (lf 1116987273641623596) (lf 12819308695) (lf 12819308695)) (node (lf 6107586627) (lf 134702523875376) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 7231871364596804927524) (lf 2040055) (lf 2040055))) (node (node (lf 8117414155484147122316) (lf 6711574539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325087) (lf 105558888316992) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 6125039685380314759180) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 1071965575314260038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3440961) (lf 581639) (lf 581639)) (node (lf 6778298373) (lf 8265042148516679974936) (lf 6778298373) (lf 6778298373)) (node (lf 4899528773) (lf 126450683002964) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 7674611227969055965204) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1008892084881096732) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1103473178103300116) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 7305676349792728727578) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12416458905) (lf 94564711235595) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 864793388674187322) (lf 16711688377) (lf 16711688377)) (node (lf 5839167561) (lf 1103496271069052996) (lf 5839167561) (lf 5839167561)) (node (lf 1007725) (lf 7674737337554715590692) (lf 1007725) (lf 1007725))) (node (node (lf 14966595743) (lf 1008926169741606919) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 1008911876358930496) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 7453232280287582666764) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277077) (lf 8560289157077627813956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1269899) (lf 3162443) (lf 1269899) (lf 1269899)) (node (lf 162734700544036) (lf 1035911484024733720) (lf 162734700544036) (lf 162734700544036)) (node (lf 14027399365) (lf 1144050653250650196) (lf 14027399365) (lf 14027399365)) (node (lf 8121032805) (lf 7674737328758622568468) (lf 8121032805) (lf 8121032805))) (node (node (lf 3422740499) (lf 3473785) (lf 3422740499) (lf 3422740499)) (node (lf 401453) (lf 9371954881531346681884) (lf 401453) (lf 401453)) (node (lf 14966972615) (lf 1103489670912180246) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 7674728324857902694426) (lf 1007735) (lf 1007735))) (node (node (lf 6862900449933387776138) (lf 918839882200645643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 918836585276473402) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510157849) (lf 6493920523659648335884) (lf 6510157849) (lf 6510157849)) (node (lf 14093884496544902529086) (lf 8560289140584953397286) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87046201075363972919820304) (lf 136347495727111) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 981894675970031688) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 936849886958714892) (lf 123710025212113) (lf 123710025212113)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 8264916047727113371672) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926681079912863791333380) (lf 1035937872303915080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 6493929535256949604372) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980976582794) (lf 3211609) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068262641749675245580) (lf 9150359765465805717532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928820162635) (lf 9150621008329054142554) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857723248842) (lf 7231916392896497319958) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 702645114753925252) (lf 774702701744422923) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466515) (lf 900814489111822380) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 792723702625468452) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 882806692772347936) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186389) (lf 112156897542155) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893935505438) (lf 1116994970223149114) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066907) (lf 6272586616372495335436) (lf 122610245066907) (lf 122610245066907)) (node (lf 1157564758855778496) (lf 891817192172601406) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1155205) (lf 3359035) (lf 1155205) (lf 1155205)) (node (lf 11476983971) (lf 7527136356769936703512) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 981896875664425036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 7231844334202947633172) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302667) (lf 3490145) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486540) (lf 900805693018800156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 1103472078054785036) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735143) (lf 7010483408616565243930) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 1035913683047514123) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 1116987273641639980) (lf 16577405079) (lf 16577405079)) (node (lf 119860928987282) (lf 891809491497566256) (lf 119860928987282) (lf 119860928987282)) (node (lf 2039929) (lf 8560054952304818077732) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 136348770959444) (lf 2214846487) (lf 2214846487)) (node (lf 17114325167) (lf 1035933474257272896) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 7231844329804901122060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 999913478834339920) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13490135185) (lf 3547567) (lf 13490135185) (lf 13490135185)) (node (lf 11074289796) (lf 918817892505059352) (lf 11074289796) (lf 11074289796)) (node (lf 7047028807) (lf 119853479051348) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3441009) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1144000075715477532) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 134702523645972) (lf 6375989323) (lf 6375989323)) (node (lf 7449944145) (lf 8781415875692177211418) (lf 7449944145) (lf 7449944145))) (node (node (lf 85231410240267290920763402) (lf 864793387331960843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 8120967255) (lf 1103509465343000646) (lf 8120967255) (lf 8120967255)) (node (lf 2105565) (lf 8781695104366632828964) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 119856096378970) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1116998268758032448) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621479630) (lf 7305676342096147333132) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227927) (lf 8560289158177139441734) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42333143932933) (lf 3375437) (lf 42333143932933) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 8486484142194890063896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 123152013983830) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 8781587009179482718228) (lf 860233) (lf 860233))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 9372062967922403770396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1103509462121775126) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 7674755346455666966554) (lf 1007715) (lf 1007715))) (node (node (lf 8043618172539877081226) (lf 981890277923356683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 1008908577555513402) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691900401952093700120) (lf 7305577262904345001996) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 141304358887615) (lf 891813892698193962) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 106113677910173) (lf 1117019159478976523) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 1117002666804412488) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 7674701295563557027852) (lf 141302345490593) (lf 141302345490593)) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 88521223381137) (lf 7084252369413516525592) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 1035937872303800392) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564843680) (lf 8781541968785162420236) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81000834017453136196747268) (lf 3539277) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431523) (lf 1035911484024848408) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 136347495727190) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093896) (lf 7010456384819777716246) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 837764095402262572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 1103475377931894816) (lf 6510223433) (lf 6510223433)) (node (lf 679987) (lf 6493992592248802672672) (lf 679987) (lf 679987))) (node (node (lf 18143888187405) (lf 1116998268757737483) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 1008908577555529786) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844703002698) (lf 8781316788803793485836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153061708850118878) (lf 8560172049193664806954) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 7379535382582227583000) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 112155958083660) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134568226422339960868) (lf 6125012668180596998164) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 9150422815860589019164) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 9150621011627589025888) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 999900282413105174) (lf 1941613) (lf 1941613))) (node (node (lf 85772108734596) (lf 83572212662296) (lf 85772108734596) (lf 85772108734596)) (node (lf 20669939732) (lf 9150503889449974857772) (lf 20669939732) (lf 20669939732)) (node (lf 1728595) (lf 1103509463061299236) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1044936279357980704) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914654638221) (lf 5772050439) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117051) (lf 900825484362317888) (lf 140200686117051) (lf 140200686117051)) (node (lf 999920078253801626) (lf 7305604284502109274124) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260675) (lf 999906881764573252) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 864774698050256920) (lf 1351717) (lf 1351717)) (node (lf 113263121064130) (lf 1117004865827799116) (lf 113263121064130) (lf 113263121064130)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 3424613) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 918820091528314908) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 1103509461450686476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 7453223280784909303834) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954929301) (lf 864785690750451723) (lf 88520954929301) (lf 88520954929301)) (node (lf 855785096216887446) (lf 9150593961442522431532) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6376054807) (lf 134703463465030) (lf 6376054807) (lf 6376054807)) (node (lf 9445854497302812360888) (lf 8560081973902582349860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596059) (lf 6711590923) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 105559827857472) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664186958) (lf 6493992581253686394892) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3260687) (lf 1071984267011932264) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13423018128) (lf 3342661) (lf 13423018128) (lf 13423018128)) (node (lf 11745419427) (lf 1008889885857841176) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614661) (lf 1035951066443415636) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032807) (lf 936849887495585812) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1116978477548617756) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1103503964429336596) (lf 14027448523) (lf 14027448523)) (node (lf 7315529777) (lf 909828290133966874) (lf 7315529777) (lf 7315529777))) (node (node (lf 120407194837147) (lf 102263910203450) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751532957909018) (lf 8265042167208377647162) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510256201) (lf 1103512766159634536) (lf 6510256201) (lf 6510256201)) (node (lf 1941725) (lf 891813892429758502) (lf 1941725) (lf 1941725))) (node (node (lf 53328528777241) (lf 123152013983751) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 918844280918343752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1144036915530023070) (lf 8781415867995595816972) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3375401) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 8264843990133075312664) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412128323) (lf 981894676641169480) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 8781559983183671934988) (lf 6913024067) (lf 6913024067))) (node (node (lf 95118293049477) (lf 3260753) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550758563) (lf 9372062965723380514840) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1144050653250650198) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 8191075027137100775446) (lf 16040960203) (lf 16040960203))) (node (node (lf 1946361877) (lf 3408255) (lf 1946361877) (lf 1946361877)) (node (lf 483379) (lf 864785692227010604) (lf 483379) (lf 483379)) (node (lf 123709085573325) (lf 1103489671583268896) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 828755800662294560) (lf 2007251) (lf 2007251))) (node (node (lf 1279038238836817932) (lf 981894675969933319) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 981886980059775034) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 7453160222693544607756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148553160883421374) (lf 891813893100847152) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3522861) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 8043618169236979400728) (lf 3422871587) (lf 3422871587)) (node (lf 112163408068740) (lf 1117004865827668044) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273252903) (lf 7674539170375017906196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 3539291) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 8043645193033766928412) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1144040757645852772) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 8191246163922941165590) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777027746147745798) (lf 864776894657298443) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606375) (lf 1008900880974118956) (lf 12416606375) (lf 12416606375)) (node (lf 6107619411) (lf 1103509463195516966) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 8781587015776552484896) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117288054694580748428) (lf 119852807913483) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200686117039) (lf 8265060184905422045248) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853197) (lf 8559982881516640485388) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 368677) (lf 900803493995544600) (lf 368677) (lf 368677)) (node (lf 126457663250626) (lf 119852807929940) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143297191) (lf 8560027921910960783380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3408231) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 9150503880653881835548) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 1103469879568367636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 6494019610548032061466) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 981879282806915083) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 1144008871808630828) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 65426780905495) (lf 134706147819630) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 1044936279626416164) (lf 1040507) (lf 1040507))) (node (node (lf 10805829787) (lf 136347495612427) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 981890278594658368) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 8560027917512914272268) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 8560181070686570725444) (lf 3178773) (lf 3178773)))) (node (node (node (lf 352267) (lf 3260743) (lf 352267) (lf 352267)) (node (lf 7046750245) (lf 1143997876692221976) (lf 7046750245) (lf 7046750245)) (node (lf 14027399367) (lf 136347495727188) (lf 14027399367) (lf 14027399367)) (node (lf 8121032805) (lf 7674701299961603538964) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 9150566931048665137180) (lf 4362477615) (lf 4362477615)) (node (lf 13893198023) (lf 1103469879702585366) (lf 13893198023) (lf 13893198023)) (node (lf 1657385143260282928) (lf 1071957876719599642) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 120407194820755) (lf 1035930175722176523) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 9371846811632964010042) (lf 105016045559963) (lf 105016045559963)) (node (lf 5704851481) (lf 6051198665889813790732) (lf 5704851481) (lf 5704851481)) (node (lf 2089087) (lf 1044936279760633894) (lf 2089087) (lf 2089087))) (node (node (lf 87045020344130017658339344) (lf 1117015860944044043) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 8486421118188385828936) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 8191147079233580695564) (lf 53332689952801) (lf 53332689952801)) (lf 3326235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 9371648634557661675544) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042086981) (lf 8486511190180933402696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 8781650055176219508748) (lf 1859779) (lf 1859779))) (node (node (lf 6346382602072256233604) (lf 3490133) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8043555121041219354652) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 1035947767908565082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878251) (lf 8560027923010472411158) (lf 16040878251) (lf 16040878251))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 9150449846254446313516) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 1103509462792863776) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 7305703374689027883040) (lf 2023603) (lf 2023603))) (node (node (lf 103914654638235) (lf 112155958018059) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956079) (lf 8486511182484352008250) (lf 69823350956079) (lf 69823350956079)) (node (lf 121510733439131) (lf 5903651734897633214476) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 1044936280431722544) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483200005) (lf 3473717) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 9150422813661565763608) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1035940071327055948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 6493974571253223391252) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 9150449837458353291292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 16443179131) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941677) (lf 6125039693076896153626) (lf 1941677) (lf 1941677))) (node (node (lf 10671562903) (lf 981870486713761803) (lf 10671562903) (lf 10671562903)) (node (lf 16577454265) (lf 1144008871808499756) (lf 16577454265) (lf 16577454265)) (node (lf 6107586579) (lf 101166881923120) (lf 6107586579) (lf 6107586579)) (node (lf 17114783975) (lf 828755800930730020) (lf 17114783975) (lf 17114783975))) (node (node (lf 8117414157133615890572) (lf 9328951380) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325179) (lf 981890277923520576) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 6272613637970259607564) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 999910180299456586) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10268844165) (lf 3473729) (lf 10268844165) (lf 10268844165)) (node (lf 6778363941) (lf 900803495069286424) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 136347495612500) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 828759098391920660) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 3309935) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 85768618541084) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1103475377126588436) (lf 6376005711) (lf 6376005711)) (node (lf 7449976937) (lf 7453250302382673575962) (lf 7449976937) (lf 7449976937))) (node (node (lf 828750302635278484) (lf 1035922479140667403) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 8043645209526441345082) (lf 16711622809) (lf 16711622809)) (node (lf 8120885333) (lf 1103509465208782916) (lf 8120885333) (lf 8120885333)) (node (lf 25502367852) (lf 8560199067492894195748) (lf 25502367852) (lf 25502367852))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862815) (lf 8191102043237306908684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326229) (lf 8781695121958818873412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1400971) (lf 3195211) (lf 1400971) (lf 1400971)) (node (lf 162734700625958) (lf 1116976278525362200) (lf 162734700625958) (lf 162734700625958)) (node (lf 15638012101) (lf 119853479051350) (lf 15638012101) (lf 15638012101)) (node (lf 7047258185) (lf 7674755343157132083220) (lf 7047258185) (lf 7047258185))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477613) (lf 1116978477548732444) (lf 4362477613) (lf 4362477613)) (node (lf 16040714439) (lf 1103490770423824406) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8560172040397571784730) (lf 974947) (lf 974947))) (node (node (lf 8043492070650799079562) (lf 105558753935367) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221098) (lf 9150503897146556252218) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967193) (lf 828743704692031500) (lf 8120967193) (lf 8120967193)) (node (lf 14093884496544902398014) (lf 8781650069469870669862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87046201075363972919787536) (lf 136347495727115) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570617411) (lf 1008916274136907848) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212065) (lf 1044936278015803404) (lf 123710025212065) (lf 123710025212065)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773784) (lf 774702705502683160) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 97926681115941660810297348) (lf 1117002666804543560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422340206660) (lf 828744804740546580) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 139275) (lf 3227993) (lf 139275) (lf 139275)) (node (lf 11068532859376786292772) (lf 9371720694350722990108) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 9371981937213971415130) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723248810) (lf 7305703369191469744150) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 702645114753925252) (lf 837753097467133963) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550824099) (lf 8043681230626878980140) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 134702523777060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1108019663920054450) (lf 891813892027105312) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914386186381) (lf 112159514984524) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732696719070832476190) (lf 1144016568390025274) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245001371) (lf 6493947545257412608012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 909831590682116158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 12013854883) (lf 864774696976515096) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 9150566957436944203852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 7305631310497920057364) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433739) (lf 3514795) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 900805693153017884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1103475376589717516) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 7231844337501482516506) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143619768341) (lf 1116978477548142603) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819259559) (lf 8265123224305089069100) (lf 12819259559) (lf 12819259559)) (node (lf 5704818709) (lf 936845487771353136) (lf 5704818709) (lf 5704818709)) (node (lf 206716307161192) (lf 828759099465662500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228128799) (lf 139646433132555) (lf 4228128799) (lf 4228128799)) (node (lf 17114325151) (lf 1116998268757901376) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701911) (lf 7305631306099873546252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 1044949475108126800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10201727108) (lf 3178821) (lf 10201727108) (lf 10201727108)) (node (lf 11544076420) (lf 918817893578801176) (lf 11544076420) (lf 11544076420)) (node (lf 5436416069) (lf 1035947767908483156) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 7674638249566820237332) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3457393) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 981870486714236956) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1103486372243030036) (lf 7449731147) (lf 7449731147)) (node (lf 7449944113) (lf 828759098794573850) (lf 7449944113) (lf 7449944113))) (node (node (lf 85232590831888008332066826) (lf 900822184887795723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 7527172404258653405242) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510272537) (lf 1103509465611436106) (lf 6510272537) (lf 6510272537)) (node (lf 2105533) (lf 828755801064947750) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 1035947767908483083) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 1144019866924908608) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708908190) (lf 7453250294686092181516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 8781650087062056714310) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 9150566928849641881624) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 50033081294923) (lf 1035951066443415638) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 8560289130689348747284) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 7084387488397454164012) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 765696607303057434) (lf 5436465229) (lf 5436465229)) (node (lf 1007699) (lf 8191291202118238208026) (lf 1007699) (lf 1007699))) (node (node (lf 1286173) (lf 981890281211904064) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 102261292957754) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449786056728) (lf 7453151215494289850380) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 141304358756543) (lf 909828291207708714) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954589) (lf 1117019160754192486) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 1144024264971288648) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 8191210129628363997196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p36856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3228bdc0b70176179a40dc81b0501405e0219016a2f3010403147c7807a40e2059c7c7016543c60a790f0a1d3134c8745177808240e28bac47100c545ce075917189d603228b7c14b0276006c87c516d8292017a3eac8d50fa945ae1e281eea2d301bc875516791ca217442d83cea2cb05341a851638932147a8b0d12103ed457e1fa8484a2bb03ac8ac515b90d621de47d8876a2b301dc16c80c88b9b1dc42e650c581664314096515781ba455616d80c8a2a702ec0638304a2a313e42f3514f81760c223e5c7cb0165453605b80c30609452e1af9002909702cc3e388d510960e7a8a4c7c10165451e1b0839ea28b17bc4e1514387860c228a0c0c3061144fe16e8348a16f005c05990b70f45208645b8820a27b03e489dc1df0275218e4758862a27308dc15e4873909e21ca89bc047055644d611b82588f871f0c05950218166142c81087c0a2670374180513181e604aa13ec36104f944be29785bb0b1144b62dd8ca4a2570764894c2dd07814476061911ca24f03ec0db508b85e60f3a409d08b102544961ca83c6a247243c41fc901107d44863ee8800a23f235440f511d816e0c2288dc0e706114466448884f0f7d445e274911587f6111a889c04b02451ef641088b70f79444616d8308a1bf01cc06e82af21bd443e10b8608a21b23c442a510b8e7e44263ab88ef120223fa40ac8e11029441e05b90cca20b1c9439f5103921e229e48088a6a2030be41e348f191e623c23e4c7c90165224e4808892a12b0c3c193483da12a20f287fc21107cd1dde39685bf0eed43f61878324a1f7198c7ff490b921a242c85150f981c2052c02f50f789da032287ac4f90bc5436606c90d887ab05541ea80e10435439e18790e6a1e709fc40dc0b3216e206a40cc8f9103143c606c805ea1df08b431a8264901323ac40450ed80a204aa875c0510166431409950e981ae02ca873c32521120d9a872c90d1079438e19290a10e7d1ede47d87b6a0071c243ab900311cd43863d9877691873fbc46147a98e121ea446150df808e025a403c80721bb23ec40d50db8376060c05980830f8223e43da50d980e600f404b47ad90e602cc3d687ca8f8b1f1405950d787de435605984390f8a21b6475886c901b203445b8870a1a70fd42a6843ea1a303cc86150cf808240d2866c03f00bd432e03c90c989ce0322863d0c50165430e86180b28fbb23ac3ee50c58fba23ac3e250c38f8e415c09550c188de194a3ecc8f90fb142fe09e805ea17b23543f550bb84a631f285cc1c302551f9e47d87e690d323e443450b791f61f0a85ac3d707811e863d0880b8ffa07c20bcc07502f11f7e3ef88d5101542ce3ff87d191f61f423d4c90d11cd097e3d4880c84b7096c00e825e82fb01d4080817ca16308d413548df8dda1ec63d888dea15f007c0158258a03b010c80e50ad8eea1ece48587b311fb23f43ab50ab80ea05f27f8c7251fe142a606283c0a113422441e50a7847e090438f5071871216dc83850a58116133a851c725211941ee83d883ca14323bc419c90110651ebe47887af10aa0f1a84fc2ed078d42760f083c12137031c2f2508f8eae17cc84788fea1331cd4390879906aa1d2284bc239005942563d98850a12707b41e4509185f24032847c901117542363a78776906b20d41e4908b8f5e2152844c90d1061421e193823b8eae08ec41a50858aba2ce2474c8e90e1122564798894914b229448687f0a1071cc43c45081915a22fc422507f921a229283ec8a520f7243447650798422182283bc7f520eb23cc41a50738b6e022c10781b2a0e3083404581b2a0df0e243b6479f85c60a4229bc52b0a6e106c00b885f11f21e7a836c6b511b316bc24784c48a4b1d3c3b986eb1216243446c451b8a3602ec292506b8f221d1a834c4f52081419e071805ea02b100c80a50658cc219bc625474d8f2e1d32831c38306f9418605b80bb0bbd417e825874a909323e4424505d8f2a416e1c3876c800702ec062821c80030014001800109aa11642a58437025a4166437905791aa1f7a82ac0c10059414e35490518c4e413e3ab88c7047723cc4814239847208ec38f504d89de111a825c7310bb9412607081d10296086a823c4f90191411607f853ca08716cc265504183aa177a81fc7990e9940f6399874aa07703840e8814b043940e6070815500bd22c647c88b0a06f051c07c811e844b16cc267421f844a02dc10f503588f2018a819c7210e9940c639087310e9140be2fd902d89d6148a815c30901860882814c0e300c5409e23b8062a04b039c183502381ce0f74184502191f2222280fc2df0da9405603c84ef092d17e62fc85f50ed9178603c83fd202917762f080c50bb9403e274900ea03b039423a8062a03707542fd84eb0bc54066274846f0891405e072847500c1405625784e7092d404e274901188de111a807c46f0a4540363ab83c711fe2404429500b8b6e0e2c3b650098b6e1db2803c587200b1d5c4529003921a23f2800c23d05213ffe39f862111de231648088c49ffb0a7c7fdc757105623844824ff98d7216cc3b64ff781221d7c3ae875b0a2e083c267804d036d3fd63a885c30b1e137c3b94ff381fe04240d845198a2214640644ff18e7e1dd44768fef921a242a7f6c10902ed3fae35682f70de53fa63a885bb0a5e161a7f3c6ab094d3f9617b86ad053d) (ReplayFast.packedGroup 6 0x1b40388751200a162a925c06d00e216c42db89b913be2684919923b2493220c45552458ea61ce4036807100de49141b4838f0f161f3447e85b9110641fc2c589df248f48ec2d789a0a48b211c3ab5243861e0daa920c6a7247e48ec35a89a0a47701c4035923aa47f27cc443882f0d4e01ac03786b712ae48f612882a2a477140c254523980da01ac91a523780da01ac1c2893d246b07ac0c652338a561632918c07109be21d2917c07301b6032212cc01b04b148b62db90710712032403981b2a45716bc2d4522983de4724040522780920262912c04b04b9488e3db886aa4430754074917091d701442a688eb20b204ca90fc7d90f6948760c38080a437184434e52198b6a06da90bce0f0c6a380290ac5ad0b6605dc00d8098a42700f404c521180ea1754064520f83ae04040ba520d8d721332905c59d1fd9181e05d861123451806303875d0c01482604091c903e1481e81f874d0441481607190278086409a3dec2cd045a1ef2901c0d1006a128c042520182ea05e408485a2a3ff011409151fd81d60c128c6c619231947ee2c185dea28313ac2f2464b805203f407f844f0c8b1914325871ea20f450410d433186620cf4203c407080a1c7a40dc06f059e0d8440d42b38566441a8fcc547025947de01e90df055e026c2db81b107120c2a8fac52b0b0d47ce0758308a3e3135c43a51ef83ba03228f6c5fb044547ae35a86a2a3d31b343c351e781c6467e01f919ea3cb0f041c291dca3c7053c87451e185be0c028efc81d0fba44c20aec361059e1f0440c815d00220a020aec361038a05728eec31906f90e961d280c8a3b70b740f09172a3b3078482351d78daa475630886a2a3a717c428551d187de10da8e7c13b239b00a422351cb83e2020c8e4c7b70ffd471e200842ca37713e48dd51c589ea113a823c2eb208d470e27a844ca3831f4c3dc51bf87f646f627a8446a3771e148d151b9804e048a8dbc30f06c946d62518082a06b039481a51b3805609728d8c4e9088d46be2f881f0a35b04b48d5d0570f4d46a63ee90b8a34f218424c841ca24317b42a381f1224204b28d2c54d0265202e43a880aa3470bac36a51a18a7e045a8cfc15300bd4676314844ea2bf010402f514987de10e2883c4c101350aee35b82b8856f0aec3b482b6a1df1aa445f50e785d61df41e050e19112142a86dc6b50ed9434e8278624a0bf037c25f809aa0630fec216502b8d6e0af23dec0810f7a09fa7f8c7571fcf216c1e4440188020ffc38f490d838e21d2484c79120611ece3d98772920f03840a890cc920b441c09d490388e245e2480c88511fd0d3e07c813a868f0d1c38b834e901b203421c48fb8e9e438229bc0cd21b514d629a853684fb01bc13e48f980e2457a2e6c4e50b9923ce02a90ee91d7137486948e98e9e3fc2473c72120bd2386073902a825706f409548d78ea6439a2c7c7510b1d162e3a8858a8b0f1d442c3415d80da0572042c06b0109021e035808684ff01bc13f415f80da057a0b0c06d02c110ee02a843a8873015421c408180d60202241c071090510de02a8436887f015421f443d80aa10f2132c05304c904ce0288132825b0144096412f80a204ba098c051026112060388480810701ac04148d58a063f9a140c06f0501121603884848ee71d3c3b943658ea60d922c6c7510b1916263a8858886d71d4c1b543698ea60da21b3c75306cd1dd63a787748ef31d3c3bc48d391e623a207bc8f301ed234647988d0918f23cc46348bf9202239a43fc90110fd209e48088268fe724043f947a591d61e9244fc8eb113d1f4e47587d290eb23e48a4485d91f221d242dc85d10b5211e42e88469077217441d482f90ba20ba40bc85d102d1fee42e87fa917b22fc45e48ad917e22b244bc8bf112d221645f88848ff322fc3fc48c991c2234a441c8e1110522e647088c88e132434384484f909e22e2451c84f11452246427889090cf213c43348b7916e235a45ac8d51169228646a88a09007235440147a391f61e8a430c8fb10c11d5e484875691ff241c3ab48e791fe1d5a3e6c9050ead1eae48187568e13239c38440f78f9a03da00bc7ab002d1e9e3d380168f4b1e9400b47a38f46005a8cdc361038a0b3c1ce50b981e6014485c518f8376463a8ccc0d9007a017a897c751225d1dde3a7877687ab074c1ea479f80ee1e7a835c72120d51d36390874ca07b1c8481e503f8e4240fa8cbc04f204d403e072900ea05f03a4817449780f2125a04dc07301350a4603b8290a00301dc80047458e421d1204cc0730131025e0398096813b01cc04e47478e421d1a3a5c7210e951d2639087489fdb01d47f6417780ea05da0bac07502e905ee03a817aa09b100c8265195808240a2867c0e5219d464e3c9876ca32300f487c518f80da03c40c0815ca31b185c016518b906e20ae470882a835f1c3435141ad835e1dac0d650f1807a43c27fcc79b070e3fe28b6c6b9098942fe01e80d9217d44c60e2805322611fae03687eaa23f07542f347eb82c21fac1404003800617923f5d11f0fd5213645b884c87d31d743b583e287c30fa43af83e090f7213c43d50e98082419a3f2c03f22d91f0647c87e48f43034c03890e90be21e843e0412b81de04fc095518981c6017c16d9182a30f0afc8c2c0dd0611460e1a98308a30301d40ed9172a2ff094c7ff517d83a2)) (q (ReplayFast.packedGroup 6 0x85c0ab531f8a26182298bc07900e6009400c86b5262d4c760398021003201d409181b4a63716dc2654e299c7238a40c18d76a61716b498553199066425298bc4cd0996144c216531580e601dc97982b6a62722e441b5305871201cc03a9304a62338c40c18d6e886310c43ab530f847643f2986c8ef106643f2985c07900ea17442d35309a2124c1e33d873ea60b16d410881b2a60719cc3104e199c3235a40c18e1aa60301cc010801900ea048c0d652ff8f2a1e2a31cc6390e3d3cae0f58f2aa5fb1f343d886eaa5f70e1c97cc073003201dc01192f784ba0afa46fc8df0f994bd63e688b90c3d4bce00c802304b94bc63e687b10ddd267e35586a9133d4bbe3a988bea5db0c3c84352eb8b7a1622974c20907c94b9e03980750b6a082c0d952e5830e06046d552e3817e02d418252e1918a22fc37e8620a5bf0b8411e826aa5bb0b6c85852db8092026a96cc243048a1c7a96bd2890716026296ac5e525a702dc29052d189be0fd431a843ea59f18d421e52cd81e64312965c5eb0b954b2606e82a901354b1e3958774a58b039c961c1d301914b0607392bf83aa032295ec4f708994aee16c8304a57313a428f52b781c2457a95acdf7006239aa959c6a91309242e48588eca56314ac2c452afa542032403a837ca55b127c24d8d7aa5570bdc80652a98dda4a9e3d888f4a207440c2c452a581d2036c6c052a38b0a12028d0c03923414a8603b82e301914a7e35a869ea53703bc0798d6aa52f041c85550c580a24312946c04f005949663c98786a4a3184c39d871ea48f0b14115829504fd4906271862b0871431e06380bb04d600740314cb589de4a32500c1bd218e04c24fec3730f3d27ce1c7827b06ed0c2e06e809a86070c2c05c830293d741d442a49df87420c641bb49cb8b6e02540db49a193420faa4dcc6bd0cd61bb24d0d1db0c112616306862092af183438441278f321db2090c1270036048249ec9850ff201ac4ab893d00da49424c2ccb514021d3c920495792ae26143538cb514021d3c47f495792ae491c4ef498593e6272c4fe86a9196a28044c289eb0b6a1e5c390874f0eda1f344159258930b27cc038806d196a28044ab89df24da41fc3a7896f8d5223f24abc9f30d52272c4fe85b112ae1c844dc876d0f32261465a8a010e9e01b403789a112de49fe1ca92578eae211c1b449a1939627f42d889570e4226e43b689f30d521e644c28cb514021d3c035806f0f9a26844159256934305b44e589fd0b62255c39089b90eda1e5c4f589a100da01ac037929b247f0a2c6ce495780da01bc1c5838512ae25bc187836b108620ac3569258934316c44e589fd0e4232d4500806d00de26e43b68799134226140da81b702da078c4b7839506d220fc42982f9079526e691f86a700e201ac35a89b913e526862d889cb13fa32d4500806d00de1e5c3cc89eb130a4a7c4ab809513421aac91d887d21ca4a5c0b6927ea53f272c4fe8799130a32d4500874f253b01ac03786ad05ee3fec150529b8b62066c94bccb500da01c40379297091e1ad42d485a71dae1c6434e82e5253313e436a5297996a28043a7807100d6268494ac6ab0a062404254529381be1482948c799251f0d643a4528d88061122218c7fb031d10a6214801f08614a2e3e687b10de54a2606f809a88570ff42155287912e23fa942c74f117d26e64d089b92507105c25552818b82163a93fc96f24fb0e541b4527b80d601bc92952798d5648ea93bc79b0bfd272e4dc8557139521064209075212949d61459062a4e708441f2525b8b5e496a937c5b124dd49c63fc88fea4df05b42d2526d8b7a162a935c70706d549a617183c0a4cf2184445524d8a061aac2545247915a493291bc6f70c3d32d665a879313d6272c2a989b8996b48dc4f5924713be16b465a52658d5623fa923c751248e22b4920d24111fd498e1c1876ca4bb083c0ff80c8a4b301ac03783890716261492bc95724a70bdc1505247a46e27ac929924d13be32d62e89259134232d42d385a30e1e1c5438c878b0f0e0764175923713d601a4038806b00de1b3406492470d22377c06f922f0c09491e1c786ab246e27ac351876d06da25bc3a99246996b49644d086ab137248dc4f585d124ba1e2c3c3838f0d761a3c34c8cb513fa1c843b69257248d4986089818ea4af01b4037875324ae33fa923c06d00e201ac47f87570ff2221442384a9248e13f449e860503c6063265ac6ab196a236c33d86eb24bf13f42ff4cb5871e01b4037883f117e0da465a8cff12de0dbc3b6525d8e62272c2ab89fca4b348dc4f585d124b2496e24785a2a4b3123c91b89eb0ba201a42d387150f1607643c382eb0e1e1ad4366876d01920dbc28b9201041e181292bc36f12dd493603680712499494e03680710b5a49344ef5251831e044c4dc5237a48248da927d0e50fe14916145869ea4831aa44f95237a4824914928898524a625bc927806b00de48dc1c187f712ae20ac12782a2a4a71d4c036806f24a54946036806f24a225bc92ac75324a723f418790e506d5494692092450702493e3b68721137215a44fe524da46626e2925c28b06ed491e036806f070a0da44b75245a48a492c49e5245a48a261491c87f70ff6220c92389df0ea21d5a922c73900da01c4922896f074e1e2c2dc924d13be16bc2ca859313423404480923aa49b) (q (ReplayFast.packedGroup 6 0x20b4417882b20fe22143ab94430b1648ec255874f136233fc68089db2883105c4d74d018ba205b44b94cff80da01c40378d010d2633faa18c5b9284a1a9c03680710d6e511c412882d105641fc442858b247625f44d885d1131250b63a787cc910350c44404f89910e220c4179440910350943b3875b0d4e01c40358f891102497c25448818d6e1d6c353807100de2204443888311e220bca2387cd287649eca1687870d1e1a44699544780d601bc4a3943fa47a260a7c4c6b7284a12643ad86a700d601bc4d8850324762204443888311e220bca1d8f89287e1e1aa22c74f0ea227927c4c69100e201ac037868f0d9a3e249498ddea87f50b415082a305ee095c4c15431a84a1a9ca1889b12476221c441882f287d50ee3e6874f2875510635b9440a8871d4c3e654418d4e1f343a99438a87f1da43ad86a70f9a1d3c3a986b7287250ec1d3878d0f161a44a1ec71706ed50ee035806f12b648f44fd543980d601bc4b6923d128950de17683e6a86350943b3875b0bfe180c0748211042e50c424c81210d6e0274a1a81110226246aa1ac07100d601bc6b986931afd50ce35b8954a86350943b3875b0d4e01b4038806b00de1adc4a589b504ae0a8c41687f9110a12a427e860503c608440c6893293635094353807100d601bc35b895113d2095c151882d110a12ac20b89b0a85f17444a7542d8e461cdc398893d12b250ae333873ea85323c439f5427a84e27a2a12d4250d6a2672a13c5d113b55096a1386b72849509e353806f00d6095c151882920ea20bc19287010ead509635a8948a8470c641a4530384a64c0aa10c3ad26d5507e33282510d622612a0ec02700360972a0dc71d069950661f7843aa82f13e40f087850bc54d6e116935aa82b1e4c3c5541380960492a08c72f0e521cb465946698ce219a433c8caca81f038c184540d97f2044c561540b8cfa19ec60f540998e6105c62554078cc219c43378c22a80b307c3338c1ca8072374376536982124da2823c0d9208d500601e847926b1484e06c9212a7ff00fc07c8149023d2a4e5498a9b082e2a529fec2a722694fee1f8849b09014dde31f9376a7f304242d090aaa7ef0c0c16c82bea7eb00ec230861b08394fce278859f0bc54fc635a8617091a1a729f7c24f04a62a6a5ebd3ef1772155c5eb53ef8aa615745df53ed85160ae29f5c20907121e541f253e98e261c3438c90a727cf0b6c13553e58092025a933c45f094600d406884d507de499c9be886b10da2184446841b0ad6142a933c45f094600d406885590abe106c933850aa7c715642af856518d11eb603680550a8a071c3d6937ca7c3010c23b8060a7bf019c03280bb003e111a9eec6af0c3d4d3e393860d269e1cfa9edc5b7036d4f660ca8098a7af1aa437551cb8062472a9eac59f02ed4f4e0de80d3218948a60c380cd24514f4682c843ea79f1c5438e8350a79b072c2a6812c834f069c3b653cb8d521d5a9e4c5af09954f1e0c380cd01054f160188185022d4f0e3e987e8a397061c8e553c18942020a760c031019a3b029dfc29b01094ef62e4884f0fc54eee1c28176a77320ec19553b78fc6213c2e553b58e7e428419353b386564ec698986269217242c88243db87b647ca9d7c7310e894eb60a181bd03ed4eae3638788a75305b418c8378a74f1bec19353a584be0992117c231045e1c228e0c86f10da415c3e2800b025914de03685368cb720cc19546578cb61c4c32b4ec1830e47026dfd3a51d8206146df53a5830e06046d353a38e4a1dca9d0c48f0d394e7e1698a00a73b1ae404a84cea1470e54851539b870a0f029ccc3f509014b360e192cca72f20cc192539584a643f29c9c2570d62189a8e0c0832382045a9c8c835212941ae398906aa7070e149c1538fa446020a3a3c73506aa1d1a9c6c8531fc70be41e74fdfa5663f7698983249eef09943ef81329eeb088c1c4821c9ee73f747ba8f730c563dda7eecfe31fba18b47ef4fe38c5e18d47f1538b9f6218d47e253898d7a1dca9c3c3c7270b216c48b49cb8716272a9c1c5b102da06c29c0c5b10ed94bde3b292f6a6ff0c641c18378a6fb0fbc22a8436a6f700f406c8060a6f3134c24d84810836218c43c537789ee11229bac6110d494dce36486110ca54dc625c936f87fa125a9b6c0f1030a057a9b5c7390f114da62ce90aaa6cf025c04d9009870a40229b2c58502c14d8e0e180f302654d86205871ea6bf02d41fe804d0059051e0a3813aa6bb167c80a535b859a09929acc0d900c54d5e10c85170c094d561c581b3243203ec85549df8702277a9a9d3531422044456b5353821e044c534535184d6008c064534f91de231430f534d914a06329a5c3810ed94d2639b8786a0b71e6c82d5347807e01929a2c7350d0a1d12194c70506514d0e2da8604a5ff1ce41d692fea68319bc9a088b90c421bdc382873f21420ca29a0c83711ea0ca437d873ea1ff1da43ad90fea67f074c950533d91b61bca99dc48f0999232e44288caa6731f3444184aca66f1d743ad84890995235648088d4a66b0e2c35c809505794cce358825105e60a928eac07900ee4752998c3e305da1bb246ec8c711b94cbe39987478f321d1a996c7ab265741d419253298b7217ca7c2cf851bee0a5c7cb5327871e1e22992c1131281400e3069002a64701e403a85b10b4d42de1fa90b6a643) (ReplayFast.packedGroup 6 0x54ce9549104a88f0434a2355318cb21954a97c4f7088d54b60b69528aa570564a94c319076e0de2a93c319076e0ddaa6ac8bf10a60f3aa1ec6bb0dd9509e3c894d4a72f0e04a13879528793ffe7ff88ef0e0a4e5a7eec6fb1fb954960228096aa4722b4a90c6af11fd1fd63fa87fb20ea1d5c3808326aa3f4c4c4c254a58b7a5292a8ed0750651185630a871eaa3714bc64555198b8216f464055178e4e1ca4646546583d65192a8ac46508c611747e655138e360ddaa88d04d0cad543e18c83b306ed543639083192a171cd438f55098ab62caaa83d42306a20d4c09d55058a5e2caa3d7c7af0e7d540e1298d1eaa030c641bf54d785da535aa7fc52f18ad53f635888bea14b16dc85254fb916e21c2a7ac83b29e953e60f18600a9ef170463e54f58df60c92a79c557190553c620b9286a9df1c2c3868652a87b0e9ca1e54ed8b7e1dca87dc60d0e4e43ea84fc38f213d525ea4b8c64a9d74c4c19554e98632539e39d834ca9cb216c84554e38aa6302aa70c5570ada300aa6fc5a10e3d5376061821aa99f0e140b694cea9b727ac19554d980f60642a6bc1e3079d53563988786919712ac4658624a9831c9ca6048878b620e14443536188124d829dcd3b90ead534e2ab856918f953460758300a99f1694a66c70f0ed9532e1c0831907420de2a64c55d15a1531e0f58ff0a46b139c2ff43cb8ff6216c0f5838320c60ddc0ac838f246a0f2c03d82ed057953163838540a987094c4c254c18cc61cfa37fc8391076225c3ab86ff0a8152fe1db87390f154fa69f48540a97b0c6492854bb808611ea7f3cfe7122d47760bb91dca87b50f43c554b98aae2b82a5bc319296b0ed41bb54b38e4a1cac65654b186ee07640bb54afa09e1882a56c4e70a4552ae399865ca95307ac0f28a80a94f1cb42e088faa86750cc559507da0fa1632a52c5bf18ed049e1c38126a9471e44a1254a185c6527e0ec83c0a4870564921549d8052007c091549b804e42aa28ac5150191526639087970ed9525e2ae8c5283f707ec0645495821a05640da549382ca06caa48c75325d941ee1ca910520f646da850d09521424412a47c7370cb95236333938919cf339c488548b869652260eb810102ed521e0748522a84f0e9ca1354858cde1bb2a20c74f28814e9e45f87ab11de41d49d3873ea90707ac0c854818c1a198435492f4a8ff044c1955287a50e15029c4c72b271151f693d86ed28f709b431b5479876a0d2aa3bd075065551d637386db1cf951ce100835907c951c60898111142d4fee2b593faa8df15742b98bf2a8db196c477546b8b8231faa34c1130222281aa33c9eb079d45fe33a917ea8cb0f3c886873ea8c741d44545461803e0972a2fc70b0ed951760e783e6a683094c9a0545b85fe0b02a13c795284d049e3908126a8b3030c1115089a486422487e5457872a2e72a2ac65d0caa19fc22354538a2617fa4abc72f12ad514633f8654a89f013c267544d884e133a673c8f12209337e6738cdf0ee233b2a25c6bd258d51260e780c8a88f091c1955441917e23bc8824a0180a22802a1dc1110226283a46bc39511ad50e617c928aa86b0b64184543383ce291aa18c1eb031550be2a98ba6a84f1a643c654258e621e2aa10c5670ad2154c60453fb8ace154c52853f38aba2992110c1cf04414fb689187749a2b17ac2f88d14a7d31c1c1934431822610c29e3c5ed1c813f7e3308fdea6ab16d49aa5209819a4822890c1c12241206e0e2881aa3ef03748fb47ad89c21eb29a7c663269d472e06691caa5ef1d8497b537987e24de29a0c6a926814b5627592d4a597135c96548eb839623aa8a3c2cf228d48460ed92108c9713dc32553038d524c0a823c073208d4f1635b93eca77f03c49e2403380664efa9b2c1c726c94cee2d7933aa59f138c96751b581a246d2962c2dd258948562da9214a43b00c490e52818a5e4a0213ec2cf04f917360e685cc91e70b4447948e78e9a239a480c5b112014ebe26993faa73b076c9f9536983b64f529acc031278d4c5e2db939ca5af0b7c81152b38b664c5a0a3c1d1028d49ee33092b2a477037c96b42b381be0aca095c051025545d60719174a1071e54a10500183b64da27c4c63b27d134ce3c893ae9a0300f49ac4cff83b6482a662c791210526c61709000920305b42d3488782da169438e837c910301b403792428b1713e4254c2e501910276a1286a700e201ac03786b709521d4404e894f13b626bc12b84170546221c255409d910212a467f87530e9e1adc2c5942509321da43ad807100d601bc2cf89011a66331493d809d1f12036c06e837307cd221e417888692035094353816d1a023e2491d89b089531a9c48088810b1650943b3875b0d4e01c4035923b095226c427e907924f71a9c3ad8767284a22042c5806b00e212ac91d89b1095213f488786b7093204843048219013a50d49a984171266043c491458ba84a1a9c038806b28621adc2c587570f9a20bc441927b0956511ca19458b8d4e5094a18858b0d6e50e44d8807100d61d3c3a8942f0956509c4fd8417137d509e2e89441284d50be4438883105e50ec93d942ea87348ec44387fb105e48e493d892a8b171adca1894250d4e01c4035858b24f650cca1c87cd110612aca23c417129550e635387510ea633fc4a7816d2871162e2dc94250d4e01b4038806b104a)))) (q (q (ReplayFast.packedGroup 6 0x411a067c383278900ce0678032a6771ad499d521d819a4872a12c79128494e7e2d8960897271d3c5c9414781f2051a9c9c7350f2e4e4a8e0c053273d430e02890c2899301448e044c789921d9c263568d806e11741f7861b0a7e107ab45c1bd2c895a260209096a8cf519c84a568785fe0bf406454258e621e1c1759424ad0b00fc03046d38e6e1b4c3c4568382264252b40c0e921ed41de83b9094acff0f8c1d8c2df25810ebe1d883af019143fe3c983af0f120b7c87f555187025542ad5d5ab2c79516e044945aacfb010c032567bac9e0c12b3cc07300f21332b3bc07500f216a241ac30f072a20d2b3ac7150e2e042aa37c38500ea01dc05e80bf23ca51bab39c0d90135504639294108c9b193438f56718712084490c566f83c20f02b36d26903a607640d9545981725162b35c1cf215559a60db81b301f6444aaafc02d02d2557a615c5771855599e19e871eaccb0c3cb29566383b606b25c9c7510ea62e4ab30c27b236d597e0e996330445597603a807706f9596e3af81b6acb30e54aa5549ba9360a42b23c0792c8d595e2f1939d2cab07841bc5653872a0d9ab28d1410b4d58260b59608ac9f0b6416f869eac9b0b64148564b83ae04ea8dac035236959260ec90aa84b3009c12c564787fa00b2797c5eb1e5d5916077812c8813102424b55f5aa3231ec2df8c94906b20d41925411a82257d2b21c2e704d5590627a8448ac7f1534966563d872a0f22b1dc1670b4958e639d95a10e3d55661279088aaaf5564aab5637869a58d6082871eac6702e405b83c097972f2c7de55a18636568282fc04920bd568618e802caadf0ba413554e1aade5384ad08c68a2470e54846912306d158c60ee83c097973f043b88fa0974f2e9c5e54fcb9f363f2c1e28f30ac5f16e46734b85a1fa2e12b16c095263558ae38e8348a7db0e549f68368ac53082c3004365872a0d92ac4d3fb2b11589e2dd8a78ac4b0134091562383be0d1ab10c7352c31587e2da9498ac3b03f407f871eac3702ec0628222ac330c741a441fb840e07eab0bc1d3078158562db920cac2716c42d1561186ae0d22986d30d2209206e116881aac1f0e54a25560d8d561d5ab05c08903654d5692e80c901124d52b04c53b0b49196e32d88daaa2f1cfc8829516ac0f0be446f4ce799ce4e8ab02c8190ff90e9614589de87470e8c1d256038d6e16d482d55fd8716022417f82bc97972f2c5df4ba7abfa155cafe8571148128ee51d8559174d296e2ac8a5aac030b7c3c455fd976a159451f55fbabfa57ec2b7855918112f2e5e58559149157fe2b6857914c9313e627856d0aae3002627cc4f0ac22fd2259c4b30ed957f662b8a6d0ac62ff2afdca590aaa29da9d8d3b1064957e6a5d805e9f8f3f1c7cb86e11f7d57de0b685a8abeb1cac64555f384ae2d42af8c5ff0c12175492e55ef84a22c9a9a1c5b926855636ac688fcabdb4e143ba55eb8e661e5caf4c67f0e89440e39685c10a5e440c3b955e78f2e4c7a947c797251d57964878774abc70e141dd816506f1578620b841517d154162959504a9ff14aca7f5549877255241bb450f8a2e143c06455df93e60f1a7eecfdd0c4157760b68378abb7159454255d98aba15a459555d78e76541aaeac16d2995574e4138852aba344642854bd797ae2f12ae7c5710aae29c2ae6d58d1061572ea9e80c8ab932334462885b11b60f1cacb86ecab8f1cb429785c122064232ae2c791284a56a42ef55c381224f6aae0c8c724f556fe0ac81b0ab7b4c4c98155bb828a0caaadcc2f90ce61bb2adbc55318094e4e1ab87488547095c9c982a3105e2332adac65f03c6459e8b386f2ab670bdc7f5959f078d56c646e86f2a87b22fc1c788db287a3312ad7c0e1036d56b61728cc4ab5727ac19355a98f22331427c9424a37300748dc55a789e2177a28ac50d0a2956960b69560ab470384033558b8a064a2aa31d463064d47fe0d891ff03655626ac48bf30abe293a52ad58b1806156452a552d870a54b2ad0c57517f9567e3d88856ab3b197c699559b8d7616e4a1355998e6e1e22acbc6bb071e3312acac8532115559e35686670d7a559aa72d4e50ead564e17a86ecab231f44435558f85ee237a978c2f725e1563683f8588ab1715542b78a70ab13156c2ba8a64ab0f16fc9c4558585ee2cb2ac1c3570e9556061998376aac7558c2d4557f85ee1bb2abec027005614f2abdc2f9162555e605d85e4aaef23d44648636aaeb16e43c5557383da0f3a802d00525614bae29592eaaae31c04192556fa9c215ac2b78c18aacf0bd4a99429f85ea0a7aa70ca8314b2159c536546f80ea557aa10d4e1284251bcab3556d86420ddaab4d4e12842556453693e318ad5386ab694e12ad155b66288c690ac22fdaab5c0e9214955a660c85551901559e62b855b17f9559627884f3284d558e27885e4aac30e14aa6837903a606c2aafc37906f601dc190555d80ea01dc1bd555b89f24102aacc5770aba15cc5285557aaae15942bc8c02aaaf29542b08a7086430c7c190802caaab01d403981b4aaa7454c1f35551874e0f92aa7c5071fd555360d881b501b6088aaa5c2f7078d55261728788aa8f1d6c3c4554586ee550e34b871eaa83045c85981f0aa7f1e541d3878aa1a30144868553d841a0f9aa9dc6bd0a4954e61c79537a70e1dd2a83c3a10632541aa9ac24f0649) (ReplayFast.packedGroup 6 0x5da4390803729c25cc4680868b027a3534663814f019a061caa08cfcae63348409e976908a211e42bd8d4d1136053c3ec960919f953863908d1708f21a2a690d7690ec61d943ac87212efe05040a294e10ae215dc6908d0b19de345c1ad833507ce478c0718d0500ce540c23c86089a435dfcbb494e10ae215dc0a2810d1a42540cb9880e100ce466439082112f0a0d6c6a68cc308f211c4bb8cd4924ce351aa81c25318c9348607080672f0e3482a70c1450282043439097712a060444a708c6f04a65e0cbc6820d2f12348602f92b700863482bc6c7630eca5e2e8cc81b6af131c8463782532f0f466495b8cbd1a4e11e42388d2524ce348abc1c72106b633ccb708d0aaa07043439097832f0a0d6c29f8d0b18de4adca81577182225dc2bc2c7212f060d6c6a68d451a16083c9f05783a33259c2bbfc7212efe29dabc0c6a90c4e233441d957120a5572eb4395caaeff29cc12997692efb1aa47ee5109a2125302ba4c6b12e915dee10886028f531ea430f5731aec25ddc2b8810f15a135863db93589a2b34546b08d12a71f21a442f4d618bda17c46b0534f897e489a99fc0d12d5e127c9c74ae18d52183497a4207aed21c3438587590e421d845708c51190231f4103853f0d5251049a78c8318fe1b1c3c487870d3e5cc499f57798d521aac61a57778e42315c0898ae6aeeb2bcc0898c68aee7010c81857718e4229b40878adaaedf044456d53258cc231ca4dec10d0ec61d943909555264a26f2bb6c6af26715dae0898ae2aed31c8433d97678ce6321abb2c57114e55a9606e81b6a2ff1c8429f803907de107cb528c570c1a1abc393917eaec708543045761941a044c532575f80725a92b3bc7630e1e0304b3b85de95c32b84baec11318a12ab65da81131559356e2a585471ab55d6e35b97598c221a7ababc25326195d5697f83b1210559fe1d395a9294633141c087952cfd5d4e1ba8cff2a8959feb3f9550aea303ec9b4574f8ea64032ba6c47d24355d2e1d383e2a64f0f1c35d9326ae93095c7ee57478e3e0cfc32e5745850e418aba1c6bb25f95d063638652ae7f094c7ee573d8d8e420ab9dc7510f555ce6070821cae6f1aec84143b189f20ec2b9ac6c7284d56c6ad88626ae67123c480573189f213c490d565583b65952b97c7370d8e1952b96c7670ed206cab95c02b004600741c2956caa8303bc0de9540ae5316b42da8176ae4f1d9c3b582bcace700f4b395723808e4a22a6fc253160d3aeea6f837c9b775c8c75d8dba8a4b198435e872b0a495a0603b82e52d015c963b2876303615c8e0c38dbaae43061c0c08d9aae3f2a342ac8c72ac571c54b15571d8a965822b8dc1bf01aa1f2ab8cc4e908995c5eb8b8f4f1f2e09b47b75717ae2e09cc1378f60ae2f3cfc1388f329d7f1e541d7878a9b7b17fc07486029b4b36940c281811b7936966d281871d7d38b67168d7c9c4f389c6b85715a3625c4e00f80629c5738ac0c18e3c9c5b38fc0c18e2c9c4f389c0c18e329b7736ec0c08da09d77061475d57118cf65c42953d2a70de55c46339866b19595c3e356928aa39303340c39359239207e2b86c26b0676429a08ec02702395c2e079812cae1303cc0af5707871206cab82d2d905215c0e0ec837324015c06278936eadff08f4320826aadfb1724076858302ed5bee96c879eadf31cf43454e87837e3a1ab7bc3f509b610e2b7ac6ad0d522c82b79c0b7018a147ab78c1db02e95bbe037806d1b395bb626c84e31c0545860de9160add706f4b759161a2c243b2b75c13f1aed5ba680e8608adcf219c3df56e580820972b71c38b0d6e587a9fbc7450eb61d7c9fb8308adc303840e88222adbf1e5c30451af81aa46ba888c0e322215b76aa681d10361592e080964aadb700fc09156d981c2088ab6bc4ef0806113a9c3d44b05f24e1a57ac5bf148329040f681eb1419290652081e715592ae657a8bd91496079c55c4af5adae2bd40f28a84adaf07b40f58a16adab0b7c8a7901ea3a711648e956d389ca1b1291ac48f24553ffe2e792350b453f767ff86f71fb93ffe7ff873eada313c424b5331a66228742b48a1aad9f2cd45a3856b14414cc62bb8571165d26162e4815f0fce22ca461c6bd130a230c462838f11b64cc2b66c20107560f82b65c4950b45230ea2588c324f55b261a9820907c15b1e0279646a52712d494956c58f2e1d12b61c6a70d395b0635a9008a193073c03a80e92191069e0d481a6a16b074c85a56bf90e6005ab5ec19b02ed5aee3a68522ad73072c2a39644ad6f13849be56b589aa152c9be517181ca07848b856b381c21822b58c07705c20322b57c4db07ea10dab56c467237d5aae07881bb02bd5aa614882450d395a9e0809368a34b072c8d256a587de1154b51c53f0835487e9ac921f02555a8606f84e7096a026400f8496ad275a4c4295575871e55d2b4fc2531fbd5a761c883c6ad37184492248d58d562352b4cd3852c7956962d895a4ad2f05b4b4ac38506f15a4e41f8366ad23056c8975397a72e168a1b3c30f06cd51f682793dca54f4a9c39f524b8706492a489c60d0d52243c4888913118a23443d8947cad1f49141459512ad1719ec17a86ad2a65491635b9244ac2b193cab754738f3251caa29c5b328a5451e0e29146ac1304fcb4555518f2a5542afbc0952c29579e2d995e6a78b16c4afb504783c2)) (q (ReplayFast.packedGroup 6 0x5f8690292ad01aa134c2f7850b111a21b4bf057ebafd606f40dd8d691ad65f2cb2557ebadfe015403884d301aa21d444483f510da10e431496af01aa134c8e9854b255a1b846b484772cfa164c3448d87029e02e405d89090da95bfe16182c5058e0b2c6b98d712dfe361abf0c5452d5d5eb63708d74847f08f411a82b71b02135402a82931b0a5fac6b680d52ffa0e1c15f875b0ece06dc11f83d31aed08fe11e8d7300de08fc11380271af20ddc1f297e1059e05d43e197ad1ad55ffe26c8d86affb08f411a9111056d5fee6b782731ae95f8ebf18d712ff335dc8bb826d1add5f8ebf78d8705d21904135801d2fc55fbebf78d752fca5fe2bf7d7e5240a35ec27197ef26fa21c412f90e91ade5fec16d97f4aff735c416a863504520992bfcc0e100ce11e4bf857f788f2019abfad11b07ba35dabf9c6e11b0d5fc63708d80afdf152c6b4916f83a245babf6c6e91ae95fae6bb92d72fd31b746c357e780ce5f960aa8d76afc740e46bb57e183925f7e19c8d68afbb0ce46bb57db866635dabecc46b0b255f5e36f8d84afab09c41368d851ade1b848678d80afa741346bf57d18dd23602b76c59b0a7923ce1c293da901b20346c2826f1ade478c6bb480daf9e11449028d7b08e211e46be96ed0c6a0fbc40688f2af9f038cbe6c0672f97053c6bb57c98c6a0fbc271843e8c7b21041b3436d86da0e2c3cf46398c7a18e2be3c46926ed5f161c58089036d5f0eaa597c193d654d2787c5ef1e1d5efe35886af16515ef62b8857718c938a66dd8e28a8af515c5ee4e8f97760e545bf4e1f828a050c70f4e8d9d1a17ac7474ad987062b62b67cbbf02262ada998d3312d9d5eeea388a6e9437286c08781111529286e50d8113140958ee2d8963aaf7316dc26257b7a55a39cabdad7b51cee12846c057b58946126c6bf4d238222297a678ccf11a465eac66957b387de4902bd8c1bd0a9604c2bd7c0ef21855eb686e827caf57152c0a657a78e425e9abd4c72106b6330abd3c35b1a895e960228124af47222cbd0c8770905540e0a68d5b8e42356ca81855704a6328a6adc7210aa615748bf4cfb8a96151467d4cf78a8e0532670ccf719c2356c0a6579f89ee113abcec55718095e6e86284c920c7004c21b4ad9a0c607641bb42038406180a509ca1302222b62bccc1db0b2a05e2b42c0e52d092826504979915a215bc55f57998ac6156455e4a099412282c2aa8a0caf2f186c5fc4b6f8e9e1d4c5b7579586ae0d1abc9d1a90f715d3e07185938086018a25bc4b70b265c02a62c113298a421a4e2c3952e9d26ae4d585570ad227124d5c9ab0aba26caac1c67b2b055e460899086af1f079447f87f903155e362da9192af131a9c8ea57878a7a5432bc2c3812cb95e0e35b91d4a0171ae4805577fa10216329bac07900ee4dd2bbbc7170e36194abb5c6ad255556ae18795aaa6230c2498a4eb583ca043c71b4e25a62238926d9cdb31d6a06147185769a3ae1a8285bc4db216d5d762978588ae831d4c0f594d4abdb0c64b2e4e2d80ee01d418c90629b6b06146da4dbf9b7e38b2ac1c65f2bda1cd405a80192b06017ab9fc18303e15cc64368438ad7f01dc03a960987020deaaf6c67313f1572e39b86112e8151b633a825328da441230ac7370c2956c6014853924565bc42d154e187060aa416e837d03b20322a42c6752e7d46ce1c595caa3571e4439885b90f160e3c2f683cc9f130e54af6963c9a43199c46f4cb7a5be3e2434f49a78d52521221dd0e907d5081e27991a2829b5da44d3853f0e42053464382530e425e04643414d829a10ec6908569040d269e39089a718ad2ab62cf904084eb455432a412f81de04ba0a6c43b1a4209d40a68cb704165da4556853f2ed6094c829517f84a631ba13ac43b1a42055413a4aad9a4210ec10597772ed2269e62989a72ef9204e27884f90d3909d6690843b042e082c55681e32ed21c2c388834b069a45fc1c78261134e0f244098274a2ff10ec690820b2eee5da429f856d02262afc6a284771a99356635482f92b61344e02791b308593446129824f1689343e1299780998f1c14192443b9a4204f4bb487630eb210ec29f8cc71a1e35346ab814f203a33f43048d632c1206f42f887dd10025d748d74d0faed2348421d853f198e04f4677847708f235146aa814f19ea58240de87dd022620048d74cef8e421a2a663c7630eb21c8468b8d0f08ee40743049420887710ec4d3c25318a510ee6638d21027a5da4677843b1a4e347c0a78cf101de58243ed87e30fa2228c4d38d01197a00c40c38116934f114423c857b0be2349221dcd21027a5da46838451134e35340a78cfd2c121f6c3f1886110e6228c2bd85f11ac640742378d571aba0fbc8bf843a934f341c020825d046e089c12d90cf29c2269a683c04104ba08dc12d87650ec234048ca82bc934f348409e845108ee269c0a78d451a92351c2f884d50af64df467cc8691135269e4d389a918a217c46aa8d5919f200e41f780ef23565c72677c7211a16345c682814f04b6433c0208cef1a26097402880ef044e08dc683806f29c23444a1084771a1e00e4b5a83ef2d7d53863b2876108e245d468082bc998f5da43b187590bd2182466394e11a2e433c68254e181ca348409e973122f234040318d1f197a00bc0a780cd030e55046784cc78ec61d6430485e91a42) (q (ReplayFast.packedGroup 6 0x4d6a0dcc1b908a20f6c6c080b70b26117c6bd41b987b636040dc84d71b0607846bc81df1ad207546b681db253634842f881432fae45820dcc3db1b0234841348d71037232ec45a92cf1ada5bcc3d68d7903ba07640f08d692536360c2f781430a8e431409682d50fc62244451884f0a1615fc96586ab117e1c94af247ad87b6360469088b52de64b3c6b682691ae2014c0dc82d30166200cbd18d6903be360c2f797d70f5a07dac0bc01f00c15f5e05b80c307860f141848d748f5b077c3d68d82af4709a46b8805307b6360469096f303720b4c3e2880904ca00440a190c2ade70f6c6c08d2104d235c403680ad1ad6075c0ec81db1ad235e46c185471eed51ce448850aa59f09a4beb4d2181aa601245ac629116a35f41ed8d81067635b4690846b1af617c445a8d7d2dae0f6c6c08d7f2f6a0fc4bd1850a9a4322d46be80c5089922d645a8d20a3c7114c8e84d2187b636046908d6903a235b40ef8d830bde180422c8545180522d61ed8d8109aa34846b481d71ad601b40dc82691ae2014c0e88d6d01aa07746bc82d3016622d43e2886d03be360c06280c308a21514965843d259e1dbc31486d51b0d34861348d212fae35b2690c54b07b6360422c84d504d235c402981b9197603542f881432f621f8c3ee88731122228c21b843d259e142c2bf800f0d561f141638d2087b709a46b880b7067635b41ed8d852de635d41378d771ade45e48f1846f28e635a46be97cd90de415cbd8c1432f6151ce1ed8d8504d235c4228846f08ea35f46bd862f283215142a594731b055bce1ed8d8504d247e61388d70a263152c6b443db867635b41348d7119723fe46ba82c701a60f6a7fcc479018a02dc061830523e6148c7fc96f287b711e405b83db0d1304f403343db88f244c46c186892f9a01b40058d6b03ae07646b483db23f144c6898947383be35a2898c1db1ad607846bc82691ae244c41edc7df07b51a2627098171af90f6e1348d71219e35bc1148479016e030c132826d0c5235dc0338d7507b647cca398688af9b11e41348d7100a606e405990572f9a35a4c0c8d8303c2076c6bc91311ad55f3605b97ccb037053c0335819867635b41348d7123f24a6c0ec8d790a8e47028fcc1b923f1605e27284dd1b0e35fc2019376b02b1a646b9581381a6601619d8d6caff30cec0a18d6ca2875f2c02f426984d2450a8b8c7e310e610f2134d8050c520cec6b682690c82190c6c38d7d0286138c05b90271af60cec6b680c33026360423c806722e235e4bfc80d31aee35d41a991f2b027138c1f780d508a65fe421c8d7910de07640f09057253646946c1426984d204a46c291831aea09ccb728d6eb00b02dc06190b104d635bc00e802b00be018c09e98051b0a09cc6bb8d7506a64442c02c33b1ada409cc0284791af635f46c097b120b25ad2befc3051ae91eb619d8d6d028635a46bb97df067635b40a18d6903ae35ac09e80b700be01046b782d30f5a09bc6c245cb8a8a5adc2e593e1916a21ba3d6c13d27c235ec033847108f235f46c080d50f5960462a6843caff306e416b84e3140215346c181db1ad64a6c03690c294031324500806f087f003c6b9843f0c524b7abfac2a706095fbeac180c905ba5f8abf4c64f2f3d5f9ebed8d78a7ef08f4bee9182a3130b141688d751b0e03ac2769154a3070cec07182db04d6460c02f918902ad460e6b480e305b6010c6bb93f72306038c0338d811b0a11ec32797e8a7ef010c6bd8629067635b40718d8508c6050c9fb806708de35f42a597b120b250629fbc0e3230545f6073917ca7a3134c96bc3f1090545c617380e5067635b40de9803203a018c8b88d7b003a360c1f7826b0a9a18a49e8813086775f5c96b8d8501c235dc0aa91771ade09cc6ba83dd06764fdc1ad501988de5c4c80c57e58dba3602bf1c6df1ae95f5e6b892d71b0a5f8c6c397d71aea5f94874826f1add5f5e96b97d6afc735c4bf197f91ae95f8e16f97f4a5af5f9c6be97ef1b0e5f8c96b57e788e25f9a96bcd7725ae35d2bf3c0e12fcd603e175937709ee00940644f778392014400687c521d620240088264801b002c0068f76a6c70b0c16d8d71045a09943ef9362b01706f4c05580dafda3602b1ac1032c69602e6b481bf068235e2c04c6dd1b09601e6bf96d71af95f4e19a8d76a04340746bd80e500c640846be97c910de415c0985021808235bc1368d751aee038c03381551ada09bc6c2801f2042404c6c05021afa6134c03880d508e2409c03380631af64ab400f93771b0e60146b8805305aa35dc0a78d690be2117c0de9020b00b11c432190c70891600e00c8079016a560c6bf8d8500c611e46c0847110f235f2c00c0e301915ff60df82c910e95fae03782cf0f89457616382cd1aea45746b957e18806404abefc3391ae14a36200928ca2875f7c6bb488f8dd2361243cc45901aa078c1fa805509a601c44478d752dfe5fac43c87c5037206fc0e081bd037635e46c18d691ad6134c3708d87090a160ca44817d282e0e1490c488f81aa0fd426980e3240a4ab4bf08d83111e06fc0de81bb1af235a46b5807523b2474c6c3888d10da10e431a83411ae1223ebfe813d240a4ab407180d500aa134c03885f123a62224447887510060b0c8a181f6affb5f846c19205255a35ec07180d509a6017c00d91d3111a21b4b5a913b1ad1) (ReplayFast.packedGroup 6 0x40c6b4806d038603b4052854b21d5191e6bc81590c8a35f408180210372197c32682e90c8e02c626884d501620322323c1030c8a056432f864d05d2173432386291ad2070c0368d7d00a202940768029003600840dc8cb90f921f2c059884d10e6415c8d28d8309f20324058845b08720fd46bf87ad0ede5cc42f347ada28e6052326d6752eee194c38c810a8c9302ec2234645820635a405280ed0c8a134427a84ef09d2360c6bf8d81039601c4690854721d5191601484470c8a1f8c4488451067611bc2358d6d1b0235ec2f891c1259a35d4324884f2ffd19160818d69005206e465c87ad1af2193405781bd038635b46b581070212113c3ef86451b024a946c3846d2fde36123efc6491aea00a465c844f0c8a5fca326c1031ad203b432647ad820635a407681c90c9b5fe48764649820635a402880a50052193416d82dd05b235c46bc8d73039201bc32487c51a4240446c046518fbe4d6a326c02103726002324c809233a4d6a31cc7ed109a2084116827d05e6466a081c103003602e48a14469829e017a081c1032fa635e2081d7dd1ae2014c0808d6b00da02940e284690b9a040c26884f709f213cc3e58d7d1b0635fc43d858511f1040e23497dd1ae2041408180211972192431c8d85037209c43d6464988d217340808d6b2fba35c408281030052192432687ef1afd193601484690c9a5e7c6be85cd020235ac03680a5038a5f746b880530206041432487cb10f60fd402981b9197212142c1881b0e3e1a5c328481b8f02179a326c4690b9a04046b5806d014a0714bee8d7100a600a408181050c921f2c43d8d83103635fc2c2848507ea193240dcd6b0fdf014c34c8651903635ca324c6491b061384326d79f1af9192665c979f1afa192426d8d7e8c931b5434a87810e3d173601081b90196348406484ed1b0111a60808d6b2fba35c401081b91b0e11a40658d210192360427484eb09ce35f46c18d7f0b0a151496893e10b9911a66c38649020235ac03680a5038a5f746b880530c9a1f2c43d87c9116e00a43288d830fde18d43168d7d1b0a5b5c22597131afe11a46c08585275e35ea3f7c771014a5b4a328c64d005247146be97dd1ae218d402981011ad601b405281c50f92097c00d935b04ca35cc11497d51ade4ff46ba464d89c6137cc0346498e7604140818cb90c221c7a1a2c6490ca21c7a058c0e51b0102963268d870fde35f405280b101da00840dc8cb9063a42d431486410d8e1b241a28d85020a14ec6b485e71b06469447587e31afe21cc34c98111ae6116c8c48d80a16b0294161802704d5193616b864d1af11fbe05297e7014a00a416b97e91b0d1936bed80a4868b191c32640a59ae20b1c6ba81b900420b0cc008d7122ba36041668d73058e35d41698d7905aa361c05282c301da06e465c84f91b06550c3f790b507820c746b683c307a61a5c2f79637068a5bac6b447ef85aa361c2798d7f09ee35f41fa84f91b060b346b982d31af202c4076835d06e635ac2c293650fde21ec242554385aa1b346c3515d85aa361c0dc84ed22b946268c482cd1ae11e0e3c19542ae6314ecb1c571388da46c2b7ec2df01920c2427c92fea1af136416b87c48b9717bc0e08d7d09aa435c35e85caa1af17bc0e081e30b7235f426a84fd0dba361430085450b961b0c4e190d6ade735ec6be83ef09aa015403c84511a4206e427896f31b0e0cec6b680e3300245548ac82dd1ae235cc6bc8635037e5cc4bf556f389e206e4b33c2df30014b364398d7b08a217c469081b919724b346be805509aa0fbcb5a937d0dc210e46b485451b0e18a46c186950d3246ec6b98d7900de06fc1e297fd0ffa07dc09e813b1aee579618e81052ccd4b3637486e11b0a361c31f96d6a383348427e8d7f2f6a134c285484f89ee06e416f98010032560c8ba8d848f4301c426b8d2109ee0cec6b681b90286151c8e08d7905d61e846ba80e33002603cac18d848f43151c0a1805300e2070426b85f11a4206e416387a10f964b34862817f109e5bf46b55021867635b423c80eb00ce06e4c0190f71b0e018c00f95e51ae240848d88d7ca0430cec6b6813d101a360c0e097cf1ad2153481055e581d611e4033911106a635da87bc2df21ed4fd613682711ade433c6c252cfafaa35d286bcd2100aa0cec9028d6d1af6070422990d6a5370b4413f480d81ca13ac0dc880d1b0a560c06492cf27ea0ba494d53f59aea361436f8d86a59f13ac07281b91b0a560c8aa929b87b635c2406c0e509d645846be833b1ada06e494d8d7522b235ccc0180c922aa476c16f8d711af2361c0df880d1ad2152c810529ba03a433c07284eb22c235f40dc8d7b07de115494d8d7f00f203246bb96ff067635b40698d6f303635a40de854b2596138c6c382e904da35c2965c4c9086d4a6e8b08d7d1af61154b7f833b1ada034c072807109b635dcc0d8d69037a152cbcd5161a37a007c8b08d85206a262e00f91751aea5bfc19d8d6d01a6100c6bf807107f635ec20280291972360426397b509a617c422f850b1316222c444887710ea5ff49d781bb1af2160c6b591c3297a59228b0d1bd080635fc1fd8d7b07da45846c097b509a636042308d21067635b42f8850b111a218c9fa8d6f232a5fb28b0d1bd01ca5c4a45ac1b905860b2c3d6d8011ae90f6e13782711ade46546ba426984be))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc285813d255a18e6021805e847f10fc6be80211b0e04cc6c2958303720ba4ab78613019213b46c0823f0dd25f7a309c1331b0a172e07180e5301910fe0998d850042361c4278d75087e0394be8454f808244d221fc0211b0e213c6ba84f702663614ac181b904d3032417491f8804304cc6c280210c5218ac6be97e501ca4062010c43f1b0209a46be84e30266361480e8d7b08ae0fbc21c887104be00846b880e5026636149ad827104de35cc6ba8d6f05b25fd2010c021127a09a46be84e30266361421f8d81203a35ec22b83ef087221cc02a833b1ada4b7c6b982d130161f2cc098d7525ba153a010c2690266361435d95830042195c2e58041046a00b4309873b0ca5172e35d813304d2195c6c2854f27ee5f8a2a7c1331b0a10fc6c0901d1ade09a46be84e31af6115c1f7843910d643740728d732ff608ac16d830505264a6a134c26909d2360421fc133301109a60998d8504d235d413882731ae235bc1edc2352dc909a60998d852b0622d419d8d6d0372038c8ac980122aa35cc16e8d7100de08b46bc805307b606fc2378d8104ca348440490d6826704cc6c082691ad2153c6c3843f1afa11c431f9377196a00ac4c58d7f2c2a360c3d08d70887f10fc6ba96ff02663604690833b1ada09a46b4822f89aa06f40a184590a9608bc007979a8a9f10fc6ba81332fe108be0a18459045d13262388643218e113221fc33b1ada600c264843f1b0d13260998d81067635b40dc884f068635f443c8d7e887f0cec6b69803087e48146bd81331b020cec6b684711afa172c43c8d832de635fa21fd2051af6038c1348d690d1210fc2a585471afa45846c1443f8266360422f833b1ada17c426c8d2104d235a40de8c030c0245846be887907de4b2c6bf84f1116904ce3f6813308f20394b8a4133adfe604c32f81331b0e11e41348d69067635b40728689101a360c27281bd1afa40d42a68043099235ecbe48a011ae10d0e279966684d300840dc97cb027508be0de854b259508a626a8453229104ce0728d85026635d427681b904524fd46b8422985d219049a8416187f65f1a099d0211b09040e28f85b30a4502c635b82c0814b03ac87b4021997200a40818d690c8a35f40588d6b020e042401084d109c6138426d84d51b0e360c6bf8d810b3e125c34a871f0f02406c9ce8d6d0a26050c4064021b00a04cc0108d8704520d0c6c1843f0c8e040c6b480a501da06f411740218686360c099843f0c8e040c6b480a501da006c01081b904d235d40b08d6d037a600407184f100be35fc09e80712189058609983431b0609a46ba8647020635a40b08d71087e02943228d7d0c6a18e2134c1612faa35c2099c64702c235c43228d7d020635a405281330a9e361c31a8f771af20b7496741338c8e05846b886451afa040c6b480ed0146604c6ba82df05b204cc6c38d730fc218d4134454f8c8e040c6b480a501da0bac1728d791ae607248b44161820635a43228d7d0a96153c16d8d753026040c6b482e71af207241708d7300de02940b0454f8686360c0588d6b020635a405280ed004206e421f86470a9e361c11484f9019243ac0de81c91ada35e43c2917b0bca05cc10c83c08a9f18ec2a746478c8a35f408191308c7702c46b58109020600a400d8021004e32e413596390c76460cbd645cd89e22ab22a7c3431b0600840dc8d8109d61f7a21fc0210372032c69080c909d636021a1c54f1ae210fc17381031ad2072c3228d7d0a9a02c46b58109020e02940768cb90b9a43ac03780711ae635fc34d83430e3d173601385cc887f153c6b88027087e604c6ba82db0b9b1fbc314826a887f35e421f86451afa03b40818d69039615340588d6b020e029487582291b0e0d2c39c877113a510fe3228d7d01da040c6b491a50fc621cc3ee854f1ae2072c2a68051014a173487597eb087d17360588d6b021232e4c098d7505b65c3431487ee8a9f153c6ba86451afa17346c386350c8e040c6b481cb0a9a029407687ef001a43aa323c6451afa040c6b480ed05b235cc32891a48c733ddc6bc8d7707a6446a2e6c54f1aea040c6b481cb0c8a35f42a680a501da0b7c2e6822921d5153e0818d69039619146be854d014a03b4c09833b1ada5f546c38229045f050c862422980de01c46b986991afd058607690ea816302c41148d87004206e416f85cd300208a46c381031ad2070c03686451afa014405284d109e613e427687cb1afe360c6c0887307ea153422c8436816335d40b098130f5a19146be8021037202c20b0d8130452361c3238d71020635a40e186451afa03b40dc80c705d60b946bc8d7306c218e43d6816109c2160c6c186cf0bcd08a61148d75302608ba114c2290c8a35f43238d710c6a040c6b482d91ae6152c9b1422f8c8a19346be42298c8a35f427186471ae218d408181591ad2070c0368051014a03b401081b919760c7408585270fde1f243e590eb04be21cc2a6854f2faa09946c18d75002a08a411791730872203c6c0845b04f11fbe3228d7d020635a407680210372032c69080c91b0213ac2738d8311d635fa323c0270c8e1fbcc0993e71ae91fbe3d686451afa00840dc84d109c613546c38d8105d21f7e07280c88c8f5f6c3238d850fbe3484c098d810fdb40846ba47df8c8e361432086451afa361c326c4e30c991eb63228d7d0c9b) (ReplayFast.packedGroup 6 0x132a254c69d0d4613dc254561584b6097411b9726abff036c913536da6da4f0c9df53d981b64f626b5c59f1ad5425e0259096abb30334b9f55cf83865c2aadfc20107c156260a99684ab0716cc304875b098955ae02881c90f910f660ec92a087a30f441ec876ca243050c890445788ae5ecaa0dc7152835550e23c8477262d5426879836aaa030bb427e86f2a9d71ae480454dd85f25352a3cc6bd25f90f363ca83cca65f19fc9975443a05a13ac05b85e480070754001454f8712153a810c6ab2041501e32f96c4a80b0d54b3f53fd8d7a244c9c451318d5644c29c2c72d072a44949c2908c94034e4c09d49a18f3616d41c489a114014fde2d99192a7eb056cac652a9a5521cfa83cc5b520f14fce08695bea7cf1af447453e3acd20b029f0c5b52ef54f7636d83c6a7771ae493153b18d5a1eaa3efc4ed0fbd4e8633f903ca7371744a13429f8d5a0a7a6decdbd0a3e17fa0c5c11303154d962768522a6c705540334ffb80fe3fec15250c785ea431a9a8c6c724361a94994c6b713614c4e62c857114f14ba6351869d25af0b9436a48eb8d7a23aa528ca510ac257fa528ca510aca15c45f94a51949e155c5284c51ab1229545fb8a670ac63142879c06f21e54b4e026842ca3af039c111505390a644927acd4eb24f52cce12994eb26052c761a5834d05ce04ca1f1cf5f06c23d8a1e6c3e30f150ca68eb9053079a154c59c90990cbe0c0c19443cda0a6475c7ac865f163a19fc5988b330d5218349698b3725d21aec662838f25ae1bcc2f89303119a22e442d9443079a2c0c1d38b0ca5d3183435486ed25af236c4629302a5a71cac35e891329da2caa829d5d920a5487e1d383e32a7d0ca6129832904b63472829d2d316690ca612986a90f9a1eac82988b920ea14fc1949302a3af475c90f856925a7154c59e52cf84a63a5a966c79507025d2a961c6bb0dc24ca43c7521f8aa60be484c8b0ea3af0be458690992bb22cd27acc5672a113d5e01a841b2dce020a74bc7cd0eae22e441d8e969e171ac412b92e09d2f331c3104dcf83be17923bbc3950eed27f67278f0b1b9e3a5c7ab8f59093e487a303c6070eb20bac0f08785259a4b3c03a84f913fa22d428c860893fb181c386870b0eb21c843b092c3259a4b4c1c481b705d607843c292cf23760e2403a878503c20bac27c917b0b3e05b48eb92d707d65a1c34589b113fa00aca9852d786660d4ca4e868b2a61181e96182eb03c21e1496692cf25a60e2427c83a1200222d43cd91bb0e76181c38f832d07d603ac30452d385d607843c292cd259e13e41e0816d0bcd4b460de81f0a59f06ccb83939aa59b16c42da9416a5871e140f082eb09f24764950807523ca5c1c98285b121e94afe0a291aea55b05148d052a5821e044455552a3861e4ec2368c7370baa1b443c346638cc61c9c87143e38f2a0f941f183b10f1149ce0ba817b03b6168a8fcc4df25ad047600e811ca3e302e4a6e51df805610b28e3c29b052e3ce2509ca130226043c53551c18092471a8d2c79b2695153e1a992e8854f0a9c2a7519d8af6226c44f8869100210dc05780a703e133e627085ed0a8a10dc67c857aa337139c24b45c989ba17b42e450b3828a46bc85991a0a31713749515189818a4b4a8c1c1b3008a06c28b4c04b008e06d285bc071216d458611691df04f945763d586fd0c3d455607d8176a29303ec0e78176a28f036c8a1c045013119a6afa8caa8c9b19a432651318a02459a2e9c5d32c7543de35a93a09b07094c6c1832aa1db186443c50eb86e6400286bc04100c9431e33986ad0d7a500ca0f50b58d6e0a2c1c182bea043140c375501b918a20cc1948620a0331aaca205011a996277c1d0810125be0d42802c7350e953dee09b831928f13cf620b93dc9be31d742674de583ca043ca334d878e52360463b4d85871606c26c1d3130c45360635494849aff1ae415b82c10ed61a642654d7da7760dda6bdcb470a062c9a6b9d3e31ae615c42bb8c509af301e427892be8f031e046f88dcf052a37926bbc75b0ed20f8a6b9d3e31ae632026bac513044935ce9f1856b18ad35c635586a9187931e663c85bf192535be1c083e49adb073cb9c4cbb8ed60f92541ccbb150629b42a98a769ad7076cad34d6983b642aa690c319252d32ee65c95cf14cd32e62b493f298071c5438e834a955b55bc34f4a018f360e24939498bac960d2a47cc6b90a3d23ae35486610c1a1bac46e861e916f0a748c58324916b07842f2488f8d6e0a2c3514879891e47aa427d56b01d25b1c265481b8eba1d6c26284cd101f037c04b480d8ea24012404c6b92c591fbe38d871306911fb6b2595008fbf0bac96147ad81f65af23d0c38907cd1e063c08f7b05323d1a3c0c29b052e3cf2344c75d2cb5194606a91f08c9b501ca0246478daa13cc351461380e60e14309464581ba0aa495d463b8a9a39e2309c0912abd172e244843f8d6a486a19dc4b925b509a61ab8908847f114482641b990ba120a099d0a704d5008611f86290c26008419d8d748043184c0108d8702663614ac181b9087e36042768268887f04cc447423f826636142e5843f1afa04cc6c2823f1ae218bc19d82711ae90cee21f8d7d0042361c0998d852b060cec6b681b9014a0b7c1a183091b0203246bf83c31a42135422d84f907ea360c21c81c10bde21bc4368803111a)) (q (ReplayFast.packedGroup 6 0x1d4c5b285ad16de17444b087310fbe4e6ac0fc7530ea22c7c1c18b64a4df221c93782870a714d2630886c70d3e1d6c9a4566bacd606da425c1bf25524a9c16b84d901aa212ac0ec6851a65401e3a89006b0370dcc0bc58198e76113a56cc6b72fce0a2c44786a10e362b64052543581ce50d2b1ad6350275605630886b70d4a26c4a5548c38cc2230ac09c79b042e0f92c08c66f2e91603e24d858683f31adc34f41f38d6e1db2051c1f9014607ca9d4c3852751603626a8436b017160c24b58098e6a5b12663c8c51066331c98158078716025435c82c0ab331e4cacc58058d52094c30695c90c4151f6357860d28f955de3069576a91f1844363948e8c3f1834330861eac170834b0557f1851e0df2bcdc31924e90dd638f83752e09487e1c083a72aba487aa24c69d0d460b94b82540ba5be508a943d597078d1bfe37f83270e021c1c94352cba7b616dc3b484ce9c4b00fc0314d999b3238926e1cdc3030a060c7204dc3804206046e14fd98d5239fe0ad92549b6701d4a244d999b66061c0c08d98865f0cbc888844709921d1c27484f51fb21d1c73f50318eb21d8c2ff4fc7a6523532197c32f099240f480984c90c9e0cbc9948fc69f9737dc0c38f269cff085ca1049fd8eb21d941f5432f8666053c0aa8153027a0d4c1ab832f1a020f6c81884c922224ca415b8d01209a111c80984f51cfe27f43008f2d1a210cbe327832f0ed24b2a197c32f1f96193c3b392ca9f970d5c1998d0102aa054c3278fcb0eb64b2a994c67328153cc679885f11fc13f2e387876d265206dc38e837919fe180ca104e7f9f9639fa197d79b065e0d12bcdc7610c9e4b2e826921aa063010c23590308c930fec2358648883b128c01a845307de08a49c7841c9fb31804a104fcd8a965fc40984e039c063f642508fcc801f5e6c00792ca9b5301ac0388da8a1a301b486858038b3613c42045171a2e204b2bffcca3190e154c63757fd82b6571a88cc4e308790216269849f0a16446404257fb80de01ac0388ddeaedb105cbb657f987de4352541cd73150557ee03695faa447152c91150d580aa138c86a4acf959e177a20fc53f0072107abfbc7930da55fd638f85398a7614e2bf9c5b51b0914e629c802c9aeb1ae46ba4acf8bce1e4c3c44ac9958e2b3c2ab8ac8afe3138c8b84905829203e448257ef8d56140cace86f2afdb18240ea85fe8fbf1e4ca0a86030fbe17fa570c75115c1130e2619226afd7223c2799244afd3011c12e4ebd8e9e1d4c5d14e8b8d5e4952743c22d059a09fa740c6b70c320a2434f41c5838a070c0de81c91d79071674081bb038a3a2a740ce871d015f9e1c1828b205535f608993b886ff35f41bf5223a3c6488c901458b80ee162a486c06d12195f962a395ce9e7702dc06285229b9b3cec6e682971e8953dea7b8ca4afc70e9cbefc38106ed3cb62f685eb1e5939fe73f8fd51e6238547f085f109464722beec043085d555e63a856b195550c682c95cea4e30c0c7c9515b80de0b143e24c1981d6148a52cd5571832157c52c4ddd80de01ac6ee4fe7a732456cb574c09a4e250c253bcfe7289515d6aab8a77181215d464057db8e2e1c6c32a53e589964f942624b27964e311c3598b4c964f1ac43578b26aa3f2db46118253272a1994a8f57d787160e0c553875315ee5f5635497caafa7094c33992a2a6df13cc9b757d18d5623f292fc7390ba25052253c5b924be129abe7c48f087d5a4e0ac9692af9719cc96750038d52400abe4c6a925dd5f1e13d8368af77076c0bc5081a10249b2bd9c5030de55eb623e97a38d8e486abbdc0e122f150ae393942aa21b0e548865693ad260f22bbbc4f3092d5dbe03982b6aeaf0bac1e0510d8792443488254758d561aa46245471a8e25eec0878adca6334c644294e63a8ea397c36c8e62ae971aa43558b74ae7f361c9da57318d524b3a0c5c15b0226062ab97c6cb243557360ad95ccae4f1aacbc855cdab9a4252b8ac8010fba573ab86c0e52fed5c2e06d821aadff5bfc087976eadff29b40898a14ade70e543a788fd11f6439437d9652addf0be45f156eb819a0212b73c66f1fb95b8635e9020ada707acb1e56cd8e362c72976c11325d930ae2b88c2aa0ef0e549c3418ba0ee062ab55c1132d555af63548a5ead731a6c38f4fff85a60b3c7af48d7848e235a6decfff1b795ade0c0963cad5707acad55273a4e616a2b42c10702f55766afa8ca0ab6306ecaec557f8d5a55fa9a8c61126a11f7e07487dea0230c748084cb98aee32e2117c0d5045d53b639694ec8917122cad8553d871254f2292c6a90a4959fe33a9756a3db07548f64fff8b5a3ffaa2dc38928b54e6626d9398a7a3126c9e8567781d64d929f0c79b27c140161ab9004a3c713548f1434380f20d0a8f0c0eb23c1455e0399156aceb1844b975669817a59dab33c14b2dc14a4e2739292acb70504b5c56578a8a5adab1fc1812d5550461a996cca7f71dbca084025804a4fea9abc5b326ad514e3cb94528da31e4c36851478346451a8a4c193229158de03596ee82fb075c0be534f81be4d3ab16c4f12cad557e1c2955eabf71384b1f546f863a58da978c6ad25e1232e35788caa8ab1ccca2a42a38d620a8a91ec6b124794fee00c946e94a32944afd531f8b664c7a52ad3fb14a9533e2d894cea6af1e6c9ab53bda77a591288bd04d222e) (q (ReplayFast.packedGroup 6 0x102c30897a3202a0cfa205d81d06db0d8c3b1875d0ece0db439b86110d8e5e8c3c490152e8d0db62ba864d12ae19341b186ab1abe1a0432684290aea2a8420b8ef70816105c55d815b157e0db2205d48118210db656285b50a36305c2818fd286c70d8c80a836d0f22559424b840b067e4d12253d58f2b36401a19fc7210e621c7c36394ab067e33121b6cb2306c640541b6868b2b950db61b1857517fe1934355857517f614ac355847d0aea2fac20b88d5157e305c3c988ff200e2214253436386da11fcc0e83628c2b1b34a13436386da11fc2ba86150c9a0d8c5f88b1b17de1ab4612436388fe10a42ba836317fd11fe30886c70d490d8e35585750c9a1a045f58bfb0ede15d429584171f0e300477b8fd108fe2aec1b083631f921e143528fd70c16185c16887a92c823f3c31986c52ded2aee5b28b6c8c2b15d435b97a30d42193430a895797e22fb45f787270d52442a30ac57517fe1aac340864d085215d430a8bfb082e3e1c6008ef70f0a3f241b08c1a8c2b19342ba8c1f184a30721b6c27b06da340c30a87210f221cc466294a325b21b3c34886970b720a443b6871f07160c344ab8be916be2fb47ec8aba92af15d45ff86ab17ce255c5b0852b082e2afc2ba93f516d52afe2ba948092af15d455f8abd158a5f44294895697cf302c56146158c2a2c8e5f88be50aae2f9a30ac36d0c2a2c8c681c7370d8e551cbd14b238d5615d43268beb16462fee5fe8bfb184b1c9c8854b23882e2c8a362d4fb0d892c8e2ba948120a2095c5914c1b95c22daa5f5caa117f1185613d86151cfe185435b97a30aea2ffc13d8c248c2b1adcbd186810c9a15d430a8be917e22d7c5f28bed15762fbc29586a907161c9c3068beb1a06452c6a84beba32615a45f546158d6e5e8c2ba861517ff303c5fa8c112bc2520230ac6b72f462ffc35586810c9a10a460d861497ff5f5c1c58bfe98371adcbd185751836357e5fe8bfb0e4e15d48854c1b8d6e105c6ab8c010eda1dec34e860b209e3cf230ac6ab0d0219342ba8bf9183e2b0c1c586150eb21c2c6af8d570f12126cba14615a32615a460a436d84f60e3c1b686150e421cc4b7d86b72f46306c73fcbe916be3f645f64c1b8d5639fc6078c1b17e939fe3558c0b16c2306e20b857511fa520487291b716d5302e3558e7f16d118561b682e3071e09ec2ba8c1b20060a44121861518163f5230ac6150ec25e8a605c2e305221864121864d0d0246ec34e8761181546ee3c287831a06357c2c28d64a0070e3c60d85750d6e5e8c6128fd5981e2fd46088417290130963558c2516c339fc5b04c258d5615d4295811329e22a8260dc57517d22d7c5f6815b0d52495a1b6c2e306da1d8435b8c0b8e725c12600cfd51fa2161477b4aa1980a155c60f477d8b0a30021b6c2e308520db414896a904861e1436387830e42302a1b6c38f04f615d4144877d0e421e443b6836d15422aec8db90e52fa11df6214877d0e1a1a743c286c7181719343408d5f1a0635946ab8585181e57845fa477d85120e3c13d8c0b0f261df490d857518362fa45f88b5f17ca2fbc5f6852b061e1c9c8014c1b8aea1aac47e90e5236e2d845b3856916d9302e3b6836d2fae2ffe55e8557157d296e1459513111d296634d837c8aeb1d3c2ba8c1b0e9e15d46058bff14b230949c98a5a94b31d3c2ba8a58a267593c8994dbd9b7a0dcc91a4dbd8d6a123c43c86a10c2246ea60dcc1b29c62ffa628d25b2e661c646de4a599816155c5ff490189f217922bac5751202296439887910e920d5c62852598f221cc43a297350d09487e46d957e9b7b16bc24788792e06169a52cc575120250824c9c5392d9600b2480c5ad0f2617444b0871524b636f23c6c6910f19221e48094cf0d26221a4c8d18d0e3d25862e8930b0fbe25824c7c6c72d3525862e89258909716bc86d4575932625842ba83b7198915d63a88c1314b21bd439f88f710b61d442ba8ba91322263c3a987550e9e0be41e3884b079d29663a8959d243e304a4c9c75112c2296460983b7132529663a886c718221aec3338a5893271d443638c110cd64fac3a886cf0d76264c606857517522584a9f80b703aa076cacf828b286e2c7c18395e305ee34240f58ac0ab3f1d444b0837b070a607c56081eb259954fe4c995c4a86f0c644b053eb8ea21b1c35d953f2946296460949938e721e4c4b093eb132617548f453eb87721b3c3c452cda116567cabf49938ea2264c60987512726294e6008bf50ab2294a4c9c7930ea2264c90fc66f181d264e3a885751752264c4b086f50e7e23dc42d8a590d761e1c3c481e1071e03241e382ed05ee2c7c35b828b2fce4914350808d0c2e5b4252cc6f50ea215d45d4875505f24aa22bac9610dea1d543a8879507020e9cb5f93eb0aea17442eb85d53042304c39c87890d761b1c3678c110192199c9548219286d15d63a885753042304c606855d180115d69f589610bb229641aa857494b30e9cb5f921f259a554438b92c1051a5f8a2bac35314b215d2c10c961280b0e9cb5f9404aa7f528c3a88c130cce30429f5c9610f2a52fa9cbd53f0e2a16b49cb539b8ba24bfa5b7c3ad27d52d8e2e887930c05289e5b1855716c125863a9896116c22d9c5b7856b144d2dbe3a98b6f273609a45b649618ea64e6c4b08b6ca7371d4c5b0875316cb155c5b149618ea2) (ReplayFast.packedGroup 6 0x5544a54943317a9080e3c98202a4df4c8c9375579870e582a9fec72b27f90036056800ca3a703548e950798f3641e2ab6c1d93035187e354861e8c4316d43104a5b8706296aaaec3ff2089122e2d7848aa3db03a48f64c21831630829c8c793272136a60368da8a7eb1d4c9fa484f8116213a85bc055216d538603994e0922719cc4894985838e26129fec67327f9477e00e91de8b9307042e4400d81560032328c1c10ca13dde1698f76a3a713548e9530f8ea64c3aaadd55d2ad955465598a1103da2bc2a64cfa91f66114c7df5405a80a15a4a6445658aca155c2b88a2c8acb28ac2b28b78aa8f49740d84a5d882a104c52e532791ee216c47a87b105ee4c9cabf52af8c122a0a1ddc3bb07724aba21dd2b7087555068ac8376aa7f0e140db54f38eb61d7c15c430b855e0c2aa69c52f0b824fd2887c79b221d52963cd8217263d4d16a529344a92f05a401641dd83be07743c55411a82215a4a794eb782e23adc2d3871d2ca93ade0b885a89c4f598c2ef4db59c4e5c846da8eb6a8d7534ca4b4c7998f216f4a35552f98e215c45455351af7a4d427e8c3811fa1547e8bd8604a4571c943ba416f8a7205bc91555138ac215b46295501843618028e2d79f238a1e1aa5cd2df297153ee04684caa9ef5a1c10c838707cd53c6082834aa9c7011c02581b683f707ec0db4bff97fe17543ef50b1a1620d42837c5b50f3641baa6bd613241d533e07f9624a97309ac16d82b8a95702e40638520a9171cf4a1054378e7a2a0a556d2df155904de09b83b5068d50be5bc855d16f95046635855d18b15016a5c8ad4a7d75b5c263539783b25d5a9c8c739077e175c3c550c9a1925d946294a6ba72231542b28a6aa72315c42ab8a74a6e74c2c9f25351950215a4534534d8b5a1db2601cc0302654d16a7b8c90a6275aa4350530b816e55e2976c2ed24014b662d187630e3d496622284fa868b110c29e8344877b0ef4064525787660ed406451ef86920d341d991ee87f70feca9752378bca076c2d4520185725fa415e51e98b7e2ce28e0c4c52382132a8ddd3130aae15945374a79a376320c2bb8a78a3771574aed51aba3960a928c9c6d1158a2ffa8c3d2ff09f2420a8a5c3190742522ca654b6f86a62dba884c42509893fee3598ffa97ff1e4c101851917fd35be1d08d6ea19315942ab8a6893d743f44f591248fbf1e4c3ef50518d565cea827c3f521a940461a989a094ab1e4c2da8a5504061462801c5cf0926168a7ecd64b06a130061d68c009faf1d3c85643ab875603227eac3832d1d047e07d811e9fa30e8cab64a278b6e289a7e4c13f2a813e1ebce8bf89e7b16cc3044ef7892a1a7273fc38b1abf02542db81b29a0716f447d4c4f8f3608443d049a184224c144d093e0984b1b2436580c898371b249b984ef2435305e15e82392fd130461d383810e724bfc841975313bd080e2eb820298174d342c64c07875a420c1a980a507c1300639c835307992ffebb180c88fbf1f7c3c34bfb85f2379210dc0bb018a086a5f6c6ab0d522fb25f8c1652d0d2fbeb2490ab0bae50525f5d66b03692fa63c5955b0f112f9e944860897570e1418c83b72bc65774ae24b6daa024c5a5b5c247021a2aea5b2c25725452b161de97f695831cc43ef94268f1f123c3c74abb9396535cc03440b8716102a528d18705710cfeb2596dc8317294419f940503152a86550873929964bfc80885d702ed2946a10818b067e294410b83532aa12a862e8939694ab16d45604a3b8d622b121b1d1ab0be50cfe19f836315760d8c550939314750d8e3d4836314a92d860f58fe296bf0be4bf7436395420d8c3548d330d0a2c8c1c786c719892c8e2ba90909413044c5044b1b87062c6a1b1d39306c5221e2e88886949b105c5264b1fa31a491258dc28b2a4d2a863d48aa0958b095c6be4ac18f2657c20c5c18b067d2afe0f2810f27212aeea178baa94ab56dc60a4957a402169a0c5c95703162aec2e8826914a92aee92c8956944f02544e593172bee43240da4961878e09ec176933492af50840c587378b5a1ce44b041278d72049a310c20b2dbd129e06180b7060a50421b1ca570ab230120c5c18b21320d8a0c5c18b067f1ea45fc418b86c656741b1833f0e6e062c2538c0f17522c7c12b86a90aea563c3e686bb0d6a1882253c52b094e5bd42ba875710764e523c7c6b52f45129eb7a8575175a2c84253958f11fa11f435d90e5198a0e3c3c791b683171c843c885752016062c6078ac10d524bb20c5c7210f22402c0c587a98d5215d4be5418b975a2b0c0c5826914ad062e0f2818a8f1f09ec35a86a08e6f15d4bea8b688d8b0e3cbb5436386c61b145fc4621905622e43548fe50c4209ec305869e8d8b36045fe440b8d72025415f436386c6313c609436395421aa4994852b067e2a841b186b50aea1ce43ab884708161b1461186112f461b1c34f847d04f6401c2dc878f071e46da362c5750f9a22e49d3910b0a7e48da205c6292a3e15d4884436d80f606b21b1ca2716d90cfe19f8363303a1cc439097350c2240040ed92970e3d0cfe19f870f0e2a1c6438e83630f220db420597350d8e5e8c9a89815080e13d4a2a440bb03a0d8e1b1868b2b9659d480a935086c715d432689570c9a1aac1b18d5e86db1c54204980323d10d8e5f584170aea52046118557180d0cfe1b1876706da)))) (q (q (ReplayFast.packedGroup 6 0x35bc2b48b729877242cb044a29953e4f8435b80cf216a516c039808f16520e8cbf5871b231a05a493a490b9876242c35490112c4a35bc88288ef2cfe094c80d8a2892174f8488288f1153e1adcb01945b0e1e404448582fd20065104ad786ab0ae230b2801d3050b6a400cc195011a0224f8261dca9f27c24c14b0187110e1a30ea5b9d67f16e55cc644797eb092d5826392874f2216617c355856918594f869f083a5153d4f863a79731220a23bc41994410d562b345ba968318594a8e3cd821717e135beb3f8b7098771adca2d80cf216a5faca708b2897e30d4c6b74b49acaa1792594c28b14b658247ea84f317e1242e627838f121616e49f04b0b8d16353254fd88d312219ec54f974916512a7e33d8a9f2e922d2254fca9f2f7e094c33d879b2e9219ec59b841725462c2c1d0854f0ae2288a54fd7bf153e30c42ab8c3a953f094c33d9749166e2a7c20b93b382264ecac47c6fb311e236ac48d88d2b89623e4199534b11b19ecc464b49969215a459b501b8222406ac46cc9f2881622e9a98a1b29fa23bac44c2eb07cd621e03a80790b4d61e61c49380a9730e14a935061a0c2162a7ecc3191fb20de209ad879297104661c2831902d2046409a8ff3021502160688084ad975b2c30449cd8e521c9c4e656238bca22d4b11540b8e720e0c1db940b2a4d620688587290e4e2b94c408c54a153031c85456cd8e325b32c42c9df29964b7ca448346ac33586489d8346b107085c1a983e084cf099cba154238e760c641d094cb28461c7c32085a10d3959ee3cd83ad2106461c9c894f730c50f361d6873907990fa6b3d83e8b103044c9d357b38d565eca4abc48f21ee16bc44792e909f203144ab587f8ed60b02c3ec1db019150a637a9428b0f7123c87b92e91fa613b49f25879a5be099c52858778112023c77bcc251ded560696f9580b0eb1e6c9a653bd83964ef2580c6ad0d562c02c39c0b500bd42163569829307e1aa48425311a6224632c38d1992e1a131a988c0b5262161be05a80bf262161b68cc90e9057961aea5591f2900f201c74356e9808640e4b744dcb8946126c6e545778aee297ac2dc2f930b561a624480c8af3f5b5cbcf52a98d5a4aa2bcfd79f0d41619e3398b4cb0cb2e645c185531719618e36786cd019143563358ca687f30fe486a58618ce631ba185c0470615617e3558c40b0bb310c617856b14c1616e17a8b16b0b31aac3548bb095a319cc5ce45298a522b442978ad2b0af123c2d792350b4e1c643bd90f68a5314ac2948adea8fb105ca3e5855a2a66002c29c7510ea62c12579caf315b6154c57352a985ea4aa2c1fc6a9307d614605c8522ab1f1ab4ac74a2f8ea21d4c51756798a1e410aa56c52b200d206e3ad881b2cf252b2ae0d5c10f55612617598488e07515c658462591fe1f3444b88b90c4a1c0c306854118e5613e6458c730aa6329ac26c739069644ec3c54e2b966a30bc03f8ada9b4b36947158020b09731bc2b58ca2b06f1a7c3508617092d5d5ebab8378af7f5efcc1b5849a93e59bc2d24ef7ae1601dc8c68ef700592a660f68a98b08f1ca43938c848c6f183431b584589f24ba2c21c6a90d5a2c1aa17d42f3083155c2b48b86b07f1ab45a2478d8f1a0ddac1ec6b527ed2a660f28a98b0771ab43548b14b0731abc3ab583798921acc5a74ca18e9e1d44650583583ca4b32c19c5d3019160c6308929f13621952a8ac0eb2a2960be3ce925d036560b624484fab057024c01658298d5a1aa45a658278aaa2b6a526ca4f149a295ac12c479099d32a630c8ca8b0474c2c4ab5515ac9e0c1aa56d36100594dce35686a9143d41568a093729fb752b42664ca9a31a32a403b970a9fa702e405d86d49953463434b868d017e41523d9c74f0f6531e663c8ca898c71d3c3a88c629f9f54547ed8fd308b23f3a7edc45f08aa3f6ac10c40308824ba2c0ec6ab1869606ec0d981d18dd607e35a91eb05221a72c0ec411082a311ac0dc413082a30bac0ac5130d6a0892bfbc6ab0d52311abf7c7970e915af635596bcafd31d443a98b90afc71d443a98b8ea25b44b464d50ad8d7a42b2bdbc1cb1dd5415630b970b20aa1b52bdac48d23d55e7627886a0aecb59cc0d95563aac61692afad19b202a11eaaabd557151d57663a98b9e993f1ab435586a9164931e663c8c9f0b763232654cc79195119a6afa86692bb216ec6474e71af6a5edc7385763805210b2babd64b068d18bebab862d0c5e3ed2babcf670c563dc2ba9cfbf1f52128c6fb5747803e112aba1c6470d3d1246248869cacf7039cb3d429185ca0a42b90d70b203e191c30b9054ae171a7c350807923195c0e32792bcadef3ccc6e982991ebd5b7605c80c304395b2e2758602ad6f321c64c85c119615aa6072806681d303a4290568f902209e2b3ad7ed2e1559aeb358bba986b30d42ab8c2cacd7155c5e35663876e497ab20d6652d6e4252b12c6af2881582e356910aa5870e3c96155f18e7e457647788f1118a4572a7cc5b929f12d8e2d68b62abc7340416055e18e061502aeec7532215576e03b8073057d56de20695b6ab8b31c42ab8c88aa27544c7c355b7848e2db2ad7ca5f20a229eaacfc2f922492c4e0f38b12961f0bd4587559d93965546c039435081551a6033937b268e56ba952d469254a28faa54d3172c8e20225b6cb6d300d50ce06a8fc8a647) (q (ReplayFast.packedGroup 6 0x5d8e00d9762a59b1af496658a3a6c2125ab59c0e52d65628616e8cc4b02f113422580bb302d627e39a97ee8f7b00c43de589d8ebe1d7434481b5039e5b62c4dc4ed284d1b5627686d4b133499c01058979ece13847b658958cf623a2c49d4710d7a284a085c10b132108b6029822cb12349a489482bcb11b268454157fd99621c0cbfe8b9ca96752cc65845e389e2178a116c22d059a43cac43c2bf286a0b029f1c38b27c562162c98fcea5cb370c7628dc325ca38bac40d6432ade3312c39cda508aa36fac34d2df2c860ddac2bcd01098d049e2d78126b0a7073c8eb54b3a966328aa9dc72130a553c6a78871ea96752cc6238c872fee32b428185bf2a75614e3c8900ab09b166c2ef52738b5e123c939584982b248b2550c6ad1541611627784a8b0671d3c3a88c9a93170c644c58378b0432be40898c70ac8f591c26557db8fde593ab90d64f2e415f4e35b84952b32264a603d391079a085c3b58c07221d5efe639811315f557cec42873b229551e659a811315394fd62dc93f4a64b0e1c1e64fdb9fb6146a832c1870549300e39a872118060d1a6bdc0270636613219fc34f067d189635486252be619846bd825728f22d4a312c6a9295e1894992841720c95ede5a38a2103ce2a721f5c75b0ed20faabdad3fb211953a68c385df25fd539ea7494e7068e506cc2497da8e5f1aa4397576f87120824aa3575b8632492aa3cc74f28f11cbe39786bd2eb5445e826911709995d6e2df87b29af709446bd4cbb8eba32eabaad25b21ee21e491a930b03b6162ab97c5d9019141b635a925b091e5662407c48f20da4cecc0f801d101d5a962449312a9f3144c2d986b5098a605423e807b200e53e40c851418d6a123c836850d25d21c6491a925b03b64502812cc25253d0c1e18390252d490ac635c82b117fd5cae1448992acf701dc03982bcacc703942674287850e5caab1cd00f098d58be04984271ae911ce23984ccac135d6c35186c9081142b63a790acabfb01dcbb744258d6a123421297b8a5a710b496995c2abe320cc41f93f2a89f16dc048944ea89b16dc048944cabbb30942e555d98d6a410c34e91eb0116162aad7c16906f95666c22869caaa3123401654cd812a0e2c35a85b72aa2102cc0389cb03660a1414491f301f60c2498d935f099d2406a668900aa3b05a4b854901870a4f1438c8900a99b1ad42db83852a3a53349e2551d82da615a4c9c5b1273e264aa57c7ab2a3a52ba221c44330413a16acc97b71d0956660e181c71d4d5636a30909696532ca4bf3555fa7e24a7c147802caa5f3094a9755478236570a9e2c48f278954be35a929f0d3a0a34c3449018b6e123c87b97331d6e2402a30c02b28c153eeafe83a2a7e742549f98366a7c34f84aaf54f784b60e9aa70c40d0c4552d635882571ff90eee35a8383051642d4049808d202201cc190955b296a0eecc3184890d41520612392a2a7c30a3caad448b8c221ad42d78a5b27c2123c245972f087e21e4144802d017a309428a94faa8b722fc970825730a550a614180c8a1c3217487053e18126109c99d4c518d765a6a52dc48f111e296c38c8c50a76b1d3c87753a7ae922c0a993d0f724b61aecb1752fd8d7609ec94f501b805205da61ac28b07952ffe54f8d8118692a7e6c0946b1b024bf433d86ab26124e9c80d87290e7e442c3a8875317fe1e4c39c8a9f2fc640849938b40953f3604b318a9ea03719ec80d53a78cf651045718af90e52442c3a8875315d6598c552501ba036044c62952fd874e3604b3552c391de23dc419883f10b6590245dd2fd11764b0a9a8c74f2bb1408618c92a297ff51048108c70877b1e4c1de47878f261ce45ff80b9077b4e4439c98630f0e4dac2ea83bc8a83105c2a0530990a62154a1488bea547492c84f80cea4bf044c195861d27d1434630896388def57c437b86f525e929763a787aa8823297c534841114ad293652e8a4ca043044c80dd3a70dea1c049da40bd803602f2513c38b144d404630b97b4a0071d44ac648c38d52230a427c5b52a8d02d605a94f683f755540fd416f8b6e213a05ec0bd02dd304660894ca9b7b1d4ca404993b10e264a628cdbd18a134a60e190d0933f1aa4be9490b81ba53822a7d187260a4e449aa43a79216420c4cf82df230e19ec1d383890e7a34a435b854f2eaa07f49178077057d153e3ca83ad0a9e4c04b3d8a829a53242c4cf908305be30ee0718304933f242c33d83a7075a1e54a9e90830f4207f42a798630aef0064c3943a79b02242c84186bb074e0e1c61d83a50aee267c37a88df05da4c54801499f8e7e442c47a87530f622e548108b748aef617c4cf86ab180215da61dd2ff0b72461c84183ad0f2a4e4492f8c3b1a525f8c88586f90e52361c5c493f515c534a64cf967a987738b44ef94f70b150e9e1d38c9f29090e9e48583a72106404464f86bb18761bd469487cd261e1ec4688824f20422c9261dc73d18761b1c3414c3b993e577461d5011870257b4801cc0126a135be359930e9a532c1c550c2f511bd0e9e48583a7154130ee583824f1a524c22550cc9f075a497c5b997e331010e9e48583a715422dce3639598953f2dfc514c5571711242e33d8d81121628a4652856918e128a64858a9f28ea28a45cf8753061e31c4bc88557210e2be40a696029453242c951952e921728a44858c3b2c4a) (ReplayFast.packedGroup 6 0x2a0a001c3a102e20e044ef828f063261a4109829f317e1ce438a94cb07d20a34bc283a521321d6c34886930d6a51742008219068a168c00195530bc90866a2e85970b46173c064821930020f9a2cbc25b0d065c448aa85991eba624c727440187424264aea8cdf068b096c34197112966177433482531eb50a7e1d0838106325d5a109c9df051a0c64bc283a507420d4c253829f043a0d14b6483e12be6084c24980c8868b0c64bc283a513be0a342539854853f0d4c1d0864e843b0e841c089df051e0c640b8986906a61fbcb15978518020fa41d2959925d2168c8a996c92be505c64ef828d06325e141d283a10e7605c410e83531ef6452cc2a96c8843b0fa44ef83192f0a0e94a6583a10702087414f83450ec21d6490d945d04b630941d3840101c20f9a200c64507bf03ac2654345874a1cec308829f043a05c41f489df051e0c64bc294cb07420e0438f810904b60e9c35a90db234a262c1ef834502ee02dc9f28f3b0802109c86c84cc880300b4200881a868b10fc35a810902ca0d14612802d011652749ed4345ab860244a6784cc853f4264b9e8171043a184439d83e913be09ec18c83a529960d143ad87590f361c7c14f94cf0242066c2668c3a853f532c18c86110e760d143ac871f0f364264b9e81711942277c13d83a50742165caf98cff07be096cc148757105e19a42cc8f09053e5eda2cbd4cb063208743ad921b07d25e141c08165184a0834bc5434582e2184439d83e913be0c641d294cb07420e0484c945d0b2e197c9948ce30e3e4d2c08486912bae0d143294ce3a1320e9410e859904b60e041d094cb28ba0fa418c978513be1d8490d8c2530f6334cb7f953d041a19140db459787020e84a6583a528ba08740b886110e760c6484c8597291245547f683510e3e1d84b7f921b0c8233a22cbc3a1074a05c4b9e83e913be0a342cb8cdf989e084418280eb2a3d165e1c083a129960e94a2e821d0c220c64bc285970d6a10fca97953d0116029498d4597ae7a42640b889df04f60e9461d421d82e25cf41f489df051a09ec18c9785074a532c1d0838121321a4c2cb830519be1db4a2e83e70192452412d95dd074e08746278c3a99bf532c18c86110e761d6438f810926c205c429e4c3b99422c9c998859914f30bd47fe459793be5cf434981710c221cec1f4828d051e0c641d294cb07420e0405b80bb0b2e1d6438f936108123fb4309820d208a4f6a2cbc9df0d320c64bc294cb07420e0484c876d14f245ec2cb4a79817602dcc00953c8b2f02ec05b817722aa00a424b9357043a19ec10e8a790e9e4414c458cde843b096cb7f8c1082e3184439d89df051a0c64bc283a529964264aea8171043a123c24985a101921c7c12d875917fe165cb7f81211823334c2ccc2532d3108764ef828d074a0e8410e83530b32193e3ad8d770b2e0c122ccd099043a0e041d0835330261cec18c86112f0a277c14785990a72532c0b981712a0e1c3c90d9423184a193c10983e1014a52eca10421d8e76532c0b981710b32541c18c978513be575467f870f07d20a341d283a10702426410e85198f362a0a10ec76d0d22304461d96b1043a019c28c9258987708645414c1187ce0c14312c0eb255d1666a6581710e760c6430895d507d2277c1469785074a0e841c090990b461c7c3b0875904b6486c6128597024203841f3864522e6132c5ff96ff19a6338c67280212d32127caf7459784262fc21f4d4cb063230ec2ca85970b320fa439d861125b10fa63b183a51876575460885ad07021d7442583a10ece277c1478319213261a4312835317e21fbc1f446258d065c4412d812117fe5bfc7278ceb0c4a5a6261dc75d07420e04a6598c103320f9c4ef828d074a30eac60c3a513be0a3461d83810742532c1d2875d28ba05dc00d95f320720f9aa2ed14d28b95a661278b4ca49f493c93055938d5a564aa7ac75729ea442a92fd6990eed224e449883324be22fac5fc35307025602c5ec247074d560618c95811fb162ee1c7975a980b15d4bea8c04ae635184b9858b984a627aac47c6b10ce6564a90fcf0b243d4aa635692a9311e564a4f9d76b13e63ff2c5bc253053e20a64149075118e54d43829302b16b0be417a8b14871b06941c658b381c2409ac58c85b1076211cb2058af87060a2c8ee55578e6a0d6aa02c5bf27092bcea028af294f329e4aab56c78e3e08e408396c6b15b015403884db0f8937c63ad8df0b14f629c0db58ab9a2207b4c54c253049e2c52c53c1b330f703ecb6d5733857e0b04b91c2d9281d576623b967cab831d7c3ad8303223a456415f54c5849e2cc29a2c07300f2132a259c4b3268a322297ec6a92b81255e2d786b512ae61ea550caa125fa3ff29e2d2750e36223a4f5c2f913d548ee48b8776a38b078cb1e48878f26221a75bc3850b621ad424793c52e663adc38787190bf25762896c41729890ad6023923b2e460ad42fc463f8c7e4af2133d2df04ce2ab2831c371252d3c5e3ec88690a9a138483193cc9e2b55f411c44b3a68a44b2258c4b109653a8617a82f914313a7e0e981d5294536e617c82f51619362e6dc8e9f1d42362c9338e9c9b73050c6dc4407880e47126dccf191b723c549338f16948329045385719850a0afa587c2f9161d453e063914eaa03470c22697192a01614e0db9853036962968eb80c32235))) (q (ReplayFast.packedGroup 6 0x35dc00c8041007e3ccc7288f091ede186cb8b84a3006a357c7868e4f1ada218c29f84229eaf04f46974d6d894603446af8f0d027a1ee444691b50a1605fc0c285e91ada3b2a784c13d0012019c23892671ecd35de09e8d769c9f136426b8f7107623db26afc13d0012357c74c813f219a39426bbc00900bd35d62518f569abf33a40a28e509a5f00240334ce980121f9265cc4a32ba246d24f6c0551ecd222e01f8124869f03cc74c41f589a63da2059cf690b06134c87093ae801303947b580091ece038c7b086e10dd23dc47b784710c7d002606c8dd300d6038478680e31ec200240728f6b019632e47b2834f0932127c7b483fd2e0210042c18ecb030606ec059963f02be394407680f31d32052489d40b389aa01542f890bd0f8202cc3fe82f103e90d3e0728f6b09aa038478680d91ba6002469780b723a62234445886d10ee1edc9ac8e5113da001421b854b1d3205241a749ed81b2374c0708f0d26b2394406580b7010627b40bf81830b0645547654cb981c23c3406c8dd301ca3dac06584a3006a474c446888b10da218c3db96b52ebe020c74c8e5102fe4ffa4f6c0cb016e4d64041939919d119263748f60801303947b58f6d0bd63db40048f6701b2374c4f6806b00aa03947b584d71a5e032c32486511112142c24c849f0946038c7b48f651ec2010c3748f6f08ee10aa324c64901ca3dac26b8d2f01c63d8416482c51ec63d7c65c888d111621b443b86991ed20fd424f96af231612042a68ecb0b063a641b9817c997334bc0728f6b0196142c24f86991ed119267b88d5f01ca1b847b541618dc23dc2004cf6d001205847b480e31ec20b2c1628cb91ee105860728f6b09ae058444588770f6e19246afc0e31ec119260728f6b05920b147b18f5f01b2374c6af86491ec9357e9d791b50b0616140bf956d1d95058669780e51ed6032c285849f0936374c7b280dd1ec20b2c0b04009801203646e94009801227b60708f0c82c31ba47b881611edd002603580e51ed63db426b81e31abe2174328800913da3da424f848293db039482696d708e218047b7903d0cf627b26afcd2f01ca3dac06588890a16128c24f8f651ed211ac8264d2f81ca3dac05d845108be11647b291151ecd33a67288ce91ed133ae3708f6099d305fc0c18ecb01f64f52671c29719731a647af4cb394ce07ac5054cad99d21db2653c7210f225b0264ec661243d322e395953898f3214cb2c4be18e72528c1a88ba122751c5604a933b17c2123c35c90f71d021a8438c871b0e1a1c4c14292350e2a4a340584c73836a09ec9214c4b8e1a43da611c38b220a44341ca88ef11ee078c41f885b1abe0f1c17681592f8e4cd2418d09510624394187838b0816601c13d82ed06d6519c0ac81e31abd2f860b5853b24692e8639a961096a356f41924afb83aa475a567c6b707160b0415d808f2e5528265048a4f021e2af2546d2a10b162b3a38ac5b7101246042d14379820e542a14fc37915f631cc14f8715174232b4c2786a92f7e1fd437f840d082a50246118d7500f6063c0ac979a93ff0e3c0ac937e853f0de457d8b5118e65efc14f8a3b19590a7e14f8be106f22bec3a787510e0232cc64e83271066214c4ff81e303d62d8c65349ff853e422c5f0488782da5e6a1bcc37918e51746a0b962d0d410de61bc8ca70aa6322a1bcccb90e2a2e842e8838f070a27fc659831906f205644438c9d0ea223f483f951b18f216224ffc71517420e144ff879319160c6439c954918e61564546855514aa308a443c38f0e2a4ea45d045d1853e2f842da871517420e146758c9d02da221cbb58b5119c6312c3558ff103c64e0c8c1810d24de421c37d85b90ba223ec65948878e2a2e843a78887196533ae3a8829f17c2338c6258cad0d5e4242671c29f17c25dac5a88cb91fe240343ab81e305da20ec4e59447300d32863a986ab2fa23fc43ab90e503c6328266fc38f0f161e242dc86bb211e0f14377496199be043484a8831106643944298961236d337e2db80950716272c0da81e32d2532e63548cac91af0e2c15d4367872a025446b8853106620fc84a949506cd235eb1e912503c60bb46af980702b2235a650c83b27e531e62e08c8a98771ae428a944d2951298eb8892f49037225caf047158ea65f54656429f995a0a7c5d083818d52094c987429f99160a7c1a9971e853f277c96f838107420a7cc09984e8ca74754612464f81c24d8a303cfbf256a3ee40428df68b9f1a2c7e3459794c6140c54244018b3e5b421f4c7272aee53021d2d0470c0d0d162c185dc867b060c6fb421db0521eca10ccc4b271231320b8d5990b45000e001867b070205c41f483a507424264341825b074e1ad410c8d271e9e436c8d283530f2a560433d87150e261c8c836873f0bba23bc7ad88c518f249ec259421980060e9412d83a70d6a42640b886830702277c147831930d20fa41d08219234a08741a383531972344210ec38107d2000c1d2825b074e42640b886830432436c3ca86b513be0a3c18c978529960e8408083450e2a1c4c19e906d2c9657cc10e976f2aa10d16a6581d7020205c41c089df051e0c64c3495068433000c33d838113be0a3c18c817130d20a34bc283a529960e843ac8d2f28ba09b4c2a8d40800705c41d2909900065c44341821384b61664693400387d242641098003234a) (q (ReplayFast.packedGroup 6 0x115405385e90332152c8e8886f20ae2284ae7857f1d962ffc07d941283eb02cc7b28455008a029c2f4800909aa3d74068850b111a1f9443696b51d3102ce02280a70332002402680b3098616cc2d68dd319723d9c15a81f51ed2178425b936f1ed63db430098971ee203442a29149206e3b2c7428e992bf603cc35f9170856b32e47b38459026107d600484db07ea1f948668e9902a2152c78697cd086d02ce0598131a03a3daa059ccb91ece116426a84fd014e17a40cc80090fca43340a88e99221e3c342a5822f037a0354161812d0ffa4eb41788130808b029c0598dd3069e06640fa8f65008a3dac0d18f0d03363b2c0dd85e902fe03540f88801100a224443687fd08be18041a382b51ece3d5c8f142b5856a4054285849b1ed10d1e0cc80451ed602cc6e981a31e1a066c76581bb014e17a40bf80d503e21ffc3f380090b065c241a342b589b2134c7b882b51ed10d3e0cc81f51eca01147b580b31ba6068c786819b1d9606ec05385e902fe03540f8880511221ff424c86012b06117c28584d91ee20ad682386991ec605747af40458166374c0cd8ecb035601140bf80a700120ad4274846f00c2052474c851f01e617a469584b509823da42fc8f6d0b0a151c26e8984856b07d47b280b31ba6066c76581ab014e16d46958f6708aa0ad425a851309823da42fc8f6d0b4e15143be42b583ea3d941f780550166374c0d18f0d03363b2c0dd806d035601140bf80a7001234ac04d82b505660abc96485f91e663d7c7b6803b0456595c43587a30fca0d3a15ac5e9033200246958f6101a607c4400886d2cae3db415a84eb0a3e11e4b8b41f5a03a3dac0c98f6709aa02cc6e981a31e1a029c2f4819902fe035400484590961064e00497d8823f126425c81f50a1502ce61581931ed6029c0598f65023e00240bf85e90332078c300819d1ece116426a84b1868e06960de92d10a9604b43fe419d88d646fa0c9c0b302533d9400484750b25047e06880cd1ed63c341059016816702cc0668c2a816702cc6748e98816700d40bf80a70bd20664059854b0a8e3d9c7b6811f03263c3496887ff0f6e020c24c84a126ba3da208fc4f5006a05fc05385e9033234ac76581c301e6047c24c80830f6a1eec3e0880302be4b442c18f0d223e0694c1e411f9d96029c01a817f0332047cbc98082823f04a44d085b5094612847b58f690bf6100c80a96d716c65c4ca7340b3814e268401a817f023e21bc3dd80b3236a020c7b38f6b093213a4004846f0a3d047e0bf80a70bd2066482b88032b9e4b4476581931e1902ce1f78455006a17a40cc96b52cae10dcb578f6b1eda02bc2718f690bf63dc47869209052647846718f60814f06640048d2b1c4a11440598f7b1eca047c836817f1ada126425a8dd3006a11e423787e51ede3d9c74c83ef0a96029c04187b90f6a21b43ee8f172482573c7b68f711d9606749ce877b0961029e71280b3033241b46b6811f096a374c7bd8f6508de3d9c00487e51d32152c05380cd26fa3c34437819320ae357a6b6c0b31ada047a836c009219a05447868e25016611bc7b387e51d32152c23c8f6f0cf65d9c9d0903f20da19ac63f81eb15c941b65e48665178d41a63fe82ef03ed047e00487e5023d411607c97a49f8f0b0c064411f807e3a640598e25023e152c2378f66823f3a647b48f7b1eca02cc7128451033211bc7b396af10d621bc3db90572b9e3b2c08f817f0326066c7868dd3006a03349e0411f8332389422880b308de3d9cb57886f20ae573c765811f02a25ec47864f7b816611d471240b39ed602cc2f88c2a997311ac71240b3920e02cc7b28f6b1c4a11440cc80091e1a035423584770fca3d9c7b78e990a96135411781bd058604b43fe93ad0dd20f0c098d40f1ec104b643487d9086e004c09640b39ed63894228800901663db47bd8f0d068e070406a84d70bd606642a381311d9603ccbf291210fc605fc4488f5d0a1504c60cc8cb91eba142c44687dd026132e60bf819b1972374a7bdc0b31eda3dac6748e990a8e17ac0cc815114e102ce615800901660d1e3f28e9881673dac2f880d51c4a11447bd8f5d068e3b2c07d81db26d202cc0bb434783323f1c7b585f12b62374c06a8f7b1eba38940948451208a223428584d91ee2411c1a35045833246a27e3cf6b1ef63d7471285f101aa114469588010ffe201443687b711225ad42858f6709b2134c2388f711ed23dbc3748f610686453414992031ba6192cbd24f7b837a3dac0cc817f235e20043ff87dd0f6e46d46e9819b21723b2a7bad43123c53d7600484990946450c6e94e25801238927adcc051eaf152c7ab81491d31131e263916d21b13d5e2a2854b1eda44f474c4f098be217ac78690691ed935b600484e70a41357eae78eca833335b47b58d5f1e1a06642fd8f6d027a405c7b28f5708f211bc7b78f672cae21ac4308907256e3944b468f329857241c78641999abe3c340cc89071ca106666b68f6b027a405c7b28d5f1e1a00240a0853f1d32074481d8f090eba16dc2d881991d9630ac7b494ab219530ae85f8dd3027a12846148c2b0b0a61747b6904b0e913c2609e810d1abe3c340a08e99207600240e88f75217e592c0da4d6da17e35b2727c6dd1ee135b66b68f65027a002431c4d77a5e65632042c293010935b609e80091ada11440334d6d9ba6) (ReplayFast.packedGroup 6 0x135c03c80451ca200240bf9213093212e47b280390a7e117c042850b111a21b43ee88632cae596c20d8f671d320fb4277920f303256848f7408580623dac0078dd302fe11f490984b91eca117c0228e510072126486c85eb09ae05640cc80a1013e035406b8f0d1ec20fdc15490df1d323d7c799854704564ef429a8c0a8063003c6e984b5006205fc9094031810a16846958009001e374c01884b5030a58ec90941858012003c6e984b52196484c0428d2b0012003c6e980311eda12d403c8195273e3c340e0809b01a30b0c01e9673005a0a4c14282271d023d7c13f960505d5026e2f680451ca206641f683fd08063d947b3853f08aa15148ce40859a5600240078dd300623db425a84e7008a39440cc96a126e2405424b81951eca3d9c1f68f0d0a7e115467c4031896a01e42cf81db08025a84014801f0c2e067c855809b0d6e49142fc986321e9003e0228e51001201ec018800f1e1a03340c3808500263db40688ecb0b3e076c2f090cb1eca14fc0c28e991f9217a46b541858b3e5a9c260817d070a4864a5540d1801e3c340428f6d008a39440c38013096e077c05787d3068d02be40083e2801f003c2019013001e064c7b284ef00f601147288f6b0026128c0bf81851d960fdc74c904d015e3db49ae859f302a4102057c0d109ae151c261400f9ece02bc7b282b51ed6116400740af9ece02bc1a18e99008a394422a81c9001e072e8178f6c815f3d9c0228e510332114400784fd056a11e47b28f6f0a7e02bc74c81cb1eda1514b2b886f114219ec2be41cb829647b481f81f4815f3d9c1f780451ca214fc02a81e3006201ac0cc80091a5a03bc2a581c91eda07540e5937d283202bc3179645235a162c3ed87e306223d7c43088a30456107c331857c839714fc018886b10de2184450841b0af6129484741c9acb64164b2b400f9ece011472881991ed6004c068817f030a3b2c1fb8e99001e17347b685eb0395003e2a584d5008a39440cc80091a5617a40e58f6d0b3e35e42fe93690bee5eec1618029001e5b440e490db06de3d8a0e5c54b01de13540e58f1722e20d3c444889b0a1615fc333901887ef073cb53904920760404b9492768687052c6974085808a39440cc80cd0382061c2f6801303e20ad44008f6510da595c2584081916221a426b85eb1ed2066427784f31ece3dc42a286dd223218cc35e980d0afe1afc39f85c707ee243483e40138a3e004c02780451ca210f40778e9901e23b2c0eb8f6b006200248cb8f6f00c643e42288f0d0be21b743748f711ec20d0c16f8f69010a0c12009c07b00123ccc00982932dee0a6c95d8f6080273dac06880451ca200c404087b910da19247b7851f008610f40788ecb00ea03bc74c80130332002403190f908a211ac7868f670be2482426a8439037e07043178f6323b23db2324c51f0012409a21ec51f00125f6421e84990a3e19241fe97dc887b3dac7b384d50a3e192411f80d1008a394401881990012020c3dc87bf10da1f4c44881170a16474c2f585531e1a3db421e8d79180a11dc7b786e90c5e0b7c7b0423f88b208fc7b346498a3e3dac06880451ca200c40cc80091ed2127c04187b90fa6045c32484510b25192628f80451ca200c47b58f69093e034404187bf1122134c004850b0aa64cfcbec8f668a3f3dac7b2845f1ed63d940cc80451ca2131e8da87b90fa6034429f91a1002635d2261c06b008a39440cc800901de072c862964505861f6c6d987b726b23c32260d48911e605f21a3c0451ca20604078819923420d1a1f1c0092196139c0228e510fd2463c2608f6122b20b741f144c1808a394407881bb0fd2057c2c1819901a607c42f484e70bda177c7b642eb83320b7c1758f6108663d8a25bc1e3008a055c74c8e5101e2066480b8f6523421f3c3ec971d09635f847b3443381a645aa1a7c0ef0a9a4edc9e643479eca0ad61fe84af2fb902ceb2b95912341029e00497d9008a39447b280391ed6002429f845f014e3a6407782b51e1a18040de84f52166061c0c08dd31d96076c90a86090f2602ca15ac2b504160d1c0538e991eca3dac22f80451ca214fc8268bf31ed2151c24d8f6d17ca17dc2634347856a085c0f18f651ed60114728853f1a5a11c47b7874d0cf62efc37194dc856b3d947b5845f008a394429f8199149e11c47b7874d03eb19ec53640a7a2de3d947b5845f008a394429f80390c0213d40ef80a70b6a18243af8793036202ce2f385830b3e4de47b440a78c023c347b28f6b08be0114728853f014e2af42388f6f0e9a19ec56d40a783be01147288009030e06046e98ecb007a026490a96a7098d011602280b31ece34ac0fa8f6b014e11c47b7864b1c9d029e0598f670012029c86681510c0213d48e641f5808a00a405990131ecd0116022888a826f19247b740b3808a07d46e980b3208a3a62059c137001201140fa8dd32a4a1ae405385b301663d9422a81990a9630142898f6b098a3dd48668ecb02a203ec9b4860083eb04dc0598f6508aa029c0fa8f6b0a263d6a09bc045026e4ffc74c4137856a3da426d8009008a450c6e980b31eca128422a81990a9647447f3886f0b06415c86695cf1d9603ec8aa813702f50ad600480452286374c0fa8f6b0866029c2f4819919d23a642a582b5312e17ec78683472ea23b2a1a3d7152b610ad602280b31eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dac6e98f6100e60294a0081db03be3dbc8fb8157203a3ccc7b2861b0a7e29a2050cf6d01363dc427c80851ec606fc0078f6900e20114728819900121f143e1887510c61edc3fe80d11ba601cc01e80a102fe060404c8ecb0932076c06482df1ec20f140fb85e90be2018c7b5900f08ea3d9cbaf8f64814306fc0078f6900e21f0c3db88750ffa03446e987c510c606644058433235e17a47b08f6b2cee500423a8f6f01423d92068c1bf008a39440cc81870026487421981ef05263d841e191e08137026c7b280d11ba6407400940d181363d947b680091a56034422880811ed613ac82f934f097e041a068c09b1eca02147b182d71eda0024695819d1ece01540688f6b09d6417c9a784bf08ea041e1c588f90bf21472068c1bf001e3da40388199001203542f8971b10162244053c17f023e489a04dc00f1ed2011472881990a7e026c028800700aa3a647b380af1ba6029c059849b1ed611bc4c640b3801e3da41f880451ca200e40cc841b10be219442e87d50902045c2c1817f0302522476540af89423b0204dc00f1ed201c40428f63037e0b5c0228e510136029c6e980cd094235843e140a788a2340204dc0851ec60114728853f0136035406680d31ed6374c7b094011ede028442f886908ae3d9c23791952f2e3cca050c00f1ed20fc40228e510a7e00e420f841b0c3612641858f328137003c7b48071037e0b5c1f880451ca214fc01c81990f8a1f0c91887d310c643743fe841b093212846e9803d242659cc0bf8293086646847b0801125924a6c7af4085808a394404d8f650a7e3db40078f69033200240428f71208e47646e9807509423b040788eca810b0114728809b1eca00e47b681e10012021427592a11ebe078c0078f6905a202848ed807500e63b2c0d68e291ba6246425085368143003c7b48f5f1eca00247b080a108f2433c7999247104621ec8b191f881433d8436f8f6e81374074042c0131ba63dac7b6800f1ed2011472880851ece029c7b2849b01360282053cf6b00123db40098dd300e647647b886dd1ede11dc04b40a189365d7a04bc01300610216004807323b23dc40f084f501920b74675408188a2117c22c8f65237e3d9a018cd011ba5004e0228e51030e004a00ad2370bb9003e0078dd3007a020400a8f65097211ac2154015812e05fc040840309de005476580311eda071c0228e5101e2003c6e9819923421f3c3ec87c12cb6057c74c8583092e12d47b590b30109025e040800f1ba600f40188f6d002a3b2c0228e510332002404c84b509723dac7b2845f0bd614fc04b857b0b02151c39e80a71d322bcc81d81811e19025e0228e5101e2066444e889b0fa21f648d0965b0302025a040c00f1ba600f40188f6d008a39440048f670a8a020404c8499096a12e47b58f6523c64e3cbaf408180623db47b38545312e011472880151d9603c40078dd3033205fc0598f6509720ad47b5823f0bd630144c284770b063dbc9b7862f0cae29d4b148c7e806300c40078dd309723d9425a8f6b0932011472880811ece5d7c42f886310d22234b5a91d3012f3a64042d1911e190206018800f1ba602040498095008a394425c8f650a7e00e425a8f6b08be126400a8ecb01e2066420180851e66025c8d08abd0fae11c44338f6f0c36108a04bcf6b008a39440c08f0d03aa025c238917526ee05847b04097808a39440c08f0d1e663d9429f80091ede481c30d867b18dd0216018800f1ba6020404a84b51ed6002486f8903026d020612d8045001e374c01884b91eca002472880151d9603c424c84b51ed600f404b817f010a3c340cc91a10072117c29f87d710ce106c1f9975f1ece108c3e787c10b7211f4799861d0c363dbc803847102be0d0c0e18e988063003c6e99673001e374c01e80311eca011472880151d9603c40078dd30332002404c817f23421f3c0428f0d03520202042c0451ca2005476580f1033246843e981bb21663dac05781df096d020635b838b02fe600c2788ecb00f201140048d2b1b0a07cc6bc81d50bfa0a147af815d1ec647643bf9563306d00c60078dd300920ff42174015801e374c03c800901023db4278859f03b6032400a817f26d205e4013801b020e026404b924b097a0a0c1c182dd240100560188f6b001e374c0408f6d09e2167c9b88f6508be0114728853f0072076c0048079019206640428e9901de46843e787d7103221a443396b51ece405424c841b002a0284bdd81951e1a17c4a1940a185860d7414682811ebd02160078dd301023db4b5381951e1a067c2cf817d020213c49b88f6503b6002403c80c900623dac01e8085093212f4050828d27c24764b8540a188be0114728853f00720fb4201841b1ece026e431888d23a502160078dd3007a02047b6859f02fa04040ed8079001259cc58f986322a102060188f6b001e374c23e80451ca206642f580850142065478681c1013603540f888010ffa1f7444f965b1d32075c08081851eca12e411f80d109de27b404040d180f2002406880c8830b03542f58199038207c4400889f0fa61ff403c847d008a3944004845f255a001c00580811f8e1942050c085001e374c0188f6b007a17ac2dc80451ca2484c25c84bb1eca14fc56a860124ee17fc3cb83f715562b6c74c82f90cf607247b08f6f22ea3d9a042c00f1ba600c47b5803d0bd6) (ReplayFast.packedGroup 6 0x60d456a41178d5a5f2c63241078ce63192077cc690cf65d2463240af8d5a093c98740a78d52094cbe587011fbd026e6338c6b0d521af433090c7165e026c63490fb2a6609b41f4409b870e094c3cc8c6706aa230a01bc0a7006e026cbbe8084814f094c01bc0850136096c18198b5006e1a0c3458629014e02bc077810702aa3c1a083c085013600dc34580a7060662d43418629015e096cc5483cf10aa23c4882873f0dea041c68880a129aa5e243569193169d03bec5a825b06063cfc78998a9079e214c42a883311e21cfc37d80ef021a0c9a077c25b1e7e395c0778d11020f15a4a6240ef841603469f78113298902be12d835b08a211dcb868471015d029ec5a825b0606029c1ad8f3f016605140a18e57120a3a6a059c24f143d029e01b868b08a21a0c31498b504b60c0c23b847908e2029c057cf3f1f1a3e4c7c7803b083a08a41f78de910d6469cb3940a7806e1a2c23b98b504b60c0c0a9814f014e3a4470e8e9d0a7e5312053c303006e1a2c23898b502a611e423b86830c52096c053812b0fc621cc05980d1015e62a2068cf411e8a08a47a140af806e1a0cc5a8085013602ba059cd3b1a7e08a469e40a79cb6397472f97cd045100dec5a809b010a096c1818f471f2e350cc54835b006e029c0a78ea302a63984057c62902561f8412f80af0e7e23d440a82490f5e09dc1698264815f18a439480af0d5a2ce2057c757201a4a2c46f881709b203547bb8276814f026c18198b51f2e0d6c0aa8f1a806f096c7a38037079e2154478873f0e4e029a01bc25b1e8e00dc053c24f169500de7cb81531cc2053c751812b20ae03bc028825b1e8e00dc6a18727285623d4476881504ee098cb05895506461e9c30787090a5a5312050c5b30b6a2ffa04dc67b010b0214c33830330b6096c2cc80851a3a60a43ab8ffd261e012442d882f107609ec568976b21160a941958319071e061c1bb8385012f19cc57b40858606096cc2d85991a3a60a43ab881704f10206380953480935f545ee40458f2a0c141d7960080630eb41f3401398a629cc2b58c7c801f3cb47984009807e054c091400781720b7c13a40018002064c0038f6b0002003c7b480451ca206647b2803907e2117c24d853f08364de44328583114200242388f6f0cf616042f48f08801301147288f65001e3da40038f6b093614fc22f985717c9001e80e800108de13a40038f0d00123a640e8814b239d00267b2800108de00248bc8f330062011472880ef00a2003c7b483f10072001c786807100921e8c3ed80128093003c7b483f109420114728853f0072012412684208093011472880071e1a217c3ec8013acb6072a000c0071e1a45bc7b38e990a9600040078f691ece0fd426d80132f421f6a009ce99008a39440cc812e80033a640078f691ece12640008f650942374c0228e5101de003c7b484db000e3c340cc803d24264f640bf8ecb038611542a591a1025a1f3a000ce99026212640228e5101de003c7b48f6707ea01540038f0d00e20664004849f0936374c7b280492bfe4b6c9ec817f1d96070c00980d71ec20aa41578f5f1e66152c000822b2359004e0e180451ca203bc7b380071e1a003c7b480130fb61f743f398ad02be0b0c2c28f6d03aa48bc27c8f7105960b447b082a91ebd004e0e180451ca23d9c0cc854b2c89001e0038081012d001e00380811ed617bc06a800f1ed213740228e5108a2004c7b2803907e2126c285888d10c65a8a009c01308d63d9a009c4510102004c6e980071ed617bc06a81c1001e3da40cc800907ea02147b28545301a21bc4368803111a029c8d74085801e3da41fa800701023dac2f780d509ba126c285888d013621b4c064081801e3da480e8f65000e011472880a11d9602bc04280b3180a11547b3900f203a3d940078f69008a394400380a11d9602bc04280b30102160ca44817d180a118c7b7838503c6500490c40af801e3da480e8f65000e0114728853f07e20664228846f19f23d9a040d01d1eca001c0228e510a7e17b40cc80af1136034422880810af50346057889b008a39440078f69000e40747b280a11d96137429f85ed07e206640048085016617242bd88b308aa21dc7b3848109d2458a059c1d70b72003c69585451ece13a48d8844d080a4944a5e94d71a4102be0078f69203a3d9400384dd07e20024434885d1162595c24085c91ece126404092b8814303c40c08585255a4f0cb1f409b8a8a001a040c46f0a8a3d9a003cf6d001e3da400384db1ece134c7b584df1ee202040228e5108de46fc7b2853f238618fc81e8f6f0cf62ff2042c0451ca214fc0f1800f1ed2066474c815701de4dec0578dd2810311448df8f6508c60212003cf6d000e026c0408f6a813704a404d8f71000e114422a84631ece021631f8f6e800f026c7b880851ec63db40f1800f1ed2011472880091a56034400380a105923ffc7b0858b054e076c0ef8f331d96055c078818101663fe480b8f6f1eca186c1f892ad083e219c3eb40b3808a39447b6809b1ee200240428f6301a2001c0508fff0b16076c765818101e2077c74c81bf03323dac2f890b3034a3d940ce8f66800f3db40078f69008a3944028800700aa3a647b381071ed606747b2853f093602ca083c0551ece011472896ad08de3d9429f898c81a33db40f180451ca2066406a80cd01a6)) (q (ReplayFast.packedGroup 6 0x5a44881907f0d764fc494f945505c223f43a286d90db61b5c3cc8f9b23e63f822aec67f0e66157c81e87450f320d5c521421d82f616fc396821d0aba1aa421a88fb072a156c84c8ba88abb156c08342218d5210d42a98c5e843b05ec39085c70d6a05fc1ae876f0bd216bc247821d12ae1c6438d871324b64c2c81691c0843b123c2d787210d6a184425287332eaa1c748e085231e76608a0bdc5e92842171c00a855d053e18440bf85bf0e5a1dbc3a785e9043a1774110890f0abe4234bea838f02fe0d7464c8a890e06056c39d83531dd6352c0bd968529e108862ae874f114e43bcb488c98843b1ad48ea97cf09161aec10e40158b8e157431486bd2b0e1cbc48788a72d22157c2a98c6f06ba31740bf876f0bd216bc247895714d21c64389925b246a0054948930b044213e484e8e8f1e562eea2e3c5c92132172c2e385c90b9a1ddc5d9867f200a157c51e45cd8e9e243c48b90ef10b65b4c5d845cb8e9e156cbea81068b9315742a98c2e8b8f1cbc2a98c2c8b87140c35587cd201a1ec466f45818e6657a22bfca2d0af61604169457da23a453c2f2457b8a9e42642a7857f2bd628d4519860d144a15f451c857b0d521af498182f9280515fe2bf85248afb15f41698a330e6e28bcbea4585871607ca2c0c553145515fe5168555145515f65158553145915ee515854f0cfa19ac2928a352bd628b42a982d28aeb1bec983456585f25eca2a7c565146d14de330941f11ba564a29ac2530656360c40d88388a5b4034987875705da091c4239661057114963d481068a3f1abc967451db1760f2226fc52f0b8214949c4890f118a229cc07861e898702cc98744c18eb6621c344419daf0a067208bc38b022d12fe35b9718897b19bc9eb442f8e2610ba25dd5d930e102d63cd80b4896f1cdc5f744b19d6e240205ec0270179129e0ec9062894b1b242e544578d6e61da221d39b0a9d10f63b4878c886b1d44a6944338cc22b82217c70d2d9910ae356925288475ef4c2544218c2e110a20fc611195102d605b80b4883b044c295815b2b9a55d431e441b8d7200da205c6ab29e910160f5925e88074ec41279476874319ec8824107820e2eb47c39099183d041e08383a08803447489443a1984230541d096f517da10045b4839512c22b0c0f5940d2b551006610831914b65d6c93a8c0f071e0564ae38c04874330542ba83a1063223fc20188ad080207ac56193a92d2a303c0ac912f180910062ba94dc87432da41318c20820f30842ba8107117e10042028853238a2da2083c6a72dea2fb40838b6907420e0c0778c1e820f2fb4b7a8c21072a25840838ac3183e2afc9c98a56880b30842ba87ab117e1d5c83a8853108e10045b4830f072a5904b2990952ed62b0c0ac810d2fe62c82201c38f164510061d08c1f2726295c602855917f10e8661083190aea1c9433d83a10802442a1d0cc210cf61c9439f88ed1fde15d41c783a111d2512c5d686bb183a5dacb4d8b208803492cb7a43f786aa4c921f9c15b2efe49f21f6d2572eb50fa635a88d901be4cea1f1c55901350dfe1db83192a8a482ca94436f8d52617a119c7510eae211cb79965324fa170c11990f2860f1d7c3ae8306869f1ab447f434790521ac412b82f7054a08ec195818729c90d0e92b9540867b453c88e80eb23e64564a874323a6f6019cb3e966285a70c8c04d811114620b4c5ca4323972a0bae59986fd2fa90b4ea178b9905a6401433f80a7172d0b4e04d8b670aaa2e1a165c67704f3094c17c8279198e2042161c25305e60ad6785968e854f044c04d42838d7a199ca9942819cea18ec710427589322a7a132d50d076e0c649e7810517c1098e17c89c484bf1d5c945885b09fa0f3c0f196de849b16cc9dd423fac9e4612114d8b10ead07de08986fe83eb282450984352ec107be53f8c610ade304a0e8ceed067a3c9a0e5c72b2a6d06ee35987aa8353094c1278b4e834b166468f40b384a602ca0cec3a32fbd06663b2871106f9064e3b2871e830b3094b4d4061808603840304161a6f6629a0afc5a11fd904de1db831906fd04c6354813102be04da0aec38725f2300209bc1310d5204dc0ae89b72a2651ac2d9878682bb1aa409881372a2651ac2ab85b313921e1a09bc15d0d5204dc5dd8c71020e0e3cbad8e8e826f058433d86a902ba59aca89946b2b8a155cb17910515c64b0c09b41618cf61aa40ae813102c2046cb3595c50aae308c09bc137171105864e5820b28d5057ea8994a528d5057635686a9166204c439e86a7006e19ec0018b0702ba2a6c089856d210a4284a528c2082bb000c5838353094e19ec5b785b7071208245a79105214223bc08695f1036e0e3c04583e122a6455cbed8304808b454c0224137851640441c1955b071e041a098c6a9219104be2db838b012a31cc20541078cf6041a094d3a510e1045e04782bc81df16cca4c409b98ca045c077812906aa4cbc04d4129822e2ee409481238ce6048a095c74f2fa903be5fb867701de2ee408b812302535f543a78c6a82471aa417c97d52b921bf498140efa132045a04dc9b3022e0d540778b2f264a026c632411f872a625208bcc650d5231a4a428c64820f625488288f710b64f72077c0ef1772000c0578b7c81df0bdc07780af16fa0f0c1498303020e045c3a787511a6e31ac62d8357076e3314a968a670d76) (q (ReplayFast.packedGroup 6 0x266c4f8836f13d2179c4eb823305a605940c2893d09be270a2f3c98100da01bc9cf816d0b42264cb8582d304721aec39193ec86f3167c3c8875b00d210841bc45cd93e20dbc169874f24fd1086044808f012a221c0b281690516033c0c285fd083e5c821bcc0690b3e1e449ce875b032a066c044808f012a0e2c68083790f224a4c3ad8029084212541fe90ab02fa1734154847b0e86055c20245cda23a53ca1bcc37929e617344c9914f092d173604480950b9a3a040b384930ca6407a1bcc1950342023c1c5872105121a6c0168ff306f1167e0d087210b09163e04e876c832f5b8c0cb4511938e25a44cb89a9082e36f21c6cdd71c2e18d470241978332065a107d14717cd065e04e838d0b1e57ac2da87972c3e083c28881970c0617ec0ed84790e8a34cc2f387130b3e4ba22fdc3852bd659cc0d3c93d00da01ac0378d9d1b5226c434c8d9b1b6218d43168da708da36ba0cbc51100d216d4b0f87970e4201b4035806f0bf6069c0cb925d158236b46ce8da905c60b6434c8da31b3e36c436dc77112b60bdc4c4420fac3e0e1449e85b50f2e1c84036806b00de5b7c2ff97ed041e069c0cb8d9d1b52162c4d88db11b3618d4b6b8da6871b02743cb858f263e083c2da85132fda1884a2995eb127a1c84036806b00de587c80481a7032e0e3438490431b3a0084278858b254204446628db10d7a26fa2c7c6db0b1d1cbe035806f08551b6e9c983850e121b6c08886bf0ade257a36dc3850db51c26035806f1242247448f86ff91021b76421882b08551b6e036806f129655644b246578856574c8454199a13206622c7c09d2c3d0a76036806b24c106660cc895900d601bc4dd89f70b1e20b491e4199853a24fc32b879b00d601bc1c386b71376163c422888112e20a2c36d934d033232fc0b997a50226335a36dc93f00da01c403589e10db348cc45787fb24c1163e14e893f00da01ac3fc9260853b195c034806d00de0a742c7960313ee1c3435486d924aa25c236cd7eb0daf1adc14594fa8b1f25644fb806f316d0a7632b86d712e20a74b01871124950a7636b89710cae313c17682110f3601b4038806b00de2564127829d116e2094383830d20fe5f7cb4b82d913c247f49a1858e8daf01bc036908904a627da364d23313751afe42088808d1301b403892331fd226a233bc88524c9198eb4d893c8caf195c84c89cf0aa626ea32dc6412add195e84c89ee8ca302749c0464b8e7a00da324cacf050a02242ed972e8c77031cb5243ab99ca33643708cec87530ea41d5463387b60002317d0950afd02fe03b8079017e0304bb440eb81d6146c35c8fda8c3f305c15c461daab6406c1bd460fa2720b022fec02b0b9b1adc30c82890b9917e601683212e8917de3b3825d2bb5173634f97770d450dfe1bf87888b974aa499845c9a6a6094450d45c799ba1db22d5c4b102da5d922aec66b0ce62a1a2a8cd930a963812299c47127bd14c60ea9738895b1c843988406891704848cc8907314d119e1298a5e843b094c10e4435acfa605c7e74405a332457c16043f985820104b0a439ba83a444a1b1c65b2b250c5e6448b89072a2f1a18acc872ffa3262170c73928290a868a695be84430d4c603421d849e2ce20f4c739070654a41db9527297e076c8308788831f425416941838a261e4c79e818323325764c0a4183a332038431c93eb2bf1060617c8a4682f70b7cc504175a23a0292093c50305f215940f688e511c6216c45e836281ef3a7cb6c40f581ea281450c81eb143903d654c8b13152102f66598a3e80ff044437f407d882e5e0200ad0fd05a500462df872d0ede1d3c2f480150d56140c05e86bd0d821b0c21a88fb25de23f447f908f0aa6157c2ad839b113243943fc888503d249e4093801102b20d7c0c18d2902f64934293853108fa01f424240118b7e005435585030bd21cb405e86c10d861d3c47d908f0abe0e6c47e90e511fe22140f492790ede1af42ad87f9024e03d497788990aa610d40bf835d00224934256818f08fa5fe41f897af0aa206042428527241e01f643d85ab135a1f2a008c5bf002a1aac28185e90e5a02f436086c30e9e23ec847855f073623f487288ff110a07a493c876f0d7a156c3fc812701ea4bbc44c83950f5605fc1ae807d00fe48a400880f702ea05ec2a18181241e403c77d4181a01e3aba0bdc55107f21c220bac74f0b7e156c36186bd0e5a1c1c18a85512ff242dc46a40f78a660c5c07b40f582fe0d740ba807f03063bfc9078eb3002355ac8618821002203d413f836a82eb12649098e10824f12640bf835d25aa4c2c09385e509e213d40ba8183095a1034bfc92131c0505d60ba817b241e3bf48278ef882f73ac48278eac82eb152c8618ef901da05d2093c49903b6077c0938e8900a25ebc861818f002203d403f9508824f05fc0c081831a5238848a18d90817b16fc39687b2802b00542e3817f02f6087415082e1017a088484c8bda817b1ad43b785e90b5e123c8a08957084e1c6420f925b017a4154093855317790b8615080150e9e1ddc2a9890f21de31b2150c40502f6087433f87330b8e1ad48ea861102fe0d743a782e1091e122cbe788791362203c35d827b0cb2119ca7687452792243c3cc807b104e43bcc1d8b15316a0a82170c17b043a19fc39985c7094a18442df876f0e9e17a42ee855d02b6) (ReplayFast.packedGroup 6 0x7e40b8929727f21a6ca85411b81d6013405680a90e42046cb1b81f903f61cc4a9d94a3094e628a0fdc38b2c6e07ec035806f272e376c1439335223a088a143c06f00d658dc0be8d891bc640546ee82338a9a0612111d0ab005203ec88d89cb092d07ee16f902a83f302a4b1b80eb009a0e2ca1381f9225640aa0fcc06b015201bc6f380eb284e378c02680ad02d6376a08dc73501d601340568699284e1c8408d926902e24a5c9fc96b882e303aca13804d015a02a4036806b1b5a36c40b58da2823703ac0268699284e02a41c5806d00d605c42db966d03f236b46d881b51b461dc4086811a83f30e2c9f88e81015201a40e7816327b600b402594cc82e303aca13804d015a02a4390806b202a125cc51802902e205f4b2481b3030a15440c2806b02d6381c2a68d94836701ac6ff8df91b1a15344e189d30b7a27020b8c0eb284e013405680a900da01ac6d68db102d6368c1968da082d71dc40c289f10b762792075c0ad015201b4035806f01d6076c0f08da91b3a1a6466285dc81d702b402680a92b4e412c3908da921564a5c80080270e3e177c0358071018e13e427a861102e224f2026c0ad015205ac65381f901d6178c02640eb80da01ac0378165247d0136054806d00d601bc91f816b015205fc04f800b00d601bc0268373266a378c0d98dd923ae0cd46db91211b110136143816b009a0a3499a82df1fa901360b480a902d60e2c39096c10d6a03ac98b94a9289e013426040eb80d205a461d81f90b6e12bc07597e683f31ad40348ad9263505ae145816b015206ce035806f06ae37620b5c0ad01521c840d9816b0e625594c51828b03f60dc4b1b416b836605ac05680a90e4201ac03781f904460a2cb1b8de3094e08cc39a98a2846702a4035802100de139cb0d8de11b6e17bc04d81111249088e05480ad036607ee85a8fd50d2a5cc20fcc06d00d601bc9ce923e836702a4035807100de0a2c6ef4171a42e09ac6ea416b815a02a485a85fd244902b644380ac82371afc4b940ad815a02a408d816702d61ae41c5806900e201ac037848f26761c5498d8ddf05ca5a04052828918760b04a3092d28237123c6d440ad87161c8405687910ca102b62d880a9071601b4035806f0b3e046c05681b31b3a59b46d187231b5201b40358503092603a46d5411b80da01bc2e640ad82e24c2c05d80b90b621adc0b580a900d207e4b098495015a046c144802d007e02a42d88721313a161208dc38b057e0af48899852815b584c24a86b70b620e2c39081fb0236264c30782891d02407c05682be83f30e2c05481670d6e62442d8806900e201ac03785a11bbe37ec70582890a7206140fc833f023607ea0fcc07100d6151c6c7418592f6274c1ca896882e30e2c05481670d6e6244034807100d601bc119801d02e21c6438e859d0b42377c70584a90d3a0a1470086530daa38240c2964b0446363c6e0854d228906165568ba082e301a405485b10466007c35b81670716061408d8171055a07e434e8285092607ea156c6b7071601ac0378611127a0ab415f82bd2f3e37746f392dd0c6a3742156c611127a1c842d88585071601c403582850d3607ec2d18e0f09ea38043158e0d0e8637ca0b8c6b700e201ac0378653055a377c34b8170855b1adc2498699203e0af2119c6b702d6059c1c5841f046600b430782891d02593c329974284671adc0b5841f02ce00ac77b97d2830b05ac0b385b101520e2c11181b722261adc16084bf061102b6399909681530e2c39080a90f2219440c28095015a01b403782a904662664745896a846701b40388751046648ca154c06d00de26547458964846722bc42388ad110254844b140ad830a01b4038896d13b6220442288ad246626d2055c88112b902a604a8293013e02a405580ad00da0aa4156818506f22604119899a86f301b4038806b00de18b443e924d0e1225d2156c9f106f226920c2c1852f350aae2e089c28553061404a85b10a22179c04a806d00de221c2cf82ad0e9a3b6477982ab05520b8cb378ace8e9b01b40378503134a258c93e8847122e1ddc4cb42ad812a0ab42818723934a0e544b142ad87161c84036807100de3bf476c82ad05521a649c08ee31e061b7c77487431e01179e94991892ca1167e036806f12ea257435592548a2302544cd86ab110e27c43a7898100da01bc93f82d2830b167c3ad8791030a14440b3816b0112023c20f869d0d460a242c589928a23167c3c88095052601b4038806b00de14442f3862d10fa49344ba89a50e13258c4cc908124f918b6036806f21ca17ec4be89e524fa25aa2fdd0e520fe01b4038806f24da163493589728bcf027c05480ab015a01b44c0899b13e208ce4eb82d30d5608ca288c1850b3e1e443ad808f02d2137e20f888e86f301b4038806b13ca274c9269249225d06161bc859f0f224e740478721030a16844c98735047106162f3859f0f220de4044808f012a01c40359445030a137c94a89a489bf01b426f898312da276c4e383952b8d137e80a82ab25261d6c39084df127a1ccc30896092d8e018c33f847a89bf091c395806d00de144426f85bf12ea448c4b141858112023c034816502d2061458f82072eb5137e038806b0c1a232c20b89a909be26ba2f3c59f0f220de4155939d0eb60224047809505261c8404f80a9015602b4034806d1302)))) (q (q (ReplayFast.packedGroup 6 0x25e491988ad069d003e0268947001a01bc1ab824f001e25f43a886ad14f1003e18c952d096256944c48975021a1d3ca3b81ba801b02b400680a9009a01b4037800f01b60d5c075927d072a20fc42983c72c7a0bcc4a881ed123903ae036806f2ab2256a06dc06d00e201bc7738f7f29423e7c1ca80da801f1cd400680a9009a01c4035806f05a62514007838f01d6046c6f98f7f032a26c47908349078a090cb268f90823701ac03783570afe07b432b40eb80da01c40378da91dae44dc1278ec6801f01b4038806f01d63b5c7788ee724d2074c1ab800f1d8503ae038806f01d644aca5082f31ef103ae038806b1bf63e7c0ca83571e52003e0f6857e801b02a400785b9009a02b4006816a815b01344a3814112b90036075806d00de0034169927d107e31e2006c0eb009a00344d880a9001e13c408d88532cb20bccaa59573071e02b448f411b80d601bc413842a81d7013400689b10152003c278898912b625cc0758853107e2202075c17d071e27c41799573125202b66e79794801b02a40268157009a01b403781710152003c9ce804d03f600344a2806d00de3b441ab857f03da0bcc75c8afb1d9d00362dc806d00de448c1ca872b0e5a3b4c0f083c105ce3b447648335001a3a0a007c0a9009a03ac037800f023602b40358de3032a3c440c2895d03da247c0cdc3571f05061602680a9023601bc0b5806d2ab105ae036806f128e25144ad91230e5a253208dc0a9009a05ac08d818512a216fc4a64185809a02a40b5811b030a0b4c2df8968830b02a402680eb009a02a40b5811b0b7a01b403783691086220c0be897d091e49e44ba417d80da01bc1b48843105601ac215411b80da01ac037898912b6046c4b9416b815201340c281570b7e03aa0b3cf0f1f01055e4ad8973028301b4037955882371b741b440db80d601bc4c4895b0dfe25ca007c0a9015a013434c89b10d36003c06d80eb023605040ab816b127a5b5c7b94157aa2224f465a8f728283067c349872103421db40ca87431e4a17c47de411b809a1a6400780db00d6385c70886e1060637ba06dc00f0d361a4c34c80ad09ce4a4c0358e17009a26c40b395151bde1b7c70a80db0a36046c29140db80d605ac236838d1279003e34d804d0d3226c405680a901b6003c0a0815702cf013405480eb02ce3ceca22816b127a1af44f281f913f505ae399945082af139c34d869913621c849fc81570e66195433f98512e09055e34d94a10d32055c87b817d02d65b5c0d94157a7f21a6c39094ab0e6a0dd20a0c00f01b601340568303009a02a407594a10bd601ac6f686db1bf9003e06d869b0d26013434c80ad01521c840cf81a1032a4a4c3b680eb226617b40a085eb1e32055c3a186df001d055e0ca819b02ae59cc87b817c828306540cd85eb1c823c640d381412c963a320d3c91d05ee248206dc0db0159046e05c90f72935036e035804d015203ac34c80db1992046c27e81a70b7e2534978897a834f2624978895a82371a6403585eb1c25036e02680a901d61a640ca92930bda3cba056c0ad0d3202b4026806d00d61a4c34d80db1b5a3c149498eff22661b8477240db815a013406d811b05b253420d1c4b52511046e08d929300da01ac6d88daf0dbe367a08dc06d00d6046c9498d970bda07ea08dc04d09ce4a4ca43867f034d036e056869b0d260134036806b023636ac78181fb22663b8c36f8f010bda3b1406d81a3067638bc77a853f06520bdc4bc41fb81520134075411b815a1a6c02680a901d617bc28181fb023626244ba85bd21ee25f20fdc94912b643dc2de894e823701ac0378656815b02a4026806d00d601bcb1b8edb25263b642f580ac81d701b4035806f015b26044f882d312a21b7493e40a98152559405680eb2946509ca128699077e01a406480d92c6d03ae05680a9009a01b403780eb2c6e046c768835703f63ae406d94591af107ee037806d1da601b403783031d9e0f1417a894682e3251caac895c823702a402680ad01d61e14037806d1dba046c04e869e823701b403786110c3224f4b6b8ed50c6a590c76440ebaaca1cc43908699198a0784c2696fa815b02a4398804d0e4202b434c9427198a43acb7d40ad815203ac6b587310e4201ac03794a3284e07649fc8dd9065a1a5438f40a98f22013439080a9015a046c026806d00e201bc76b82e302e20274989417180e201b40378ed7009a046c3cf82371d8e09144d88ecd01521a44899817082370134054806d00e201bc662811b1dae26c414886910d2e3b3411b91331d8e05c61368ee08237013405480eb8f221c84056c19f0342163a054c7310e4201c4035806f1bbe36a405494a3198a40043488697289102a63c8873100d601c40378ddf1b521c843cf96fb048643ac70597351be6101c19a8e010606363c2a68b0f1bd50136390807100d601bc05480ad009a03ac08d8ddf1b5205c4a5194272c92129c084878282e305c4054811b1b5201ac038806f1bbe01340fd8dfb2c660f620fdc071023601ac05481fb1c1e02b402680eb02d6382a0fdc0a900d601c408d804d1b524e5c6fd80ad02fa363c0758e0b0a8e06120fcc5fb12dd05c6056804d0152046c075861500d601c40638da902fa363c705949f1bf605c427b82331c0105c6038806b1c1605ac707411b809a02b4390811b018e0314ab284f30782) (q (ReplayFast.packedGroup 6 0x26a4006811b021601b4038806f246614ac457907f07e61fec04e97d101dd046e00686b70f2e003c036806b135e046c2d989990d5610c208dc00f001a1c84931896b02261afa085c06d00e214bc035806f07e6571c8818c0b071e1aec0f28fd5272615fa077c06d00d6498435b800d01de265204ec38312d1013600580691272003c0058937013a22b4026409d80da01c49408934809b002c00693931236066449788451072216402683192eb64a8c1c782472b760f22034c00f001a002c0cc806d00e201bc2f48069125e250c49b811b24da16f4457885b108e013418c809d0516492c2e8838f0336424c48d40698332003c036807100d601a44f2898903d6302c29789d280d3003c0cc806924721fc43fc88590c5a07ac28e4069801e0664036807100d625f493688af0ff602a2007c0690282003c4f889bf0aa6274a007c10b00d225cc1c1800f00190506085873702822c6c16941418216050404e800d0f221c841c192632a521654a5f410b80d2002c08589430e6e24e4499800b0aa624d2085c10b00da01ac0ab873702ce026a0abc06900da01ac0b389be8217042c91c87f121ca2202085c00b033201b4035810b125d01a6005819900d2055c497816b14b62574008897a82d7055c0cc80690e9e25d433b927882cf493c440415780da01bc034815724721fc4872927d0fee220c3fd874f00e201ac92693cb133a296c4b6415780d21d3c005807100d6055c52d92951261055e005816700d1046e00583830236055c0b3c92d009a24d4423923a82af01b403792390fe2439493e814192d2154c4b2411b80160664036806b023624ba034c6b7001a1c84005819900da01ac034892f13021e5c2d6926302372574085c881108a1fe4054d26112f101a635b874f001a01a41c18a5b0152266c4f486af00e201ac3e688830956105c04d40a98b5a5262034c00d001601b40358069125a0b4c9c9857b013f079408781890ff221647f1406980da01bc93e883f10a6567a026c00b033201b4037892d24fa24ba007c5ad013a5262006c00f0332261c005893f00d601bc00689590d5a10ac416882b0ff248e44f78737285a280a006c00d0d5227da006c00f00e201ac00687f70fe21fec44190e50eae22043a789711406296c39b89a3249a27ba006c00b127e01b4035800c801f27844dd800b127e01b4035926100da01c43f8907f0d91003693089ba8017002c038806d009a209483f800d0d922782006c04d1056002c0078959001a1cdc501874f0d5a1f32026c00b001e25640cc872f130d003e0268887001601a44d1807100d6278400788ab110627dc35784ab082e26ea034c04d001605fcbeb800d0332261c04a89f700d2278400788a91156231c3d890b5048e1aa493d95b918a224f2034c09500d205b48398e7f1b5258dc0ff848728510136005817f2fae00340cc898700d201c4035897111022114456800f13c21cdc5018395009a268c04a848f0e2a37ec9cb8da8809b220487287532fa1003e005806d00e21b22006c00b13de003c4f0804d115e211c006888112e1003600589ef001e27843a8800d12b2013445688ff013a05fcbeb806b00de0c6404f8a030b7a0a2cbad89f70ba21abc6f180951345027e005800d16362562026c06d225e273a007c00b001a2564007888712e1003e0cc800b130e00344ac806d00de1d4c44086bf211220fc872810d048e214c55d97d113450036005800d13c21d440cc929d130d0036005806d00de0034aac8970801b002c0cc8987120254b49d489a314060e3c359874f2555002e0cc81970152003439087350632002c085800f26c20502007c00b001a055c1b98165001e0134038806b013e37cc6fd835702365b646e0411b80e201ac08d409f801600340ab8373013a027c146800f009a0e143908071034206543b6830701d63e7c79083c51f21055e036807102ae36a40758ee682af042c390800d06321cd49b080a90016050634d97868217027404f800d00160a3418c8735015201341c2872100d201b4038806b003600a40b493e1076a042c38c814106ae3b9c6d0869903463bbc77491330dc23b7a0a0c16900d255843ae85b70282628c06480d91b5105060b4801b0176586c9b381ac8217006c034838500524f840b483190e6a1c8403680712a1a042c34d83351dcd036e39a83572b01027e026800d001602a404f80db06ae003c038806b233236a41b991491bf6370408dc3c5060637aa06dc06d00e201ac7738df302ca1eb204fc00d00160c6439a80a90e424d8434d950d2c3a14f2005c00d063202a4026838502fe027c005806b00de0df4a5c94b706ee036c19a811b0f5a4524bfd8d891b6e58b48908de28237013412d800d070a0c641bb804d0152036c19a8357296e01ac03780eb1b123714b6c806b004201bc6db813f016503ae1ab919881b70c641c2837d29721cd4390807100d601bc7bf8dd926c258b40ca8f8301b63cdc08d8091233603aa08dc06f1e6e01c47bf806b1bb2068c075c167049e254206dc06f00e23dfc0358dd9008e068c0b389f10556275a056c111013502a6006804d0e421cd49d480ad076a0d5c2d883852db216aa007c04d128e00343908735001e02b4054897c815b0c641c2806900da01c403585b12d2e05b41da83b31dce36841be8493245e0a3c34d91832fe902a603680710ea2) (ReplayFast.packedGroup 6 0x1643b87b709020014b75412d837a482401a91151f51021e017810700ae028c0708f2701c603946808e6b010e3f2c6fb8e6b243a1eec4018fbf0be24afc0e08fc3237e41347d4845f0c0d041e9ef80a3805e03947d980a32cfa532429240a3805e03947df84d501c23c9c0718f970196340409e80570be2116405181491d52152c11781bd025a41a2051cf270be23e5c6fb8e6b010e3f2c90e87bb10060be405140879f2e37dc019c29305363e1489a8f4e805f019c0318593007e3ea473580871f8600bc7d983ef027a14fc22a81c919f23aa40a58f26805f021c7e18063007e00bc00d859322f2019c68080331f5239ac29f813d1bee041c0a58ea92cb61f6c43b87d1277e3bb40e78177209a160c7dc84a107e2137424041079f5239ac29f8df71e4e3f2c0e085ed2396482424c975304ea0a4c27496bb1c5500ce031801f0066111a043c063003e021c8de8fb2810f45e42c98fa91e9e115412981068067018c01f8e6b0b263ea4033813d1a0237dc0bf80331dda06b4078814b04163aa429f91a103864db43e785830fb25f947e188e7284100ce0bf80c700c600fc73585931f5245e47a7802f0032019c6808df702d63ecc0b88fbf01de139c7e18fb9094205f43dc9359010e00cc79382931f2e0824180417d90da595a0b8c5931f52018c01f8e6b00ce04f46808df708a6131a0b5c4d11f5237dc27784e91f723efcba983f1236a06e43da41578e8e0e1c0ab85190875059e30796e482af1adc8cc815705fe017c01f863905fa1d1c0b3816b02fa04440b8417d828a3c9a0b8c67b30c105ae3a38e6b1c72392466e826f04a6387c00083411976416c21141678e8e01b41d38a2702ce19ec7354167a6a619ec1298f4e82af0e1c1f582c082832eec5e093fd1779046e1c08bba8217317412986730d52042c7ee8c608217317484c8bb70246318cbea40ef89d661f2055d0c9190d027e6588737194502160bc817700361872036ca8902562a3c0368a49010a15fc04ec30f2e7a5a7c14f408580da000c524406d80da2a22038c665298501b60368a7f0ea25f52036c06d151e1cdc541406f821a04ba036c74f151201bc50a834714421aa4036854f14b629843d58895225a29b2037c06d0a9e0f0c443808480db0e5418797c3144201b45308961142a440442988332d0629b2036c6ab04c501ae17a8aa080d3236c2b2400fadba4882006c05304ed002e005800f11de4c1c034800d0df601ac037824f116d003600682f700d3002c00788ef260e1ca44a6800b001e23bc983872900da01bc0348b1b12d203bc4e340698016003c4778068801f01c4007800b013a2c6c034c3a100d24c1a04ec00f107e002c9838729110225a2038c071013a093c4a5409d90fe209c08d80ab021501c60078833001615d419240698e52274a007c83f001e046c03489951102259452d8069001e046c47b885b135e229c419806d00e2055c12383250e0e1632034c00f023623dc42d88a710661fcc036807100d601bc9198141048e059c034809d24c20cac1458383126e0434a878095266a272c8118dd880d3091c52d848f107e20cc462800b064a01a404f87052bee19eca70416780e201b44539233107e1fcc0358999110249844b1888712610506038806d114e48cc41f800b02822ffc4cc88871102258a0a0c14102af0034810809c828300341e1848f14b601a404a98070716202425f91f28237209c006806b02360504999894a8283046c413800d00d64ccc4a4807100da229c919894f107e1fcc035888124c22514258892a8237209c085c00d00d601bc08d400f904e0034035806f001e042c08dc42b12a9042e038806d114e26d49198499107e046c123810a8237002c5ff89db110e027a085c00b0cf620cc19287010815003e43f80ab0932002c33d800f137e5d241548b1b1295003e005867b2c490036005800f260e002c393893d0e4a1ca4006973d13a503be1299088815701c403586af250501a641f87f300da01ac4408068813f22044b6409d914e20fc0368071013e220404e409f907e22044b2409da46625aa034d2611259003e006800f0d525214005400f91de20fc440800312d9003600789470d5a01ac037800d11de209ca1f400f801e002c58d975b13120e3cc4a86bb0d7a198a007c00d11de20fc055400d801619ec39f872912f5002e005819912f20664005800d124215644bd400d8332002c0069393130225e42a9897a8017002c0078069013a254491c87f910b22d8204ec0690016003c036806b013a027c48e4069849e0bdc035806f00d1013641e91248017003c005819900d601bc495892f009a093c034c8b70e024a72026c00b033224bc00782f31255003e0858069001a013400781990152046c08980ef0d7e25aa08dc9af013625e434488a52471042e0268069001a003c005806d00e224dc4999233115e211c440892d01531e440f4406980da01c405487f120fe4394034804d001e220458d896a8153042c005819900da01ac054892e8217002c036806b013a042c0c6829d03ca248a085c9331236156449a409da7260032034d2330b1a14bc4d4404d801e002c036807100d601344f289430db226fa026c069013a0134007809b13ae03be036807100d61b6204ec04d001e0664036807100d602744be86d9033225e204ec00d009a003ca22811b0216))) (q (ReplayFast.packedGroup 6 0x6cc1c396f90d7200c41ee8d4d27ee5082018c1b3070e1ae4b3d800f1802568a007c24503661b340078bff00624bccb43403183660e1c3ca8030801f1b340d986b7048a003c3ca838705625a1c01842b1870e008c00c85f726890916007973d2df2062c05b92bd3109003e3ca81b3070e003c05ac2df3111003e27681b3016a06cc1c38c19262a003a0d9c73d0562091419d9569075a461c1a981b2801f4bfc1d687951802003c1f3433b8cf65be419d801f000a0d4c032433b83165be4b9e91870cf6112400283532cfa3f3a122c2b103920912158c3ad05624b8cc41857685634e4484182b101c65bf2158d73d2722420c1d696f90316620ca7b84350d9e143a05ac3ad272202d4064931505624bea183d68705fe175c75f41c98e6e1cf418381c90d72057454141c9875a0c1c1c381c925fe176c2ec87370f2a2ffc9799687180214c41f34307a9ee4bfc2ed90830e6e26acc3183e9081a04c4055867b22ba51aa0e4c5b107124bfc2ed85d9060e07243ca86b725f6517cc3183af0f11072697f81c929ed0c1e97f81c9060e1adca7b4307a5fe1e5410681c9060e1e843c285b10e6e61e4386869d1ad655e4a7b430785fe53da0e4c5b10712176c2ec87370f2a072424786b521b61b3c0ec9669019254f404583de860343f458042e3a3564ee215ac5730ace31820ccc8ef0155048e64281231b020a7a091cc55024629d408882ea82470ad45e4819927260d5c63f812315ca04ac646940b20d654ec5c5865f186e1d4c28f42d9900e4d6a0cccc8516760664646874f05b2068a0cccc8516760ad45e49811053e0bdc0cc82d98ce6321215ad099190a094c14f80ab11de20cc87e80031715048e62a82b505b2048c64642d983d6044c3a78a3b112656ac59d88530a3a2e2a15ac569053d07e65dd80711b022efa08dc6a92efa56dc37b407180e22ef408d867f200a28fcaf582d90135046e0fc82b51636046a15ac2b50d522eea15acbc10e9e2e9433e92cf177507e65dd8b0d05ea19cc12882b480e301c45dd4141870a5262038c071178205045df9811161a1aa405588ef16364bbc5aa414180e22f040a086bb198a0edc171414180e22f0429b82e316362c32038c6290ede07e4038814083f31cac35e8913258d01c635e86610d5207e403886ea83f31af433086a903f21bb4038c07111b507e626b81cd0e561af433086a912ee0b2406b81f9109a0e741808837060e18dc4678071918a01c2183c26d21f90c0639586bd0cc2183445c88c928f649ea173c38527c1068e12b81a28237046c5aa42e396aa0c3cb4f42d98abe2ed2156c269254a0bac5dd42ab8f162fa471342a98e760edc9d54299815623bc33d88bf28821d4404340ab853a0a6415486d10d8e4dd49c88ac501921e4c6c093070e521cf415585b30a2e182410a80aa85570aa414c867b053a2dcc1c7973d260e36043949779178e4c2488042a985320a743c993070e4e1ca437d86f5139a0ef405c8a6b18aa08542b68c0514aa4c7c5729727186d0a766c0946a853319ec88293070e52360464442978ae6026a148c84d03f10a1e9d38b7e84eb53d437a870121c509168a694e88017002c405424380165c6a119c00b27a5005e00580168447002c3d1420980161f2a0ffc00b0f8507ee00587c483f3002c3e441e980161e920ecc4f90f0a22d20e8c2f505f22c620e7c5d515190726625884a83875f54129957082332cf43a787510ea61c046478c7b171a1cdc640811915ce07acbe0908a82330e1459e82f70d5a274464081c3096216dc63d8751201a0e3c3e687570f62216c845957303c601b408c9547231a557c9f086bb0dde13f428384251809070e6408385167a30e42818c870386323c0e487512a5a31ea0e4c25705ee1ab494594b52ed64bf432f827b071e0a7cae5934908fe4d741bd41c385ee1ab43a78673251506eebac829e8373426434141b3a90e0f820d3c2f52e1d068e3588e9683431dbc0cd419f83b2076ca51412d86aa0eb4096419b8336048c043419ba132067c043825b04a61aa404e86710f221c842288bb70606041c20a8f41033610a4b6081a0833f067c04e810b213215bc521419f813a021c0858415033e4e4c05481a1933e2d5a0cfc0870e6202742b3928f06b20e1c4ec83cc83374ecc55741999e16487c4299286832f31ec630855900d9062662e8aeb02265cfa04ec09d1b0206220cac66f2ef9063605c80bb26a9062662e855718ed05f66bf8bfe813b021c0b5809d1932029cbea829f131e5fa203ec25300f905c6097883d15750276043809d02d600da04ec08702d6021c0b88b43193262dc13d89df013a2e420b8cd81168219ecb9b92a882d705ac0b8810b024605f42ac8c76830b325caf58c9082fb1e4469989090b02197c1ab8a7b14fa0be4c024171a13205ac0b88269148505c609e817d02e22f0a0bec559021505c61d6874706aa19fc096416b97ea294c9c98c050aa63032096c7910e621e2c6bd98812c31041e17a82f91621028e648958b1879021e64d97d500af1bf4380825316a1014635681eb29c900ce0198299053634c2019cd19052e346a017c14d19b900166808df7005e02dc05d80cb01ca038c0708fbf1f2e028c083813d00ae021c0a4803300163c9c75481bd00a217c46fb812d02fe07448aa904d0b063ee4269849f000a1ffc3e182f12759) (q (ReplayFast.packedGroup 6 0x1d6439087610b8e5bfc07190e9233218e4b8684cf17fd01163908a82800f001c0ab8045000e0804390835b07a619ec05588f5102a04e409d801b20cd0116003803104020bb43b187650eb21d8488e814702ae0f4c33d80ab1aa223d440a87b1008a0484656935328e204e40ef8d650ee2269a09cc2ed0e161c4409c4045815623d440a867b223a0f4c17687630e161c443b2804523fe075c09cc35104c209da022c67b1a2e4474022941d02c604e473f8d2719fa04fc05941578cf635320a3c0c501861c2c3888156800f1c2c38881470186031488e800702af0f741eb917d0695001e1008147052e447417f800702ae44743b1876507a6056c245872130c201b40888ccf0286332a0adc72130c201b408887630e161d94387833903ae077c09c8fd923fe16945688121012e33340ad8196852f1c8403687630eca1d643b08d171a9a04fc67e81d7027247fc09096ff1959051e390820105fe1d8c3ac82ab0b320aa40648309028e461c17e971105760a5c6b282b10c0a19a217ec20105fe1114a7784ed2bf1051e390806d0ec61c2c38887650eb21d841ee83d71a9a618408885c7028e0d2a155c721040201b417f87630eca1d643b0830105520c2417e83dd1a9a347cc30941d05550bf610082ff06020aa4064872100da1d8c3ac96cb1ae50aa639082db05fa0d6c15443018402001c17fc7210ec61d64073862485bf19ec69342bd8cb25c42100c70d0ec2593c100911d229e6002100c2bd0ec21c2c39082132e22306c3b2875906a6069417f9687075208041f242bd8cf6084e1a98d4c812f1c8404b40078e1a1c2c390914d22a60c1410980072e210a5e06280bb018e1c343b080a5052d0aee386876110250ac6386870b0e221c3c24992d8827f1d8c3b287590ec204fc8f38cac834b1c8412d81a48557444c08885c685531c2c388913e84271c8410942a18e425c4214bd0cb0d390a1e062884e84eb0a14b27902a84d30e547f841418b6a05020b8c10d02e10966a1e900c848b5dacacb958e826f583cc58891681130224047975b0632495c93a97eb02d24632096d10d03c60e549f941278f260edca5f93910e720dfa08dc11b0e6e31743a8803118de1ce40968b312d8a426432f80712726049c9a98402824f1ab417a8751024d04b60188c6f136e0fdc038811b272629a458d8b7f17f6066456b41278b6a097a08dc11b14d2026c0188c6f0f22049c096807105f255cc42b87b116be0aa46168b7f026e02bc598412d806242646374127813600c46378127025a07e2093cc6d14d207b41e1803118de0be43358fe3024e216c61681371662531412d83030d5a34743ab4137806231bc58d953b16fe2fec56b411b806209a463740b184a655c49674031806202c409b800f1b02046c04d81f915ae31b4336872705f2519208dc1370236610405588ef106604dc6c080b12d0615a457841c99066070a08dc00f0e7a046a0bec0ab11de20cc87e984282bb1e7c4d893ce806304dc0be80b1048a2ffc12d80ab11de02c41228bff048e2c6c0ae87550061057605588ef2dce07240ae4245815623bc228876f0f1e02743a88131117d089603b807923d5085618f97f0831746dc16940b1801e1cf4058811b963600da058c0b1001e02ac47b885b11ea1ec4477867b031607e410a822502362dfa112c83321fa2dac84a4215815623bc33d82870ea622fc87786ad1661062e05880ab11de20fc41981370316091c10a8569307e0b4c037818e842b02ac47792ef3081062e05588ef1066062a0e4c67b0d5609d2058c0b1026e61043a980ab11de22fc2b4836e816304dc05588f50f6223bc419867b013607243a887530e022dec4b38b71064a5ecc12382ed050e0e2c15d86490161072605588ef117e1aac3548c2c831715a400a417d831615b414b4137826e05f40d9c38b033216d4973931c83332c6c9c88737031a0ef20c9c131193d05f6007864a826f04dc098867b015623bc39b817d117e1d44380818882fb05f433d80ab11de1e4c39b81930d764dac1db945a8327003c47788f50f621dbc45f915d0ea2027420a86ed2b0a07e209bcbff02fa1e4c39b873903324e441db878906321ce412c90af026e05dc29e8697032654a20ccc17d03322ffc1238833064a0c0438088be82fb1cdc0be85fd2dca2ffa0bed2b3077a145c3c98f3d0f26003c95983bd0a2e023439c80ab11ee216c35b8225272202e4b3c83fd03660e3c3c4878b0d321a545b980bb2582085415e817d0eca013cb1a95a1216106ce39e81b303c608541e48ba68367145c79e41838b6a16120aed2ef16e902d631a8fae81171e2c27c8788808b50741d3400f801e0e240e487950e72461c1d692ff2106022c9828211189e000c9c880b52d0e0114a7b408b801e2dbc1c4808b02ba008c00c85f726390576045800f25fe05740fe9083041a162c5b783b1266a457c1d3415d8116003c5b7908325fe0eb48c38739071207243ca93010f4202d48d981db1cfe0e9ca0e911306160aaa045c00f16de420c33d815c808b16dc1c4914d008a48b404591271ad1057635d873d0b95003e00781b303061ad41d681c929d209141a9815d0541091600781b3286e060eb9e94a5030506ce05588ef000607243b7800f08a202743a8803197fe091c41988bf21fa5d2a007d083001e00c4bbd8bfe8063003cb9e873d0c9a) (ReplayFast.packedGroup 6 0x43c43b18759195a33f467b8d64812f010c03380450e1600bc8bb87590ec6180c1ed80330e1a1c8432f809708de19640ab829e812f197c02187610eca019c12d804104ba08dcc368153000e45dc1ed80330e4206e4b88986101de02944e58097022633541388cd8805f010c3b0876500ce096c020825d000e183c87880d925e60f6c3858711005d03be033804104ba08dc3b081ae814b010c03391770ec21d9412d804104ba08dcc3681530ec6001c3079213036201141ed870b0e1a1964235870f01b251846b595f52c76194a033c067008a00cc39080a501de11c42358d271aae14fc8bf40ef80ce043401980430e4203bcb7f8a830e424664b38835a81df019c0a68033137a04340228043000e1d8c3b287590e421d840aa814f00ba33c42cc8d5b05820ae430485130c060b940779212814b051c32f8067008a00cc021870d0e16058423a82a10cb20ce40a6810d19e202946a9854b19e9058603381470cbe0434022804308f652ec3b187590e4240e4b7492af0276053c678414780ce0114019846f08d6051c00380a51a361ba46924147800e34e43748d54814b1c8429f861b18dd019e02280330086019c23c80a502aa054c0dc813b19a5029600387630eca1c843b0919909160b0460840678ec61d94033848b0ec2001c3b280a5058200cc3908c10814b4664033c043000e1d8c3b287590ec2054c6698cd904e632b2022c0070eca1d8468395e31a02010c0338153008a149401987630eca1c840db80a5028e05846828cbd030e609c0a6416180661c842cc4147800e334c66c829b004102962928721166a155459e4067808a00cc02180070ec61d94390876121ae4dec0b082c12dfe0aac60840458c9e010a019c043014a03840aa806700860294070815522ee00cc01880070ec61d943908761080a466431c835b035253dcc1282de806700cc02180a502aa1aec33d910511ea1ec40a38043014a05540224147a06213f425e90c880671aec2dc8147000e1d943b08043014a45dc07081d50b160ae40aa81750f8e00ca0bac031144615c459b41478cf6339a052c0310d76084c2dc82770cf6339c052814728e102963868761014a084c13b810d055202ac4778833008601740a786bb0b7219ec67384f900621c2c38887650eb247641a883db05d20324b2a81db2e4a2ffc98f81752a062e12154c2770a4a0a5e2b0814c84ef010c3b187650eb21c843b082770a4a0a5c0a986790d1632b214bc7630eca1d8486b816106462ffa13bc67b008609dc15582130b7200c435d87630eca1d643b08cad19ce11e4304941084ef084c27c80430ec61c2c3888765074a051c0a7815300ba06c4aaa835103b60ba406441478ec61d940a3421384260a5c13b87630eca04340db8d0104260aa423c846f05dd09de109804304ee0aac158847908de0af4177c67b1aca35742a2814c857b1d8c3b287590e421d846568675032d0aeea1d809a8563084c154cd1505510aae0a981208553026c0ba82978e424d040cb4277a916084e3b187590c05010e109804304c305446a680071a6a04ec13886331a3d05463908a8308ee35142388d4708f235240038d350ec61d943ac876102a2342c4fe85f1013614fc2e3814919e608bc2a582ef1789010e10982611a9a09dc021863f1a8d010e6a485250086114c6a240438ec61d840218429085a0ff468084ca84ef03949b242618a4a098422e8d4684c31494bb984631a89084e1098d4904c2149413b846108b63514bb98d4684ef09843908b0a84c3084c6a486bb0ec61d6439082611a9a11c423b8d470c1217fc6a281510b7209dc03692672332330a13bc03119ce46ea130c0071a6a084c3748d4884271c343858721040211e42378d4d057a080423c8d4d000e34d41ed82731a3d080639085ce83b3117c29241b98ec61d6430441758aae05320adc53f292103be27580ef109e14820abc661032d00ce0038033198232f414a8cbe814b01dc03c86a2805f47641a8400782b6001c390868b000e07640529703005e357407180671a02084c0ba8156814b001c386870b014a06e4a98801f205102960ec802f000e1c2c39092bd0d0e35746808157014a13b4b3b911d229a0c1c80f41d9800e149439081d90d0e1934071974f00c6355c00f844b08aa35720ecc1b9000e1c34385865529de038c0318067003e0cba0dcc00719dd056e00387212651055e29287630ec2358c2298d5708525d8c8ef80432c8d04e622a8524800f001c017c01900ee008c03992f725c5001e0ab815b02720d4c685802f0eca1d641f2834119e606f4003813d08a206e431486410c86353c7e68d46805f00bc0ad81b9000d00be0ad81570272001c3b1870d0e161c443b2875904020f94071847108f2197488781d9069a351c6a587e50a8a00ba100c15b06a604e20cbd46b2ffd058e0988bfe82b7503c38687612c9d055e09c815722360b7416d870b0e2245941a4415782720f740038151829611c40a88cf31a8e152c017413b8e42356c129946b190d04e6003813b02ae039c1ee813881cf039c88341578276001c3b187650e421d84874920508e211e44839199036a133cb258cf102ae056c1ee988c82b71c841ad97a72ee25ea20abc7650e421d8403680b3074e50d415f4147a332629a09fcc870ab231ba09dc0070ec61d64390970d255d04e609087630eca))))) (q (q (q (ReplayFast.packedGroup 6 0x5b04033406d8a021492033c0a9014a01b49c9806680db020453d8081015201b40d080870e9e03ba083c4150a4902a608380ab0062021c08c92c311e223bc3a782990d5205840548137b1762e3a08cc107015600c40438119152e02a41c783952eb62a8a08cc67b0062021c3a78d872c15041e09d81f90aae2f0a054c74f11de23b447b88bf1fde216c9ee922a8103020405481068103041c040857115a502060838081013a043ca3641078276041c5e781370276041c087811916220204292806702ae57ac5e882571eb1041e0b186a9026e079408c806702ae04ec39a96c504a6041c32f83cf25c2214a0b1c081013a04dc0f2811902ae149403385e93012197c0c292cd168104de08c8157152e020404e852500ce57ac576813b155e1af464e8aea82330204292806702ae57ac04e813b02322bac5578aed0d521cac35e813715460e547eb413782ae046403380810a4a0274af58aed15d619843cb874f02962b2ca3e8ad2823304ec03380810a4a1e5c04e85e902ea061408c8bcf026e1aac5c7814b187904660408175021e02743a7811903ca56ac0b18b8e82eb1aa40338081013a1d3c39a96c50cbe4b3a0abc081013a1d3c09d8aef17a6079408795ab172232640ab86a902c707947f889ff2f1d055e64c8aef010202743a78b4314763182040c13d010211442bc81ee815315c462e40818102158c56f4081821e019c3cb813b0ade07e40f28bfb1fc60be433e8b7b10a644c44198c290656052c1278b2c80cf055c09d80670102021c0188bd3055a154c5e1408182ae019c09d808116ae2abc0088bc280cf02040ab8067154602a456f82f9280902a6040815700ce021c054803115dd02a6040815700ce02a4043406782c605d4043809d0ae6019c2838d330cbe07ac5b082f910ae21643d888bd0de2566c2f940679722019c0f582f928cd05d60f58b8f24be31da0b1c16303422e4cbea41638d5207ac0b1874f0ede09a414c8b9082c7021c04e85070ce215cc5c887390d5207ac8b387532f9222ec7f84157810204ec5e682d30ea632443548157192a19ec6c3910a82af62e40cd40818102021c3a781572faa2baa0abc0070102021c3a7813b0632055c0b1897f16225d6c1c783b524ea62bc7f68bcf003600a487790d1121e512c5e841638102055c0b18b3f2eb6001c0b18c910d5202040ab8b3f13b2021c18c838f076a49d4c578fed003600a48688c930e5642b20b1c08102ae021c3a781632faa2d020b1c0071c5a0e0c0f580870e9e0c64bad927505161adc1c783b50796477453b8fed2796006c01490d1192d055e043813b0e9e5f545e7874f00a2324208cc13b179d02063b7809d076e055c0408c9515d2331435d867d02322c6c59f4119849e0a9c1b1408182ae02043b7809d076e058c0f581752eb62d0c028855b023105d63b7809d0a0e0edc09d94a30b7217cc460885b079e2c6c083416395de02a60d08aea81031dbc04e83b702762f4c5e68cc50a0e1aec33e808111b61bc40548106810304ec419975b162202040d3415782ae2c6c0ab835d0ede027409d81630ae62cfa0b1c76f013a058c2b98bcc82c7027405588f710b623d43d8867b1fd655fc845954b2a9e136428482d7037e0e7c4ea829082af02ac47888ef010e1d3c0ab8161a1de4ec45a04157815623bc043874f02ae23dc18c82990d4e04ec8778bcf186a32420abd0ef15d50546b3f8b04829b000c39d85b30f3619ec35a91d530621aec67385b926ae309410286028297001c126413b800604ec84c80a5015623bc00793b5010d04ee84c80a50cf604ec5c74147848e058a09dc30f031103bebea8a7a814b32645778c61012f044c175406782263182021c619004e0a3c18f821510f252c2019c66727cd00be18a8af6800f1d8401991990ec602943b2848b01de133c01780070eb21c849578a8301c20eac202803729ee0844b7f40338066025c01787630e1a1c2c3ac8721008605540a980ef0c12019c23886830cba04ec1ed8cf080cf010c0aa87630eb2054c07786090e42019c339819681df00cc04b802f0ec61d943ac87210ec211e423794ef2e22357467e97ab1959010e04b802f0e4203bc23c846f29de010a077c02f000e353c69a86e11a9100ce04b87630eb200cc23c80ef029e052c304815081df1c340178097006611c43858721000e1d8423c86830cba0f6c05287630eca466426782c1006e53dc19c81a48067025c01780070ec61d943ac87210ec203bc245803301ca11bc8af840529de00dcb888d4d195a349c19a85c9189e540a019c02f000e1c8401987630eca03bc2459199005e001c3b0870d0e161954b2583db036a0eac19c8d1f05821722077c02f012e1c343858721029e052c6a682612e2243040dc40a5812e00bc003872108ee11ac23a94ef00675c440194097812e40743908cef2652080404b95890a4a1d8c3b287590e421d846ab8cad08aa0a5c6ae981b1a02445a04bc5250e42025cbb98cef2652355c22f8d62812f00bc292872119de53bc3268d5d08b2358a033c02f000e00ca022c8910411010eb888d4c8067359c6a086e11ac500be02187610eca019c12d804104ba08dcc368153000e183c878802f008a025c2388ce108f245dc3ac87630c0600cc3908d1519f6320204bc097005e010c3b0876500ce096c020825d046e61b40a980070c1e) (ReplayFast.packedGroup 6 0x73c84c852509fa0814699865f0e6e019c3a887972d96032434286d3071e032cbea8a9a819756cc13c81f9082a2aca042c7370e62067cb9484b72a7e05da004c17f30e6067c0bb4007840a002400382610a4900264848d33039e4264c5496df0f2e3cf43b585b50c0216e4004873700525b4406596730cbe019c3a88c9f000e08e41468159048a541480140078f2e3cf4b6f876b0b6a1804004873700525b4406581cf2ce6021409080072f320a32042c7971e7a5b7c3b585b50c02002439b80292da2032c2ea81cf2ce624249c8873102a601741468a8d02f20212065c1cf27de006c01381cf2ce6242484c8d33040a197c398879704c214942c0830304ee62044828469020a001c05c80cb030a08347a08dc91c963cd479c91c70f79083654982691b99002684c81cf0c0217542dc96df0b6a1e5c79e9673121234cc9c882050cbe1cdc03387312e522804004828d0a524fbc13b847d041a161c186932b11510a36b6f85b5040a073c9728da51b3236fc9c985c9313202ca13bc30327de09e41348f451eaa09dc74a427986063d047a88e9304ef152c5874269a7de2a4c6e58acd05862aa2130c2611ea611547aa426188b2117c7a8423982a64d1a0e7c1cf040b1cdc3988041040a09720e7c1cf01c6073c0bd90990611073e39895fd04720adc0f082610fbe1cdc2eb81ce84c308e40f087972d6508e611c85b30b6a484a12bd7d526a5093606492a12b5908e63cb8183272657f43cb90990472037c1de4239acea18220f0c76730fd05e60f0873702f20ee49084057978e015cbea8bc680df43f484a824700dd0856af58122824f1cdc0334007800e049a0c1c0070305084e003861e841b001cc514209800e1612102c0071e29080600394f08267001c09941fd800e35da0f9c00721a107be00381f283b7001cc3a41d5800e26420e3c00726c106ee00390da8373001cbc641af800e57920d2c00720dd068e00394488343001cb60419d800e4eea0cdc0071639066600394ea832b001c1984189800e0f420c3c0071d750616003970482eb001c8054171800e5a220b5c00728dd0596003926282c7001c82d4161800e429a0abc00724a10546003905c8277001c11c4137800e1c7a04ec6b71c5a5d6c14583ed23b25e72043c5af00cd02060e0800a80e3001cb0140678102426404380670a4a020404e8bcd2726290c2b78070813b021c292808100ce159c0384087810e1144095809c810f019c0409099179d019e0408067034204ac043412f8d52047e33981c905f24cf2085c089216903be339827881530b2c29240a5872a14b2051c2f91f25019e040806702d631dc2aa811a80cf001c03380a316820e2c4ee80810e6a0f0c0439833014a1a9c6b885b7012a0d9c5c794cd2fce0a2cbad941d067a453c88e82dd06124794bb49317289e4b1498897c52aba5b1a052c2f901462d048068263026d028e05286ad010e1d3c033824f13d62e3c1c283190145029617b82930786093c181876f013a020412d8f3f06ae29ec2b18c768147093c17989f28123441447b885b11da3fbc477883f2cca41ec88690a3224a047c0e382d101a61394879408180ce0244077986f014a020405588f710b623bc419867b179e0be41e3838f2eb65f8c5c7839521fa021c1238199015235c405140ef812200da052c253032a0202048c0a5010202440078087000660440a840a58006001c0408091001e021c033967f2c060b4c2b4810a812302440018b8e81230204007808701222d04127867b26190246040800f010e19ec0408067220a428498688ef021a091c41f812f1ae24bba040cc9904a6020461f8c99014a104c04840a5810230fc64c86af013a1d3cc1c883b064a1c14869841718c102463389780810332640e4867311b61aa4052874f00ce020404886b916da4c5c12384fd0dd604641428a27021a52ba048c0a50e9e068c5a14081881a02044cf8b908103236c052876f13c6019c1c280810eb603bc09d815700f6024404a84b91686058480891eb064256bc20f4161881a09ec15141578276055c040875b00ce0e14052876f0b6e278c98d8161266e05c414680c902ca058cc174171814a02043ad80670b6e04ec0ab93372636058485a8b43091a1aa44f181192afe1bb45e982ed02c606747e8878101921c6c21386810d961a7a0b0d0b516861234040875b014a1dbc4f1806702c20a3c08c988e82c30e140b0879d1fee525c8394161870a41c4106816926be4f6a0abc40d0d52029427e85e10dd623ac35d843f053d04ee03386a9014a2db45a1813b051e055c35d86bd27e20a7c252816109fa0bd43794163870a07f4a49416181021d6c4f180671be2429492b861282af02043ad89e300ce1bacabf84fd17a637c485297b90122123424483a305cd04ee040875b014a278c033901102321bacabf84fd17a637c485297b9012212247e841198d761af40dd40ef81021d6c033838511b61aa405285b701de007400d944f29c602448b4804f09fa05bc0b284cd0dd6432c35d86bd051a06ea077c0810eb6019c1c288db13c603bc5a1913520220c841be81692e161aecc4740ef81021d6c35489e300ce025414597e720220bb419086ed24ea1aeca8e40a982e220c2052c09d014a0ad464a40a5800e021c3c980811722019c8058b4318c2027464c86ad082a19c45b24081800e)) (q (ReplayFast.packedGroup 6 0xc325400f80623604007800326a219ec0069847221600cc56b855715c500ce05588ef1066000c6c0803316fe051c87e40339b02155cb418b88801f360400780332b89003e0558d81013e28a4055809f11de20cc6c090952d06608455980ab11de20cc33d800f0526360449d8aa521fa09240484033801e5d6c1c78383051602ac47b885b1b02003435b98950d763a0490082ed078e00cc5ed40a19a0246540b3408f89460082007c031011e192c33d800d2a2e23bc41980a127de3604006824f16961af40018b072d06003a050c67b001a360498680a12ace000c58340a180062e6a047c67b001a545c47788331b0260840d4832a808b0b4c5cd96e116e9003e6c0968b16610036018800f008a0a7400683192f06003c18e830d015623bc41f883311e218440688067029a0c941938247021a0e9c5ff80a10716067c5f5827b050a023c1b595a102b20a1c098414dae965cea098d783031a1adc3089355184a1242068c29d001a5e0c35b800f063a0c6c186871d015623bc41985ad02c60c941238bff0412174c22b838b064a0c9c123810d0981003e14e800d063a0c6438e867b0c22003c04280d1264e06cc93940d1801a0a743088225001e04c42928085063216cc18e871d0e76034404a838b299a07f45f541318d6a58bc0bc95a081a302ac0068319053a003c042856d013f360463881f903b62b5a007cd81001a0c6418d829d0d6a0c3405588ef1066184439e981f006e123c0d2829902fa0344193400d801a003c022c73d29ee00da007c00f00621ad400686110e7604dc05588ed1fde23d43d8867b1b021cf4106817902621aec04f8045274504c6308929f2f9e55f429e8105021205340ae4045801e08342f480311b02114400680ab11ea1ec433d809f312a073424c80ab11ea1ec433d8d812d1604c44a98b390dda1bac2e282fb05920112106c0311b02003405588ed1fde23d43d8867b0c22083487b86bb013e4e8cb4591e916890836018800d0c221cec09b8527015623bc4538d810e7a019cabe84b30b0e162423e8159303e0536a658036801f522c00680ab11ea1ec439d867b1b021cf401b868b001e000cc18814d0d76027eac98b4e801b0a7410680851b0212642f480ab11ee216c47a87b1102a19ec01895132cd65714228813105f21c9400692a70dda0f3c88086c30d82035404f420d8cf6360401895c5303a51020c3c1372fd6223c2048383111e0a2c0c3420b8c22089405c80c3050a40920edd2c316fd073e88288ef107e20cc986806f317906ce05588f710b623bc41f88331b022f7c880806f071e4ea45cf41adafce427cbad419f8d6e0ae411f82be82af055c0f94045808a142a0cbd1e723320b020c6c0b70319053e0a7933b012609720bcc5130b661234884414f851243b209fc6e11f2904661c485b70375040e178969c813f51cc121402fa60a0ea200bd7ff002e00bc0d9401795ee31bc0898017013e046200bcaf7013e2e7400b8c6f0226040c033852b2d6e5732081d7ff0d4e00bc5ee81db070e60a204fc02f00062f72017c3c3006e027c00b8cb102062bdc0cf8067005e5fda04fc09f002e32c4c5d819f029e019a081c103078600da081c09f3176005c6588c870e5a067cb5b908d122e216c1e382ed013e27e404497e6813f005c0cf83c319622e74381830f190e5adc3969385211a0bb44878917106620fcc5890fd06ca2bdc123827b052a235c5a64017827e5ffc0cb810315ee1e4c04f8bdd0e6e019c1068b9d18de311c3a889f52fee5e440fb830d06260c4420c840f002e52fc1db936b10f616e435d81ad27a2492c9788b4c8207040c3b781791739065ebff8793190e065c105931f0a4a15546374197affe1cdc0338793013e2bdc1068b9d029600da04fc0030f2a1dbc5ce81971946027c0e7806715ee083663787390839065e2f48196833f067c65842058276097209fc13f1511073e1e181b397ba01c45ee8b4d000602bc5ce4179996231bc2f4809f0e720d740bc8bdd034a43fc22181a521fe1a9c10880670f264bfc2dc85d50bae2034c248211071216d4406815903625c1c8c1820e82f332c4637879302fe0f0c0e78c87036615640bc8a8904164c7c101c5550a4906ce0d98cb0839f1e4c5ee85b502fe073cbeb81751942311a0e7cbdd0ea65dac5a641ada95a31ba08bc1690516137c44786a1022e1844b6a4179969a2c9c3a98c470eae216c5ee873907260e441c789f50f121aec84592f102f2141427f800a82f30bdc2e14119a9222e72017c3c30b0605fc0178b9d07061ae41458043023262ec97681792a6d067e0cf83c3006e62ec3a7910110b6583452d8c46833f0f0c5ce9457033e0f0ca2b9100833f1d4c428885b1fde583c14f8611033e123cbfb8756833f321c39687750d765b0c3ab41798e5a321a017c76f06ba00ba0bbc1130c79053ea538c86809b0134b324103820654b4033410396362d3408187932ffd040e3a8800317ba1b1464381a1188e1d441c297d120fe065c0dc81030b7254acbae4103a82a1c5c21e40cb8cd61592064c3832a1e2942042c6b90b66058a003c9091a66001c004c3572bb1001e00393930a6634ca003c909000e055407085770779001e4848d330e6e001c23c96a9206a562407285251a02053c00c801b001202140d681cf0196080c9f780c8819717d4c4d81028193) (q (ReplayFast.packedGroup 6 0x5d6c0ac838f05160e0c012808d24ae027424486a109da011c2d982610492162445689152f6a053a023c1ef0f3a0f543004043851600941c1804700864044c15404786320a2cbad83370d6e061c8c680470191032e04382c9098902ae2a08016812302ac089812c809309849fa40158532062400a820d06224c3a00ac24d0b6a005402480cb101a062404882850ea20d7c188932c81231d443ab885b0ed61d9c04883c702c60bcc296817c819700540c4824d025a07e40a68395012101262da824d0ea21d5c42d87cd0f621d7439c8049019607e404d8cdf2201032e2da824d0ea2062c02488fd20fe00543b3818923ea11f4bd1829101962f5c1449438819720340ac87510f9a1ec484781e30326032c1064193a922056c086836d267101262da824d0ea223f483f80150316073c8fa847d09361d9cbd181db032601220edc7670d3a182c5318016839f140c04d41938d761d4436382110521062e12687510eae20ec0c485b7028e4e5400b409191f64fec3a888fd1fde23ec37c8218802b08842da824d0b6e00540e785bb03b50056355875d0b721ce43c5838f0b6a09343a8876703121dac00a80910b762f5c29682d2812309343a8876703121dac112852d00ad00563a88757107623f487280910b762f5c0c5801503260a54806409180ae4aac04842218b6a092412642198ece401c3bc86bb2e9907f618c82f710b620bc0fe4217882e10ca035c61100d507f6aef8fe4838f13ccc054189804a05a60018036822f602cbb440738e321c6c52c82ca804b2c6c1c2818900e216d4012979b02da05a4bad803306e21adc08b81fd076601ccbf3911b29c64634ba1873b02ae071c16841fd8d6e009421090b483130624126816d070a0a2c9e2820906f601e416186d70f390626bcd814f02b2062400b8249041e4ff48818c510521062600b818903fa053c3a7952283fb05640a7926d08fa1adc0018116831305640a78189063216f40fe92b1115a245410c873b0c22061a0c4c28b0d6e02542db81a1266a1e740c4829a829f053c0a6855302b908463359606834b031405d80c1308902165268410805f00bc84c8277034a1e6c10b931f21320214017804f021a0d4c5f89321241e484c6dd4085805e426413b879b042e2fc4017909904ee02141088353042e00bc086932121b2483c7144211805e069484c879b04ee085c98f8085051a2b24055824f1add02161089099005e02140898ac90d5609dc1228a5d0442027a108c11320ea42640178277042e1e6c188827721fa2fc405541a5834a0b7c1a990990d1600120d2d09904ee00be086802e81bf093c0cf402f84220e243cd802f07ce59c483c81a5007a0aca017d67120f2037c3cd85b504225b2c017431184a6005a124c249029e16ec0ae430f88a210e2185c451086d0c1e22c8524860b1194292430188ba149217fc56f0a490bf6283852485f7118c29242f18ac61492177c55b0a490b9e2b3852485bf19f429242d18b0614f2033c5a700cd0b2e2d480668593123c03342c38926019a15ec59b00cd0ae624a8066856b176c03342b18b22019a156c59d00cd05ce0b9806682db05b4033429d8a76019a126c5b100cd042e18c829c80ef01dc12640899c5a042a039c073011103de00380f685531e4425642a78d6a18ea151c0071755046e08d8c708543005c4848ca4853f56044c5429dacba0d0a100c31d04010a6eb5f8b2885331aa400b4297981227fca6342438ce21492052c0a5015502c65bf8b811606507c466883b016103661698d11261d01fe06c83f880170e5c1cc838f0a5605fcb4a8159101a48cc7fa8771078a1bbc12180d510f6002c9e8807e801b0034bba4017801a005a024c00d00910a46006829e8433003410c428d801a51e2144c00d21a90a1e0068ad0850b0034c324283801a5fda13dc00d1d7909e600696ee84ef0034b7f4275801a5f5a134c00d2d9d098600694fe84930034a8c4245801a250211fc00d18ad08960068b8c841f0034640420d801a2d720fec00d185d076e0068c38839f003462141b3801a2a720cfc00d1669064e0068b46831b003458b417d801a2d4a0bcc00d17c5059e0068c4c82c700345d1415d801a323a0a7c00d195505360068c74828f00345bb4131801a2c22096c00d170503460068ab681570034553409f801a2bf2048c00d167901be0068ae6809f003456d404b8f5623f483a90e500dd0116088949080670dcca504031a73e019a007c319026d003601880331b024d440078091001a19eca8b88ef106620fc022804b009e019c04f9475117d027e019800d1b02027c5cd974b16b20be4141409f801e16c433d8091071600346c090fd025a091c5ed9859291a0a0c2dc82ed159d013e018800d0cf6545c4768fef11e200cc6c0814d20a23124622960f1761012e1c585b7012a533404f941d04ba013c025814f17d50116018800d0cf6545c4768fef11ea1ec44778833012200cc0078d8100e2011405581cf17360b4cac38b88815720fc4198091006200cc0078d8100de2e7a022c031006636041d38247008a43f45cf4045801e0244038867b006600346c081cf0089027e35b86191d020a2413a8646812300c40198d8126a202ac4778193117d00ce018800f070a003400195ed00661adc443828b02160224a87941d2fce5d0cb6a914f23e6107ca2798368067) (ReplayFast.packedGroup 6 0x18e00180490cfe3efca0e82731e95018604180030e6a0c7488e912906960804b10810505b6184409940519212000a008c0a5002a020c05280ab013e15fc77480511e4601845208ab900220be41ca8f9308023e82008c083140e0044522405181060294b2f8fa1015615fc1b080511f0101861c5824d23fd014604180ab0afe50d47c98071072a015c04180ab014a07e42a98a448093000c04180510e661d243ad875f1a020184b9980030106014439987490eb61d7c0308f4b2fde0c0c68880491f250186050825a80a3018402880af000202f40318f4a817b018422680bb22f102be00184c92009018e03180e304da3e4a031c0612e8e018a030cfaf06021a147df405180a202bc7d74051b02e000c02887330e921d743af946880a3000c04180511e46018439987490f2e4c8c12990d71e95018604180511e4602ac0308121017a399c173943a815f04e4b3e8fa480c3020c05595011f5e04840fa8e6680a3020c001821f04361e5c3a48733089a3ebc09c80611f4900560558051002902ae0558f230286051475289051ccd02ae001813d313e020c00195a3120e466410f94592db2599cc4e81d3206619fc60140a5b13e000a04fc0831d4249c204cc08304b606a40e883031a39024608382431a1d02360418003011a07e404c939306ae026c0f582f916c2024442897d51fde0bbc9d0811b2b0e31b204cc08d0132026c034808303f22d8442981c914d102660018007013229bc0958a6880970b7c355804a8133023417880030106043c0fc81e5000e0484af5989f013e0294af394530a2647c481192991cc60262052cc31025630b204fc083021e07e40f286ab0133020c0fc8fe305d6214c942811a8123020c68688e11a6d023662980910136020c00181f9000e31643a7879727262994129810f03ca20d49dc808d16f21abc595814b184d024604181f903d6020c0fc81c927190236a7e95948117041c29a40898e561cb40914083a132000a005c00321322f5400582d329220e541b78961307d002e5ea874f13ce0c64041983f168a1f343ab88fd210e0bdcbb587b110b63fbc83f86fb079e0e3c005816d2d29020e18c8bd50e9e020c3ab93b910b65202041cbd506de025404481ad048e536a028c0512c4e2a12028c5c100a101c617c8a4a80df152c09140698abe0f8a028c5bd14e1013e36f87b2809701b4a1c404985de2c3a021c2fd034d00de0a98196805f5f54578402590da456a00dc32103a9005e0068d78802b0d147de400d8186426a001c08d0006005404880170085000e001800c802f003401782eb002d0056006801500d21e5408c4015811a003400a8071004a0a1200ac189013202bc0be400d801a006c0c6801501a207e402481790e9e00da024c18d00ae00dc3a881270aa62f5a01bca3b002d006e00a800d04d20a64a48820d1636006a006c0370096005414c801b0d6e09ec006809f04ea0292006c2990096006c13d8049001a044c47f88970eae20ecbc896830e0e02ac0a3400d8532012c00d827b0eae20ec024811311fe225c3fd86b72f224fa40068707081a005c08394f90a26032a006c83b00360054006855300dd012e00a804b009e1d440938af2809f0054025806909321dbc02482990eae216c02781b305ee5dac845824f0eae20ec87e8082809f2c6c00a82990eae20ec18880be8097012414c811303ee1fd4a48840d0116044c03486b50ea2049c1648087099a01ec930948302b20b4c9e28036809301240258247009e01a41dd80de809f012c024801b01bd012e17c8049002a013c14c804b029a006c3a7819f0eae4ee480680511ff6216c417810f07320b8c1e7404b85322c6c0cf804b0eae4ee442d882f20ca0f3a025c7510e02049c192809b106607acaca4049802a013c09687530096053417c875305324034ba0838f01360b840248126809707e400a804f053208a200ac04b00d2026414c814d02ce00540be8189015f02bc0b1401584f2006c0b19491021a4c3c022817907160054650839304f61d5c42d8103079e078c0db81b100f6056492a822b003609ec149801502fe082413f879d002e207c2f4976d100614140f8409985321d3c04c404b802e0624025827b2fa9012e0c4817f0096083420d80c9071606e40c48284819304b43b782990262032417b8499117e5dac429908b049e020e0df87cd10564ee47fe82a5022a0b3c0668083073e21243da404b853200dc3a9804a82130b2426540c98ea2049c142406f841e0894037823f02ba5aac02b40bfa1fa0244195400d801a063a04cc7ab20ea070c00b406980d202363a9808bafaa005a034c06902d201a40a38131049e005c1439781082e04b2034cb1b028e0a0c034973b112a04b4295808b05a61e4c0c180910155022e0968069028e1adc00b8751082e085c46a97ad052101a635b8b1b002e049c141814705a60a1c0348151049a0244175406984a608349708068808f0ae40164043850a0a64a48403da3f6022c1a24029a40208d4a79401b80365f9c14583832a1e503a00dc03d004a006c18c927505160e0ca8786b7017e00a4084810102ae10bcba14029863249d414583832a1e52dc35b80bf231a137cba1815f02ad006e18c927505160e0ca8786b7017e0094021801b005205cc02380990176045a023c6b7017e010c014831924ea042400d81f302e6)))) (q (q (ReplayFast.packedGroup 6 0x20cb334135ad8a000a099c0832c6504c6041961a825b579c0014127abd6000a08cd5a90005045e041954c822b528c00141058106439a081ccc5000503c681e800281db1d1400140eb8e86000a073c7910005037e3cb800281a71ccc00140d181062ac2066c0831569032e04181f88193020c5d740c381062eca05fc083152102f6041821e816b020c52340af81062912055c0831495028e33f80028143020c181409f8e96000a032c7490005015e0418b1480ab020c5ec403981062bfa016c08316b500961ab80028013015cb728003007239dc0328e5f00ae002401680110e82009c015813b046a08dc7298e5500a611c423b91772dda39d47398e411cf2595c06981c109c2009201cc05700820974004802d08e239d426d805521ba019472f805707b6394c163803880ab019472f805707b6394c163801122ee39040698009005a11c473a805503fe06f40df8e21066a39ba01cc22700720a4c11b827f1ca90196001805700220d5c87440578106000c72680571cbe01940bd940e80cb397c129808300060024016867f2daa39f40328039195e1adc65b8e530c6a11c473a40658006020c004802d229e447401c82930cfe1dbcb6a8e7d0d6e32dc729847101c639d48ac863505b2395202bc00305da393401c8009005a19fc008826d1ca64b7c07582b68073020c1818e5f04b6393404182f9315100b60018d330106000c004802d2bd6015c01c8e7b013e028c72f8e41223a179473c85ed00c900b60418e7b00e2027c72f911d000600b402b98090bc901c66998002809f6024001402d80ae00e473d801100e2013c73e802d014239d43158673195d02860ca844e805b39e401685471c4101c6001802d0022528c038832d05520a02027c0571cf6407c027407180060cd4a514057810639ec8a7804f813e397a01cc003301200e40168e7b0022013c73c85bf01463904339800301060d5c0059322809f020c3b7802d0e5a39ec2dc800d26160c2472f86e5009d00b6001808300ae004401695572d8a1dbc73d809f1cbe02842be8e7880af000c0088357000639ec0508e790012015c00380710cca322202bc0830156015c04f8e5f015e39040f6867318f902be0418afa814339ec00480a10bd2028c9e340ab8ce629ca051c083013e397c0088155314902863398c7d0cd601c204fc27104e6394c1ed8e4c80e3085400140658ce63292004c003002201c473d800900c901d681380bb22290196001801100ea0d5c032407580ea397c0388e7b1ce604e473a84c91ca601041368e4c80eb020c73980711cf604e473a9175003e453c223407180ea027c0388e5f0106453c88a409f860239d2038c07100eb0bec739407187f61b7c73e40638106039a01cc063007202343548ad68073018c01c809b0d52000c2da87970d5a082459840638072026c02680830006004431095570b6a1e5c0fc82f90e8a56d4b6f404d809a012202ed40700050136041811f03f101260468ad68077023450540398022000c1ab874f00725f54534403980060d5c2f4874f0abe004ebea8012806b0c64b4a815925d605b2016c00306ae004200ac08300ad00460018049005a3d2c01a867f0022094c48480148023000c0418049006a19fc0168f4b121200440d480391f82094c6578bdf05f23e4c35b8cb7000218d40314039805a3d2c12980708023000c0418049121200d433f802d1e9600e40088fc12daa1adc7c9826d00ba000201cc083005a00ec7a540118006012401a802d1e96013435d825504960944484801100ea1adc740809f0002014c01c8f810d3e016c23b84711d0e46347d28faf103a03b41f781e8813f000c02480350cfe590c13580a5001a2f2a026c0710006020c7e08049006a19fc0168f4b0022056435e8bdb049e0be45a58f93009a453c5cd90b5248a3f5438d890a80e3000c0418049121200d433f802d1e965b547c9826d316a000435b805d8cb6090413340359f7e020c0168f4b04e609bc7c99111000100b600180492742000c4848003283a004401a81d714021cd40168fbd068a01041568204805b01240168fbf00ba1514031c4711f5d0176091805d1f26018604182f900ad017604194612daa4b748a78fc10002113c05a403580061cd4020820504ba08d4a0d402d800602ac32f90050ab900460018011200a020c0168f4b006a00ee18180a3315100d6001802d00924e8401a8f8125be000401cc0831e9609b4b918f92806b020c149802d1e9601240088ee9045600d4000805304da3e4c02e847708e2503c0308fa51f5e0b7401d83ef1f4207a440e827c806b000c0168049274200c43a4875b0ebe020c09a40318e6a000a016c08300060124979941d28c200c401682350002014c11b8f81044e096c2fc829300222424774805d08ee11c47d28faf07de018401a81e904462074435827d2cae3e847de966f2726003201acee90092004402e8061059a0a4c0558035007237d473382af0292241c7c98ea51e46034c2a591612bf608cc7d08fbd09c6411c7e0406181e603c475287e51ccd00c6024805b0021005604180ab151606045438f930d7a5b547e0401180220c64055809f24ea0046001808300a202ac0088735014a0c740308f9300e2018c00a80a1053a0034a2c819b1f7a00c479180f915ea0aec73340a18006020c18e80270e6a09ac1a696312c41) (q (ReplayFast.packedGroup 6 0x6c0b581370c8e00cc03382d107fe131464f8fd680370c64018809f02f20d3406080650ebe1c6434b861706fa592c080805b0035007618c80c7006201943af875d0eb60294028802304d60d2427d869d03860d140198072802f0294037400f818e00c4032875b014a0004050800f26260a9c23e8016801f01440db803100ca1d6c04f800102f213ccb1587ef0345000602a874f00a200a401880a50002019404f865f000a0324044803f018a13440c3800f0d7613b427b84f90022007400b806d07ea01843b98f95121e244416388c500a6150c03a810506920c344698631046204a41874075afd6033c30c96e480a7035c16383f50112014c00a8123061618c4435886d10ee07ec9e88483090a09b41cc8623093a340c63e40618a8a01d4091401d80620194002800f007e13cc276875b0eba027c23b84c4801f00fc00280810b720074286800e803b02042dc803f030e02940148001013a005c030847d1f32007427d409d807e001422080c9006201943ad802900a25e7c0d2828b036e1fba040c03f030e020427484f5002204fc7e24081807e02ec0288081036e035404e8fc481ab00140408051007e06dc05d80d50a1a0274c1640d5807e061c05d80a50052000400e8011013a04fa040c03100ca00fc0c3875b014a00a43f7869d00df11f42448016807f00fc08480050062027c23c800f801e004201fc005019201440a280e2801f0014018809f08e20324052802900020204217941b02d6003c01f938b1f6201bc753403f88ee11c42f5809b05a6035429f815b02720dbc01f9543024903567d181331f5502060028031013e11dc23880c90052000402980a502762414074809b027214fc08881131f463eac78e8fa709c20b5406a8080827339a47368e650267151431a81228213029401480512c45038e0188005019201943af875b005201448d192d72c56084a002c03100ca0294071800481d317c42f58f24805303a40148173030e455a014c0e9021200c4032875f0eb600a2084c031013e029496f864501460012074c031014a019404f875b0ebe03a496f80a3028e0012074c3db057d03960f680ca81c7061c07140e181be001202ac051014a015402880ef054232242a9811a80ab005402a85530195007628d80c902be01b431a801d0a8a048a00ec0050192014496a94ab1f2a1b547e286df08f23f0a00bc05101ca005c96a94ab231203847db401780a20014064806d01ca03a40088139003a0004163815302ce4c2c0998fbb002e13c408485e5045e077c75541679f8a3edc34786950d32191a0a9c051000a0324074801d001a3f147db868f0d32081c02880310692019418d875f2402327c0d9819b0a921eca00ec051003a00341748fc4803b032496f826b003a009c0188065013e1d6c0bc970a827300440288005019201b407286e101d104260288f251e42003427880ff916a059c2f240e99f223e54278930b25aa005c09988b50bca00447898f991f16077c16b822f1d3503960368005019201442a2812300c234dc7c88075002252ac27386d501d23e6478985ed0d7a320a03ac0150bd630cc64186ab0cd61af4b03406180da1514030406d800a3e3c03680750021038607290ca80eb01d4064c0a301e101d6a5580510daa3ed423c86df1f6501b67c7800500a2035c37486e11f663ed405181791fa604cc0008fb109ae17ac06482f500da3eb424d90271f4501b634c82071efa3e740e6822c800b038428d8011060a0c1c00280ff316601d40848f8f0be201b4064c2f9019103fe070851b00220c14002830703b23e8c7c6863f0dc2054a070cd0100a203840e480ff060e04e4a21801083934134b1c41399a020c1c09c830100223ea47d38f8d01ca433c2a285230366139c0f0920c81ff3e3c07f806081c340742c98011017603841839115021217c407f8d1321763d220c7c5450365038e07191951a02063a0e1c6a10d4a1d6c389806482cf077c0b3417980a24b7c32d82e900620904323875b00c9054e0ec8faa8267003494c4109860e3c7a07fc20305de026a07ec031013d03ee11c80508047009c011801d231a0a3c34f40d9b07e0362043c087021103e63ae875f091502e605c80090022054c48391e7055646641cd8385314e07842da80fe817302e4004801102a60e6c8cc91e7233e241c01882ab2db603e407d80fd2e5a0d44099800701fe0e2c16040ff8022479c0a9839b01fe01a40d9821d1e8903fe0bc80b31e8902e6004801102a6467c01f857701725b6ca4e91b901fe07cc13541c183da06f62b580ca810706f4059407781062942001c0770005001e003800282f705ec00141bf810655ea0dec083315505060a080028373096400140db81b6000a0dbc083215106ce0418b0e8067020c01941b1810651620d6c08330a503de04180f7000506a615480028303020c0c041a78b02000a0cfc083062d066e04181d0832f020c19e40f5810603d20cac2650005064e12f8002831f020cae0418d97c2000a0c5c0832aad062604198b4830f020c8a74183aa76000a0bec0831b7105e60418ea082e7020c88e416d810662720b4c0832b39059e601800282c7020ca66415f810661aa0aec0832549055e041932282ab0a8c00141518106585a0a7c08323e10536041940e8293020cc544147810644420a2c0832da9050eb7180028277) (ReplayFast.packedGroup 6 0x183c0b78db28033001c01d8019022600bc0908003002a0bac50f8a8b016a0604493874f001202f40ab8e431c6e535416f855d02e61b8c1058515017100be00396bd0076000c01880150032044ca48857f05d604d454580b51502287c3a782968033001c001801880030e140004007809e00dc003802f0e9e1564bea8c7c807b008c09a4037800e013c04d4007805e17a43a7813d000d00ce688983f277100be001802f18b200c409a8068805f000c027802b8ab215ac6414027a3325c34aec84711b8e3d147a092671e8500961c1829e8003036c000402383160002010c0250001007e0758000803b023454a400d80020034051864e803328440958a168027000c3a7809880230934104400d8002034c07680df004a003405e400780d2004a001c027000600bca4740038002001c0128011006615fc3a9800301ce00c400c8183003e43f41298467030202d42e18a80803300040198025002215fc9b984c280230004008802501ed004600180110042007400c8007005601c432f8023022238dc2b582f5037d008e065817d1a1206e2010c001005601c401295d923325c3400c92cb193d00460008003005601c401295d923325c349658011193e00660008025004600748cc838b07f24f8a008c033000e00440e082d28023524402280e50159000e000802f00060cd40128007017a00ac008801d00e25c348cc95d90066008400c402f8002009429980708043043c05c80211b161b9c01781e71c7a499c71f402fa9220b4a00cc00100060cd40128007017a004400e80712e1a4664aec832d0352362c17c81bd01a1004600080250076000403880252e1a4664aec8003065a06a4019857f066a0e3c00380bd0056005400c81771b86044c0ac80211c3236949118dbe800700040128033004e00c408c8103022a004417286970d3200fc34896f122764f3c0c2802f056a0b2c001876b003a01fa017c001022a040c0088697007e009489d80332de2001c05e802b004e01c40738031007a02dc0b980412bb24664299970d22be362c0178d9904da36d2017c001000e040c0088025005601043a8802f00e21a6425d970d2332576401b856b1ce22b1a020c001000e00cc0738025006200ec2bf841d003328342a98a0e8023045403886850206011c00c8011056a0164c31401f800200cc012857f0ea65af411d40118002011c00f8019004e004401f818d061a0454012913b279e16e400380e7006200f40b9804123d611f4028809302e20ada028c001004a0054a828a1b28c6161a020c001022a001c01880e7007a05cc3a88047003e009c008803f031a0c340128103038e484c3518041056e1a9c00a8a1b210d011e0008027002200fc0c6831b022a009489d93cf00665bc400380e70062011c01e80b700bd011e0288079008d01463518767059500fe000802700620c740d78350802300040818025000e02f4019802b004e00c438c871b06a2483c008818d283a0054367868d0d2a0b2c3b580770142286c07a8e371c6609b471840378002009450980a726a500ce0008027004a00c418c83b7032a040c1a886970fd900ae000802502420554000803301f6039c0d380250242001c08680710cbe0364015803f193e524401b857e807f09340dd81ab007d00ae019810d0ea200aca4893b9049e537a015c0010066001c06c876f004a1aa40159372807f1ad41648473010d00de2b580b080670004012812107361adc1c58036805715ac08d4027800201c401283330206196c8dc8001006201c419981030cb6058408a803302aa4004120823d0056009c003802505a20af415a82b10d461da408b403380020ccc19c803100e2040c32d8161022a33fc0128007017a071408e8241047a089c015802705a2005415e86a30d6e028407a8a1b1c4638d471b8e1b1c7603cc1b082c50fd5004600080e700620cd40ee80108053000401280828047000401291990ece1da4c53401d82f60532008c00701ce004200bc74f009500260468121002e0284031800903ca3344a6a81e5079e214c3f9819100f620cc06f8de506560bfc123931f216a5d2a004c00102e6061c050818b003a5af40fb94910afe0bac1c181970216297c00480dd011d005e0008007011a04840c58cdb002e008c01481e3003a5af445f8d7d03ee236c12980851516049c4dc8a86803b001c06f85b3033a04b42bf862f003a20cc8298a8a8053037ca3383cf0afe214c0a596bd117d008e00b8121011a079471b814f00460794a6d83ce8047079466d8247079e216c42987570fe653640f08e37000e037c353816502a239642ac86a9033d005e090808d04b6391c0598559043900561498017002a0bcc09080a119b6100a00ac0170196006c00a80af000e02ac3a78402803b017404540158aa6005200dc0cb0ab2005200bc15d0526028412d824f05e6347412b4011807a0452007c08d15b900368cc80f902d90016083978080030014000847901f90006000800d01a603c4051806501420382006c0050062027c2388001014a0284008800f002e00347ca80010062027c00d82f5065100360528051001a03fa00dc00104b600c4032875f00a2029406c8d1106322d247a640178002096c05085eb1a223d240c78f3e801f031c0008031013e01943ae875b00a2028402a8089001e0c6400b801d0d7605e427c8349071e))) (q (ReplayFast.packedGroup 5 0x16d400b86ad001e2cc200bc0070b6a002c17c865f0325004e054811a8023007c008400f803e0822004c01f02e90016007800300420014024800b05fe297c00b8a8a800b0024002804905fe008450840098016001417c804905fe0b9c01080490226002c0048a80800b006400f80050016003479e84fd00261aa4026401384a6001c32f81071ab10016003865f0016094c002809b05fa04ba007c003012204ac007400b803e001c00586a90026032c000801b020e028c00e81a102b600b200ec0070016032c00d81070146000404b80cc8037007c0058253000e197c3548013019600044cf8627119a20ec00d80a3005a0684a3f80cc8037002c00986a9000e197c1298627119a20ec00c800d0036094c195810d139600840ae401b803e0064006800b0d52001c32f82530c4e233441d882f133e004c24c80cb0142096c19581130222006c01c81a1017d006e06582f5054a3c1c17391c88027002c003865f0196004c0838d0e8027001c32f80cb0002028c03e80c28003029c000800b8042006c05a40018042000405380230006007401280130016046c2b58ca48017007c3a7872b0d7a002c04d81ed1f122dfc0cc8c2d003e03b432f86ab2c0d002e088856b0015004e0128013014e2bc4024855315c5009601180130002029c0a1800315f218a49c3838f072a0094552401d814e004c50886290002000c54586bd0e9e007c2ae960702ea5af2009c2f90042000c0bf8121011a044c0538629001202f40ab8e37028a391435e802b1515000600080130042000400e80a71536044c02b81890142048450f8009017a3ad2000c0030002029c5a780030002066c05080070042029c314824f04b62a2c0138018800300a400086bd0e9e029c314802100620e5400c8189006a04440194035800e197c053958f143d00ce003865f0142008412d874f004e093ca6f856b00660504353960680631af439581cb0eea0bcc4878911143e20cc4688111064e0cac382827328f500a600086bd014e015c0a48021016a0444003865f06c5000606586bd014e18a40148b3116fe0bcc6458000805f007c0d04029a0ee032a00fc01f000d00663428006802b028c003401380420052003c0210006001c00980ab025602d2009c01300620064027802f0736058a009c04f0032000c0039373098615fc1c2803500522a2c00997d480530bdc3a7875729aa00a40fe4035943e04ac5114031800e5af40018031015602d43a797ca8063001c01196bd0032000c01e80311516165c08f40318e9e0be480688fd04c65f541c7907f0afe29a401a8135150100be35c8095071616dc4e58169036a06b40d88131283a) (q (ReplayFast.packedGroup 2 0x24bea8019001e0034002800b0096005c08880130042001c32f9373143e02cc0354017821a272c009c0211a450026bea8003001e001400582f90096100c009800902860b9c6204013969e2c940178b0726324492007c0050016001c32f80130e9e04ac007809b0096010c61680091661003e095874f000a) (ReplayFast.packedGroup 1 0x30016000400a800501de31b42ac8122800b03bc0108a868007001400180070e9e1d440088098800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36856 : (runProg 6 (evenMask 217) (s36856,get4 s36856 0) p36856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h68 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z790,Z4707,Z790,Z790⟩,⟨(R u65 Z1695 65),(R Z5672 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2502 u108 108),Z7016,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z268,Z3674,Z268,Z268⟩,⟨(R Z1049 u53 53),(R Z4883 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,(R Z5800 u107 107),Z1893,Z1893⟩,⟨(R (R Z2713 u114 114) u120 120),Z7173,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z5224,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2042 56),Z6271,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2944 57),Z7390,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z653,Z4443,Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z5546 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2268 44),Z6896,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3254,(R Z7647 u28 28),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z4782,Z808,Z808⟩,⟨Z1737,(R Z5697 u114 114),Z1737,Z1737⟩,⟨(R Z2582 u58 58),Z7048,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u7 Z303 7),Z3729,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1100 u30 30),Z4967,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R (R u117 Z2769 117) u125 125),Z7243,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3999,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u121 Z1280 121),(R Z5252 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),Z6370,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7447 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z687,Z4535,Z687,Z687⟩,⟨(R u91 Z1580 91),Z5579,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2339,(R Z6922 u28 28),Z2339,Z2339⟩,⟨Z3318,(R Z7736 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z853 65),(R Z4829 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,(R Z5732 u114 114),Z1792,Z1792⟩,⟨Z2646,Z7077,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z326 71),Z3764,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,Z4994,Z1128,Z1128⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u56 Z2833 56),Z7300,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u44 Z550 44),Z4116,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u91 Z1384 91),(R Z5286 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6526,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3106,Z7514,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z714 7),(R Z4591 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1603,(R Z5616 u106 106),Z1603,Z1603⟩,⟨Z2413,Z6940,Z2413,Z2413⟩,⟨Z3382,(R Z7762 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3633,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z917,Z4857,Z917,Z917⟩,⟨Z1830,(R Z5766 u106 106),Z1830,Z1830⟩,⟨(R u56 Z2667 56),Z7126,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3830,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1167 71),(R Z5022 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z6142,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2888 56),Z7347,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z625,Z4376,Z625,Z625⟩,⟨Z1461,(R Z5522 u106 106),Z1461,Z1461⟩,⟨(R u44 Z2250 44),Z6678,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3204 126),(R Z7578 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4643,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,Z5645,Z1653,Z1653⟩,⟨(R Z2450 u107 107),Z6977,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3428,Z7846,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,Z4739,Z796,Z796⟩,⟨(R u65 Z1703 65),(R Z5678 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u108 108),Z7022,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨(R u117 Z1056 117),(R Z4892 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R (R Z5806 u107 107) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7183,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5233,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),Z6307,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7408,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z673 u30 30),Z4467,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1542 126),(R (R Z5553 u107 107) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2318 u46 46),Z6905,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3259 u125 125),Z7673,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4815,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5709 u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2613,(R Z7058 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z307 7),Z3737,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1105,Z4980,Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z5846,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7255 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z493,Z4047,Z493,Z493⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5267,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2086 57),Z6395,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7455,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z693,(R (R Z4555 u106 106) u107 107),Z693,Z693⟩,⟨(R u91 Z1584 91),Z5590,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2346 u125 125),Z6926,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,(R Z7746 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 (R u20 Z866 20) 26),Z4836,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1814 u67 67),(R Z5742 u114 114),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2655,(R Z7085 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3780,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1137 7),(R Z5003 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,Z6099,Z1973,Z1973⟩,⟨(R u117 Z2863 117),Z7320,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4211,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1389 91),Z5297,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2197 44),(R Z6550 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3120 u108 108),(R Z7524 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4600 u107 107) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5620 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6951,Z2423,Z2423⟩,⟨Z3388,Z7774,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z194,Z3642,Z194,Z194⟩,⟨(R u91 Z958 91),(R (R Z4862 u106 106) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1847,(R Z5772 u106 106),Z1847,Z1847⟩,⟨(R u56 Z2672 56),(R Z7134 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z369 71),Z3837,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z5029,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),Z6162,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2897 56),(R Z7357 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z631,(R Z4387 u107 107),Z631,Z631⟩,⟨(R Z1471 u30 30),(R Z5526 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2254 44),Z6884,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3208 126),(R Z7591 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z773,(R Z4651 u114 114),Z773,Z773⟩,⟨Z1657,Z5655,Z1657,Z1657⟩,⟨Z2454,(R Z6982 u28 28),Z2454,Z2454⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,(R Z4745 u114 114),Z800,Z800⟩,⟨Z1723,Z5682,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7028,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z291,Z3696,Z291,Z291⟩,⟨Z1070,Z4924,Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R Z5817 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z7204,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u26 Z456 26),Z3883,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5239,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2061,Z6322,Z2061,Z2061⟩,⟨(R u121 Z2953 121),Z7431,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4483,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1555,Z5564,Z1555,Z1555⟩,⟨Z2322,Z6912,Z2322,Z2322⟩,⟨(R u126 Z3291 126),(R Z7691 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),Z4819,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5716 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2629,Z7068,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3750,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,Z4984,Z1115,Z1115⟩,⟨Z1952,(R Z5862 u114 114),Z1952,Z1952⟩,⟨(R u62 Z2790 62),Z7278,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z518 u27 27),Z4079,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1370 91),(R (R Z5271 u106 106) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2097 57),Z6450,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),Z7486,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z701,(R Z4563 u106 106),Z701,Z701⟩,⟨Z1589,(R Z5602 u114 114),Z1589,Z1589⟩,⟨(R u126 Z2384 126),Z6931,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,(R Z7751 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z877 20),(R Z4840 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1818,(R (R Z5754 u106 106) u107 107),Z1818,Z1818⟩,⟨Z2659,(R Z7097 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),Z3787,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5012 u106 106) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z6111,Z1977,Z1977⟩,⟨Z2868,(R Z7333 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u68 Z583 68),Z4227,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1393 91),Z5305,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2215,Z6594,Z2215,Z2215⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7539,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4616 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,Z5627,Z1634,Z1634⟩,⟨Z2430,Z6959,Z2430,Z2430⟩,⟨Z3413,Z7806,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z977 20),(R Z4869 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u68 Z1854 68),(R (R Z5778 u106 106) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2678 56),Z7146,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1191 56),(R Z5036 u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2018 71),Z6178,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7364,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z641,Z4415,Z641,Z641⟩,⟨Z1485,(R Z5532 u106 106),Z1485,Z1485⟩,⟨(R u44 Z2258 44),Z6888,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3231,(R Z7596 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z780,Z4671,Z780,Z780⟩,⟨(R u1 Z1666 1),Z5661,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u44 Z2472 44),Z6990,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,Z4771,Z804,Z804⟩,⟨Z1730,Z5691,Z1730,Z1730⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7037,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z295,Z3718,Z295,Z295⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨Z1924,(R Z5826 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2761 117),(R Z7217 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z467,Z3898,Z467,Z467⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5246,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2074,Z6354,Z2074,Z2074⟩,⟨(R u121 Z2961 121),Z7439,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z682,Z4523,Z682,Z682⟩,⟨Z1563,Z5570,Z1563,Z1563⟩,⟨Z2330,Z6918,Z2330,Z2330⟩,⟨(R u126 Z3303 126),(R Z7696 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4825,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5723 u107 107),Z1788,Z1788⟩,⟨Z2640,(R Z7072 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z321 71),Z3757,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,Z4990,Z1124,Z1124⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z7295,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u91 Z531 91),Z4095,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1375 91),(R (R Z5279 u107 107) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7504,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z705,(R Z4571 u106 106),Z705,Z705⟩,⟨Z1594,(R Z5610 u106 106),Z1594,Z1594⟩,⟨Z2401,Z6935,Z2401,Z2401⟩,⟨Z3375,(R Z7757 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3618,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R (R Z911 u84 84) u90 90),Z4847,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1823 44),(R (R Z5760 u106 106) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2663,Z7119,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3826,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1158 71),(R Z5016 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z6126,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2881 56),Z7338,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z599,Z4247,Z599,Z599⟩,⟨Z1439,(R Z5515 u114 114),Z1439,Z1439⟩,⟨(R u44 Z2246 44),Z6634,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u126 Z3200 126),Z7559,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4624,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,Z5637,Z1641,Z1641⟩,⟨Z2441,(R Z6972 u28 28),Z2441,Z2441⟩,⟨Z3422,Z7818,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3665,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4875 u107 107),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u68 Z1863 68),(R Z5791 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2683 56),Z7164,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5046 u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2023 71),Z6214,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z7378,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z649,(R Z4431 u106 106),Z649,Z649⟩,⟨(R Z1496 u125 125),(R (R Z5542 u106 106) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2262 44),Z6892,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3235 u64 64),Z7637,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z784,(R Z4688 u114 114),Z784,Z784⟩,⟨(R u1 Z1675 1),(R (R Z5666 u106 106) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2488,Z7002,Z2488,Z2488⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z4731,Z791,Z791⟩,⟨(R u65 Z1698 65),(R Z5673 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2503 u108 108),Z7017,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z269,Z3675,Z269,Z269⟩,⟨Z1051,Z4887,Z1051,Z1051⟩,⟨(R Z1894 u53 53),(R Z5801 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7176,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5225 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),Z6286,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2945 57),Z7391,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z654,(R Z4447 u114 114),Z654,Z654⟩,⟨(R u126 Z1535 126),(R Z5549 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨Z3255,(R Z7649 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,Z4783,Z809,Z809⟩,⟨Z1738,Z5700,Z1738,Z1738⟩,⟨(R Z2584 u58 58),Z7053,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3732,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),Z4971,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R Z5841 u114 114),Z1937,Z1937⟩,⟨(R (R u117 Z2770 117) u125 125),Z7246,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4011 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u26 Z1296 26),Z5253,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2081 u120 120),Z6374,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3018,(R Z7448 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z689,Z4547,Z689,Z689⟩,⟨Z1581,Z5586,Z1581,Z1581⟩,⟨(R Z2342 u125 125),Z6923,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3319,(R Z7741 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z854 65),Z4830,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5736,Z1794,Z1794⟩,⟨Z2649,Z7080,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z3775,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z4996 u114 114),Z1129,Z1129⟩,⟨Z1968,(R Z6062 u28 28),Z1968,Z1968⟩,⟨(R u56 Z2834 56),Z7301,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u44 Z553 44),Z4119,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u91 Z1385 91),Z5290,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2191 44),Z6527,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3115,Z7515,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5617 u107 107),Z1606,Z1606⟩,⟨Z2415,Z6941,Z2415,Z2415⟩,⟨Z3384,(R Z7766 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3635,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u20 Z921 20),Z4858,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u44 Z1832 44),(R Z5767 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2668,Z7127,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3831,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5023 u107 107) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z6146,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2890 56),Z7348,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z626,Z4379,Z626,Z626⟩,⟨Z1464,(R Z5523 u107 107),Z1464,Z1464⟩,⟨(R u44 Z2251 44),Z6682,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 Z3205 126),(R Z7588 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨Z1654,Z5652,Z1654,Z1654⟩,⟨Z2451,Z6979,Z2451,Z2451⟩,⟨Z3430,Z7852,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z797,(R Z4741 u106 106),Z797,Z797⟩,⟨(R u65 Z1704 65),(R Z5679 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7024,Z2507,Z2507⟩⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,⟨(R u117 Z1058 117),(R Z4893 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1902,(R Z5809 u107 107),Z1902,Z1902⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7193,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),Z5234,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2052,(R Z6310 u28 28),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z7409,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4469,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5554 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2319 u46 46),Z6906,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3260 u125 125),(R Z7688 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4816 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),(R Z5710 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2619,Z7060,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z308 7),Z3738,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z4981 u106 106),Z1108,Z1108⟩,⟨(R Z1949 u46 46),Z5852,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7256 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z514 u27 27),Z4055,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5268 u106 106) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7460,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z695,(R (R Z4556 u106 106) u107 107),Z695,Z695⟩,⟨(R u91 Z1585 91),Z5591,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2347 u125 125),Z6927,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3327,(R Z7747 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z868 20),Z4837,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5745,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2656,Z7087,Z2656,Z2656⟩⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,⟨(R u7 Z1139 7),Z5004,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1974,Z6102,Z1974,Z1974⟩,⟨(R u117 Z2864 117),(R Z7322 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4215 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1390 91),(R Z5298 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2198 44),(R Z6558 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3121 u108 108),(R Z7526 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4603 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5623 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2426,Z6953,Z2426,Z2426⟩,⟨Z3390,Z7794,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4863 u106 106),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1848 68),(R Z5773 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7135 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z370 71),Z3854,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5030 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),Z6163,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7359 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z632,Z4391,Z632,Z632⟩,⟨(R Z1472 u30 30),Z5527,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2255 44),Z6885,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3209 126),(R Z7592 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z774,Z4655,Z774,Z774⟩,⟨Z1658,Z5656,Z1658,Z1658⟩,⟨(R u44 Z2459 44),Z6986,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z801,Z4746,Z801,Z801⟩,⟨Z1724,Z5685,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z7030,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z5818,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2755 117),Z7207,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u26 Z459 26),Z3884,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5240,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2067,Z6330,Z2067,Z2067⟩,⟨(R u121 Z2955 121),(R Z7434 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,Z4484,Z679,Z679⟩,⟨Z1556,Z5565,Z1556,Z1556⟩,⟨Z2323,Z6914,Z2323,Z2323⟩,⟨(R u126 Z3293 126),(R Z7692 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z828 1),(R Z4820 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5718 u107 107),Z1765,Z1765⟩,⟨Z2630,Z7069,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z317 7),Z3752,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R Z4985 u114 114),Z1118,Z1118⟩,⟨Z1953,Z5868,Z1953,Z1953⟩,⟨(R u62 Z2792 62),Z7284,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4083 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5272 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2099 57),Z6471,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z702,(R Z4564 u106 106),Z702,Z702⟩,⟨(R u91 Z1590 91),Z5603,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2388 126),Z6932,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,(R Z7752 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4841,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1819,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1819,Z1819⟩,⟨Z2660,Z7102,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z342 7),Z3789,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5013 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z6114,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z7334,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z586 68),(R Z4229 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1426 91),Z5312,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2243 44),Z6602,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7541,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4619 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5630,Z1637,Z1637⟩,⟨Z2431,(R Z6961 u28 28),Z2431,Z2431⟩,⟨Z3415,Z7810,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z4870 u107 107) u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1856,(R Z5781 u106 106),Z1856,Z1856⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7147,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),Z5040,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7365,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z644,Z4419,Z644,Z644⟩,⟨Z1487,Z5535,Z1487,Z1487⟩,⟨(R u44 Z2259 44),Z6889,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3232 u64 64),Z7615,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z781,(R Z4675 u114 114),Z781,Z781⟩,⟨(R u1 Z1668 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6995 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z805,(R Z4774 u106 106),Z805,Z805⟩,⟨Z1734,Z5692,Z1734,Z1734⟩,⟨Z2576,Z7038,Z2576,Z2576⟩⟩,⟨⟨Z296,Z3725,Z296,Z296⟩,⟨Z1088,(R Z4931 u114 114),Z1088,Z1088⟩,⟨Z1925,(R Z5827 u114 114),Z1925,Z1925⟩,⟨(R u117 Z2764 117),(R Z7238 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z477,Z3975,Z477,Z477⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5247,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2077 u120 120),Z6358,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2962 121),Z7442,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z683,Z4527,Z683,Z683⟩,⟨Z1569,(R Z5572 u114 114),Z1569,Z1569⟩,⟨Z2332,Z6919,Z2332,Z2332⟩,⟨(R u126 Z3306 126),Z7730,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4826,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R Z5724 u107 107),Z1789,Z1789⟩,⟨Z2643,Z7073,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z322 71),Z3759,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,Z4991,Z1125,Z1125⟩,⟨Z1959,Z6031,Z1959,Z1959⟩,⟨Z2825,(R Z7297 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4097 u114 114),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R u91 Z1376 91),(R Z5280 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2128 121),Z6503,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7507,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4583 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1595,(R (R Z5611 u106 106) u114 114),Z1595,Z1595⟩,⟨Z2402,(R Z6936 u28 28),Z2402,Z2402⟩,⟨Z3376,(R Z7758 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3619,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4848,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1824,(R Z5761 u106 106),Z1824,Z1824⟩,⟨Z2664,Z7120,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),Z3827,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5019 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z6127,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2882 56),Z7340,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z609,Z4251,Z609,Z609⟩,⟨(R (R Z1446 u84 84) u90 90),Z5516,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2247 44),Z6642,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3201 126),Z7564,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4627 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R Z5638 u114 114),Z1643,Z1643⟩,⟨Z2443,Z6973,Z2443,Z2443⟩,⟨Z3424,Z7825,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z1023,(R Z4877 u114 114),Z1023,Z1023⟩,⟨(R Z1865 u108 108),(R Z5794 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7165,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5049,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2024,Z6222,Z2024,Z2024⟩,⟨(R u57 Z2941 57),Z7380,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z650,(R Z4435 u107 107),Z650,Z650⟩,⟨(R Z1497 u125 125),(R Z5543 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2264 44),Z6893,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3245,Z7641,Z3245,Z3245⟩⟩,⟨⟨Z785,(R Z4691 u114 114),Z785,Z785⟩,⟨(R u65 Z1689 65),(R Z5667 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z7003,Z2489,Z2489⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,Z4734,Z794,Z794⟩,⟨(R u65 Z1700 65),(R (R Z5674 u107 107) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2504,Z7019,Z2504,Z2504⟩⟩,⟨⟨Z270,Z3677,Z270,Z270⟩,⟨(R u117 Z1053 117),Z4888,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1897 u53 53),(R (R Z5802 u107 107) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7178 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5227,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2046 56),Z6294,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2946 57),Z7396,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨(R u126 Z1536 126),(R Z5550 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z6899,Z2310,Z2310⟩,⟨Z3257,(R Z7650 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z4813,Z810,Z810⟩,⟨Z1739,Z5707,Z1739,Z1739⟩,⟨(R Z2585 u58 58),Z7054,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3733,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1102 u30 30),(R Z4973 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1943,(R Z5842 u114 114),Z1943,Z1943⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7252 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4023,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5262 u114 114),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z6382,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3019 57),(R Z7450 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z690,Z4551,Z690,Z690⟩,⟨Z1582,(R Z5588 u106 106),Z1582,Z1582⟩,⟨(R Z2344 u125 125),Z6924,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4831,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R Z5738 u114 114),Z1797,Z1797⟩,⟨Z2651,Z7081,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z3776,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z4997,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,Z6079,Z1971,Z1971⟩,⟨(R Z2851 u53 53),Z7302,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u44 Z559 44),Z4199,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u91 Z1386 91),(R Z5292 u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2194 44),(R Z6538 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3118 u108 108),Z7517,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4596 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z5618 u107 107),Z1614,Z1614⟩,⟨Z2418,Z6947,Z2418,Z2418⟩,⟨Z3385,(R Z7767 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),Z3637,(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R Z943 u27 27),(R (R Z4859 u106 106) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u44 Z1835 44),(R (R Z5768 u106 106) u114 114),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u20 Z2670 20),(R Z7130 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3832,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1171 71),(R Z5024 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z6150,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2891 56),Z7350,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z628,(R Z4383 u106 106),Z628,Z628⟩,⟨(R Z1469 u30 30),Z5524,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2252 44),Z6702,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 Z3206 126),(R Z7589 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z770,Z4647,Z770,Z770⟩,⟨Z1655,(R Z5653 u106 106),Z1655,Z1655⟩,⟨(R Z2452 u107 107),Z6980,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R Z4742 u107 107),Z798,Z798⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7025,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z3691,Z289,Z289⟩,⟨(R u117 Z1064 117),Z4896,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5810 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2746 117),Z7197,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨Z1235,(R Z5237 u106 106),Z1235,Z1235⟩,⟨Z2057,(R Z6311 u28 28),Z2057,Z2057⟩,⟨(R u121 Z2951 121),(R Z7413 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4473 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),(R Z5557 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2320 u46 46),Z6908,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3261 u125 125),(R Z7689 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3533,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z823 1),(R Z4817 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5711 u106 106) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2620,Z7061,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z309 7),Z3739,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,(R Z4982 u107 107),Z1112,Z1112⟩,⟨(R Z1950 u46 46),(R Z5855 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7273,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z515,Z4067,Z515,Z515⟩,⟨(R u91 Z1368 91),(R Z5269 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2091 57),(R Z6411 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),Z7481,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z699,(R Z4557 u106 106),Z699,Z699⟩,⟨(R u91 Z1586 91),(R Z5592 u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2377 126),Z6929,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,(R Z7748 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z873 26),Z4838,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5752,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2657,Z7090,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z3783,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5006 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,Z6106,Z1975,Z1975⟩,⟨(R u117 Z2865 117),Z7326,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z578,(R Z4219 u107 107),Z578,Z578⟩,⟨(R u91 Z1391 91),(R Z5301 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,(R Z6562 u28 28),Z2207,Z2207⟩,⟨(R Z3123 u108 108),(R Z7528 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4604 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5625,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2427,Z6954,Z2427,Z2427⟩,⟨Z3405,Z7798,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),(R Z4866 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1850,(R (R Z5774 u106 106) u114 114),Z1850,Z1850⟩,⟨(R u20 Z2675 20),(R Z7136 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨Z1182,Z5031,Z1182,Z1182⟩,⟨(R u71 Z2013 71),Z6166,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7360 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z635,(R Z4399 u114 114),Z635,Z635⟩,⟨Z1475,Z5530,Z1475,Z1475⟩,⟨(R u44 Z2256 44),Z6886,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7594 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z777,Z4665,Z777,Z777⟩,⟨Z1659,(R Z5657 u114 114),Z1659,Z1659⟩,⟨(R u44 Z2461 44),Z6987,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z802,Z4749,Z802,Z802⟩,⟨Z1726,(R Z5687 u114 114),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z7034,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z1077,(R Z4927 u106 106),Z1077,Z1077⟩,⟨(R u117 Z1914 117),Z5821,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2757 117),Z7210,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u26 Z460 26),Z3885,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 Z1253 57),(R Z5241 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2069,Z6338,Z2069,Z2069⟩,⟨(R u121 Z2956 121),Z7436,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,(R Z4515 u106 106),Z680,Z680⟩,⟨Z1557,(R Z5566 u114 114),Z1557,Z1557⟩,⟨Z2325,Z6916,Z2325,Z2325⟩,⟨(R u126 Z3294 126),(R Z7694 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4821,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5719 u107 107) u114 114),Z1773,Z1773⟩,⟨Z2632,Z7070,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z3754,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨Z1954,Z5907,Z1954,Z1954⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7293,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4087 u107 107),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1373 91),(R Z5275 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2100 57),(R Z6494 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7493,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z703,(R (R Z4567 u106 106) u114 114),Z703,Z703⟩,⟨(R u91 Z1591 91),(R (R Z5608 u106 106) u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2390 126),Z6933,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,(R Z7753 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z880 20),Z4842,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u44 Z1820 44),(R (R Z5756 u106 106) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2661,Z7113,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),Z3823,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5014 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z6118,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u120 120),Z7336,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4231 u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1427 91),(R Z5511 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2244 44),Z6610,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 Z3181 62),Z7547,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4621,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R Z5632 u114 114),Z1638,Z1638⟩,⟨Z2435,Z6965,Z2435,Z2435⟩,⟨Z3417,Z7815,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3661,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z4871 u107 107),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u68 Z1857 68),(R Z5788 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u20 Z2681 20),Z7153,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u1 Z401 1),Z3862,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5041,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2021 71),Z6202,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),Z7372,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z646,Z4427,Z646,Z646⟩,⟨Z1490,(R Z5536 u114 114),Z1490,Z1490⟩,⟨(R u44 Z2260 44),Z6890,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3233 u64 64),Z7630,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z782,(R Z4685 u114 114),Z782,Z782⟩,⟨(R u1 Z1672 1),(R Z5664 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,(R Z6996 u28 28),Z2482,Z2482⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z806,Z4777,Z806,Z806⟩,⟨Z1735,(R Z5693 u114 114),Z1735,Z1735⟩,⟨Z2579,Z7042,Z2579,Z2579⟩⟩,⟨⟨Z297,Z3726,Z297,Z297⟩,⟨(R Z1097 u30 30),Z4935,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1927,Z5830,Z1927,Z1927⟩,⟨(R (R u117 Z2766 117) u125 125),Z7240,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z487 u90 90),Z3983,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5248 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,Z6359,Z2078,Z2078⟩,⟨(R u121 Z2963 121),(R Z7445 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z684,(R Z4531 u114 114),Z684,Z684⟩,⟨(R Z1574 u27 27),(R Z5575 u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2334,Z6920,Z2334,Z2334⟩,⟨(R Z3315 u120 120),(R Z7734 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z849 65),Z4827,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5726 u114 114),Z1790,Z1790⟩,⟨Z2644,Z7074,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z324 71),Z3762,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1126,(R Z4992 u106 106),Z1126,Z1126⟩,⟨Z1960,Z6046,Z1960,Z1960⟩,⟨(R u56 Z2830 56),Z7298,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z546,Z4103,Z546,Z546⟩,⟨(R u91 Z1377 91),(R Z5283 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6507,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3071,Z7510,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R Z4584 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1597 91),(R Z5612 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z6938,Z2404,Z2404⟩,⟨Z3378,(R Z7760 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3620,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4849 u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1826 44),(R (R Z5762 u106 106) u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z3828,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5020 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R Z6130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2884 56),Z7342,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z620,Z4371,Z620,Z620⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨(R u44 Z2248 44),Z6646,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3202 126),Z7566,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4628 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5641 u114 114),Z1649,Z1649⟩,⟨(R Z2448 u107 107),Z6975,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3425,Z7830,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z265,Z3671,Z265,Z265⟩,⟨Z1044,Z4878,Z1044,Z1044⟩,⟨Z1871,(R (R Z5796 u107 107) u114 114),Z1871,Z1871⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7166,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5056,Z1210,Z1210⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R u57 Z2942 57),Z7383,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z651,Z4439,Z651,Z651⟩,⟨(R Z1498 u125 125),(R Z5544 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2266 44),Z6894,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3246,(R Z7645 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z787,Z4703,Z787,Z787⟩,⟨(R u65 Z1692 65),(R Z5670 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z7004,Z2490,Z2490⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z795,Z4738,Z795,Z795⟩,⟨(R u65 Z1701 65),(R Z5675 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u108 108),Z7021,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z272,Z3679,Z272,Z272⟩,⟨Z1054,(R Z4889 u114 114),Z1054,Z1054⟩,⟨Z1899,(R (R Z5805 u107 107) u114 114),Z1899,Z1899⟩,⟨(R (R Z2716 u84 84) u114 114),Z7179,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u120 120),(R Z5229 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2047 56),Z6302,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,Z4463,Z663,Z663⟩,⟨(R u126 Z1541 126),(R Z5552 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2316 u46 46),Z6900,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3258 u125 125),Z7665,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4814,Z811,Z811⟩,⟨Z1751,(R (R Z5708 u106 106) u107 107),Z1751,Z1751⟩,⟨(R Z2586 u58 58),Z7055,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z4977,Z1103,Z1103⟩,⟨(R Z1945 u46 46),Z5845,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2772,(R Z7254 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4028 u114 114),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5266,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7451 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z692,(R (R Z4553 u106 106) u107 107),Z692,Z692⟩,⟨Z1583,(R Z5589 u107 107),Z1583,Z1583⟩,⟨(R Z2345 u125 125),Z6925,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3323,(R Z7745 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z4832 u114 114),Z864,Z864⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5741 u114 114),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2652,Z7084,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z3778,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5002 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,Z6094,Z1972,Z1972⟩,⟨(R u117 Z2862 117),Z7314,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z573,Z4203,Z573,Z573⟩,⟨(R u91 Z1388 91),Z5296,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2196 44),(R Z6542 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3119,Z7520,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4599 u107 107) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5619 u107 107) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2422,Z6948,Z2422,Z2422⟩,⟨Z3386,(R Z7768 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),Z3641,(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u91 Z954 91),(R Z4861 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1845,(R Z5769 u106 106),Z1845,Z1845⟩,⟨(R u56 Z2671 56),(R Z7132 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5027 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z6158,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2894 56),(R Z7356 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z629,(R Z4384 u106 106),Z629,Z629⟩,⟨(R Z1470 u30 30),Z5525,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2253 44),Z6710,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3207 126),(R Z7590 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z771,(R Z4649 u114 114),Z771,Z771⟩,⟨Z1656,(R Z5654 u107 107),Z1656,Z1656⟩,⟨(R Z2453 u107 107),Z6981,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3508,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,Z4744,Z799,Z799⟩,⟨Z1717,(R Z5681 u114 114),Z1717,Z1717⟩,⟨(R u57 Z2521 57),Z7026,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z290,Z3692,Z290,Z290⟩,⟨(R u117 Z1067 117),Z4903,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R Z5816 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z7199,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u26 Z452 26),Z3882,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5238 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2058,Z6318,Z2058,Z2058⟩,⟨(R u121 Z2952 121),(R Z7424 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4481,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5560 u114 114),Z1553,Z1553⟩,⟨Z2321,Z6911,Z2321,Z2321⟩,⟨(R Z3263 u125 125),(R Z7690 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3534,Z35,Z35⟩,⟨(R u1 Z825 1),Z4818,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5715 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2623,Z7063,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),Z3741,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z4983,Z1114,Z1114⟩,⟨Z1951,(R Z5856 u114 114),Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z7275,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z517 u27 27),Z4071,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1369 91),(R Z5270 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2095 57),Z6442,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7482,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z700,(R Z4559 u106 106),Z700,Z700⟩,⟨Z1588,Z5601,Z1588,Z1588⟩,⟨(R u126 Z2382 126),Z6930,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4839 u106 106),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5753 u106 106) u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2658,Z7093,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3786,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5010,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨(R u117 Z2866 117),Z7332,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4223,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),(R Z5302 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2209,(R Z6566 u28 28),Z2209,Z2209⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4615 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5626 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6957,Z2429,Z2429⟩,⟨Z3412,Z7801,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z974 20),(R Z4867 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u68 Z1851 68),(R (R Z5777 u106 106) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2677 56),Z7140,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1187 20),Z5034,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2016 71),Z6174,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7361 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z638,Z4403,Z638,Z638⟩,⟨Z1476,Z5531,Z1476,Z1476⟩,⟨(R u44 Z2257 44),Z6887,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3211,(R Z7595 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z779,Z4667,Z779,Z779⟩,⟨(R u1 Z1663 1),Z5658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6989,Z2463,Z2463⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3515,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z803,Z4750,Z803,Z803⟩,⟨Z1729,Z5688,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7035,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z294,Z3713,Z294,Z294⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨Z1919,(R Z5823 u114 114),Z1919,Z1919⟩,⟨(R u117 Z2758 117),Z7213,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨(R u57 Z1254 57),Z5245,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,Z6342,Z2071,Z2071⟩,⟨(R u121 Z2957 121),Z7437,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z681,(R Z4519 u107 107),Z681,Z681⟩,⟨Z1562,Z5567,Z1562,Z1562⟩,⟨Z2328,Z6917,Z2328,Z2328⟩,⟨(R u126 Z3302 126),(R Z7695 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4824,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5720 u107 107),Z1787,Z1787⟩,⟨Z2635,Z7071,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z3756,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,Z4989,Z1123,Z1123⟩,⟨Z1955,(R Z5915 u28 28),Z1955,Z1955⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7294,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u91 Z525 91),Z4091,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1374 91),(R Z5276 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 Z2102 57),(R Z6495 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3055 121),(R Z7502 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z704,(R (R Z4568 u106 106) u114 114),Z704,Z704⟩,⟨(R u91 Z1592 91),(R Z5609 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2394 126),Z6934,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3373,(R Z7756 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3617,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u26 Z882 26),(R Z4843 u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1821,(R (R Z5759 u106 106) u107 107),Z1821,Z1821⟩,⟨Z2662,(R Z7118 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z344 7),Z3824,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z5015 u106 106) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6122,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2879 56),Z7337,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z595 u108 108),Z4235,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 Z1430 91),Z5513,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2245 44),Z6622,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7555,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,⟨Z2437,Z6968,Z2437,Z2437⟩,⟨Z3420,Z7817,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3663,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z4874 u107 107),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u68 Z1860 68),(R (R Z5790 u107 107) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u20 Z2682 20),Z7158,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z410,Z3864,Z410,Z410⟩,⟨(R u56 Z1197 56),(R Z5045 u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2022 71),Z6206,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7375,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z647,(R Z4429 u106 106),Z647,Z647⟩,⟨(R Z1495 u125 125),Z5540,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2261 44),(R Z6891 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3234 u64 64),Z7631,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z783,(R Z4687 u114 114),Z783,Z783⟩,⟨(R u1 Z1674 1),(R Z5665 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2484,(R Z6999 u28 28),Z2484,Z2484⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z807,(R Z4778 u114 114),Z807,Z807⟩,⟨Z1736,(R Z5696 u114 114),Z1736,Z1736⟩,⟨(R Z2581 u58 58),(R Z7043 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3727,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u30 30),Z4936,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5831,Z1928,Z1928⟩,⟨(R (R u117 Z2767 117) u125 125),Z7241,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z488 u106 106),Z3995,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1279 121),Z5250,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z6362 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7446 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z686,(R Z4532 u114 114),Z686,Z686⟩,⟨(R Z1579 u27 27),(R Z5576 u114 114),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2336,Z6921,Z2336,Z2336⟩,⟨Z3317,(R Z7735 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z851 65),(R Z4828 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,⟨Z2645,Z7075,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z325 71),Z3763,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,(R Z4993 u107 107),Z1127,Z1127⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u56 Z2832 56),Z7299,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,⟨(R u91 Z1378 91),Z5285,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2151 44),Z6515,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7512 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4587 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1598 91),(R Z5615 u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2407,Z6939,Z2407,Z2407⟩,⟨Z3380,(R Z7761 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z3632,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4853 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1829 44),(R Z5763 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2666,Z7123,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z3829,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5021 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z6134,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2885 56),(R Z7343 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z621,Z4375,Z621,Z621⟩,⟨Z1459,Z5521,Z1459,Z1459⟩,⟨(R u44 Z2249 44),Z6666,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3203 126),(R Z7568 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4631,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R Z5642 u114 114),Z1651,Z1651⟩,⟨(R Z2449 u107 107),Z6976,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,Z7831,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z267,Z3672,Z267,Z267⟩,⟨(R Z1046 u53 53),Z4881,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1873,(R Z5797 u107 107),Z1873,Z1873⟩,⟨Z2700,Z7170,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5222,Z1222,Z1222⟩,⟨(R u56 Z2033 56),Z6247,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2943 57),Z7389,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z652,Z4440,Z652,Z652⟩,⟨(R Z1499 u125 125),(R (R Z5545 u106 106) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2267 44),Z6895,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3247,(R Z7646 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z788,Z4704,Z788,Z788⟩,⟨(R u65 Z1694 65),(R Z5671 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u108 108),Z7006,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36856 ok36856)
