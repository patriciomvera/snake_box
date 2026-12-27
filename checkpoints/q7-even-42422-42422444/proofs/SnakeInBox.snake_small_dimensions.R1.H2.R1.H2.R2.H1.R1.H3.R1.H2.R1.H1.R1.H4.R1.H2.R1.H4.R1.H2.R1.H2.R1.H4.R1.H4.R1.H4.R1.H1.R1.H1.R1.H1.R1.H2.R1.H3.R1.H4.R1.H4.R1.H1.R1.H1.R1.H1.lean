import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s44274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 819738698689347608) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 7969732107153134878732) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79791760605869320014209030) (lf 3244369) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 112155823800360) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 134700912476192) (lf 14564270217) (lf 14564270217)) (node (lf 131407411962027) (lf 882796796362391590) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 109964048269376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523156041) (lf 1103512763743715396) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023651) (lf 8781388854094412939290) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394325) (lf 105562176651328) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685041819) (lf 126457528238156) (lf 12685041819) (lf 12685041819)) (node (lf 1794139) (lf 6494019600652427411464) (lf 1794139) (lf 1794139)) (node (lf 17249067257) (lf 999900283352629284) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 9150449835259330035736) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 134700241944598) (lf 1613893) (lf 1613893)) (node (lf 1153045214430691488) (lf 720658413683736598) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 5167751181) (lf 3490139) (lf 5167751181) (lf 5167751181)) (node (lf 97318390292645) (lf 1117021358502264872) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1103512761596231716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941677) (lf 118759605043288) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 864774700399067160) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 8634085138372831739968) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 630578719991365640) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 7969786158045244817434) (lf 2040055) (lf 2040055))) (node (node (lf 10671579283) (lf 13422362631) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 16643981396) (lf 69823350956079) (lf 69823350956079)) (node (lf 120410684874907) (lf 101164197216264) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 7453277330577507614758) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1116976278525345816) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 134704671129688) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911075) (lf 765696608980779034) (lf 16040911075) (lf 16040911075))) (node (node (lf 253963) (lf 3424615) (lf 253963) (lf 253963)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 134701583564842) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 130851816718416) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256524826167014998022) (lf 105562176487464) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091751) (lf 1008916274136907848) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 999880490264281096) (lf 14161600663) (lf 14161600663)) (node (lf 9445854497302812229816) (lf 972878685319921696) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112411) (lf 1106004) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 126458870415456) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 693635715870965772) (lf 761933) (lf 761933)) (node (lf 3326221) (lf 7453277332776530870314) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 918828887084204072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1103472078994309146) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 972865490375082016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 981884780365381686) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 16443179088) (lf 5436465223) (lf 5436465223)) (node (lf 2105521) (lf 8191120063133374562326) (lf 2105521) (lf 2105521))) (node (node (lf 48930482233367) (lf 864791188308672523) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 139651399532616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 6493992579054663139336) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941693) (lf 7231889378995314442276) (lf 1941693) (lf 1941693))) (node (node (lf 1318945) (lf 1144037459110920203) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 134703328747588) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321423) (lf 6493929530858903093260) (lf 15101321423) (lf 15101321423)) (node (lf 3522841) (lf 108863999836230) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 1008911880453030032) (lf 1116976278524985368) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5570617411) (lf 81373256704012) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738332016672) (lf 7453232280287582666764) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 900799099506311300) (lf 3375445) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 688168) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1103473179177041956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 792727002838073386) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 9150503900445091135552) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 1103503967784779846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 747682205907861530) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 12885426187) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819194011) (lf 1008926169741606996) (lf 12819194011) (lf 12819194011)) (node (lf 50033349713947) (lf 8191120055436793167880) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 7305793448880598712356) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 87970863341600) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 792716007721795606) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3277151) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 105564659515436) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1103486373450989606) (lf 1679437) (lf 1679437)) (node (lf 61030076833839) (lf 891820488291565636) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013756563) (lf 83568521052171) (lf 12013756563) (lf 12013756563)) (node (lf 20669939748) (lf 128655746220096) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456747122756) (lf 720657313366802440) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 17114783927) (lf 1071941381092147226) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214813709) (lf 1035937874518523976) (lf 2214813709) (lf 2214813709)) (node (lf 11732417495893667069982) (lf 1144050653250650196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 990912328639266970) (lf 7969849198544423469064) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 9150566928849641881624) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512067) (lf 1103472078725873686) (lf 13490512067) (lf 13490512067)) (node (lf 16040911047) (lf 882790199292624922) (lf 16040911047) (lf 16040911047))) (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 1103486374122078256) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773485287) (lf 828750302432985110) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 87421443301523) (lf 123154362794024) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 1144024264971288648) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577519767) (lf 6493929528659879837704) (lf 16577519767) (lf 16577519767)) (node (lf 1007725) (lf 891800692518862880) (lf 1007725) (lf 1007725))) (node (node (lf 6375858207) (lf 128651921014868) (lf 6375858207) (lf 6375858207)) (node (lf 17114325151) (lf 9150621011627589025888) (lf 17114325151) (lf 17114325151)) (node (lf 123160135155916) (lf 765693309909024780) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260687) (lf 909820588586516522) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122439) (lf 3293511) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 1008906378532012072) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 1103489671180615706) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040009) (lf 792723704303190052) (lf 2040009) (lf 2040009))) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1144014369366638646) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1103489673596534846) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 7969885235038023893014) (lf 974931) (lf 974931))) (node (node (lf 1261056276323049480) (lf 100064618512438) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 136901614297241) (lf 9372062992111659581512) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769369) (lf 7453223270889304653832) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 828759099465662500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4362346513) (lf 15704342535) (lf 4362346513) (lf 4362346513)) (node (lf 106115557105825) (lf 1103466580228128776) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202833862815) (lf 7231817308207136849932) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326235) (lf 7969885257028256448574) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 9150359763266782461976) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1103473177566429196) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 7453277316283856453644) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 221195) (lf 3490133) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 15033172008) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 101166076616740) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 101166882127920) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079361672) (lf 3473791) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 864788446912544912) (lf 1116998268757901376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632368042000) (lf 134704670638160) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 7231889373497756303386) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 1144019866924613643) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104466222497946) (lf 1144034160575987796) (lf 104466222497946) (lf 104466222497946)) (node (lf 104576584816600607743361050) (lf 7231916385199915925512) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105537) (lf 7969885242734605287460) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 3020201989) (lf 918817892505059352) (lf 3020201989) (lf 3020201989)) (node (lf 112163609419970) (lf 134701986775088) (lf 112163609419970) (lf 112163609419970)) (node (lf 1053968771877191842) (lf 891795199524126742) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1008900880974118956) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 134701315129382) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538449985582) (lf 1071964473386713156) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 83572884127876) (lf 1008889885857349643) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 9371999937318829768768) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054535) (lf 792714907404861448) (lf 14967054535) (lf 14967054535)) (node (lf 2039929) (lf 8191093047033168429088) (lf 2039929) (lf 2039929))) (node (node (lf 156136825372684) (lf 1144024264971190283) (lf 156136825372684) (lf 156136825372684)) (node (lf 12953575599) (lf 9150593986731289870426) (lf 12953575599) (lf 12953575599)) (node (lf 6241869909) (lf 891787498379329544) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 9371954879332323426328) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503777987) (lf 1103486372377247766) (lf 15503777987) (lf 15503777987)) (node (lf 15503777959) (lf 738678309751390240) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 3539307) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 8043681236124437119030) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464516) (lf 134701986218032) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485231) (lf 7453223278585886048278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 126452897726504) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 9150566955237920948296) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 6051225685288554807304) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105589) (lf 828753601907441700) (lf 2105589) (lf 2105589))) (node (node (lf 14966595743) (lf 139646433132555) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 128658296356966) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 882786900220870668) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 909823887121399856) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1008911876090232872) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1103500666297057306) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801099) (lf 891802896105521188) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 3473785) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 8486511180285328752694) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 1103500668712976446) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7453205266386399789082) (lf 811091) (lf 811091))) (node (node (lf 88520954929289) (lf 1008906378532012043) (lf 88520954929289) (lf 88520954929289)) (node (lf 1116998273120780440) (lf 1117004865827668044) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950553) (lf 8781388844198808289288) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544365527102) (lf 792723699739787300) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197630113) (lf 1103475376321282056) (lf 141300197630113) (lf 141300197630113)) (node (lf 140202699612367) (lf 6125057699778824273932) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490077) (lf 972885277557784644) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8633895965198249279512) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1103492968776024076) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 909828289194442764) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1269899) (lf 3359067) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 15435874344) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129207314784459) (lf 1103492970386636836) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941739) (lf 104465953882174) (lf 1941739) (lf 1941739))) (node (node (lf 5570256915) (lf 83571943735320) (lf 5570256915) (lf 5570256915)) (node (lf 417811) (lf 8634058116775067467840) (lf 417811) (lf 417811)) (node (lf 1794259) (lf 1103512765085892696) (lf 1794259) (lf 1794259)) (node (lf 8523800679) (lf 7969759136447480545306) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576584) (lf 981894678989979720) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548461) (lf 1117015860944044116) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 7969786148149640167432) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 999889283538616356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 981868287690965016) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163408068740) (lf 134703328952388) (lf 112163408068740) (lf 112163408068740)) (node (lf 13208400242012121219142) (lf 999881590581215254) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 139271) (lf 3514795) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 134702523826218) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 999910177883537482) (lf 17114718443) (lf 17114718443))) (node (node (lf 10201768068) (lf 1143997877296545816) (lf 10201768068) (lf 10201768068)) (node (lf 11437512780695877238806) (lf 112163608428616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564253847) (lf 891794099207192584) (lf 14564253847) (lf 14564253847)) (node (lf 25233924184) (lf 7453250305681208459296) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214846487) (lf 1117004865827602439) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 139652607492186) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 1071931485487497224) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 7969876236634862157862) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3359043) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 139648178307096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 134700241387542) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 855771900063236128) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 918834385179476022) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 134703329247300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105583) (lf 7969741119849947774998) (lf 2105583) (lf 2105583))) (node (node (lf 12282224791) (lf 139647037456424) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 9371954905720602493000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 7305631303900850290696) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 747687703466000420) (lf 2007277) (lf 2007277))) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047604256) (lf 139653681234026) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12913288357382577569822) (lf 972858892768444428) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 918844280247222312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13490512009) (lf 134702523744288) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261412394) (lf 999889287162609700) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 136351656640566) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972615) (lf 1103492972534120516) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 828752501724708890) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507017) (lf 1116992772206690358) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819341491) (lf 9150566957436944203852) (lf 12819341491) (lf 12819341491)) (node (lf 16711884953) (lf 7305658325498614562824) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708850118878) (lf 891813892295540772) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 123705863905425) (lf 17046757502) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 1103489669972656136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843297) (lf 7010501415318493364236) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 972886377069412422) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 90117) (lf 90117)) (node (lf 1008911880453079192) (lf 83568521183256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5033730115) (lf 1103503963624030216) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 8191093036038052151308) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 110511187435657) (lf 3260753) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 13690830888) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 1103500666699710496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411765419) (lf 891803995617148966) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 8633977051981774651456) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 1103492972668338246) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 6272640667264605274138) (lf 2023635) (lf 2023635))) (node (node (lf 101715094446217) (lf 105558753935371) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684976283) (lf 128656551526476) (lf 12684976283) (lf 12684976283)) (node (lf 52233044189267) (lf 7010528434717234380808) (lf 52233044189267) (lf 52233044189267)) (node (lf 2105599) (lf 1071957877390688292) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 9371810764144247308312) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 82473305202710) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 738672812193251350) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 1144042956669141032) (lf 103915728511147) (lf 103915728511147)) (node (lf 8634058124478226456714) (lf 1103475378334548006) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906480301) (lf 122058139926622) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 900803497418096664) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 9150593972437638709312) (lf 1466515) (lf 1466515)) (node (lf 12544200349672429731908) (lf 8781280757807751200776) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130743) (lf 909811792493494298) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698143899) (lf 13422878792) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 17046683732) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867210) (lf 972878683709308936) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3277119) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 1143997876692221976) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 134705073782878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 792718206745051162) (lf 15504007367) (lf 15504007367))) (node (node (lf 385035) (lf 3457383) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 128654404042796) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1103500667370799146) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 999917874464931928) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632912558071889926) (lf 109960223064104) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 13422461000) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 1071938084302340104) (lf 16577716423) (lf 16577716423)) (node (lf 1040507) (lf 7305793446681575456800) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 688139) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 128657893703776) (lf 12819292319) (lf 12819292319)) (node (lf 15101305051) (lf 720657313635237900) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 792726998274670634) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 11543085096) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 1103473178505953306) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040039) (lf 999887088139354144) (lf 2040039) (lf 2040039))) (node (node (lf 1433735) (lf 3391859) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1008906378532257846) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 134704671424600) (lf 6376005711) (lf 6376005711)) (node (lf 140753462198448) (lf 7010555464011580047382) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 48929945346057) (lf 900819990092513334) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 9371981927318366765128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 828752500516749320) (lf 66526426865689) (lf 66526426865689)) (node (lf 1810621) (lf 7453250307880231714852) (lf 1810621) (lf 1810621))) (node (node (lf 4362346527) (lf 15436144742) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 1103458883646619656) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114603743) (lf 6051225687487578062860) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 111063023091786) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 774702704428941336) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 1103464381473275916) (lf 6644359235) (lf 6644359235)) (node (lf 12986944727638820388896) (lf 7453250294686092181516) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 900803497552822404) (lf 3391829) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131685) (lf 136347495596072) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 1103475378200330276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 93468421128234) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 12885590080) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 1103512763877933126) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7969741122048971030554) (lf 1728691) (lf 1728691))) (node (node (lf 119307817394313) (lf 12886040640) (lf 119307817394313) (lf 119307817394313)) (node (lf 12013887643) (lf 14630469716) (lf 12013887643) (lf 12013887643)) (node (lf 104576584825608357357961290) (lf 8781415865796572561416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018081) (lf 882795692287361060) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1204363) (lf 1204363)) (node (lf 2751766563) (lf 109961363914776) (lf 2751766563) (lf 2751766563)) (node (lf 11953832472922519257092) (lf 134701181468708) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15504007331) (lf 101165137297430) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 3293535) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 109962706092076) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 1103489671985922086) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 909834886801080388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 981868290710913048) (lf 14161240211) (lf 14161240211)) (node (lf 2523172) (lf 136352327729216) (lf 2523172) (lf 2523172)) (node (lf 14967054547) (lf 738671711876317192) (lf 14967054547) (lf 14967054547)) (node (lf 2023655) (lf 7010501426313609642016) (lf 2023655) (lf 2023655))) (node (node (lf 1279072873855795212) (lf 1053952273296474184) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 11732696719620923834398) (lf 123159932829786) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999919527894007962) (lf 7305793433487435923464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 123155503644696) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893181639) (lf 1103473178237517846) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 891797398547382298) (lf 16040911015) (lf 16040911015))) (node (node (lf 647199) (lf 3441003) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 8633941017687197483062) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871693) (lf 1103489672657010736) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994831) (lf 6493992586751244533782) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615582834835) (lf 1105960) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 119860189937736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621060294) (lf 828744803935240200) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007709) (lf 7969885240535582031904) (lf 1007709) (lf 1007709))) (node (node (lf 10805829787) (lf 136348502523988) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833775) (lf 9371981940512506298464) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 792714907673296908) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8191264189316566958122) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508196) (lf 12214255656) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933703852041) (lf 1103490770692259866) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644882632) (lf 101166076821540) (lf 16644882632) (lf 16644882632))) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 119858981978166) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 1103490773108179006) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 972859988790345750) (lf 974899) (lf 974899))) (node (node (lf 88520954929301) (lf 100061195714571) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 1008918473160163404) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 738665111048454152) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902529118) (lf 7010555471708161441828) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6510092321) (lf 15704580202) (lf 6510092321) (lf 6510092321)) (node (lf 106115288670369) (lf 1103469878763061256) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 7305604284502109274124) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 972881979022901310) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 7527091320773662916632) (lf 3422904355) (lf 3422904355)) (node (lf 14161584323) (lf 134702523580428) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 792710505600253964) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 352267) (lf 3539285) (lf 352267) (lf 352267)) (node (lf 59926672416805) (lf 1035951066443415592) (lf 59926672416805) (lf 59926672416805)) (node (lf 129206509478091) (lf 1103486373316771876) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 96766956011568) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1144019866924777536) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 134705073340496) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7305676349792728727578) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969714099905612644488) (lf 918844280247222279) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366039781530) (lf 15033172052) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610379350219) (lf 7305703361494888349704) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248821441) (lf 8191246171619522560036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 10773096719422698307588) (lf 112160387203096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 918844288368394372) (lf 16443179156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 909809598033641494) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3408225) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460010125) (lf 11543412780) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 1103500667102363686) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 108861583917126) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10201768082) (lf 10201653272) (lf 10201768082) (lf 10201768082)) (node (lf 65425170161703) (lf 918844280784126024) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577716441) (lf 101165002981384) (lf 16577716441) (lf 16577716441)) (node (lf 206716307161176) (lf 828753601639006240) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 156136825421836) (lf 1008918473160097803) (lf 156136825421836) (lf 156136825421836)) (node (lf 12953575583) (lf 126458467762266) (lf 12953575583) (lf 12953575583)) (node (lf 6241869901) (lf 7969885227341442498568) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 126454038577176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 1103489670912180246) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 747685509006147616) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3162479) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8265042165009354391606) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 1103500667773452336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372022478413690945710) (lf 7969732112650693017622) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282175639) (lf 126453166161960) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568620961942) (lf 6272586614173472079880) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2105581) (lf 7231871364596804927524) (lf 2105581) (lf 2105581))) (node (node (lf 10671579287) (lf 1008926169741606923) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451359) (lf 891794099475628044) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 972874282441506864) (lf 3227927) (lf 3227927)))) (node (node (node (lf 22541129293829) (lf 3244363) (lf 22541129293829) (lf 22541129293829)) (node (lf 10994466657705893576714) (lf 12885426216) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 1103472079396962336) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 909817294615035940) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 3506553) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 9150593966940080570422) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893198023) (lf 1103503967247908926) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 6125057707475405668378) (lf 811059) (lf 811059))) (node (node (lf 101715631349911) (lf 12214919222) (lf 101715631349911) (lf 101715631349911)) (node (lf 136351858475160) (lf 1144026463994544204) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101272217) (lf 6494001586253917896712) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388959) (lf 7969786163542802956324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (node (lf 7121298999747529801888) (lf 1103478674856214536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114587343) (lf 6272631652368769122316) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 1071964470836330564) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 9150404799263056248856) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 134699570298892) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191840) (lf 101164465651724) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1400971) (lf 3391835) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292748) (lf 15704342568) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 129207314800843) (lf 134701180911652) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 107764488765508) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 83565568262155) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 9150566950839874437184) (lf 1499315) (lf 1499315)) (node (lf 1728707) (lf 666609719791681544) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 8781415875692177211418) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161560200) (lf 1008916274136809479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953559213) (lf 1144037459110920276) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 8781442887394336833544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 828755801064947750) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 11074289796) (lf 1008889885857841176) (lf 11074289796) (lf 11074289796)) (node (lf 112163609419908) (lf 134703463170118) (lf 112163609419908) (lf 112163609419908)) (node (lf 13208400242012121219110) (lf 1071939184619274262) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253969) (lf 3539297) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1103489672254357546) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 1071967771921596490) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 94567328481320) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 8486421118188385828936) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577667223) (lf 909808497716707336) (lf 16577667223) (lf 16577667223)) (node (lf 16712130745) (lf 792721500716531744) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228128799) (lf 1117004867103031372) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117047) (lf 9150621008329054142554) (lf 140200686117047) (lf 140200686117047)) (node (lf 794717) (lf 8191327221019652587528) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 891803991053746214) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 9150620972045170425880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 1103500666028621846) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 882793497827508256) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 3309935) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 8265060179407863906358) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097415308) (lf 107764488560708) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958065) (lf 6494019608349008805910) (lf 1958065) (lf 1958065))) (node (node (lf 6715326495144419672198) (lf 11543830572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 126457259802696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 720650712538939400) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 7969741127546529169444) (lf 2007261) (lf 2007261))) (node (node (lf 14966579351) (lf 15033171979) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 139654620758136) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 999880490532716556) (lf 15101321435) (lf 15101321435)) (node (lf 3408153) (lf 909834889216999492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 981894675969933352) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1103486373048336416) (lf 14564270277) (lf 14564270277)) (node (lf 109412288167125515646877738) (lf 1071946881200668708) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 139650191573046) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714439) (lf 134703328395332) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 7453223280784909303834) (lf 2007267) (lf 2007267))) (node (node (lf 119309428007063) (lf 900825483422728199) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819341483) (lf 9371927886321861476428) (lf 12819341483) (lf 12819341483)) (node (lf 123709622395033) (lf 7453232278088559411208) (lf 123709622395033) (lf 123709622395033)) (node (lf 1153061708850118846) (lf 909828290805055524) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 123708011454617) (lf 17046683659) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1103490769484300296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690051105) (lf 7305649320498383061004) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326241) (lf 8191327255104513048646) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 1008889885857480728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5570601027) (lf 1103512759717183496) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517664) (lf 8781388846397831544844) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 684626317392527492) (lf 3293521) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15771984035) (lf 1117004865827602472) (lf 15771984035) (lf 15771984035)) (node (lf 1663051) (lf 1103503965234642976) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 91269397872678) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 918839882737614912) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 134703462613062) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 119307280490633) (lf 1008911876090232839) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819259563) (lf 136353133035596) (lf 12819259563) (lf 12819259563)) (node (lf 51133398212635) (lf 7453250292487068925960) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067233) (lf 855774094523088932) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 7527172385566955733016) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 134700510380058) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 747680011448008726) (lf 7181492323) (lf 7181492323))) (node (node (lf 95117487743109) (lf 3162463) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1144050653250650152) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058123378647646346) (lf 1103478676869480486) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 104463537406014) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 918817891967762443) (lf 12013723795) (lf 12013723795)) (node (lf 20669939748) (lf 9371954901322555981888) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456747122770) (lf 675621317093015560) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 17114783975) (lf 7969903251635556663322) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 13422362635) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1144040757645852756) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867162) (lf 7305766411889671651336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3309887) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 8265123213309972791320) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106405347334) (lf 134706147524718) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007335) (lf 101165405732890) (lf 15504007335) (lf 15504007335))) (node (node (lf 647179) (lf 3539303) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 136350985551916) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871749) (lf 1103512761998884906) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718415) (lf 1071975468502990936) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256632915856673923078) (lf 109955994943499) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107859607) (lf 1053952271081701448) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 6051207670890045292552) (lf 14966907031) (lf 14966907031)) (node (lf 1007723) (lf 882793493264105504) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 1138772) (lf 4228112407) (lf 4228112407)) (node (lf 17114325175) (lf 136354475212896) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 738671712144752652) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7969786166841337839658) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 1103478676064174106) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892553) (lf 1071944682177413152) (lf 1892553) (lf 1892553))) (node (node (lf 1695879) (lf 3424627) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 12214501430) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 134705074077790) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 792716003158392854) (lf 1007735) (lf 1007735))) (node (node (lf 48930482233353) (lf 900819985864507403) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719513) (lf 9150639012831959007304) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769417) (lf 7231862342004387381256) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153055660864929980) (lf 765702101975515172) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 4362346521) (lf 15435874315) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171377) (lf 134700107628552) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 118759604551760) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 8264916047727113371672) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 1103469879031496716) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025212121) (lf 7969759128750899150860) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 900803498022609030) (lf 3424597) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131661) (lf 14630469672) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 1103478676735262756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1062978719843958954) (lf 972870987933220906) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1035933474257272896) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 134703731048522) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 8781397861293667696666) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 119309428072601) (lf 1053947873035026443) (lf 119309428072601) (lf 119309428072601)) (node (lf 104466222563498) (lf 1035947767908483156) (lf 104466222563498) (lf 104466222563498)) (node (lf 104576584825608357357961242) (lf 828759097586614280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 7969876235535350530084) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3391797) (lf 1335435) (lf 1335435)) (node (lf 3020234789) (lf 9150485864056349065240) (lf 3020234789) (lf 3020234789)) (node (lf 112713432342723) (lf 134701315686438) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442819) (lf 855766402505097238) (lf 15772442819) (lf 15772442819))) (node (node (lf 774698310208405636) (lf 3318163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 1103490771497566246) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 107762072289348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 981868287690473483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 14564352199) (lf 747678911131074568) (lf 14564352199) (lf 14564352199)) (node (lf 16577781943) (lf 7453223284083444187168) (lf 16577781943) (lf 16577781943))) (node (node (lf 156136825421850) (lf 1117002667811340360) (lf 156136825421850) (lf 156136825421850)) (node (lf 11732696719070564040734) (lf 8486511200076538052698) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810525) (lf 882780299124572168) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 101166210482214) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 8486511163792654336024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503794375) (lf 1103478675795738646) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 84672328106010) (lf 16577781959) (lf 16577781959))) (node (node (lf 647215) (lf 3457387) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 7527172402059630149686) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1103490772168654896) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407411994799) (lf 828752501456273430) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 327691) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 8486484168583169130568) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917878626533526) (lf 675614716265152520) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 893021) (lf 7969903254934091546656) (lf 893021) (lf 893021))) (node (node (lf 10805829783) (lf 136347495596043) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833759) (lf 9150639026026098540640) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 101165003014156) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 882802289357127728) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3457353) (lf 1368199) (lf 1368199)) (node (lf 1333088032240467976) (lf 1053942375476805672) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12101460473106039095304) (lf 1103492969715548186) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925227) (lf 855774099086491684) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 3424633) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 8486484158687564480566) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1103492972131467326) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 6051252716781923729434) (lf 1007699) (lf 1007699))) (node (node (lf 84122774184073) (lf 981884780365135883) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 13690896460) (lf 105565532897432) (lf 105565532897432)) (node (lf 12691900407449987383320) (lf 7969732104954111623176) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 7305703376888051138596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53330676293657) (lf 15704342539) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695665) (lf 1103472077786349576) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587355) (lf 693631313797922828) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 891820483728162884) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 819738700702728216) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1103489670241091596) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 7969786150348663422988) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 614411) (lf 3178841) (lf 614411) (lf 614411)) (node (lf 59926672416781) (lf 1053965465221333032) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410282221763) (lf 1103489671851704356) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 972874286468104240) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 9060024331) (lf 1812127763) (lf 1812127763)) (node (lf 450611) (lf 8265123235300205346880) (lf 450611) (lf 450611)) (node (lf 6107603027) (lf 134706147213392) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 918844284475113544) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465551409306) (lf 1035951066443415636) (lf 104465551409306) (lf 104465551409306)) (node (lf 122610379350171) (lf 7453277314084833198088) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 8191264186018032074788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 8486421091800106762264) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 12349243515) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808365607) (lf 82473304850454) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828891447050372) (lf 3440993) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 1035922479140995116) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1103503965637296166) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361574202983892762670) (lf 111060607172682) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83572884127876) (lf 1035911486239457304) (lf 83572884127876) (lf 83572884127876)) (node (lf 11437512784544503578662) (lf 8043699260418551283784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054487) (lf 855765302188163080) (lf 14967054487) (lf 14967054487)) (node (lf 25233924214) (lf 747685504442744864) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302559) (lf 13690830859) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 128657491050586) (lf 17114341567) (lf 17114341567)) (node (lf 761947) (lf 972852292208951304) (lf 761947) (lf 761947)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 128653061865496) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 1103490770423824406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 792721505279934496) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 1103503966308384816) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 8191093041535610290198) (lf 1958125) (lf 1958125))) (node (node (lf 100615985488019) (lf 128652189450280) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8634085142770878251080) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568218308758) (lf 828750301493461000) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105565) (lf 7305658340891777351716) (lf 2105565) (lf 2105565))) (node (node (lf 12819095707) (lf 14630469643) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028272) (lf 139653412798566) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 909808497985142796) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 1071953475720052784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 1053947873035026472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270279) (lf 1103473178908606496) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133265261609034) (lf 90169886244900) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473613) (lf 3539321) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 126456051843126) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 1103512763341062206) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 6272631660065350516762) (lf 679987) (lf 679987))) (node (node (lf 119307817394327) (lf 12214255627) (lf 119307817394327) (lf 119307817394327)) (node (lf 1116998273120780440) (lf 8265123241897275113548) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711885001) (lf 828753600028393480) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388927) (lf 855785095276511268) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123708011454623) (lf 16643981323) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 134702523547656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587295) (lf 6493992581253686394892) (lf 17114587295) (lf 17114587295)) (node (lf 3178785) (lf 909835981749305414) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 8043645190834743672856) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1103503963892465676) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 891789697402585100) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1663115) (lf 3440987) (lf 1663115) (lf 1663115)) (node (lf 11068532857727317475340) (lf 16643981352) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129207314768067) (lf 1103500666968145956) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 108864000393286) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 819738704125280280) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 123158187999296) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 6051162634893771505672) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 7453277323980437848090) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 15435874388) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 882806691161735176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 10201235480) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 134703731605578) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 738675011216506906) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385041) (lf 3359079) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 8486511174787770613804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 1103490771766001706) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943791) (lf 118757188632656) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650343447) (lf 100064618266664) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 8633995070778330677320) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005383) (lf 81372987916296) (lf 14967005383) (lf 14967005383)) (node (lf 17249018041) (lf 891813892027105312) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375612447) (lf 1144026463994478603) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117039) (lf 9150639022727563657306) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820749) (lf 8781623031379431981064) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 9372062965723380514840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1103503964563554326) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 891800697082265632) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 3342703) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 112162400469046) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 134703463465030) (lf 1695823) (lf 1695823)) (node (lf 17248936113) (lf 7010528442413815775254) (lf 17248936113) (lf 17248936113))) (node (node (lf 1253401) (lf 11543085067) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 128656283091016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 7969714090555602108424) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007229) (lf 6494019616045590200356) (lf 2007229) (lf 2007229))) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 9372063010803357253738) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1071938084570775564) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424537) (lf 107764488208452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 1008916274136809512) (lf 11611234467) (lf 11611234467)) (node (lf 119310502109321) (lf 1103489671583268896) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176132714901618730) (lf 792724803814817830) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 9150639002936354357302) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040845519) (lf 1103500669115629636) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 738675006653104154) (lf 2007251) (lf 2007251))) (node (node (lf 88520954912905) (lf 900825487650652224) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341467) (lf 123158993305676) (lf 12819341467) (lf 12819341467)) (node (lf 136904298930329) (lf 747672310303211528) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153061708849987774) (lf 101166076264484) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 123708011454609) (lf 1117019160485757030) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602263833815416992) (lf 1103492968507588616) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690018385) (lf 7453223273088327909388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 999910174259544138) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 8265006124671624741008) (lf 10200875032) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5033746499) (lf 134700107661324) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600452128) (lf 828753600296828940) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7379382255801213173892) (lf 3342673) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 123151745450024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 1103512761327796256) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 972868788909965350) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 112163071557696) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 1103500669249847366) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 7453232287984164061210) (lf 1859795) (lf 1859795))) (node (node (lf 119309428007061) (lf 12886007872) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819259547) (lf 139651667968076) (lf 12819259547) (lf 12819259547)) (node (lf 52232909840411) (lf 765686708812726280) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067201) (lf 8191210142822503530532) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 900803493995544600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953868503918762827842) (lf 134700913033248) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15772475619) (lf 765694409957523478) (lf 15772475619) (lf 15772475619))) (node (node (lf 112709673787525) (lf 3244383) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 134702523793446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 972881983049498686) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 83571944095768) (lf 14161207443) (lf 14161207443)) (node (lf 2523186) (lf 126456722931776) (lf 2523186) (lf 2523186)) (node (lf 1531274456545771588) (lf 693635715602530312) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2089207) (lf 8781559990880253329434) (lf 2089207) (lf 2089207))) (node (node (lf 981871590588432522) (lf 13422911560) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672799) (lf 1117021358502264916) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253801626) (lf 855758701360300040) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457285) (lf 882806693175001126) (lf 3457285) (lf 3457285)))) (node (node (node (lf 9592613182895642705925) (lf 3326271) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 56628540153895) (lf 119856968712216) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 1103469879702585366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 855768601528352794) (lf 16577847527) (lf 16577847527))) (node (node (lf 385031) (lf 3359083) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 139649520484396) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 134702523875376) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 6272586621870053474326) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256632915856606773254) (lf 9060384808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 1117002666804412488) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716375) (lf 6272568599774962565128) (lf 16577716375) (lf 16577716375)) (node (lf 1007707) (lf 7969876233336327274528) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 126452897726548) (lf 6375596055) (lf 6375596055)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 747678911399510028) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7453367404769078444074) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 864791188308672552) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 134702523695130) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999689) (lf 747687708029403172) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1053942375477051446) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 134706147819630) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 972878684648833046) (lf 974947) (lf 974947))) (node (node (lf 1261056276323049494) (lf 918834384642424843) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 136902151184567) (lf 9371999941716876279880) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 7305649318299359805448) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089087) (lf 7969759141945038684196) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 15436177510) (lf 6509830169) (lf 6509830169)) (node (lf 106115557171361) (lf 1103464381204840456) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862863) (lf 6272586616372495335436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 891817185193279550) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3457321) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1103472078054785036) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7010555458514021908492) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 106507) (lf 3473749) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1117012562409111592) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 134702523777060) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071985919098699946) (lf 1071950179735552042) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 3441023) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 1053947873035190336) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 1103500669518282826) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 6494019610548032061466) (lf 2040053) (lf 2040053))) (node (node (lf 119309428007049) (lf 1116998269764829248) (lf 119309428007049) (lf 119309428007049)) (node (lf 104466222563482) (lf 1117012562409111636) (lf 104466222563482) (lf 104466222563482)) (node (lf 104576584825608357357895706) (lf 7010555456314998652936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105569) (lf 891802891542118436) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 2751766533) (lf 9371846792941266337816) (lf 2751766533) (lf 2751766533)) (node (lf 112713432342661) (lf 134701584121898) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442787) (lf 882788000269369366) (lf 15772442787) (lf 15772442787))) (node (node (lf 918813498284261508) (lf 3342687) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 1103492970520854566) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503516619794991923246) (lf 972885281584382020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83572884127876) (lf 1008889888475185176) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307680295) (lf 9150639008433912496192) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564352151) (lf 765693309640589320) (lf 14564352151) (lf 14564352151)) (node (lf 2023607) (lf 7969732118148251156512) (lf 2023607) (lf 2023607))) (node (node (lf 1279072873855795212) (lf 1144024265575612488) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12953575607) (lf 8634085152666482901082) (lf 12953575607) (lf 12953575607)) (node (lf 6510321755) (lf 7969876220142187741192) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 9150593950447406153752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165251) (lf 134702523662358) (lf 13893165251) (lf 13893165251)) (node (lf 16577781927) (lf 972862191840198682) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723245044590002182) (lf 3506539) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 900819986669961270) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1103492971191943216) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485263) (lf 7231862349700968775702) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615985504407) (lf 1138728) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 8634058121173113978952) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060246) (lf 8191029983444245594120) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 208915397443676) (lf 972865486348484640) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12819112095) (lf 139647037456468) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588483047582) (lf 9372063005305799114848) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701855) (lf 855765302456598540) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 7969876242132420296752) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 1116992771199516712) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119310502125765) (lf 134700509823002) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030211084363) (lf 882795696850763812) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 123157516910646) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 134702925742142) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 7231844337501482516506) (lf 1007667) (lf 1007667))) (node (node (lf 101715094462613) (lf 1008906381149601846) (lf 101715094462613) (lf 101715094462613)) (node (lf 136352328261814) (lf 1035940071327039564) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 8191093033839028895752) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 7453277329477995986980) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87046201075363972919787536) (lf 15704612970) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197695649) (lf 1103473177297993736) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070879) (lf 8781343810401557757964) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 7969885260326791331908) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 100065759117336) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564942040) (lf 882806691430170636) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1155211) (lf 3277145) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 1117015860944044072) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206375243971) (lf 1103490771363348516) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315497005) (lf 1071953478270435376) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570224147) (lf 1105931) (lf 5570224147) (lf 5570224147)) (node (lf 417827) (lf 119859653066816) (lf 417827) (lf 417827)) (node (lf 6107586627) (lf 1103503968992739416) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 765696604417376282) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822186296669536392) (lf 109960223162440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581245) (lf 1053965465221333076) (lf 1581245) (lf 1581245)) (node (lf 121510733439179) (lf 792708306576998408) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 972867685371740196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11544076450) (lf 9150503878454858579992) (lf 11544076450) (lf 11544076450)) (node (lf 109964384813188) (lf 134702926299198) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808136231) (lf 972859992816943126) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 3490145) (lf 139275) (lf 139275)) (node (lf 6936768500368374268044) (lf 1116987273641623596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 1103512761730449446) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943847) (lf 972888580119265354) (lf 16040943847) (lf 16040943847))) (node (node (lf 10000416900) (lf 1116976279532273688) (lf 10000416900) (lf 10000416900)) (node (lf 11437512784544503578646) (lf 8265060189303468556360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577667271) (lf 882786899952435208) (lf 16577667271) (lf 16577667271)) (node (lf 206716307161176) (lf 7969741125347505913888) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846491) (lf 13691347020) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 136354072559706) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 999873890375827464) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 882796791798988838) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 136349643374616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1103492969447112726) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 101165808386080) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3260783) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8633977046484216512566) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464460) (lf 134702926594110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960177) (lf 828753600967917590) (lf 16040960177) (lf 16040960177))) (node (node (lf 12282159251) (lf 136348502523944) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 9150593976835685220424) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 7231844327605877866504) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 7453232293481722200100) (lf 2105533) (lf 2105533))) (node (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028256) (lf 136355146301546) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357932668928030) (lf 81373256351756) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 972881985465417790) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40134926016521) (lf 3342667) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736874783114616842) (lf 1116998268757737512) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 119310502125705) (lf 1103475377931894816) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261609002) (lf 972867689398337572) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 128655075131446) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714443) (lf 1103490773510832196) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 6493992588950267789338) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 101715094462601) (lf 12214951990) (lf 101715094462601) (lf 101715094462601)) (node (lf 136352328261784) (lf 119860458373196) (lf 136352328261784) (lf 136352328261784)) (node (lf 14564270233) (lf 7231871349203642138632) (lf 14564270233) (lf 14564270233)) (node (lf 140203773386943) (lf 882806693040783396) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677861009) (lf 16644137080) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595545760) (lf 1103486371437723656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9371954918371161129118) (lf 828752500785184780) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244321) (lf 8191264204709729747014) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 105563317338136) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1103512759985618956) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564909216) (lf 693636815919464470) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 17046683688) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8043708269824413548682) (lf 1103503965503078436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 12349243472) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 864774695634010119) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8486511185782886891584) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 6493884492663606050824) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 792718202181648410) (lf 17114800375) (lf 17114800375))) (node (node (lf 10404368998033136959498) (lf 1008916274136809483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 15704342612) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 891813890416492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7305703377987562766374) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162431) (lf 4630585349) (lf 4630585349)) (node (lf 11544076420) (lf 1035911484024717336) (lf 11544076420) (lf 11544076420)) (node (lf 56630151028807) (lf 16442884176) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012120989734) (lf 747682210471264282) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 9150593961442522431532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1103492970789290026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 122055723565136) (lf 17114718439) (lf 17114718439))) (node (node (lf 84022336846697872777953286) (lf 100059182333963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 9371864833728054919240) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005335) (lf 972858892500008968) (lf 14967005335) (lf 14967005335)) (node (lf 16711884985) (lf 101165807829024) (lf 16711884985) (lf 16711884985))) (node (node (lf 2080595991) (lf 123154362794068) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 9371999951612480929882) (lf 140200686117023) (lf 140200686117023)) (node (lf 761941) (lf 675621317361451020) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 972868784883367974) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 900814488306286632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852103) (lf 1103512760656707606) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 87970862989344) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 3482023) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 9150503894947532996662) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 134703731900490) (lf 5436465227) (lf 5436465227)) (node (lf 1941681) (lf 765694405394120726) (lf 1941681) (lf 1941681))) (node (node (lf 18143619768329) (lf 864791193073483830) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 136352864600136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941725) (lf 7010528450110397169700) (lf 1941725) (lf 1941725))) (node (node (lf 8191210140627843104918) (lf 1117015860944044043) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 134701181263908) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862875) (lf 6051207673089068548108) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 972885284000301124) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 13422362664) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490495625) (lf 1103490771094913056) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962059) (lf 101166211039270) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 8043681241621995257920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978770998051014) (lf 1103503967650562116) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007219) (lf 7969732114849716273178) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349909) (lf 918839882200645643) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685041835) (lf 9150593979034708475980) (lf 12685041835) (lf 12685041835)) (node (lf 1117015867454455960) (lf 7969741112153366380552) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1153061708313116862) (lf 972878685588357156) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 864779649745617040) (lf 1144050653854679160) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1597507) (lf 134699301863432) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 738667310071709708) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 1071975465952673872) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p44274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea8c8d135104d463e1e98300a237180428750ed8ed21aca405c061223622b4405824d0026001c876511b80c21edc3eb911aa31b01840af81449087236442147f5819e1fd40f7518b85120c428c4c7d30fc943e600c80cf21f21e6240cc8ad1031217e473885ea30f085c15e486b909221aa888d111019d46160299183854e460610b82348f8b1f140675023819e408c284517f819e143c811d0230f8545f68af83daa2f704241885107842a441a8bcc17f06ed45de89a87bea2eb045409f51738aee064a86bc06d21ad09ce0498272901f203c478482d91fe20b28b8c2f507b545be42a873910ae23d2407c8df101e09aa8b6c5570c3545ae02b8215061608d28b4c73f06ed459e44388490f81459602b812ea2c704241568310a1e3025c08482ad21e145860fd8620a2bf23b442747a18f42221a8aec8eb219d456e16d8258a2b31cd48abc74f11d623fc47e51559062454e46f880ea1bb033c86e807ca2a3445c193514f906a215c47a90cea29b14542b185b10e6d435e16d90d6913723fc44d514b8b96153a476c8ef11d945263e580ce911723fc4454909921624248635147821605c4042514589fa17da8a1c4ed202d200e0828802a28301ac0ec834302b5204e06790f91025204647b8810a27f12042a8513d820a021289dc04d20d544e6108863704a5201e4738806a26f1fdc89ac8e70f6544ce03181408f3b018c3ce51318822136a897c325222f431439a50df9026445c17e50578096415a416c82d06491ef647c87bca02f437c17e47ad8dee1d3c80b88e08edf1eb43b7512d8f5a431a88ec09300ca084488e8275100a44ae47c8812a253019488e51118f8623dc3dd510f81ea0a4417e4803812e443a3d1c86b0f43033c3d187cc8f2f200c40587970f421ebc4349110a24f1f1c0675111a22201fa892c4012247033c22187c72243239c432511f901622b4434511d8422093a88dc07b000a04fa88cc7bd222f23e44125115a22a033a889d113019d1f4e47387d2a22b1f4c47387c6a2271f24828813e8f3b033c3e3879d0fa6051a17fc0cf0f960bfc414c7a1105144460048442a1b7025c86d47cf91ee1f3a887c049015943d603190f4a21b018c01e80f902be442e03d9109819e437686e87aea20f0b9c036834104b11f9e46c87e6a20b05dc2a850e9a1d2200a881c1bf027d440647b8802a1ff01a404247e391f21f8a87ec8f710c143ee06787c70f3a219422050f991f21f123fad0dd0fe943de06a8310a1eb0454879c0cf0f8e1e743e98140a1e3014c05650ef8236056a3eac7d511b22022876c13f00f643ae3e790e991ee1eba822c09d2089439e3d0880aa1cb2434464c8ff119108fe40580cf0f421f2a11bc237004208fa871c2110499438617d90df819e208c86ec8f70f85436e02880aca1b301b417390d7842a0962045c0690115430638990c10ed9435638c90d38eda1eb648487ad11f723ec3a750d1887a1542805c7132015433e3898734a19b16c484f50cb8f061afc3bd483d8e5e0d940a9831d06b91eae3d5883c8f53087c110870c8e6f149444887370f5223ca860d0c1121142762dd909ca193054c1af50c78e2642a2862c8eb218723fc41647a591da1e9442783d4a1831eb44748736a17f0bb41ea50ad8e9e181c85688fca17b1c8c387878d06ce1d0285dc663158142e63898736a16f411c01b50b58cd22aaa859c71b0edd42c60f683d69097212c41bc90b106d42be44590ad91fe22ca855c1eb07ad42a63a1876ea14f1c5c39a482f905e0f5c3d2884ea14b2424485882aa1470c9c824c74f209220ba850c315064d427e28a8524a13b079c302509b8d3e1d9284cc315212f091c19a48e591ca1bda84ac7ef111b23bc44648999132242c3f550938e3e1dea3efc7a90fbd42464858898a11f226448588e8a11b043c188508b871e0e441908286a1131fbc843c8ef105d4216187830701d9420e01880330c61420611282e5050d41fe1708286a0fb1a6c2e2849909a141ee47688ef116941e638d839f066941de00f8033086541d610c8217072541ce1c783930136085c1718286a0e30ed41c7506f8a8a14f4096506d80d20434042506b80d212040455069823e04ba2a9c4170aa5419e04e84f3082e129a832c2fd20c7200c47b8822a0c30e641c9505f81aa03642fb87270aa120fe47b883ea0bb0e6c3b2505b81b203a4100505980de1cac22a505780d2042c0be8086a0ab0024002800109c2117c220814120a7219c828c8d90fa9413e22a904d8c861934386504b81360e4a824c8ef1201411e10c821b0e19411627a84a6a08713f407650418b8e135a81fc7010e0e153a81ec4df0a1940ee08580690312021281cc10b00d2062c23e8086a06f05fc09c5035830215fa452c8f7114940ce0b59031823604c2817c5c709b5082606980e10409080e10480d5040540b63518764a0571c3c38f8740a053039c102502780d20434044502580d211fc044502391ee21f22a9c09d09e6127a2a6c5530e061532810c1d103fe08043c9860f0ec9407e3a783d511fa23fc426501d8b661d1c24386932037162c80cc74f1132405e48588faa02b1d1c34984870cf1404e3a7881d11be240a808c6fd0d46403e2e38764a01b1d1c2d984870b21402e39a876d11d240264858908a00f04ac0d350058e2e1cda801c6eb0649400610e82e104c1) (q (ReplayFast.packedGroup 6 0x1fc924c0090881491e0c190fea44722b43584eb989ba3ad427184e51d723aec0ee9222a48b20540df811506c1490e0138234a35f0a3401d91aea483411c11e523fa26a01fa91ec40f08a9474e07d846b23a546de0df91b6a43703ec162828b243548ee37b882aa473013487f52378802110a91ac289015948ce1ef836ca4631c9c3bc522f8236056a15dc1bf022a44ca15bc2bb0ec20ada916c40f08e210da915c87d0a1148a60298107056602b2913c69b0ec948963bb82eb079d488e17580eca4430f441b7521f8f9e050290ec40f086d486e107803d235f09d48d7807aa4331a7415e521790460bf286fc2c5041e437c13a52158e9e21541eb4413882a104c386521380a60ad426780b0a3e3070c45c51e180f647568759102a3a71394285502b8f0240aa8e8c7850e4e178c3bc51bd80f646de3d787cf226546d641b882aa35b042c8d0c17d2337012c87f518f90f6238289cc80920a2051a896c15f2205447e3978362a23b1cbc1ad43618fa6051a1acc3590e0a0d8288dd11f0885205e40b911190860ea2876c4f121d944360479110847f019411f476f8e861dba827c06f209d430608191d2a167139c8e8479780ce1e5a825c1b9221940de07e91bca017138c88d490b8592463a483c4f12341241616991b69207019c89c49018e8644b247fc743201523f604c904a91f301a48f048f780de47520a0c1b9028123be27091ac91cf023c8da48e5859a447246fc743218123763a190b291b7015c81b407f80c201fa03dc06100f501f6030807c81030184040467d8e8a19f233cc7450cf119ee3a2867a8cef1d1433b46758e8a19d22c7c7470b1d162e3a3858a849b019412640a3811e028a13ac09304e9067e048819e8887019c221448b812a122a220c0670881111e0338446888b019c222425380ca094a127c065049d09460328250828f018c0a3414380c6050a0a2c063028904fe031813e891302542444279812609e2246c09509191dae3a1876a8b231d1c2c8458d8e8e16323b6c7430ed91dc63a1877084ef024c13b408580d6021246cc17323e1234e47788e4918323bc460483b91de20ea3eec8ef0fb9216647f88588fdb23fc3f6479b91ce1e6a3ffc8e70ffd22e647b919a8f2b23dc3ca486f91ee234a42bc8f710dd215642b8854906b215c41a482190ae20823f9c8570fe51f8642b87e0916f22e445b48a191722282448c8b9112121ee45c887a8fe322e43f8404791be011a466c8df1199230e46f88c290f3237c43c486d91be21b237bc90b0ded1036485840c918f242c46348bd921622f2424c84911b922be42488ae910f212444348ad915a236a400c8ad100122a646c88a8912f236444b47f991b21fe23ccc8f90f31217647c885c8ffb23e43fe474f920e1d3a470c9050e9d216647e874e8f4f240c3a7479f92021d3a37bc8e10ded103642c840c808f1e9c02340198f3e00623cdc79b00311e663cc80188f2b1e5400c50e380ca438a881c11500c6440a908c105009243fa8adc06d22b5420604d9080a0ff026c83f449f813a127a05ac097016902c604b80b084b301b412c44a1813a1282252c09d09490986036826084bb01b412e425b80da096a12fc06d04bd0a1e04d828688ab01bc22a415b80d6056a043c069010d0236034808c815f025c05740ad812e02b2059c0970165022603480888e831c3c3a050078132401a0d3c099034d483e0269026a073013c81c500180da4002906c06b039a05cc0ad50ef839a01ac0b590eea41718b401b47b38f66239c4138300a41320c440ec8df1039481e3c78616a40b0e6c15c520380d607340b8815aa4031a8c15c42fb859203fc1e982faa28f01ac0e68171228d44f6024806b227947fe13182fca2eb0704032833122e921063e98840a3fb17dc8fdc5190b5147e635c88458f061dfa1fdc8ad10890fce1fd875707e521de4248876a3ef01348364085809602128fac033087147ce334836ea3e301b40e6834502b547be10a91ed85d247ae036864b04b547a60e680eca3cf05b42a847c9889a1542067c0cf0f92236445485d49027204c13c51e585ca1b4a2c4c069009a02222c2c5890b0a1eb28f1c10703fd47863328088a3bf15141b151dd8f92033a89ec1772279476e026903aa3b315ec31051d7804e00848eac4790111444688880a2a28f056c00f9146810b05b404251d388c2142a432c0930f391f1e06787c711ce21948d351a9a1fa1eba3e1c0cf23521f0a8e8c061012a1e8c8d551cf8fc6218a8e6c0590269438e16690e2a397218c438c8f910e1472604d82d901d9128e04e84a2a38f018406787c311ee1ebc03f8007047d471618680eca387033c3e187c711ee239c3d7886500fa002422044a7813a129a430c86111ee470643e850ea37f01b416d80eca37b119c2845137a26e07ba8dbc1c1012246da8ddc5f9207946e6198880aa36f0454198879ca34b469425351b58076028a8d9c17303fd1f2e06787cb236322b446d86b2a35f44d440a51ab89be018420391aaa35b01848d5c4610885468e8d180cea35323dc43e850aa34f01842308444a34b00a407651a38f8e44d403f47cd8f9a033a8d0c7690bb1467e3b483ac828301840af8140a2ff18048bf519da26a22028cdc7c3019d466614482fca32f11d42a7423f847e093a8cac73f06e1238e47f88e30ded464e0308265007a) (ReplayFast.packedGroup 6 0x844339827505ee0be453a4e27839e489427584df1b71388e04d82e301d934860ae8115037e02446904d23a0ce154c34d86889a43073c91282050bc60f3c16182dd1b96388c6918d2102064d52711ce1326ad132e19683df0e16063438281730a9e3a242a8817f03120c8426582e704b1132e19683871b820de41c281cf070e489403784f90dfe4b4494782dd184640b401c8e431a4e132c3b286130409132e03784f925a20b0c0ae80fb0996388c133807b0f5e1ee440888871c8208441398289051602cc77e8f011dfe12a48e94e239e063c347838ef30ce609a490d44cb9e36132c2a94405822a370208cc70b031a1c140b9854f0aa201bc27c817f0232101270fc0fd1dc9308e9148053039e40b2202c1cf1c5236fc16e92d082330cb40e783df0e16063438281730a9e4894744855109f205fc0c4815d0dfe0c4c1ce8ebb05860b9c1718e251b7e389c6928e3b04ce03ec10286130c1e0de41c387651c3e101403d81190f61101601e803f1c46484c7174119812608440328c2300f61ebc88091290c661c7431a83371072238c08c879907fe101422a84711c5d133e2078055099e10e2816c6ff040a184c30780ad205a02ba78dc5db04093aee1ef8e8f839e3a2e1e785e304093a26385818d0e0a05cc2a785cb0aa205fc0c4815d07be073c19680d701de041c08783cf0bda1ddc1c2838706423a247458dbf087a38c47138e351a4a11ac162828d007601f43d7881104e6084412c8e249d170cb49ab808f1d1e3a2c7268ec1058a0a340df8115226643cc3e884eb22564d6475a4e8f811e3aec7208e8f037e045416593549d77023c162828d1d76393c693846b007601f43d787b70f72204441488871e36096471f4ebb837e045489990f30fa2139426f912b1d764d6613b866d20cd4d5e6e48ddd1b82375c04982c5037e04549aac4e521e7018c8794f1b84ce3c6478d828d042209ca78cd1d305fa12a4256828d0aa63c5274bcf19051a3a5c17e8eff04ce441c785535380b608ea86ec05b006d3a5e107828f04e53a266988e951c523a4c6e58e971d12390c030846b011e00ec27282d1037e43729a8c7850ef14d3e085818b010d4d36314872d0e194d2e184839b0d464d2605482bca68f0b14107828b04e94cd607580d904b600840444e3989e64cd2718ce371c7214c47185115837244540a253458cee0e74138838c85630ac408480b0a687421c4275341875e0c6c1c6533fa0121daa99ec2471f4904e63c68764826704e400f8132a6771fb4459533985c60f3a99bc6990ec94cd620b8454a6671fcc0d8443b87321a843b244318862008c21d53318e1e1e243b2532f882210ca996c89111c14cae28a8526a65317342d786048cf323ec4638678a64f054c992c72f0aa94c8e397835ca6431e3c310531f862a0e7c19b467b8f4e233433d531d89324aba98dc72f02a60d7298cc6f5064d4c5e1409060a62b155c30b5313873a0e3a988c5c50932168a987c7f111c14c3683d8732a6170c4c19353098b9a163a983c091012a4c1696a93038a2a4c0644e92ff911a149297ec7910ec922d645988b511164bee47685250dd21cca97cc5190b49471618291c4a2db07848b652f787321d9296ac5b125a94bd636380eca5db4bb42d252f3a2be0f5a978c1e10c394bbe410829ca5db0df43b252eb8e4e1df2974c8cd0f4d4b9e1408688a5cb17b43be52e385020e32970c6b90ef54b7e10b8286a5bb23b44655157a2ae1cca96dc1e107f14b662dd8091011e06be0f581aea5af23b439952d58a2a1642969c06510d244848739127001e093a968c097020e03b2967c01f04694b363b0876309a14b2e2e285a8a5930154057502f8946129c208902ea58f015c11d4e1381fa03c407d8e12a58b110c8d4807ea5870b241e983a8a583189c34352bf81ea12c402180a2a57b00fc22e8443257746a403e52b98b86171c0d3801f015d4ade02480aea407048c90145eb8bd64ad628c85a28b3b1674803461f8af6186630f87550c314ace0869025809e4092958c1c5066204fa8d7c0fb04ce0b3410891aea55f14642e185db0b454ab60ad85350335482e07b8043096a028a86fc28b21bd46ce08791b28daf1b5c3b24ff78c5e482a7facff709c613b47fa4ff79ffa13847fb52ab8c621c32954c10f03fd4a9e07381fea54b178c30b4349867e0d24951c41b08321c32950c86b0881204e04982cf10254a7e8958278a53b43a41275175866245d43ea824c87d30fc41f48764a5371b143bc529985ba043c1f08310a52f14542c55295841a464c874824ca52711dc04352918f220fda947c60f04094a362388454a517138c45c5289a0920ca2943c10921b54a1603581d901d94a0e1f28764a5031c9c3c285e30ef949fe235807d24fb1ee4443850ea36707348d9527b83b6056a8d9c3eb236549e634d868ca4ef0434923527582ee450400f90fea4e71a64938c6b90d15491e0259246a4df16bc3cf526d85be0c42935c4e50f8547a603591e8a4d316040cf52678f0e1dea932c3cf06360e4a931c3b301d949860ee9042a4bf189c346525d8c06142292dc4010881496635d80eca4af104c21b504385d6410a92ac6990d19494e23e808aa4a31ebc3e782baa49f00d411d42b5864a430c42683d485670ad41598764a43f487c3d7524b91721f343d7886b249549362358080a497))) (q (ReplayFast.packedGroup 6 0x4f8e3d4825890eb122c35788ad10e94f862c3819ea33f072416b919ea7bf018c0e39148a7bb041c05653db8a36107c38653d98b3e154a9ebc2cd04a54f560e28146a7a7041404453cf849e4f3c40653d184ea206c9e7c8490d5d4e0e9c186aea79b4bcc39c53cba7861c329e4c56f0c2d4f1e0fe861ca78b4b4481753c389ee19fc20f84a0a783233433a489f919a227a9dfd02f20814d061cb9340a77b01b412d802d01d94eee05093a4a7730e5c3b253b78d7e1c943bc53b58e5e1c3282ec79320b94ece025808aa763054c397939127594ebe37486eb26f14dc639483bb26e14eb628c85a31c7215529d5c1cf1c454ea6397854aa74f16bc2e6858aa74b06cc84a8526a3eb007c8fa53a3873e0f5a9d0c0550169497e04e809b24bd4e7e7cd8fab0ce63eca9cec03b22194a7694e807e8f5b1c7431287aca1971c94865539b805a09629ccc57126ad4e3e2e3938ea72f07ec1fe52718d3249c29cac6a50ed94e4e42c88eb0e714e462bb854e9c8b39140d48dcca71f1a7c9bd538d8e2e45629c5c327271320d447a8732a70f421c1935385812e026c97482b6a70722b48a453819ca206a46e25333a6661d3a9bfc5c30401383e147828b1c1d4df66fc828d1ed5253e116894ea6f7027404b84d6a5f716dc2ad88e10f3e224497d509f8aba427a9bcc52526ef0c9c9bac83511254dce01d807aa6e31e1c3be536f8c821c329b6c57926d71e249ab5369812e007404d802d26cf08ec15f536586d64d5a9b1c2bf25d30074016823a8cef4ba433b53618a3217b42d55271813a026c938535f8a2a173480e4fe59fca39629aec5cd0b194d6e04e809923f54d6601d807d22ee239a9abc7210e814d56475888b0a494a36469890ea4530e6c18583fca4371454909d2ff0f3d46be9968522a1ab1ae43714ef99bee06a477c502d8e4215e43c687409fcb06a46e74fdf85c2087412d4fd5a1d604fa7e8c2db1e453e868618859052e0caa7b8c7430d2a1a9c86a4f298ea2088e11182250e193c9e386822507253c9604982c522913c8e10a825a9e43019410687949e3f103c9464f1d821e0fac1884f1b8c6e111278cc4a1094e3c562e292f89e1b025427488b89e170b4c0e491269e1303ec07e8f709e0f058c0a24f038bfa175a780c7190ed93bfe0878efd839e03b2772c10f1d8b07440764ebb9fbe119c7f24eb98d321a1a74bc10b24713a3e0268086921324244744d7380d635ca745c05b24ad3a2671180ed01320e4a721c4ad09563742717c3750e42073c7174e41a576110271dcdd902c636fa719c68f0d36127a717c2070ae21e2c6cdc36d0e8135ce037854c899713ec3bc42f7820e375a08cc3df065a0db40c4817f070e0bdc693815d031206340bf81730e161c142a785511d120cb40e783df244a0464265870909f201bc7118d2305ee34940e784f900de388c19683df244a35cc69d81bf022a44cc3e88871225634bc6a182d10ce613ac245801704f135ce69d84ad1a79348616e831085ef1c24382870b031a05cc2a8832d039e0f7c2a7922509f201bc7448e2302fe04642658d23087a172c0ae803b01e20bdc6908e33095a35cc03e846b1c6d35ce3dc888701e208147188e3b0bf211ac27285089a430bdc0b9817f1c690bde08c80f10076073c382870b031a05cc2a8854f09f201bc7448e23065a0f7c1c3817f02ba0bdc6908d73095a137c6cd82c305ce0b7471787af0f6e1ee44088829110e08142fc850908d63a5c7904e2f80f601f42358f2104ce3c2a6cdc3df0e16063438281731d1e153a6bdc855114535ce17b80f100761c240e783df244a13e40378e23070e132c6918f271e4a11ac03e87b70f7220a44438e8b1e2a0b4407882e705ba3c1c78e82671e313486196815d031a05fc385870502e6153c2a88e8902320bdc38481cf07be489427c806f1c460e1c2658d23039e489410285e31e463c5c79483cf0ce60b9c16e8f09235e3c7a611c8b711c1132e0e78f1a85ef03c4030808f039e13e40378e2307be489438481bf022a44cc3e890510fc6067c2c08d2305ee132c74582c305ba47747e884eb1fa9132e01d80f1022a06fc89990510f6a01f404784ca85ef03c401d8115037e44cc82887b500fa023c17b84cb88d63adc7468ec505a235ca17bc03b01e204540df913320a21ed403d826904ce3a148838e748233073c382870b031a05cc2a8854f09f201bc7448e23065a0f7c1c3922502fe06240ae8119099602440df81151a424b4416182f7184635cc6bd80fb21e613ac7604d7b80de073c27c92d105ba3a4a6b9c0fd09be43ca611c2f70e0a1c2c0c681730aa20cb40e783df0a9e13e40378e891c46132c08c81bf022a057489987d10fc6067c2c0817f03120e1c6908709039e489427c806f1c46348c96882dd05ce0b0c04b815d022a06fc89990510f6a02446118d7301f63ae48794d739f423dbc7e880fd23250bde19681cf07be1c2c0c6870502e6153c912855109f201bc7448e230e12132c08c81bf022a057489987d10fc6067c2c08d230d1e05fc0c483871a424b4416e82e7058644ac3e982f71b2a36146bd821104e6308c1458d6885ef01bc0e784f925a20b7417382c3037e02440318e23065a0f7c912818905ee35cc6c08d9b0422389e339827885ef01bc0e784f925a20b9c1618e2307be48940c48e27224e040c6be8d871b72) (q (ReplayFast.packedGroup 6 0x1432a39c8af0ba951c6106824ca8df1c042aa546d906a0caaa35c7050aa943168628326a8d303ec13382c728cf22e487987af000a01eaa32c46719ed518e31b93faa8c3084411f5129859a44a294ac2652529517e48490cea8bb0a4480b545b84c6501aa2cc161037207baa13d11721413cfe39494269e7b3cfc2308f3ca88b3d0c2308f44929351044a454258e5e5092962c6eb064d3cde86190a0929325240378eb3258a3cda725ce4b1cba06a46e9494988ae252422e84612889252603484571a7a252479b545790ce44848289127001a44ca136c83122a609b2a2ac7070e021542a29c1eb131d4bf61cd92fca8a30b4c8dc544f9f2e09947df544d8c6e3efaa25c79127715126861832aa88b2524756544388ba3f72a20c025003604daa1fc7cf027d38c60af8e30a87b0e1c386543b8e261daaa17c4990d0d507e2dd8604a6cb0cc41699114a67f101c24450f5837e43d2962c0290036115c21b482d905a23aa693cd291a3606a469352bd81c2034c0ae82071a95367e4a88d9e9ff716dc3024fd9a15e14a248ec017000e4b123d6c3150d2a1eb2304c609004a006c7fd81348c1324742ba86090052006c7ec84371e6d3f667ec891d0af2248a7fdc57912393f6648e80e101a6009400d815d0e7e3eee09a82011a953cde0378f371d5311842338ea89e6f01bc0348eeb9a72116469b4d4b80d601a4a1b495188c2119c7ec494b8f5e43f422049498052006c21b491d929224cc4a8894b1f762474036801b004e352c11d8eeb1db23d6c1f582691f453bae13282671e6e0fac7b9495192a23baa4a5c9491f76254448e894b2886038406982070036009c76c826504763cda4a5c0e101a6081c012801b12324cfc4a54fbb929224740348025003604d469f4951929201a448e860900de115c7dd943b12a24af485e806f00da01ac2308ffb1dd23ef41ef94411fd201e44eec3311279254607080d300de01b400d8027040e4d9423089dd1f7a254448c536588ae01bc03492bd8052006c6d98459086e36ba7fdc06f00da11844ee94411f793eee03780691b7611847fd49dd80de01ac2308ee902be3d2a4a5c1351cc1252648e86091ae650ec1b48949129525ce8c987af049622e24a4c06f00da006c0138f55129211847de895184ca08ec7c8494980da01a46bf866312e524764a489510f1a4d9485e891d288925464a88fbb0cd227727ddc06b00d20da4104819892a319a44a842b5862a0ad24a8c9510c1201bc034802900363eec22f846b08ca10dc6d54fbb92c6091c33189a89f3f100495e49518c1225447aac669134525be7aa82691f3d2546037806d00d2117c2358d788c1301bc0368069287a18241b48951129225bca0f8d7d1f76118c3348996a84701bc0358550a83f19a44d1855913b13b9e91d8324929325247738eeb8cd2250a773c559128d25be7738eeb0cc625bc2ac89c69dd718cc123896f0ab225a2773c6630cd2507a4b9c973048e278a4a8d43d0c120da4a179423287e25424dfc26304ca36624a8c06d1f7e006c013823b0cc601a44a88f9704ca36d24a8c93d137e2542712d19105f926fe070806f00d63bac7fc83310c6e3fac9128ffe8c131824499494181ca0384037806b1dce17da304d43f287a0db407080d3040e1c84a1180690036009c11d8e25137e3cdc6da806d00d609944a48941267e182445988bb2186215419383d70626511e1ce83629e6f01ac0348ed31ada057c79749bf8cd226fa712c01b004a3b6409a8e249db301b403580691afe3b640af8f36a87f50f4a11806d004a006c1b5943f288a04d47435445804a006c09a8e25125e249c2ac94438cd2248a712c06d00d63894036806902c634b2a1fd43d06ce0daca1f891d923a199c4eec9bf125e249c2ac8922937f26fc2b0855d133926fe4df8567132d247648e944312de15744e3824712d125be4b7824713b9510e4a4855d128d50fea1180691b6a50f4a11943f06d601ac012801b026a38daa20c663123950fe1b3836b01c2034c012801b0cc624740af813504023982a17d4231ae5247648c942f123950f6a118d7328770394070806f00d64d5c3c085f70e423b9e28c85509a970384069806b02ba352c773816302ca50ec7644ee79a96057407080d300d63b9c0af943b1e81352e0ae80e101a6352ca1dc20728731e349ab4d4ba87201ac0348da302c2352aa1bd4371a6550e60348d54a86f395c0af8e2aa27344e41295435804a006c09a533f929207b44a048b1a67e22c2a19c39f11ba0f54a18c8551225508e39f9422a85f091c49a542d85420c42a15c3b528530e5c1fc495b845a256aa13c06d00d60f14a12c31b06c5508e2ba806f00da01a4014801b004e10dc11d8fe11f5a36847ee8f7d08ba09944a1542184ce09947b4541f92c6091c4d4541d847e506e00b8446a833006ca0bc02704755056036806b07760d62a09c599093d50463ae9366a81f1204046540d8f6a219c230940b88825026004807ca58706ec9615407858e08fa3cbc797049d5016383870b044d500e143940186364ffe1cc838ea7fb100422d8440a7f708349fcc2d5049d4fde284923fa47e22029fac049020a021a929c04f24a54fce42f8872a7e313ec22a53ef8ca23c8a94dc78325354fb607480d902ea081a9f5c0d901ae1ddc36953e98822127a9f3c7290ef54f9616580f5224d) (ReplayFast.packedGroup 6 0x1fbc843888d116b4c64292405f826e017ca4c43a191da1fba02fc389013a1e443c18789051209ec0d180ed040a52a4037806d00d2017c4c389f913e607ac72888b51cb234a472e8ffb1caa394c0e483a104ca03ec8a15499813a52643b254c78e861c4c8ab54bd80d601bc2aa549984fa526401b54a9a95217f43018e629907320c3008d168cf31d1433c54b783a61552a55c36f19c552a675f85ff1cbd308e0f58c229c63059471853bb8b7e4eea9d2c5bf27494fde07e93f690eb13ac43a547b80b610e2956c1db2559204e0e08812a823014409b540f81fa533283fc4f720fd1e8e27687a2a81b1d64a08537d81fa5032707ce0f26f94ec628c93b0a7cb023c9f253e182060c02785c0651e153c0e2718f02a7a70b3c1d6517585a645d2860c4e5218142ce07e90b2a76f1c24a7653a1821e539a821c09720854dfe0e5937ea7331a74a555309808251ea3ccc0650f31427e2d8909ea60f070c9f04f1b89de3c6a947c1d1251d3bfe16e8efea5df16bc9845275859e09ca805c1012015242e07f890a920f0724483490385a2240a914c21f29d1489602d94c6a127137ca5e50818316503a838c1d7296d40b60eb949a9f971e449144fc9873e23727e3c1dd24493f062d893069edf043493a4f39821a23da473c0f111cd3c5e1cb90709e271e1ca7a4f118c8a52a2787c78b273138463c193b69c0701249e94dff86d640b22cec1d70b3937e634090809beb1e048494d85847a1704a7d42b18d421a7c15880d901650ac635086990d3e128401180b4816337946f780b0847b1a646c2823d011e025435082b1046e37f2158c6a11c2108f63508d8529f612a40478093056203646f284a1006a008c11e42b18562361404780930d4208dc6fa423d847a37d67088df285631a84a7d84a9056237be010802311f30a1c07584a0856327b415886910e8a025404988f91bde2792158c2b10d423db46c294fb095202dc06280c3011e0a1c11e80eb05ca0b6425084171c2237fc6fd8e051a3a37c46fa84610c6e099c3cb42b185621a847b68d8529f612a43a98091011e00d410b84a109ee13cc7088dff1bf6381468e8e031bc637c423083890c6e1dfc6fc89e50ed226c633289b09c1718dc3cb4d8585623c447878107020a035c35094fb095236122c8c6f10b21361605b8003012a024c9d080b50042014c1438fcb1ec63f1c6c28fc91e72382c233923f20153c46a7d84a91e1e036425080230d4202d2787d4fb09521a840594ef58b4a1c2c1c94e11929a382e116895c9bcb035c06c8287006a1282158c9ed0d22023c04987450562379470582290e9e4bbca804e0b8dbe024c04a8f63011e382ca7d86a109523f0477a81051c213bd60478093012a382c05880491c233614134894c9bcb0ac43508f6d1bca035c1438021042e1b7c04a808f1c2253ec25480b49bcb1a847b682b11bca1b7c11b808f012a38466fe8e091c22098c4a64de789fa0b940764de5a9f612a40594d959b2a35a41338f6e9b2b098c1328d94856353ec350874509521d8434880b70022000c0628091012a023c04984f50942128c01a80230822107c20b859f047a37946f38ef51e223c4c05882b1020a3c5c7878d5308b209a403f87af21fa110c6f7c6250cf53796048808f1eda0a1c06b82e305ca02c41c78def1bd6379438286370cc22792a81d089064d5406350895ca9ff1c141c654fd842a0962a7dc69f136953e618d835aa793176c9e454f7a75243baa7ac3bb27cd53ce2bb854ca9e30b6c12f54ef8062007c11d51c3a386000c0088e40a4cf1c9c93354ed871e0e541cc9080a9d7007c0198436a9d30cf412e54e787d60812a72c69f0861538e10a825ca9c322e4a6fc011088138ce7198688a9bb03ec3cb54db8e160d7a717d0eb00f924761ef8e2e85f70a2c17d4797923a1e5aa6cc4fd03ba1ddc2fb53d784224f5aa6bc7270a3217b42a554d58bda4be2a69c057026d28e62da8a38a9a3043c30c507387260a8483954cf8e5e15141af504380d2041482154cd88d6180c28754cb841a0b4c12652b7820a4adaa64c04b023605b409854c785424602a62c0f709ca4432a61c70d082653063158036a97f1e4437154bd880612ac24454bb879e0e5c1c954b98c924fc283fc6831e313db610e907e92df25bc1338f6ca81f042ca0754b789ea167c2fb54b582464502a59c6a106214dfe9bf81a686af02740358357069e1ea4386841f006d52c6011812ea95f07641e754ad842a0982a55c281057152a638086fb0e0e1ea4a53c2db04b546268c4819e90bb0154056442988ca12d402180f709c210049fe88632242217444084290aba1422a52c091022a06fc87c47a38122019c0e187a327f9528e20084e124161efca50d1210881527e027847f010d5276086940e925f24bc037806b0ab624dc2a685cb0c114fe631b93f8a8b70834a2d4c239846182aa4dc59f034d5266037806b292f1bf4a4ac6f90aa9523e0dc948ea9271e0c3bc54918b8a069a704c08f012a3822a47c0ff21e55236381870b06c5522e07080d303fd2006400823287c70f8c9dc5489838e44caa43c1c528a152162e284d69edb09947b6548380de006c013823b192d490e00d92428f33024c1088798a9030cb40a2547f8e561552a3ec727127151ee14880a2a8f31cbc1b854779a5a18dc6a1528387da4a0aa3ac7cd110e)))) (q (q (ReplayFast.packedGroup 6 0x45bc1ed4b31963a2cb45858b2b162e156c59890ce96332c645cf8bbf17855516a2488ea977f2efcaa28515274e228c42a81eb07b555165de953f83d64d568be90ce977f2f745df855b0e722cc628a935496332c845978b0f1662423c58c55158a2a4e9a847c515274e1c4c84755018e4e4a6aa54c2a101d20364072827d04f6419c04e86630cd218c48a1946f8e424cec2bc8133011a01749d5c03706461474386533b8e421d042a6854b0e16401c9ff8343079d450e38f929a9c8f13dc24780e901b203941cc8e551c8e0ecc8339143054a136c254801f267610da9ced5150a4d4cee191801f054a0e6413d82890dc24acc3328e630eca3f7c9ff95072739450e15284db076609f4833809d006e069c2179142a60b4c64293514384f61b841cc93310eca1bf437f86f90df619ac9ff8661079e0d449924e55a5361e0ca984e4787324cc41d9827d20ce027424286e30ea21e0c3c782051c8e136c0558e55006d3a661ce945e9cc70f3c28e815726493956191827b1caa4ffc1e78e630242046c9924e6382ae396628e812c9cab0c8c04f819d2a0e401c091946f1131391e26393530581391602f83b3013a12a425380290066008c09b933b1caa0bb4152830d0542471481795470eaa1d6c7238e5907864eac1b7953f07e22bbc7228e629cb306d42538033004604dc208841d005209f413d9067013a0a249ff94030e0a09643be8e9106de54fc72c8e989c8f129c20f82a1005202748e2830d054a0bb420e95451c8e0e148a14fe583d6398a723c4a70066008c09b8411083a00a413e827b20ce500c7238b0b17262e2c5d1954915c9391e13e827b04b206d404e848505123a447234e63a1424d0c1ed4e47a60a39645e38aef073e3f947234e5983d639647288e5b1b86398c72f8e5d1ca6011407b84e300ce5402982cb1d29522c5c59693050b9a398c0d48ddaaa974e1c42755498b9a50caaa2c71f2a89551e2538411054a136a72ac27d00be129c011823b1ca9551638683850ef93a4613d8e9101d954661e495349cab017c83383b3094e00a420e84110066008c09b933b073209f4a8c82c10992027413d80a901da54cc72a553f963a52a456490c5165554ce1cc878f2a761d949d595329cab0e6416080a91caa3a469d581cd28d64ffa72ac1b504fa09ec254950b03be0f0c12c836f2a7e39545488e911cfe098c7354e5583d6398c72e8e5b1caa394c72f84e300ce1164163954382061f0aaa0c5cd28bd542e13e839904f60764a01953506de54fca858e99978e2bbc1cf8e98aa7f0fc458e55398aae152aa8cd3310992546299dc05f094e00cc208841f083a0ecc8338485051206741c58389034e06d40e59539054a0a848178e6585da12a426d875b0e1a39945858b93171607ac1ed884d0e4e226c9778ba29ccb00cc0118137267639945d592d5113a421c850872f15dd399636d8e64a6772c74a549304a12b0f6c8af87349ccb52a40f5933b212a370c72e8e631cca396472880f7008a019c27682d7221954e602f827d073254e475dd53f0581368e75d8da2a60b4c1458b553f894e54f6011823aaa73017c2538033034e072c0e98389071606740118137083e10741d9839920ce121404f84c92a6a54eca4a87510f12226638687112a7254f45d18b9311322e2aa9ec1b10fde1fac476909125aa2eac5db94a90e6554e658e8b2d2a722c5aa9dc78f0c3922660d7889925dd423e8478734aa734bbc44c81b0aa6b1e0c3be95318df21d92a4ad4950ec90ece1cc827b0f220c2ca9784a7005200cc0119531076654d416055378c8e4792a9ac27d04750ece185952f013a02a426480ed25fa0ecca99c6ff27fd54c61c481a703960fe2a97c4f7297d04e63878138a0f741ec39c405f8b8a017c97c490992121ccaa96c6250d4e19f2a95c42f09b5431618a90c5200954a6488876caa4f4bcc802405f87da017aa90c8ed219d0fb63c783eca9f7310c61b8769188953b606980a929d953d60e580eca99b0c2ca5f43ed8b4217142488495013a0e640d2827d0eca5334a4c80370152187426d810f2a41017e02f83ed29ea53eaa92c79f2a47421c85054f584fa06943ab85c50922125404e89d929e9548602d82c0aa3f08a4195551d90b24572a8dc7452a231e7c33d90870de60c9a88ac06322294e766038c2d00ca4e721f6c05f07da53ea33dc7450cf5539e2ac855b16bd450e390870c9267079c50f43f19d3e395c3008ea287db171426d8491092a069413e83ed228654421f6c5c509b61d5c2488495013a539c13e81a50b8a136c210819d092a02742179507006e034c1f69505130e42540f58e630bfa397a1f6c06b00d21d5ca8c83ed07e2352c0c88932aa3308ec16055178a5254569ba832aaa2725244cb5143813a10bc8a155118eae0274a73c4370036016ca739498aa1f155ca6b5095aa1a4254294550d83d606b299dc1eb0c164cec0d6550b83d6395aa84c71f0ef9541e08e8136aa0b072c102550185a64432a7dc05f0b4217142488495013a0e640d2827d0eca5334a7ad49929db00dca74c4db00b6539e18682c0a99b1be4a5e539d988630fc61b8c2d17ca138c07b81c905a64e7202fc5c50922125404e80ab0152017c4ec949984f6068c076405f80be5262641cc830bfa180c6425499813a069413e9143938200da02fc2a9054a0a9c0d2805e9ff7) (q (ReplayFast.packedGroup 6 0x54d43be85991e2b1c1478b4e9184e2017c2648399090a3c543c1913124ca3a4297fc833106a22443a786ed0a4d4bf6a8788989d23384497e8b9f0a321c9ca9c8e90a5fb4bf45ce8b3116d94bf63a292fd16621a4ca928af4a5fb543c73252658f061c3c38f950926621de41c28597279544c61e287290ef93c56138805f0992121428c8f1516da2e8c5cf8b310e861a4c5ce867b0e561b9c2a586630aae455c5d04f158a3209ec138805f0992121475d85570a9615349d487050df21c8439594af27fe166497b878f1e2a44c45eb855b178544c63a28b310d262f4c97d8bc09e2b2e142ad8b7c9d773a44390933b2aba152c21885790266080c75d8e4716522d745e1842503d6396a75dc203160e2df40f5873f1cad3a467328e4711322f5a723c7451c8d399644c8b8496631a4c5984e478d264bfa44cd3af2ab1132620b84f309410fb63538f00818b027427b82eb0181017e02f80c50742558c1cc809d07da1d5426482bd057e0c14a7788991c8e398c07481d5094e41d4a9e4e63834e4992723c38d07220c84ac3823a91330e646f683c91132069c94d8705072537b6a7f877c98cb37b46324de986360f0c1c643ed818a0fb407484a7083a0e6402f90671bd237b60ea81d91bd751ac1c94de9873203a4253841d20ce31961c683910e0a52da1f6c39900be03141d083ed07220e4c37f832106364bdc3c183cf01d60c14253953d0571318e389871917a50fb61cc805f018a0e8483381a700660c8c253838d01d6395473143a187321e4418582b9057a54bc26482b3094e1bfc0199061071a07540d340c580be17141cc8ef5034603140d085a1074201ac03780e307da0e3499283ce87db0e642e28ef500de01ac2d0946a8743027402f84910b8a0e6477a81a3018a068458c81a5033a4cc424a91c501820fb415c82bd01ae0864a69809f2a0a0e341e0836f07e22f1c5e281b10742433a416c31510592c661cc878f2a76185c97b86ff0df20e3444c806b00da034c07181ff079e245e0c6835e9133471406082eb0dc50fb68e2803701560af20d0c5c509220e6404e92fd06164d2c37e86ff05720af42d2838d0156068c1d8941701d903161cc85c50922017c04e95190f0654d41e392f70dfa1be4a5e80c1a38a4d24076405f818a017c06095630b8e391ca9980a9205d031602f80c12ac6171c13d953b1c8e072c9e240c187da3c5205bc72b0e19017e0d0891720ce017c05b8e470182129c0549130816f02dc00880c50122023c25484c9098637ac6f68de908b2142ca50888081830684ac489172ac6419c1cc827b00be02dc00880c50182030c048808f013a121472393312a8e129c07680330046107420f84112a3204dc26d82a716321d446318385039e2262631c4a70066008c09b83992ac6027413d80ed2662318ca8581de98c7129c20e956320ce02747484b198dc64bdc8f2864b18d231ac6378c6118ca18cc631845904c64b4c22141a1922e53a448b9589071209f413d8271090a52543aa875b0992130c73280330342129c27b877f0dc60bb41508b190066558c833809d0cc619a4841946e9ccb52542649589122e562cac383890716558c13e805f0182024404e8289034e00dc75d82a1083e107426184c920ce12147324ebb81d209f41cc8ebaa92b245cac395072b12562c1c4838b2ac6419c1cc827b00be0244047809d090a391c9989535094e03b420e841f03a652543a88898ab13245c1d954e981aa562248bcf15034a1714248849504fa0e6402f809d122e00dca4c80ab29d153dea7b854cab2307ac0f28a4a965f55143994afd965e07ac57e558f81d20f3a986d30d0c095636393870cab17072c1029589834e036401984a6ab0f007c0119585834e03a42535583873604e2ac0c11d025d55fe3c09508aafb25244d749ad929226b24bec94912f955ee1cf9526aaf31c846ff9067217a152c2a6851b0a3a129c074815aaaef0e6413d956325361df425383850792107420f84110e1a3a243ad80a909b552c601994b0aaeb0c5419455638052558aab9c70f0f161d92ab8c51b006d55be5e0855f0cca2d4aab6c15329e555ae8be8732aad3067496a556786ee323aab2c71b073e1db2ab1c0e5094d55868e286e2aabf1cac330555d8ae21c842a5459191f619ec8488590aa93171c82e5521aa42243aa94c5730a9548ee2ad855f16a9233e18a923b2141228638c86a72a5a2284466839d2a51228628a87450c4a1c64a9688cb119e234c45083132a924b52aadc1d30246069aaacc73311d622d6861888b1169555e37a852495fb0e741e28afd105f20bc85055558e865472aa9c3cf27fd4bfe33d92ff0f3d55461d79402aa9f54e429252ff8de24bfa5decbdd177a1d0c80c554daa2a14542ad9300a58b21643cf88eb210e4b1439a5549833a4ffaa9fc1eb036552a698781b2a60715649819514a6ab15e4099532da65a149a80cd0192a294cee39085750a9545be1e1835c9c8b4cec2bc8bbe9af70e749ff4bbf883a00cc38787210aaa4f6c18d815a9663189433d405f80be09c424283b31c8a123c27b8e470eaa1d6c2e384c909861b8c17694a92a022c6658c8b31177e2e845d1953f17252efe5df8bab178e2f1428a90cf11d623d4861889b11922154193858b07aa1bcc3b4867c977f2efc0f59355176e14541ed8d7b274d2efe5ed81eb0ab6) (ReplayFast.packedGroup 6 0x4b5c99952fb93d64beaa0bcb87014206cc0f0861d278b2f345e353678e8a1d5c3c78ef5033a4ccc05092fb979a2df2978cac7214f1d1447c951c93d74c548ab482181d603644c045978c4a1a9c33a40b1816227ac2df80b1816203145cf82710e8a2db455988f901421d3c410829d034308b454440b18b2e03140d08def016204dc9788791214d4a2618a9288a5e309c4242874511f25442853c485214d45b61cb831b075e0e3a853d01115862f645c1874301421d3c4708ddb180e1fcc43d93b9036612fc2e18601178540465618697170523e634a86931559165e062901111f22cac06288f9202206846f781370b2e2f5a808cde50f122c642508035050e391e16c82e50dc52c663c480eb13030c444f4459784e212142cb89810b860bfa4c0c271090a2604998838325f126065e28b8516321e3c8b68e468b2f1214138874503d626043ad8597163240443498b310e9e1fcc33181b301422b02808cb87155a0f6434a8add0cf60c6c39186230e192c663a28ba7158a2e1457ec74f01421fcc0d9498183d617e40588de525f20e0ca8293311b862b140508b8491f312141388bcd113223e42e182ff178523e62ab82710992121497c85a1070623e42a586f90eca1e3c5e148f985fe1e3c3b286f90a950bfe597951a834300c401988f8818b0e6417f85ad15fa06843c195352a324bdc37e86f90b4a1de41c480c50b7e27020d0cafd09220bfc2d68399013a260477a81a303422c64748c5bf16d716ec5c9498185fe16ec5b58afd013a0bfc2d683991222125413e94ed09223a445c989810f1e552480894cd0c2e1be42b792f92972526403585549d230e6499889cb17325264a99498196d62bf404e82ff0b5a0e64488849504fa53b42488b930f1e3a4480886172a761bfc37c85a50aae07841c481a3293207fc03589cf130215ec0c6835d2af631964a4896296d716fc17f4b118b7e16ec2e08b6a961f0bb43714b0580a602ba57ec2ff15cf16fc4f5c5c116d90bfe1cc809d00be0bfc4f593310b320e441c9832106362b9c57e9143094200a401191c504760ae257ed4fb297a0f3a573c0d501d2128401180af26cd27ae4f5839900be0bfca7d84c915fa1e0c7088ded226249941ce83c928de2b9c3a28b0516e22c445cc869325f52c165878745160a2c3434987152a1e455a587c74507323194349874f203e20d458782ed15c60ae418a93c498cb2daca0b8ad8962707ac90a4afd93d62e7c02f89eb07320bfca5e8ba10e8a0e64a7d94b709922bf4582869310b223ac5898713073253fc3994afd8e8a0e6457e878f0b863a4437f838d073a2db4349874f10aa4bc41eb4afd8e8a0e64a7d94b709922bf463286930e9e21644758b0f214e2b8a587c83510aa0e640f581af07b60c4c1768b0f064931965b98b6b15b207acabd855718c92bf63a294b709920c6c57e831b16e62dac38981af11ea551c3994afd8d261d3c42c81af11d6433c5cd49eb8732017c17f94fb099227ac3c18ded24ca0f24a37946b25fa2bf2a35c39900be0bfca7d89eb0f0637b41e4946b28df02742e18e55094200a48e282bd25a254eaa35c9eb05fe017c1cc878324ca44c43a2946f174e51aca928af2a8df51bc5e6c55b113127ae17f805f13d652541cc94bd29f652dc2648bcd0b863a4477a86ff03460e341e7955117ad2f365e694ff113152563a2839900be0bfca5e94fb296e1324a4a878f0b863a4477a86ff033a068c1c683cf2aa22e9c3a787f325e206b2aa8c8992a8f155c9d454958732017c17f94bd292953fe2ab93a918cb31942a583cf29fd542e349951c93d70e6417f805f297a27aaa7dc0d701d60c1425082bd004602baa5ec791061627a415c82bd0942014c92754b78e16168483043d9873e20ba0d7c7f310aa07ac1cc9061071a06741ce81af07b2027c17682bca92b0bfc02f89eb178651be597874507321d3c41a832b064e08a418982bf20c2027c0ce9332965f1a4c5be49eb85fe0e645978bd71652156c4f54b2f85fe017c597946b96562e9c3a292fb873207ac3a788550fe654340d9819d013e0e4415e839d25f52e9e3498b84965f0bfc02f8745174e156c1cc89eb93d60bb45878b2ea5f70bb41ec4ba7960e1a4c97d4b0f84520ae2573cba7172e2b9c587941783d6543ca9354038e2a1cd257ecafd17994e269c490a0a75f1c54a1349eb8ab64ebc4f54b2fa75e2cba9e2c22906494d263f9933baa1a4b5e0ce92f89d231e3c2e192f693d7156c0f5956a93d313dc37149118a4206942d242ff87323a44932830b0f22017c264891113d62e7c5ec8b8313da27a417f8af70e36509c5eb81390b2e4284419889125ae1c84a9c52d78a52109499d8b5c922309c402f84850e8a24445b6869310b219ec59888eb0dce2e743318735174124461cc8e9124ca0c2c3c8827d04f609c402f848525ae04e42cc95510cc64d245c38add17021c6c48852d787323a44932830b04fa09ec138805f26924b5a17fc3d104fa09ec1cc8289013a0ebca0183f50b320d9497b8133188630ec61b8c3129f613b40e482c905fe13dc0779498a6931a4c24286790d4a533296bc791170a2e1c38992d7284e2b7296bc3af28060fe41fa819d03c20d940d68a330fde158c96b491184e21a9ca9688cb11a2233484387f312221db41ce83f903c206b4850819d2aa22b72932c791076a))) (q (ReplayFast.packedGroup 6 0x1e3c3c485bf170a2f6c5db935f05fd228624285bf094613dca6684a5006603a40758399053609c43a289112a161cc42df8e6516ee157c4508b390cca2e02488cb8711322cc42af8bd50cca2d82480c4a70046171c81793c7015912fe01193dc8563171c30b429d833a0c4c1c9429b834e398c1c840b181621d4c3ac875f0d421a7c14d829d22620ac45cf93c117410a7614d8b9f053a02c434f829b0d2212143a28ba316da2e842e0946c853b0a6c058869f0d222e8c5b687130b82240214dc0b10d3e13243af87590ea60a74158829b25fa2f5a158c71f2a12450c3bc84a127861074a1e85a4853716fc3a280b10ea60a74898869f0562361435087610ebe1a443cf9087097e0a6ca4c44bfa26252da14ec0b1053a1a7c350875f0d2216fc5c18bd9158602843a192d686f34ddc294429d93d60de405886a10d3e0ac46c287610ebe1a4414dc0a10b7a1d1448884850f4e2384999881d10f21fc40ce84bf0366169477a81b7020210741388f6d1bde1284598829b053a04dc26e945b1b8d27ae058869f0ebe1d4c34889eb0b7e1d1424287a7119a165c9b3871325f527ae34f8b8686f302c4350869f06f21d143af87530d222b1c55689eb0cc62b124f5c5bd0f3e421ca5b94bd0e2627aa1bcc48506f1429e18d9341075e1c8c1b38f6d06b50de63a2869f0d421a445568ac706f22b024e0c02122b50de62de9416818b1c8c1b3835a816302c44e08379018a2e7c2e2878325da1a9470890a724cb12145598695173a2e84312940325ba19d2903c55f11311eb6a6a837d0ef90de64e080b1018a121493283790f59233e38e88ce8f5b17143c19131240e2ca457b8bd721425424861839d109a55641eb43798b7e17143c191311c224b6ca84933106f20df42d285132a1e1d145548b270f5a2b22a87c78322623844a888745296e2b04553882b0c4a53ee18a871d0ded4b6e3c192da90f72f4c57c862510f64282976c783108a1de438186f925d94b6e3a285bf2a1e2b14a7d8af8a14f5424998837d29a92dae1ce90be93834b6c05885c50922031404e8b6b2a7627040f08ab32a922a224e0d53b0f1e27048538b0a96d74b6c0628485174656245b58b9f0e862acc34a946d8f4e23342cb946cab13031496d8ba316d62e7c5598ba10e861a54a8e558786361cb41af557b90aa45c23eec84f0fba05a2ab5c51927514c2e08792a7062120b64169004a5b702c406292db240e4c2aaacc1e103d618745e1530b8b8a4c2c5eb92f116514c2e2e295510f1e185ca9d81e10aae2b0c54d822d261555465618bc303d62a6caa4c22d22e24d0c1955547826630aaa76c51926931cbc0a9854ea40f16fc2e288990aae156c9038bc2a14f0e5ca2593c7214d4c2e2df832b2a2e20cc21087f109b6027c0d950a78dfe07d484280ed297e0ec485352db818a02c4a7692db0e8a16fc2e2848526924c2c34a879f0f4e421c466933ba1422be457d85970cc62bd2985cac7154e4c2c1ec81e103d6187455d52db8e8a16fc2e28491013a4d2499d930b0d2a1e7c3a790870fe6551c1cb916d075e4cc40ce81a313e606b484292daaa8f29cca99c22d06554cee2e293490636121499d95118e8a16fc34a874f0fe61e7c843832b064e1bcc33d8271051e0a2c0d8901f033a0e741ca533b8b8a2b1499d8abb0ae2185a99dc5bf2676421c44683270dea14942ac90b4a67716fc2e287ef26754d263a285bf0f1e1e443c48b2b178a2b1434a93490e9d53b606280b129da54442e2950f8b7e543ca7f5511818a02c4a7685bf0b8a52f4a87d315113153b63c794ed29ff1d142df88990ab62bbc55d94fba1421a5482454ed8f1e52f62df8bcd1132157c2b18b531496146439781532721429e172838c89831c7c3bc40b1818a02c42608b9f0f0644c49e088f90e8a38443c1848516da2e745d085c1214d4f0670888f90e8a2db45ce8ae50b821c748ac44c1816249943c191310992031426092fd0b7e40445618b8315ee2f5c05090a1163220d4250874f0066008c05a81371811130606280b10f0644c4264848525fa130243dd3c11061130647c87450b7e1d3c470883510f616fca4c94b70142130421290a115f219a456a54b7a1422a9aa4cd0a115b94bf62df92fca4cb0e5c93250a78c4a1e9c38f88cd0ef21a9433a40b195ce02c45cf80b1018a429aa4ac6a50dc5429e8538ba3090a23e43a287a7119a165c5d0946d8cc62e72853d0a7174524063a2915881630314058890128d951be808848515862e0c0508bd917ae1d0c470887b098210943348b5ca8db40445618b8301422f643a1874f266620d40ce90a115ee0c6c1c9876325f151aea36874ea82f1e9c4668596920302c40628900a6172aa456292f1872e04e258cc0d91631240647c87450e9e20d448092f10ec616649858392a5e342ec3a288f911c2224443d874f0fe61214978941701424ccc25f81b3033a078477a85a50c3a0e5c289841d0a4a128430180d916322f12a0bc74511f21e9c4668485170e165c9b3cb850cc62e02978c74f0fe61d5c3c787910f123bd40ce933301422c24a868b7ea1771d1447c87a7119a12145638ac50b2e42ea480c74511f2238443d874f106a1fcc24290a125e21d8c2e1859907220e4c1ce831b154e2bec56e8aef1202028425f860103654bc647c92f10e8a1d3c3f99367282e1c4c97d80a125af) (q (ReplayFast.packedGroup 6 0x16b414d82710cf618945ce43b38d262db21d0c70f06361c8c386405f80be0a743d28ba101621a7c1d08901053a0ecc27b84a7006a00cc465839701ce0ec417281a70721232e1439341108a1d1446543b381621a7c1d08901053a52fc18388450e8a0ecc465cae50e2e1cd44758ab30d2a21621d9d34122da0a1c01880352b090e8634f83b307411e9602f829d0162128c25280eb09ee00d401980c1050e13dc06088f901d20e5c3a281a707260c4c5c585b52145030635094cc80bf017c14e8b0a80bf017c14e80b111c603045d087832262384457288e30e2e1e943529264908b16d42dd8b888f4b1a7c3c1884516620e744f482ed0f4a1cd202fc0b111961e3c14e874517162e8c5d0805f13d6171c30b85570b6a531a4f5cb8b16da16cca8e405f853a1a443a686930d2a017c5b6498186360e5215ac39f0569232e058829d11961a7c3a2906717162e8c5d08b0b172617342d789810e26455c3b785690aca0e7c51e8b432ada2b924c0c69500bf017c55948cb97162e8c5d08b9316da16bc3499554904345f485c44bf8b2e4394722429d853a1e0c058906716ee208414e887b0f0602c44c0869f0182232c2e3953b03c212fc94d89e90e220bb4594909517ad232e058882111962f5c5e68bc290430a74410887b8f0602c41da89eb0efe03045de4821816221ec14e8bbf0d3e171c060953b104212fa5dfc29d0162128c27b91d110f52ef627b84a290f70a743c180b120ce21ec5bbc71f2a12450c1e484a716eb10745de487b81620a744c080c113d620843c191311c22121459886a529fe21ec34a8ac49663129c20880350d3e1e0cab1809d108a1de41e383c90e0a0a1c07694e90dc60e4c084876309b5030634f87830162558c04e83991fe64bdc72a95352a321be41e39577018127ae3c18397076a1dfc6f684f70d8e3bd425348218d3e1e0c4104981853a02c4471d50109450bfe2d885bd16ed0a76058906705fe1d84350869f094612940758035050e1d7c14e953b083a00cc07488e3268207ec0d3815b1bd5238e019829a853b0bfc058869f0d2212144c0829d17b21d0c5da901917850a7605882ff0d3e129425184f713d6198c35080eb006a0a1c20887610d221214471874513023aec3348d850a2a0a745e08b5b084a15648d748e38d3e1d8425284a320ce198c07480eb130200cc2428bbf11c527ae05882ff0d3e2604348848513d62f645da8b75178527ae24280b105fe1a443b086a10d3e2cc44f5500384b21982598cb31130255524f5c485094603ac07484a5006600d414389eb05352efe6ff8bbe977b2efc2bc854a975f20d48014b75a11e2ef2465c5b10b6e2eba14ec5150e8a189435387190b2e0a74465890d11a62dd43b64ff38b5a017a6c2cbab169636145d94ebb96ee2df45c085cd0e320a744868e4496f716c42de8b7a9223016c21b48e3922209c414d429d8c4a14543a2889b1192238c96a829d2a59391635387190ed5361635384250a0a3fca598cbb70b622cc25bac39d06260e324c0c5b10b7a16dc5ba42ff9c8a0bfc05889810b7e36143988bd9214e240475d8bc2a14f16fca374ef5806a0a1a75dcbb5090a4c0c5ae85752af136162df848517b21d0c6c289010946129480880eb006a1e7c14390872682428457b4d859b0a2f5a4c0c2ff016239144c088e12aa22ca2470cb1911c2128a732c1eb07b126065eb85bf17b21d0c2428e6517b2361444c878f130139962df84a3094a404407580e9006a00cc3cf8287210e0a6c850875d15ee0c6c39793da9c8b121405885bf00be128c27b94cd0732129401980eb01d20a6c13881a7083a419c75d85572a724ea438295529b0b2ed4aa68bc2853b09c414e48e18b8e3914a9d48a19cce39ec31b8e7085ff16fc05882ff00be238448088a1090a39946c286950b7e1d1447d88c70f3e421c59890a7267536162df84851b0a2cc2732c5bf158e1d1434a879f210e2f6c54f90a7045a55d457d48a1914224061cb8791013a171c480944b2a7603ac074952f0dfe0f84845838d034e398e0188286914316fc24288a113d537be2ad8aee9143121445049eb8e8a16fc56386950f3e23ec843909121422bec5dc956922d9238647085bf05fe017c05889eb1bde1e3c2e386172a76155c7228745158a2edc34a921a9c8b2c6425fc4a7097e40ba6f7c5bf0e8a12145988d850d2a23ec46385970cd2198c5d98bc126062d6a6c2cab915764c0c85a4b318e8a2f145628bb70d2a40624f5c8e10b7e0bfc02f80b10e8a419c5ed8bb9158e2c6428a8695094e1e7c20e888d0e42553a470c0b10b7e0bfc02f848511c216fc59889eb11431d14450869511f6531c463855b0b2e55ba598c5bf0cf227ae44c89818b8e4c52470c7450b7e1d5c3c794ff063619e4450869511f6238484887f1130209c41c9819d25aa06b458b81eb175526062df951a91432ae4aa68aba8cf316fc9e242ff8e8a16fc058809d0946129407580e909ee00d401981a705fe0a1c47c879f210e23b44468679072e52fc845839307c20c4c37f83292896172430c85570a4a1ba428a8733217608b4546467981d20364075829b0eae260217fc0b1094a00cc25184f701d203ac2df9067090a0e64a66829b04e2228417f89e905da391433c4911970e2cc45ea46798e8a2e9c5c28bdb16562edc33c8515203a1da480f42ff890a) (ReplayFast.packedGroup 6 0x2672aeac6bd2b961b8aae0c6bd0d114be62ed92f8a31f11542fb85548a471adc34444bd8a0a16dc29184bd0dda463a7e2c09d2b813d9e2fb90711c2b07741c74e0d9c1a3f1470a828f1ee538367b3828b052238327b3ce01051a3d9a305c5b70c15574e06880dd062157461ad92fd06ed573ea3493b58a324ed2ae6d1fd0b4d571e07595c6ab970b6416f8688ab930e7447f50f781ce43daae3c0d9062157168b68372ab87074c091815aa59f00c496755c1882200daadfc49f09ea153271bce611a7e057c71b55bd8d62212442355bba266003445c55b986160b027fac4e91fe956de3398274ab6b107424f55b3928235caad8c15321924c8cad7c2e704b556b617586d2ab5713e422a55a986c60dba98fc71b263d569e24a84d09e7b3cf46aa51b5aaea46d498f44a393d2128aad2c9491736250aad1c72f2671568639694690e19508634b829e90eb19cc43a4b9b9736358ca108f5084d708b4135559f8a5614cc8235469863a51a2acec33f0e19566e0748454ab3314bc3864d8d81ae03643694b9b97363632a34c31f006d2e664a4894296830ba412d4a279732289c2b48b409733158c2ad8a2896af0194a344b478b7214143054a2d96ae28b45a38b9896432c843538b1eab2f14cc2a38192973709a41318d7496d31cbc28e831f0e192d665b48b5917352f260a993490a9a146c22a4bbb829e064a3b8c7711e022eec2e68bc8a1931cbc864559582a60d62ac9c72f0e160d6aac5d3270afd2da65b48ba90ab22f3a5acc55f0ab62d626c6cf9d284236328e1c0672385562641d890eab0b047c090870caaf703640748206aa4317bc2d250a5a14a5592931c24720f140be108881296e32a5c1238bc88f4b2dc43d28b7baa4250ea1d8c3b124c51e965bd87a48053006c014806900de10e4241448fa08240bc2479044a6cf14542d89366aaf3154493d854aaaef035c06a83ceaadf0b741e75569878a432aab1c3c5250155662bd93209c23178c70855578ade4c82aa9c3b525014a963c292a4aaa3459c286554f8b9618629b3d36711f55536438887e96e355342d885b316e155365c785bd16f155261e386c70ef51dfe2f3877ea1770f1c85d838caa731e441fc54c18e561c34314c6292981511e09d94468ff7221c3fd458d8a2a02c647588e911364024058858c96ef1e4447488f3201222dc8638605073a07845bb49098e262422a9ac15d06e9234e18a871b11a554be34f84da816f146c31480b6aa3b040c285551b8f061df2a8cc7830ef554463c193e6aa1f040c1659016a1371e0c84d550da6ea149a773c3151dcd469604e91a4aa171e7c851888d2aad22c64588604aa071f144389092aa033f24852d0a52ae9238634f93308edf23843b74f279e4e2dbaa7fc7190edd53a6123863aa99b1e046fa84fd2a11531e2f9844b0a99227e44f8674a97b55d4a37c22d14fd51b61168a82a023042c04648f991f24042a1ec54f0aa213e42fb542780a204d29e3c31526bd2d1e2b38b46a78b1a941ce8df4a78307b49d4d57b0e9d4e1e28d870ca6ef121496a5367a12216329afd377213d4d767b6934586820e3299cc39326720e3a25fc7430c4a12fc46984850a2616a2178c2f905e2477299dc2f528654c6642c890d0ed543961da90e497bb1d0c3a28bdca62b13d42505143842e450a42dc56311311e563ca885b08554c4e1b2931aa607172c3be48798e4e429a291c559084a141429184bd10f2223a97ec153223d40669a08f6d075e4062806c51520194bee59985b916814bb628a935c96af2d5c51652dd8ab6157c2b18a2896af15742b08b5697372e6c2b28b48a5b72e6c2b48a4294830bd41ea4a2d949e28b42ac8a409247252449152d7a35e0e32932c38f0722026c8d7521b8132026c1c851af86420c8c01b517d85a64a52872c391071e026c38290e49e2b3c548535157876a0fda8a1c2d9050d43963c383b521160e4485dc2e50ef542d61c68df90e19429e3c383b50ef9425698c858ca11f189435393451e01406639794f89fe708b41924f719eda0e4277ac31b078a0e3a75dc31b078a0e3272ac22d2ae937b642683da9bd707ac5c881b29b0b0a4419544c18f0213025dfc19d22d92ef69c986e50dde4e2a5d8c1e703592e463f787f3210e1d3c3778326971b16eca864b8983ca0f625bbc37307ed2dd62dd85b517612dce03c816896df0e4c1c782e3050d2cc6384838c96330c54a8181b09203016421a48e18f3e1bac9c348cb95de227638b942690f708b4548467b86360f041c644a58b8216ec5bf441f83d64e8a14ec5cd113a243c97780b1a18e0674989405f853a2e7c33d84a500be0a74058887b0cc60e5c34f81390b5a121446540b18cf6129402f829d0162198c34f878911c2211458c84a7083a107c1d089012a120e743a28b0b15662a2434a89eb85ea407a480cba316162e745728ab311c70e7c7b848cb95661a54471467b894a1a7c02f87890e1e3fcc97b44a580be0a74058867b0946129401984f70cc603ac06083970766450c074809d090a2e8c471890111960e740d3908a92032e342d98b6e91c71d145d194171739232e353859721ca3c0233dc0b1094603ac02f914301d2129420e841f07420f3c8338033006a0a7433d828716321d841c6870516e91e965c885b316e519ee1d98663228603a407587890e1e1214350839925ee))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec45e882aacc7047481656618b7e428ab2fc2e727c5597620e859b094d596e111828686971c3433087a90695596613e9060acaf35ac2318f8e86970b9c1a58258acab119c7e743bf89fa0efab29c7270bea1df270ac1d71c29594628c95b4ac9f17142d1564d862e0c9ab25c06101f60b148ee56498a5e4f8ab23c72f02a61542a1dc5cd287559162e181a6ac871d7c3b182bca7e7100c24593f30855148e3138522a0cb0a4407a9064ac83209c17e563f823a04842d2563d8d6e4b02128c2d304a1382e2778e0aac7703c403f5639837604043e656378f0e0ef43be53a3a8624e8ab1ac5bf10b138fe71f8dc6ac67376472781a91cc1392672481a91cb538fe71f81a91ca558c61168aa6935719cc4d5539ba73603b2b0ec03d2c3958be01e807cac5b097c12d83470f5158ae018812eac5313d42cf93e8ac4f13d49f45625843a47aab11c5d5022616040d3562185921fd2b0fc6450e195876134807aac370b4c45c5619807601f23b7c7430edd387627284ef1c39438604982c505164382b0bc20d049d585610e82e104b140c60259030ac27012c09a561197822e742ad8bd2ac1f4b4c2218b258022005c11f4a23ac1e2c940f38a22ac1f07ac0f28a50a4bb117c92e560d88224c52b05c06300ca0ce2902c6a12409582624c92caac0f170c2ef85a4ac0b0ba412f56038bba185aaffc153033157de2df8898aa7303ec712807e957f137c2854ab78e2a1a9c3b54ab189ea127a506c70b0e0a153a505cab1141a156c5054a11956e2afc2ae8a10956315a42b18ab0a9bb27a435d8686a8fb1a9406054798a3a154240bc5c12aa9084e109881704e5514e1cd830b2a714e2602d8fc4a6071a84a2552bd84520b0291ac06b24ca048c01b51b58e3646d28d1c2c729b93f5e91a92749d9301848d14e5d8ca23c7a6aac4ed27f92dde27093fc93ff042c31049fd81360b8407649dd89ce101c2204997824640b24c7c1c7028d25f61b2941492f31ae4344495f873a4c0a495c0fb00fd24863da807c8c13189c97343ef8b6e2f32104cf371219039639080e5041227641f786090ad2156c2ab872f124e01ac034836f0331182607289d928a60394490872f0e4e25e41ec89fe87df03941f7892112be182407180e1125614cc397872712f227fc1e7839f06de3f5a4afc3ef0b961c84495c72f0e561c9c4fe8d7292431c844c743ef81ca009400d873107de24ac490872f06e204d495e492b81ca0fbc4af85cb00de01aca79897c87df257c4ec8949132e277449585cb00de01ac72e94f307dd24ae49585cd28f92776397871113b21ccc47a88550e62039407080d300da01ac034815d03da42c410383db06e235547998ec904ce27724cbc95f0e6203944ec802500362ddc2d681370412265c0ae94791a95265e4a485cb00de01ac5e6892729e6265a5bbcb7712bd3976037806b0e4e53cc4d74b778e22276439987030b9623ac3f685a5033a2e324afc71101ca1cbc5bb938912bd2dde4ec87110e6623cc45b8b96938f13bc10695f09333121434348ab8d0612821fdc3fb11550fbe2e6899881cb039439380e11cba35cc2fb85cb0e561c444ec806b00d2009400d95ff2c060fbc4e389352c0a07844e443ef9ae6172c393872f0e421c441f78927127216dc2ad8733072e2dda1f7c3ef139f01ac03480250036272609b819287df35cc2e587270e2201ac0348025003607844e48137032e0f9c1f749c9ac0a249a1f7c1e10b961c4438086f907de58144e785bb2aaa2dec34886a50d4e1d94afb89c8ac0b16dc2ad930cac072764aff80e11cba034c0358069004a006c0ae8569026a580aaffc0e50e4e038472e8d730bee1c844ec80d300d601a44e585b7288257fc49b855d2c07080471b55ff8e421cbc4bc83150e4e27fc3a18d730df21c1403580690326065c1ef83e707de428c348838f0b2a1d9272ec7270e561cbc39095ff13fb27f44bc89d913fe0384069806f00da01ac012801b135a15dc49b8135040242840f3882b1c42397472990090c6e0cc478055ff93b2155c39795ff12d258062db8898abff1c442ab9388abfb1c9c037806b0a3217b42aa55fb8b7e14a2afcc06d00d61c24380835ea5c70e6497155f78b261a1aafad2e705022cc2973c69d25cd57ce32e8b40a6fb13849be53e185964f829e9c1c127a5455e3c391569feb172c7fa45238d32148aaa4c7832a9121162df8844a0870774821539987324e62984c0f526114a3e083928eaa131e04a8452f98b864be2a2bc7230f160da4af4497380ca25ca2c2c7470b0943b616b90eca6cb01949b2511380c6444a26ac06328ad134e26a875f09a557c631b911b27f157be233803f00f939060af937d08c241440a08015000a3902af6c09121e937b602690b686130c246c2c749052a3e846f6430990b21e7c42690871b0a0f6a181c309060603b2af5c5e30c31542638f877905d65422af4c57d0e8142ee3bd82e521760e4409481a6a5e74bcc39a52f58d8a4bd2a0fc5e725350efe16f8ee4877b0efc1de80eca47707f41fc5157872e455a5cbc1eb283d2d1691d8b450aca2e5aaf3d341075e0a841fc55e5809e022aaf1c097013a1362af0c099013a16a2aefc70b264557763978550a5f71c24380835c966f4bec2db85bd166d576e18d90c8a70f1cbc9c355d99b1a1b8aaebc1cf26712676a8989490ab6) (q (ReplayFast.packedGroup 6 0xac18280310292046ca778c8f023a319c0a58eff18f203e46278113236e312eaf78ce08297313c37c86ff06ba335c12c8ca704ca08348ba414986165c0c182803118961bfc37e8149025a075437c830b0e1e245c03881cb03220dbc1b1825b03ae052c3ad87510c3a1944ac583050062312c37f86fd029204b40ea86f906161c3c48b8071039606441b78363196f199412d4c4b829a53bc61586ff0dfa04b4089891702960c14012802b238a5ad40ae96770066007c0188f212e3210dc26e870f0db619ac6258cb70f5e58bc8c995ef08c232ac3288cf6996f1c3c335863309ba1f3c4378cf5196e114c31986fb0df2400c196813f0192071c0e286b31212342c23094649a171c3c5af4cb78c66340465b8f9f0ca2342a67ad1010f9e099495893fb225233d41c48cc4989718cc62f8c532d6657bc32887af1896440413293faae33245c01e84dd022600cc00f8031060a0a2422b847500fa1ebc3d887b90f9e221c28584a908721b6c332825b2e32317c62a8c4b0c6e5acab8cd719195652242558cb509ea32bab8cc7fd007a099410682329e43245c01e811302960c14012802b238a5ad40ae8033003e00c462c97190f5e1f3cb8e84751a0a522468984f50cca343412d8095080e3c84658571d89ba0184387843719f61b6c3358d150c663e7c68284f309f219446868d131962071c16a8f0cae33245c019801f0e1e58bc8c98457196210dc335865119f65c5622e8d04ad6b03f407c8c81031a33820a5c15d2cee245c03894ef02260c2c64e803d29560cb40a5819718b65ad409f90510f6a5c4c03e80fd1a215c4e48b8033003e115c21b8cfd08ce3442b5ac32d019202ec0e2929519e20d0465954ab8e1e52aab3bc91700e2009401586f90dfa0c2c2ab97032cee0534b5a91c4ae071c3cb81527f81fa49fa48bc01f061a0c2cb89891701123ce4240814d2d3d245e5ff830b061a007cb899717029600cc01886f90dfe0c14b8a89172e3a10da48bc9172e2a0c2c186830517f2007cb899717029600c437c86ff0db6301427297192e3b199412d835f2e3705fc5f25719803e5c4cb8b814b17ce0cb40ae81130e1e19ac319971917f61004221886720a2050ab8cc14b004a00ac37c86ff0ca20d8c2298efe922f5c54185830d003e5c4cb8b814b00661be437f870f08ae10dc3358bf908b211945fd8c010ca2245ab8ac30b061a007cb89971702962f9c19694ef17da057408980330e1e2facb8a8457086e19ac36d81b9027e2fe43198c050fae11648738bfb0ca22fbc16a820d04a55c565f5830b2e2e0cb4186801f2e2605740898be5023604745f38be9037e04fc3ec88872e295c5e387836f17e95c5600f97132e2a040428886031802061c5fa57158066007c254843917f212d40578be2ae2743fcb855711a2ce142ab87c75d057e5034488570d9fbe3f4415f570b8e1e0ddc5fa540d806a008ca06521d80aa4872b84c75b0862016c26b8411086d5c1e26d8c1519ee132447384ad19f15c160ae81332e070ddc619570181fa58bcaf78c94adff43cc26a96fd802a1102b7dc4e31c815be683081d507195bde0f98618adeb1c2434094baa6031454980858aade7079c0f28a70ade317dcae680ecaddf0434b76c18f01195bae0278088add3043404644c38986164cb1356e7804200d421b4ee78e2e3b9a4f7c69313dd5b9604e809b01320e441ca87630e1616a29d1d3a31f91227e2438693113e162aae6c0df01b6027404c95ccadc70e5c47e4b138b762c4a9c0d3811c795b860f28e50adbf1efcb6ed12113b95b6e18d88fc9ac3026c04c8d1f8636418268ecd611a3a0a2c68f4d61851a0a3c6b04c238b76308ab6cc09d01364952b6bd121088558e64359638adab026c04c91cf872e0e42194d1cf260d09b61368328ada738e426b56d18d424cc2b67c7450d26170442c56cd87320a9416e839303aa03b2932c037034a4992b65c28107324e6415f8109015d5b261c5870cad8f17b491856c586320c9ab61cfdf1e221a22b60c5bb10b15afe3ad87510ae61882b5ed17711cd5aee2308c96ad7315bc95256b789261a1ab5ac54f09f21542b59cc5918aa314c07e8f9eac6f1bec37c875d0ea21d642a2844d089658dc07690852baa0fd4ad686e2ad6311e42a856af88961542b56cfdf07195aae1ef8fc6ad5303f407d8cd0ab531be437f870f1dfe0fac8df95a8ad4f151424156a581fa3382b51c717222e55d2927c05b249e10da43dc87b157506860d08ab2918b1eac46256a1809a08ec10b82370eba1d64701920f05795a7e37c86fd0aa15a763ae875908f23ce470182bcad371d6c3a88616a35346a44ee569985024d02b4bc46908d633eab4ac2c7049d5a4e00b824ead2302a4160568f898e10e2b46c47119b15a2e07e95eead1312a48fa5687842e4e22b39c02f2ce5570637d87592b815a1602f85a2ad071c5c97956818be64a6ab3fcba129ce2f12b3dc55f2cf559f65a994e7168559ee2b28b92acf31be437e81d1039a153a5cacb950ad228fa526c55b0ac62932b3bc6f90dfa05442a781d1032559d637f875d11f9508e37c86fd284559ce3ad8759003a027426b8438ace310c45fc566f8eb61d440fc8620acdb114c2a6566b8e5a0d8ab34c69d0c4e1a22a74c71d29d145568aa826a9e2b07440e58f14accf0e2c2ce90b4accb0c5438e82471fe6) (ReplayFast.packedGroup 6 0x306c07893592c321ebc3fe8389190206a463747fd895203c4047806119de3204ac581bb03524d8c6378683205a345468982d709e222e20c0c18102fe05ac4028137003601643fe48058df21bfc1ae9615189e304c66b8ca701e20cc48be47fd8eb61d440e78e23040a306c30b80f126b213d4ac545018d421d7443a8229057e05243ad870f0512115c36d866b0c66140468a87fd196201b4328821d1a0a117467d843109ae3f1402c8c3e8ffb00f4132820d27f620143fe82328a031c3c22b866b0db621d40a4830b01fa119c2358461122e1404608815d2d4a559a608c70f0cd6464c60886511a0e33741bb8187187530463878ca719660ddc0c38c2c8a031184235846708ae0a243d787b1114a1ef447384a90a0a1404256843119f233f467b84f30aa601bc298814b0b0233fc0da85d4922f18ccb3b8c1f182e05743288c1104ca464c87493fa90eb1c3c3508c6919ea21d448b845708ce1b6c65d866a922f21d407e8c6919ea0a84a0692e918960c1418586a1122e59dc0ae8d0b28123054af787b9110e142c26e84e309c23074a418ee4a8131a846348cf50542503443a8917061659dc685815d01fa016c11d821518221b6c60f84e5245a142c60b88810c6e448489a940911dd342e254947b0952057407e8c15095657bc60c87af0db643f437d8689183e1324272925b182d245e43a8c6919ea0a84a0681490eb61bec18586a105125acc26d8917095a12d467c8d0b26c5559e3879566922f03f448b9358ad6703f402d843909524d640ae96a5a39a5c0a43acc6919ea0a84a06830b0d420a24b5288752e1e016c22b84390952306ca32c0f126b121d6a328cf5054231a43ad870f0d42115c33586db0c66148c65d8c1b1982136c68a845d05a221d4682546598d2306c18596a5051203c4a329358ad4b1c3cb47c15d2d130ddc670546598d2519460d56778e1e0ddc6095465895231a467a82a1281a51949b1958b9a1a12c467d556786ee3362a32c2a10df61a846855363a62a017a67acc9b18d2303c67a80f1061634040ae828926b212a425684b519323254208843900b230aa680c70f2acd33d66348c0f01e2023c350875d057e01843ad870f061a0a2422b866b0db6326c650846708c2139464a8c97290610c432884a909ae322447384f305aa1eec8e481b5117131a61568d0118d233d422b8467243a325267acc691a0233d415682a50d424d8c0558055192a1b6c64586fb0d12328426484e51932475620191d4a6c731a40378d0119ea0ab41528c8b0126312c030875b061a0c1435080af09521b6c9168ca109a2139416884f30f8606d49684c698db634041568c9708c2138467a82a519160c346508c691e4232643398407259212a490fd1630a153c8602a8f2098d30ab41528c8b19420b4435086fb0d12340464b846109c233d4049809718961c3c182830b192a00fc20091d5193231a40368c890c6e5c147cf4c6998d213d477251d589562afc339916390fe21c42454c69993e31a46498eff00be13fa634c0610e1e072445c87af18d134061568c9a99eb0ab407e8c9a98970c141858c4b01f203c463991631819312e38786a1189633d422b86db0cd634041568c9519364874b5d4d0188ae01841448cbb192a326c650843108d611842548c9d192e14c4328922d193e322416a8c0f007253140de8c729977115c3ad86fb05120a84b84868919f6136c65d8d0108c20b4467b97070ca213243dd8cab19f2204410895b699eb312c0a48cf523aa487ca698c38a43f016c150940d087212a40a4830b0512245ca699359180d475664a8c2b236f016409b4f2188225a3a67acc4b055a325402a81491e41312e67a8c4aa2eb2afc64c4cf5855a052467a4f21826e30aa685c6db0d1133d6a088c2a989710840a4875b0d42136c6258c0f29a6301a55fc4ab157d312e0a4870f06160a24625845708ce117433586db1936345468286330542330429182d110eb132443a8d0c989700fc3878c4b1936482c3df913518d301f40ae9566989700fc48b807d0f621ef4a69920b187d245e0ae91652e0521d620184b110e9052e3ae830d0d4247148e4809726c50526387830b29de245c0a4811b023a052c1bb836f02fe061c0ae832d189632746248c6118e6440c3ec9051110e1ed464d80f908d6180cb8096890a21312e0a4870f0616052c1bb817f122e342c63491f5003e00cc21b81490e1e0c2c0a5837702fe115c254836f065a057408d89170226312cb1787af0f721f3c4438143188e3164301851098d3245c185870f02960dbc196814906ee05740bf811d0236342c6258cf518d2314c88190510f6a5a5cb174d0b81fa03e46404cf586161c3c0a5836f065a0ddc0ae814902fe046c48b8113189611a4b1787af0f721f3c4438143188e1b6c62c8c5f09ca503a625c30b0e1e052c1b7832d06ee05740a48187023a046c48b8c712e26316c8ea962e8297245cb5281490266052408d8c4f122e0c2c18694ef191e00f40a580250056471467a8c7902be01c40898033003e06646709719086e336490f8c4a99eb1374099815d0302081467185f924fe33820a5c1490296319e0ae8132829703a40a4811b189e047463394ef191e245c0388025005600c4182814b03ba3bfc6728c79026606646858cf519b1342e07c8033003e10dc2378cdd2df6338267ac917004a))) (q (ReplayFast.packedGroup 6 0xddc09a9205015a282c0c087d11a3a058c14747d19a5e058c61740bd836a03540ae80bd051202b40c0c1811a3a31120c0c1811c1e1f44783828f90360a3c1458de09037377c1468eca8fa30b3c94f87d08303384c617814520a21ed4b1796191be502f640d8181185e051482880bd0f6a3c247b295ef1ec130be0308c371dba3b1c76f8ee11db60b2404884e30f8506060c080bd1e0e30dcb1787af102209d49a382cf1dc506060c08f0904ea30bc40a481b988a206c61e818104e9206e40a881b0fa6221c0a28d491a9a353c08185fd0a2131166c38d831a8e36046a98d8902060b2427195ec987b09d49a382cf1b1d30de07d8e1e817b1f44828912b0f6a58bc05e80fb01fa09d47e14c2fa26a1f4c03e8f07007e3b3a5ddc13717764d041bb4a1180da036c0a484170cba0ba412f81592be6008460f821509f62fa4369869901aa17bc29e85532c5a1d743ad86db1cba0ae405684da9417282c5084c258a921c3260fd469264530760ac8c138e5e153a608ce8d1a7e39dc74a8dd901e2437a5f4c7832ca52b6e7218eac90eb21d475a84b11bad21d625a84ab1ba9052632e82e909f605243a986992ca61b4a0a4c65d05d213ec0a487830da61a3411095f2830306047ae82c91ebd060616282cf1ed5052e07e923f157d0526174865d09f657ccb2982210d1a1b4a024c30b030201240a4970b17d65c6c0c08bf502930524024870f0616052c1bb8189184d052e61981498092052418692472c2605f463c4049830205241858049065a5c5c402814a8a0317bc2a9414b86161c3c024832d06de30ca024c18110ea2f9437c86ff02960c2c0c088752e2e0124b85818706ba14040a4875d0d425044b868255258e060443a86a10eba2f8c15f838903522fa243ac049029230441858adb0091052e0248181061a0c2c0a5808510e9052e60f970a8093052418580490296304cb099702982701240a5830d182602146194c1383c201240a58149032a20160258136829707840c0830b2e1630740cc40498a0207840a486f90eba1c3c37e830b0d420ddc1b783450092064ca08970d0ca21542024d2770a020c2c387836f068a30840dc8341186e0ddc0ae806d02921be437e830d0d42153c2a8814509f21f440a5912b03ae30940d48c07054a01244028c2f04163f5a280c1810a022fbc6539277185914062808c131839307e0bd8bf4983b0c2c0c08c17ae16054cb8b4c138a020c3418580852e0605dc619487582f25c0a280c1490616140443a8adb18230614b094adbae06063c619487590ea5a7a280c8750a02060437c86ff06165c2cb8b8be717f62f8c0ae835f037203cc5f28187180205143ec888717fe245e270860308be143a43ac50103021c3c185887506ee057456d8be717c6023c0798bff0db6301416a891695b7140443a927715b53036011845495b730fc6108065051206e460386db25663ce46228c3900720b5425a94c490eb07840c081490eb61be437f830d06161a841af9717182630cc0259613030a0224671955908e6338426d8cd90c0612d456d480580de025c3ad80491c0611cc01b841709a24ada280c501054a060437c86ff06160d7cb8b8e03090221d4b4f45018a020a9436d8c1103021c3c186830b06ee30349598875100930360ae8be717e22ffc0498101122f139488a487580925a72402c6fb0df21c3c37e86610cd6201489f8be4900b491c0c384828a031b6c15281810df21bf460280491c065a7489f418182921c3c185887503020a94280837706de057419689170682201407c86db181a4a54608c2cd05aa3312606d41118592016280830b0e1e0dbc48b8341100a0cb41bb815d03020a9443a8c7718ea0b3494a80fd1901245e40285010e1e0c2c1bb8917181a061c6134c0d981a024c280870f06160ddc48b817b02ba060443a803d00c203e46088c5103760b3c36d8c5918be1394893913500fa57bc22b846118a6487462a4c1181f221d4606820f06161c3c2808377122e061c0ae8181051206e461b82cf0126018436d8c3f188a13943e29127225644d413a95ef0ce630e47908c3c981b0c2c387850106ee245c0c38181054a30ba48bc80506161c3c280836f06ee0604152887500e2052448b94110325245e196815d02de0d146138c2f186e30b407c82cf25292016185870f0a020ddc0c082a5012e052437f830d031a05cc40281f3122e4182605c4e524fd245e3ad8751034e580ca1195a8900b1404387830b06ee05cc0c6817f06de0cb40c082a510ea0a246208c2f1842083c9d081b5039e3c1c61b87d1225649d2280c18102925044619418190ea00f41858501030203f4402807d0f5e1f3c48b8c13180e1c3c1b7832d2cee05bc8bc8c0b182a303248bc18101fa140443a803d100a01f43d887bd0d421d7411482bf05124d6490584a9095a245c18588050a020a243fe818101fa21d401e807d0f621ef490587af0f9e0524387836f065a304409b816f22f2016463e8c53182b06e40a24c11900a1404144818101fa4d6425684a910ea00f403e87b10f7a482c3d791010d421d7411482bf187230f4218841126c61a0c62284710cca30ecb868c2d04ca518a48bccd919be10441409362900b0c2c38797048ffb04ccb8141818e1e0c2cb47870f06165a2428086a10eba21d411482bf02920c341858289187e060409b802300b2) (q (ReplayFast.packedGroup 6 0x9a401e8f5e9f870f746e64f6f89ca37727b0d1d701b211e401a865108a930be7708dc7058e042c0339081204a37646e884011b9a476c81d8dc5007208341318dd709c2040c5bb94a510c621a46e0912b21ce09341988dcf185e3b8e1c48dc89dc332dc6ee82e90c96096c0108ee0996f1a947b08dbf196e372c7718f6e996f3b8c9598dd109de42046ec93fd10d2439c08591f7011a43fc6e280211f860b6c65b4fc39b8e0b5431b820d04a6373419883eb1b9e073c9544f6f821643fc085949f1ba213bc0348023009a37147b78dc7210202346ec845727fa375c4319121020644ac440850b0a1e12a443a85fd1bb6074427a931513fa19b49a38dc89edf098c61b863710d2439c9fd4f619bae05c40e68f611b964aa47b5c3eb1b993d963b48f02989701a48df91c91b8e312c6e44f619bba13bc0858171293e37442008edd0882448444081cd0206143c2fc82009ebf03f403f4f5d811a3b8e0c48dcc9dc340ec6e64edf8206143a76ec46108be116468d8dd92072374276dc28b23fd235660e8dc7042a040c46a9121115a13bc0338ecb0c663f7c7918dc905ce3c946e781c51b7e0974767c3451b993b2e2308ec789de11124e0c9c101113b0ea7e8dc49d6b0b449e84ea385b20c44140805f1d1b13d4b2e4e4fac2a38861a08dcc9c3f024ca304e1d9b92384e1c48dc09c1f14d46df4e0d84c631c66e28dd7183b18dc27781031b12346c6e68c1d23b637646e1891708be31c44404de18c6e13bc89088070886005c9fc4ddf9bb2363e0c78dcc9b13040c16a82671b0f118470548e584c60a2c4724d838b3e419a685c1b91a15360633686ae9aa70b1c032823f2292405c1058211115a0a246e486af06f60e24336838516dd353e35784a90cda12826a6cdbf1a9315146ed4d47a96a373268ecdc3022206ec9308dce9a2b000c007929c9a1715146df4cf59b7e38ec8dc44c5895213146e781c1038a37044cb8dbe898b13d405d80c90eee56b433686830a16372494f887e87c713841f188d510de448443e84432a3a0ffc00b8401095233d46e843e389ea027403681b50596040c27086af0d6619b43b383e308864484440951d0a1e12a42fc931520e200cc6e081c1036e06fc6e78dc31b7e0b9c1a880ed295e07dc0ad43e3836a301c1ff8401262a41146e885c5098a167c6e081c1036e06fc6e78dc31b7e0b9c1f18351079d33d616584e12c4e4c542cf866d1b8251ec0e081bf1b8a373c6df8cf51b8e18dc13193ce99eb0b2c08184e106a2337e3cc8dcc998b09a46e24cbb87a6373a638d121088931be29a8dd908be375a634cdcd120705dc0bd8d1b08c637623ccc7991b8648340b981231b82070c0e08ddb1b9e0f7c48e95770bc6080a3ccc1b7037a06ec6e08ddb1b9e570c0ae817702f6151468d8dd91ba6118c3cc9121226a502a3ccc53f0a8e301c41387992cbe371a3ccc545071237246e995c302ee346c0bd8dd908c605743cc8ddd1f8e0f441ee8dcb04ce0c023ccc0731e36002495d407389de18dc108809305aa01ac0328c072be2110c133826510c621a4890886b1b96371487387b912060cb4039912718d205740b98f9f00fa370c6e88039036e06f40dd8dc11bb6373c04c81230a8e14fc8238387082600da039c0f900e6370c3cc8113241931a6ae18dc1036e317e8d98dc29897316c22b92b31ba211e46e98e1d0c6e100488d8c4a98b70434628cc450119312e9598dd1021a024c16a80650c6e240c2778401065a451c6e18dcd1ede05dc6e7808d08ae110cb1c8dd691af0b5c27284550a8a14e43198ddb1bb21da40e486b31e0622a446b4c4582ee373261bc637080213bc2234c2f841e09ce1458272983b063c89d4a418c8e4dba51dc471297128b652093431fe5289e5138daf08c23fc2513c45908ba36d23e8ca2d144e4b742b58565147502f63e880bd0cba0ba427d8e3908aa00d420d826124aa0f3436947d1817a07740ec81cf01aa036c036844910360d0460e852d0a3a1f4401b8215186e30ba61ec6030bfa3cc261bcc3721fe04d4a1b8e6b1a663a7c75183f1007a0602617c341185e30de09b8194985f04c475047718eda1c4c3b84c1d817a077440d84751839307e5078697146530462b1856917252eee58e855b161502f636c80bc942314dc296870c941714f42a187a890371974b0247d1804257ca0efc16302ca38820a4cc9b192a12d460740bd83be052432e8e3908ea02f403680db0292105c32e82e904be0564af98021183e08540188e390cd203543e8847917751f461448f1d015a38320efc0bd00da036c0a484170cba0ba412f81592be6008460f832d0416077c0eb85310a7a58b46618cf118e2316c922927483bf02f403680db0292105c32e82e904be0564af98021183e1cbc10a821f041600c427d8be90da619fc3368e390cd21f440ef903b10361c342968a0b02fe1b6c75e8e8d1a7e3b0c7538e951c9e040c27180611025282e81d80d506ee04d41f59205015a304469f8e7704d23a5240dc4752cf11f4603680db0292105c32e82e904be0564af98021183e00c471c866908f2072c5dd93410aee0dda147c3992df10606271927e817b155c508814909f61974174825f183a59441588e39095201b406d841702b257cc0108c1f065a0854105803117d21b4c336866908ae06d406a86db1cba11e45dd81cb017a) (ReplayFast.packedGroup 6 0x39c0ae96131a3605c46e190ff02c200846df8dcd0f46371c1a282588f473764b098d1b02e2370c0b08dbf03a6370406a82d302ca346c0ae949f1ba2023423c8dd31bae04043d15603ac06584e6ec8e3b02ca07346e15603ac26580c6e1561381ce301c0af8dbf1b9a584c6e3834504be0964327852f0f51584eb29815f1b7e14e46e980f9036a01840ec8dcf05ae074c6e08091224e201c89096131e36111c03c9692ac2718dcb0b5603aca607340e581cf1b7e37046e796031b8e584c482565389e258946ed81db1c75589627784f11ba614c46ed56178a72374ab01c15f1b86018cb01961381fa375ab01c1cf1b9e0b5c0e88ddb0ed213c40e58dc1012206d407391dd0f9a210c42486b30c66097c7ef832d27a63722a30c32d2c2a3724168809301ce096410a8dc50042097c0da80d528c202247b084571ba613bcaf8d6ff0202375aa30cd1b209613bca3055a99a3603e46e781b501ce0184ad4832d29fa585412f8dc51b9219443258dd31bba13bc8eb91352c5e56ee2308dd6ab53346c07c8dcf01ce301ca628dc504d2372c36d8ddd05ae562c6e9865104b63f7c6e48a0b0126376c2789114ab1706d416b84ef09aa445404995678022372422386331fbd531668d80f901ce08549f78f231ba618cc3258ddd09de3e7c9a98dd0a25b44b46e054a5ac2a024c6e45483865a0962a31c0fd1d9151863288dd2a8b3166c719965ca8a30b446ee82c51b96192c98a4e4f9c9e3722a11c633234d5036b0a8dc8a817245c44387d8a7fb0b6c7e8825f237237129e7c10f23d1451e26f840309153d760b88dc30202120423f8dd91ba2245c770c4e1110244849fe4e978042096a65bc2c7248105c67ae8dd3196e377492090811bb205c4617c4e11bad05c608590251ba23b846e38cb71bba437c9fe8c2f10d236fc873914702e20cb474b93cf1b893d7623c8f5ca8134a8c22a53cf841a093413192418db6372a7aec10b1eb9239617594b909f600bc07648d79bba13940818633058603ac22688d71b7e018c0e291391b8e0b8432b8dc91e4a22b435786b30ce61da46ea8ddb1a4614c44725139838a018c1989063224e1e74403801304a5418e006800f2271360e08182c305ce0b8c6e38dc9183a38346e2912920c63b6a46bc45111ad23962a285db1b7e167c6e081bf080a16046ec86630fa205748c4913281bb36fc0e38ddb037e370431982111bb24f3c6e782dd1b960bac6ee872b01d6038c06e8c070aa211449208d831baa19cc4728dc5208e00dc094904ea79f0b0c06b81c50662094c4049051028a3c1c0ae80871a3549063198271180e19b4366966911ca49046e242b78c663764161804f00b6346c6e28e3b01fa11acb1787af22020adc6e482e11b8e0994b0b42b79b8a18cc13893cf1b8e0b6c6e582b70516297e1348a5ea7a336fc1a88dce85fb0b1414582fca79f083c1668265049d4dbe6eb84e109c635246e95315821a346c0878dc31bae03bc06b93151b8e4dbc9ac825aa74343ac8c6536f81de043468d8dd7021e370c98a8dc701ae4e846e9936f04b54e860878dc3021a346c6eb80ef1c814dbe077810d1a36375c0878dc3262a371c10f8221006a057c0dc806101b2301c22a8a1108ae282c6ec962f1bb6180c3d787b5226a1f3c45287f923ae05142eb94591b9e0cb43b383d12aed4d6660384e109c6374c5058ddaa62b024c0af81b9059a099494a904b28a20cb427184e51b9a373c6ed8ddd07ba3f1a96ec15d02be4b1e0ad8dbea577370c2bb8dd90326180c2a28ddb09c606f42eb4273858a09ca901c1c7038606f46df8dc11b86480c7eb8d1aa2ff138c8bf529f9b9a441c6e2529d8a62376253cc46514f1316e0268dc504c6372c62d8dcd021a02340c48dc32dde01940278dd1004652e46ee82d51bae36fc0dc808d02ba3764080924708ca180c2728dd509e638e439595ed1b8249dc28484a927b259442a75277910221f43e995baa48f137c04a810108f240940468589011237447218dc5004652e46ee92451b8e019416a82631b9a372cb7781771bb236fc30184650372408a922c4790ca24cd422a523f803a02740688dd50112375c23c86a91ba54876034810d01d947fe0dd82c91171475e04982cf224d46e613291b39b9a0d146e350dd882643728c9c1c522fb37341a28dbe8d5340ec354513f8372383a354c10100ce137c04a86a91b96437cb6e8881224e06f40dc8ddb1b7e245c88dc5351bb11aa608084df2566390c89f86a9037236fc0bc911a8d534acc6e88101080e137c35484432242220455f46a9a566390c3548dd909025bbc6e646a98202101c03384df012a497443f887d10e222e424586a922f31b6c6ee513fa566390c08084df293a446e6ec925d2dba2202874cd8f2275437e16182c5058e0b2c6e48dc72c4a377281dc4591ba2013c22f8dd908ae363c0454ff384c6083416384e100ce040c06c84fd09ee376c6ea80951fe6370c0de91272242277422c845f1ba237646c7949e9fe7025427080671dba2774434912121ce449c12681c703860cb46df92031b813f5e76e8dcb020609a401e807f0f5e43f47eb8dc71b123fca7ebcedd1b96040c134803d00fe1edc41487af21fa3f5c3198ff11fe7377427b89dd1ba93fc66e5826902060b2c7ef82fd051637227ebd1ab1baa13dc7658ddc9f8b042c17b8d1b1dba)))) (q (q (ReplayFast.packedGroup 6 0x38bc6228dc300ee371c03281b505a644b46df81db22fe376a896c0771b8e375c20c90eb85a644e2727c1611bb138be6eb841900ee371c04880c31b82074c0ea8dbf2272373a65bcc451b86375c20c80771b8e32dc0488003001a37040e981d51b7e373c0af8e2f256132de03b8dc71c9e377465b8e4f1bba375c20c815500ee371c0da91c704ce4902727cdd708321e8c6e980771b8e01940da960305aa449c89a95ef00fa374401c922c988b375c20c815500ee371c0da8171039a072c0e78d1b1b7e37042028dcf01220b4c19891c72226099cb018905a2f2372a20cc0fd0202393a0aac6330f46374c0aa8d1b08f205c46e187a31ba6375c03b8dc701d2035422a8e390046103c20c8dd509a6021c04a8e4302ba05446df93651b9e07540ee8dc10b56376c2c38b3482ab18cc3d18dd31bae01dc6e38065036a03a40aa890508aa38e42078dd5012a390c3e1415580ee371c169824b048a373ca3090eb02a9241631987a31ba603a44828c4522073c7c6e84c45ac26375c03b8dc700ca06d401f95ef225a1ebc12387cf117202440068dc1027e074c6df49058f4611d46e947a380ee371c4828dbf03b2373c16981b503a637040488dd7039a370c08081db1bb601943d18d1b08c245fa3d1c9051b7e440c3d18179188928a622c925a8f47375c4828dbf039a370c0ed8ddb0c02376430c87a308be054451451039bae24146df81d31b8202440da80771b8e01940e68dc3020207646e782d303b6376c22b917e8f4724146df81db1bb607643d18dce988b03540464c1590c21112482cdd7120a370c27081011c82346c60a8dd901aa1204b768dcc920b375c2708077120a371a60acdd709c201dc6e38c151b8624160b881cb039e346c6e08dcf01fa241260acdd70202502c0b080771b8e30546229102ac4b0cc4a6555f182ba0232ac5c4ed2b16374aad4c1770119562e27884e91bba375420b94b8a1d743ac04054c58a7236faa30c1cf03b2370c0af8dbea25b584c03b8dc700ca06d488580911b82074c0ea8cf51b9d440e1988dce9e0f03fc07d8e4f9b8605c468d4c45836a07640ea95f11b7d196e07d961c82ab073c0ec81d51b8644b46df40779c9e01dc68d8ecf188901de72780e7180e01dcb0196131bba37341a2825f0cb6592203bc1551c9e07346e180f900c2076c6ed81d91b9e01dc0da807b226a3c1cb0a8dc923ae43b62718dd69e0f3b3c72741559c9e039c07080db180e00f401f8dc51ba2085412d82590e5a0d3c0aa90dc9c9f01dc6df91031bba393c68d8f072c0651848764e4f9b7e03540b88dc32cee393a7b0ce211b9d393e622832d220637746df80d501ce3d846e9958b0c66096c01080351c9e02227b0c0e71ec246f6328825a9e0f440c6ee8dbf00ee06d40738d1b2c0643b407c94c51bb23c1c82887b5010201ec231803d1ba64fbc6e25103acd20354010910321fe363cad45103ac4a346c6df815f237943b66e181cf1b9e07446ed81cb1b82039cb12825b04b259a4319832d1bba440c3eb88ad21d958966e181cf0396087c10e8394a98b346c03b80f902be53146ee9669042a08746e28dc9007a01ec3d787b70f9e20a4b12965f1b9d58960da9678abe3101489954c59a36057cb1295f1007a53146e255f182be01dca3080f9036a57c403d800d1fa957c6b01806100ee06d407c946123c2442c6e082d703aa373aad4cc4502e2301c0ca833d068e56a49519244ab5305c40ca815d1b7e15346e98c45067a0d04ad4821d1fbe59a4319958b1bb9311607382592c2a087c62281dd2b53075c1ca4c4581ce096406a802121fe3d840a894f3011101de06a80e72b5236fcaf880772ca609640108c4521fd594ead4917cabe356a46df80d501ce0574af88d1b21fe00847678258ac2f3764a4e8dcaabe356a46df80e72c0637746e69653068a53f2ad4c0e72be20cb4ad48d1b00ee580c0af80791bba370cb2981cb03a2085479184051bb657cc3198dd3131e13b4b0b55f181aa039c12c8021042a57c40ae90ff1a36580cb298ddcabe3039c12f865101ce097c32595f0acf344cc0ea8404abe3374c07382590042035403b80892c2a372404981b51bba13bc168845702e257c46e155a9ab5218cc0b88dc301aa192c3288ddd1ba6562cb3bc15d02c202342408dd8ab1703548128dd1065a05c46e18dd709de100408084592b16110c6e7886703aa07748288405131e376aad4c0d501ce096c12f8021006a0cb487f808902ba393a8dcc4ef1bb9393e0b88dc3090240949228dd91ba2374c6eb8c1520a62dda03bc1b501ce346c03b8f2304b63f7c12f8dc52ca6372419691b91bba024c1688dbf1b9a0d04ad48dd71b864d6407e81cb080a444a03bcd1b00c206d4319864b0ca237746e984ef00ee36fc0ec81d303b607346e78dc11bb6370c16b8769012203e43e540778c9637743288dd309de346c03b80e704b208546e28dcd1c9e198c1b74e4f9a3637341348dcb07d60f74ad48dc280ef374c6ee8633036a0cb40a287d910d6111422380770022005488982d705a2393c6e7566981ce47aa8decd1b036a08546e2803d2ca659a46e781cf03b207546e18dbf080a03e48de5669843a087c1ce96691b86072c1ca5669843a372468d82152ca6371401e80f900f61edc414965f85f64902b29cdc504d24902b0bc7d910d611123d1cdd901aa) (q (ReplayFast.packedGroup 6 0xac8d7838906f637042c393070fca1fa443b848d212619b46e890731b8a08343cd803d2566346a83fc7750d021c32194c5cb180e52d48a08dc10226049428e85390a76374c386846120fe375419489dca0ff45040198343296a0b0c83f8dcb07ba52bc78c84c106e93c6627b867f1e3141fe16582c51bba41fc6e45109819207243cc83431b9d351e22b85fd09c6221c76f418189e606048814d23a33a3b7a0c0c1811a351e860e381c3039236fc6e08dcf030205746a34181807e17f40c042d180c217f42718419117221f481b90e10952154c2c080ce8443301c5058ddb043e08845088dd90bfa377410e8dc905a2024c2728419006a00843d084551cba115c23c8dd11a3601845b38d230a321ea42a48dbf1c76071c88495ee96cf13946ea887521c219cc20191628f4337746e482d10126106406c84f30896375434786730ba6022468d45d38bfa1394030846b16aa47449578b67169e143c2e987a0a81706f48bf53fd8ce637229b2c4e51bad4c560e2913500c610648eb8dc90f5e003445c82d32563371c3258fdea48307140af912d274244fe20c8c0700fa11842358dd31bb23c44508512d838a018c20c80030012001401e813f1b8a1f643e98fd110d618cc4778dd30cba3774892c4e505ae449a87ac0651b92024c3d788b91b9a317e6e781c51b7e06ec62f50e984ce24aa707cdd308ae12046ec8ee120150d5e6e88dd308021384033809d08ae106403b84f50db637747078dc306ae01a4086921d237e472416e8dc71b92373c31b81bb2dae475a1abc09d09ea1b6c6ee8e0f1b86374c6e88077180e346c2418c0b0c6618dc6e38fd105b646fc7888dc500ba3f7ca78825b1b9200c401a931528b20d5c6df4c0b89c210646054e0f9ba613846e8841900ee05c40878d1b090646fc3088dc70c6e3e7c0ae8f6b040d302e7cf815f1c1d2dde457886b1ba2302c5bb8dd29817115c30184191816376c27181bd1a3b14242548cbb9c5e154a605cdd10c0611e465d8d1b1bba00fc0b28c0a9977115c30181e1083213ec03782ed08f2192478f8d1b022237440b295ef0f6a1ee43fc888721c2027468e9261197607ba870c4191baa21d426f85089d2f13ec03b82df243a007479c48e5812a138c20c81711b8601a403b816126ca373c7478dcb021a2392747c16100ca02540de84e30c06106403b82c70f9a43d487988af2c463702717c5810ba927f620c806502e2370c24092531ba227f422c8ddb128a45fa685c2eb02e2370c0348077021a0f7491f83cf0d8a03b260acdc7041a374c9fc880d100e439c43584ef05aa18dc03281711b8630dc22384451ba200440278c151bb6375c20c845f229244fc6ec4c1582e2370c0de912701de02223e3c0f902ca01f20bac46109de1f1c0e481c7037a373c6df8dc31f8630543198174982b11842778d0b02eb106403b92a902ea37642fe8c149a1718dc6e3835129e11f1e230841909de019c168809323ba22e43e690510f5e21ac68587c70c6e371c7e894f11b8a0cb401e807f27fa36fcb7e898e8f8f024c16884ef00ce10643e34d0b80ce10643e6886b2845314622c9124988b0b44adb49fd82e2370c3548dd509ea027403b89fd1b9604348df86db1b8e18dc6ee49fd8c6627f48748dc504c637346e3818f011a022c06b8e9693fb05c46e1913f188a437c176863302e2370c3548dd509c210640338069180e08a44fe8c511b92342c6ee86371fbe371a685c0d709ea1b543418d8d2cba1dcc1118287196f0e6416049fd89ea0274270841900ce01dc07689fd1b8e18dc6ee926105ca373c6e483d321c127f603b89fd05d237246ee80930516543a628c0930516405a26ac4d5088105560aa899380463ce46e590df02e2370c07f84171baa02542078dd11bae134c43a84df0a62376430184650a12264c43e8d0b117131168748dc482ab56ac0aa86511b8d1e8e03b82c305961e8a0aac4f90a8a36fc29e95ab0c66301c6eb8155083219248278ddd05aa57b489c8dc1070e373a3d1d21d1b9505566eb84e52972377203bc1b500ee371c6eb87a31ba610640aa845718a2376c0ed81dd03ae36fc6e78dc1080a0b4c1988091188a444c27284df1bba375420b8e390d6e17bc8224c4598a2376c0ed8dbf188a346c0b88dc30f46374c0b0929c98a3311468d815508ae375c20c87a31ba601dc6e381b501d203542718c5102ba3a3c0438dc50046013c22a8dd10c661194717945b2c2d31466228d1b02aa115c06a8cb718a236fa65bcdd709c6311468d81711b86055422b84190f46374c03b8dc7196e07546e782d3066244b43198e391baa025488a4cb7988a346c0aa84571bae01dc6e380d5196e0b1c6e58dcd2dde3764b7584651ba132de6e08dd709c61064af64c4582aa115c6eb84190f46374c03b8dc701d211ac2338dd91ba23c7c29886330c9214e46ed8ddd1b7e562cb0182d5227257b46e781d51b811406af78dd082ab375c0aa84e31bb61e8c6e9929d00ee371c6eb815509c6376c0ee8dcf03b636fc0e88dc303ae10143d18dd309be375420c860302c24ac43ec88870a2212a428041559bae10640da8155188a370c65b8d1b2482373c0ec81d503ba36fc2028ddb281644cc3ec88872015502e7178dd708321e8c6e980771b8e06d406a815d02c237346ec84771d1e5bbc6e2945b1b9549066eb841902aa) (ReplayFast.packedGroup 6 0x102c6e9863728364fe2205c37b0246370404880c3029a03ac09381250066301c20585d988ae413a205d1c71d9218cc01f9102865f3d840328f0706f605340918dc10122030c8a4882921ce102c6e7832f1a3605c44858dc2865f0dec03281231b82024406191270a8a374c1978de088170b8c6e4821127f2102a1bdc14d01d6035c0918dc10186009401580bb038606dc0e08ddb1b86373c93081711dfe0b9c6ee8d1b1b96371c13385451ba6382c197c463223505360918dc10fca374c0a681c31a910536015802500ee0cbc07686811b860bdc2ec8ddd279e372c272865f01de05346e7837b1b8e048c6e080910d0a354a340c5d91bba3d8434046858fca374c19781231b82024409280c3006618cc22a853920de115c78f84791bb2376c6e88dd705a2346a340c1231b8206dc04880c30056009403b832f01da03bc1bd8dc700ca1f3444387e51ba6049401986810c66115483784571bb6402c6eb468186f6371c03281231b820244061802b004a01dc19780ed01de47743f387e51ba61a046ea865f024e04940898033180e387c6e4819f0b02129c3428c248fcb17646ee865f0056009403b832f01da03bc1bd8dc70246370404880c30c6e13bc3f28dc3036e4b4ca0e47e581de05c417b86b59dba382c68d46818bb23774275802b004a01dc19780ed01de0dec6e380650246370404881250186044c3408dd320de1ad46ed46818bb237741bd8dc70c6e1f922ecc077029a373c0918127024a301c2ec88130d021c340ab96f48d0317641978c0700ee048c0928127029a373c40986811baa197c015802501da03bc6e080c302260d541e783d1210a372c18088250fc64c1c2a38dda8d0319fc34186810e19204e2ec832f029a373c0938125180e2904ad647e58cbe00ac0128077065e03b4077837b1b8e048c6e080c30226139c3f28ddb102606dc6e1817105ee3b743cb8d1a902731bcb0747e580ca024435ac1c323ba1f9c98345d98056009403b832f01da03bc0a68dcf06f6371c03281231b8202440938125018600cc60387670eea1ddc3868ddb0386204c6ea84e90b0e477445485d88cbf00ac0128077065e03b4077814d1b9e0dec6e38065024637040488127024a030c0198c070cbe374c827845708e211e423a8dd11bae346c6ec803f04ce37346e5834307ba3bfcabb8dc3036e1f1c16887af1bb622e43bb8f6e8cbf00ac0128077065e03b4077814d1b9e0dec6e380650246370404880c3022600cc32f8ddd0c6e38342778dcb243a3bfc68d8dc31bae06dc6e691dd229242cc1a183dd0fce22b46ea9577033e1d9c2c086b50cda129a32fc37b1b8e0cbc0a68dcf024e04946038a410cbe37243f286d30db61a0c6e58dd71baa099c68d81710d52370a3f2c125024e290401980310eea41fc955465f8066048c0928127065e00ac012807701da301c1bd8dc71482296c077814d1b9e01946e08091018609c4340870d0fca1ddc6ed81c323ba1f3445488770cbe3754409c67f205d1f9603b94bb0f330d0c6e646818eea0d54a5d465f8386101c2c3848d0cda56b43b385d88b0b13d46ea432f881213740a68dcf01860cbc6e6833386861e62197c4dd06f6371c03281231b82024406191dd22921f9c456832f1bba0ccc27984f51ba618dc6c0805e8667048c6e08091018613741bd8dc700ca47743f3832f1bba449c89081131baa4c1c6ed84f91ba618dc2038c6f08850cbe0898332829b048c6e08113029a30243f3832f066713f427b87e51bb50cbe0a68127024a301c5208c090fce053420481231b8207041bd8dc7024e0494089803314b640ec1978dd51e3249a4822432f8066053481d84090246370404880c303820dec6e38065024a049c52d91491032302442187e7073a044c0188c070d02197c3698dc90ece1dcc10893d324ea1c34409819f06660cbc31186950b091a060328c070cda151c3868681186d40ee0a68409024637041bd8dc7006604940938a5b18121f9c0898ddb0fca370478c902f894e12842e285a49e3301943368683186f40bc6e44a5b980e296c6ed84ed09d2374c6ea8f191849302620481231b8207041bd8dc700ca0244061936f23b9296e6eb84e1081715146e9414d829a102620c8dd6829b37740918dc103820dec6e380650122030c604903b1ec245248ee912721ce22a4890814d22c6374c31b8c371e36111c6e88457002e102c204823f04a60ccc19795e51b9a1bdc68d88e908c601e43998dd90e7e296a8b1c1231b8207042a285391bb637643b48f031bad40ee3958123073a049c0928031180e1c34313865f07293d86092812309e213bc6ed906f1ba5197e9ff828686f73b3c1bd46578cae197c38647e9980e1cacb0f437b80620962061c0c3058600c41bd82588fcb4c1c6ea437b81860dec6ee82d71ec11e6e230903b1a350dee06182c3006247aa063d3ff1eda0e52061c2c3004a00ac01880771b8e0b1c1668dcb1b92030c06391c5050d031e6e382cd1b920b4c6e78389006600ac012801f235e0b546ee8031180e1a040638ddb0a3a4eac2a3812c818f371c1668dc905aa37743418dd505a6373c1c48dc1058e372c01580c3004a3bfc6e18dd7019a032408986010b0e4c1ca3987e88187371c16a8ddd09ee375427d8dd3080e13f46ed80251bae0b346e482c71b960b4c6e780cd018e030c0898033003e))) (q (q (ReplayFast.packedGroup 6 0x4ac6e384090186021c6e986372272373c01581711dca0f8476e8d1b09ea571c78d82651baa21a46e288ad05424ff435746539bae021c6e9812b1b8e18dc20481271b7e030c0a181b91b8605c435a4501810e374c0958dc70c6e10240938dbf018638340a181b91b8605c468d8d891bad0cbe0958dc7010e374c0938dbf018610241978ddd0c6e44e46e782dd1b96360c6eb432f8256371c0938dbf0186044c17582e51b9e37240e2833110c904ae19780bf1b8204ac09487e8865f140416d8dcb1e0e049c6df82e71b9e07141708dc901260cba280c0bf1b8204ac019801f004a00ac0188c0704b2096c32295a0828f00c40a38dc70a020b9ca418501024e36fc0e380bf1b82030c08984090f3a024c77145019b9e021c6e98113024e36fc280898f0fb221ac3e981471b8e071c03180c308121e748eb95668a03051c6e3832d024e021c2e580bf1b8204ac018947f04b9051e0938dbf0a020cc40a38dce8a03021c6e985011bba18dc0938dbf038e030c089840920c61e720a3c1471b96021c6e985011bba18dc32985cb017e37040938dbf0186044c03b832d1b9a0f741c483cf1b9213040498409038e54d48794659a2720e246e74653824e36fc08982d905ba37246e783310d02263a280c1471b96049c6df81c70186044c03b840905c643cc3ce850102ba0cc46e18dcf07c24aa2171c0bf1b8200cc1714501828e372c20481271b7e071c061811321e61e740af8dcd065a0cc468d8d0b1b9d051e0938dbf038e030c089801f1e0e051c68d81711b86140487985d982ba05848358dd88a03024c6e480bf1b82049c6df81130712373c198898f088f210496141479e0e049c6df81c7010e374c05f8dc1018600cc13381430c6e37740a382e3812602546e48dd509ee1a0c0d284a6828f049c6df80c3038e373408990f30f3a05740af8e3b065a0cc46e18dcf07be46520a1d2d3164a111a05fc02b004a049c0ce8033003e46bc72c40bb9c420962043c1471a36021c31980bf024e36fc0618033004a00ac60385011b8e0cc46e781430176071c0dc81bf027a376c6e18dc109f204a409583891dfe37246e5821104ce093c88087af0bb202020a1c1271b7e02fc2808dc71b9a0cc46e781471a36050c0438633065a018c0618033003e00940158077180e0b8c3298dcb07ba375c1e784190ece1c948d786430c921c346ee812b1b8202443e54653810e197c32986590066007c012802b0062301c9d5465f81863c1c0a180870c66051c68d82671c3e37240938dbf017e0cc46e78ddd1aa6024470942e385ba0b8c6e58dc91e0e099c70f45018ca2021a0a3c087089a051c0938033003e0554044808b01b2416428e8d8f0a9d0d866eb84e31bb5051e0938dbf003e057432f808a8287021c32493651bb9021e6eb8033010e115422b81271b7e10640a38ddb0a620d8468d8e3b0286032c0df8dc108e23744af787b9110e142c25493d910e911de01f84190296142c6ea84a927b1050e01981471bb614c409383611a3638ec20c8dbf022644cc0a1905109ca1ed46ee95ef147637421b0c033010e1a120a3c4190066021c22a8457024e36fc03180c3038e138c0a18d1b02e2197c6e192772015050e019808708aa115c0938dbf0186044c0a1913321e641440018920828700cc0438455024e1402043c0bf065a049c6df80c30226007c01880eb01b2137427c84f304c2376c6ea8dd71b8e071c04a84190662373c6e690f302ba050c043891d1a36057c6e141439b7e197c2808d1a817f049c6df80c3022602fc26e84f909e6376c6ea8dd7038e025420c879c817f375c01980bf08aa18cc0938dbf018610640a38ddb0a62376432b8d1b08ee050c71d846b1b961f5c828836121ce1ed46e3807d000e094a32bc17102aa05846e14477828e376c2988dd9024e030c0a187d720a238ec873846b0f6a102c3f28dc6828f106401980bf08aa18cc28e81271b7e030c0898c07038e138c3ce809120c637046e381290cad02fe093814720a21ed423b8d1b017e371c1b08dcb1bae102c280c4751c75102e78395ef1cba37421b0c03106c20b6c20540bf88ee346c0a390510f6a1f5c873845701861f942808dcb017e0d8223bc1470fb2221c22b817108e611dc6e18dd71ba2376430190e116ee372c1b08e971edd1406093847508e238ec2808dd68fab1f5403f47e584ce43a43eac0070499051e0938dbf028e071c0dc8ddb1b8605c468d8143824e36fc08985311c76050a0a3c1271b7e044c0a3465f82e211dc7278dc286c3049c6df80630186044c32f82dd05b2373c6e481c501260d8420491268d031f549eb465f824e36fc0618113006600940158077180e03b490e80ef021e346c6e1815f037204fc88990510122000c3da8dc100fa04a409585d888174d946ee865d04b50dee27c84f31bb6161c6ea432f8186044c018879d065a09720a6c2071b85049e0a681271bba0b9409182eb065d049e0a681271b96048c16e82d9065f04941ca4127865e371c6e68125024e00c41a287e904b90cbe0a680d7003e0cbc1338e0d1a3623dc6e9432f9e0e0dec0a680eb0246370404880c300660cbc6ed84f10816346c32f8dd30d0218cc342c47908a91a060b88dc300ca3c1c8a488291c3e3724171890b1b9d197e783863728b631c2205c37b00ca048c6e080910186449c890914921ce) (ReplayFast.packedGroup 6 0x4ae0aa8d1b08ae11d46eb8dd90832139487a87c702550b462388dd108ea376422b81551a361e841684659a35201fa32bc06f01da00bc22a44438c6601dc16d93bd0dbe110cae383992e19110ea788fdf26810d5e3d4825a8443022499a8c0c82e30b2c89341559bae1fa46df82211bba05546e984790c9252e471c80350046264c6ea95f30116376c6e388e51bbd05561108ddd02aa372c86f8dd7083205c46e187e91b7e06e403184e106ae3764240865702ba579489d8dd11b8a116432c91272242110c3eb8dc704c627f232cc093128a372413192b08caf05c46e187e91b7e375c20c81551b96437c1ab8dd9090213840dc86590cae5bfa32cc1551b96437c3f48dbf1bae13840b88dc3037210641ab8dd90902004426a865788b237446c795e486af13840dc816108be0d5c00896fe844305546e590df1bae10640b88dc30fd236fc0dc806309ca08846e986571bb2058493b89168caf374c6eb87d51b8e38343cd435782c2117c3f342219bae139435281551b96437c20c87e91b7e11e46e682211b8e0d5c0498095012237246ea8dc11c7218cc32c435788f21fa46df83571bb6195c94e43579bae106427287e91b7e018c0aa8dcb21be05c46e181b90f9a22bc3528dcd0442371c23c860128ea12a41ab8cbb1ba90d5e0aa8dcb1bae1fa46df81711b86390c74795e5031e3762110cdd7180e194492292290442106c9c3825c82ab05c46e1923f06ae37740aa8dcc86af375c0b88dc300ee3a5c4208dd30d5237520aad2b31ba204340b88dc3247e375c1ab80892be25bbc0118dd90c0611943d18dd302aa491430c88768f47375c6ec846509ca10640b88dc30fd236fc0dc843d0d52100426a87a30a990d5e9598dd11bae05c46e184791ba6383c3548ddb06ae37523d1cdd509ea1e8a3f4cdd702e2370c03b87e91b96043491f88251082204c6ee8ddb09ea312a412c1711b8637543548dd30a7220946ec48138b961fa46e592b31ba205c4409886508f214e479c84171bb21864922846510ef29f462d8dc690cb138c3f48dcb2566374440984191ba6116420088610881210627b82df243920966ea847902e2370c3f48dcb256604346e884d31c86491c53c47e9810e01dc60387e91ba6373423c81772b52056c04580d90a820cfc011904e8fd31fa46e8804f08fe37340bb808a902705c46e186010c06446c6ed47e9880211642708dcd02e2370c043807702ee056c8a0832d1b9e1104433884325851f9e0dc84d48fab363c3ea47d789c2116491b47d5890205c46e186a91baa1384a4e808d24a6022c2218dcb01ae03646e88021004621a489082cb08b2096c45688812a3a18cc6a7479b9ba612043cd8dc7183a30546e2479b89021e6c41391211b1e110e270808d24a6022c06b8dd100421164200825b0c66110a3cdc1711b864f8448583d11b9e37341a0873f031e0dd229dcdd31b8e14ec6e287d71bba362468d8f5d182914ee16380670832137460e8ddd09ee13f46ea8ddb012a101c3cd90fb010e01dc0de81c71b8636fc0b88d1b13ba21a443590e70f7202043ea815d0a751f5e16382ed09ee375427e8ddb0f36025420c84dd1fe6346c01e8fd71d9206f46e147cb85da377427b8dd509fa376c3cd8407012a019c20c84dd042a08746e28dc9058a43ec90181c703924f4235ac6b509f61e7611091bc8d6b1a0403b93bc881701dc27c840b05b61a049de440b8a6213e46038dcb0a8a282c6df8e3b08161ebc3e786b48e4b106417382e105d2373c6e48ddd038a024c89246b584ba096c19682e7028a07146e7468582be45f2340d4f1021e370c6eb82fb9b9a0986196834506820cf46df92411b9d049e06b8f231b8a1edc41487af1022021c3408dcf04c236fc1a288d9024e06ec6e142618f5e20443408dcf01ae3c8c6e287b710521f3c0e29481024f03bc06b812704c240049ac8dc905ee0bec6e1468181ae3c8c6e2834104c2400410582731b91197e01e80ef0f8e01fc6e18269021e372a329c557010e057471d91411b99176613382c71e0e021c03b9135100e02043f2815d1c7614ee196815a8a033c1c28744059ba200fc2358267029637543dc88870f5e1f3c235855704ce021c2798e391e3e37446a38ddb0a8a36fc71d8501226640b42024501819606fc23b8dc0898b36fc0e28cf488133764231910729c6373c1a28dbf1c760714b7f432f82f6056c297853b2b390b8e174864b2779051e2078a3a82573dac6e1412780c24004a568dc91b8a024c167803d221502ee16d80ba818706f478640bf867a3732043c0871ba630bc6eb80bf0a02370a05fc5d9065e377417181471bb610240958dc7010e374c0938dbf00c6030c012802b02e20efc76e8d1b1b96492c05f886910d6439c3dc87e5027a020205fc0871ba604ac6e38edd005600941978ddd028e376c1df8dcb0bb205c468d91a30c66049c6df80c300c61024171924b09fa02fc6e0803313ba11046ea80170b3e131424f45d9865e37740958dc7028e376c012802b0a02370c0b883bf1a36099c6e54501865e37741718409010e374c0938dbf0186044c00f81b91c8243cc2ec8d1a865f051c6ed832f0812021c6e981271b7e030c089801f005601dc2808dcb1bae194c6e181b91c82346c90e810d09ea43fc6ea815d012a43ca329c653065e051c6ed80250a02372c6eb81271b7e)) (q (ReplayFast.packedGroup 6 0x374a0a6c45709ca3c1c0aa8d1b029a18cca718175042a00e411d414d829a08e211fc07302560b0c1708dc91bae024c1558dd3047e0a8a155c1551a361944168840b1bb50a8e6e881551a3601cc6e68f0702560ba46ee82e11b92115c1308dc51bae1394030843d0802120c15194e3068a36fca5087248547055468d8061010e01dc60386330c8a23bc19791210e4a36fa130c03d04d201fc3db882905f908fe0aa8d1b04d2371410a935282eb464c764412b8256375a0a5c1751b9904ae03981551a3601dc603812b1ba613840a586330c96193c3228ddd0596053411c82691b8a373446a910729fa0d1435986af1b9e0cf46df866d0ed21c340e28ddb2166375427a859b234908e678381551a360eac01c8009007a23bc6e28869042a20a48cc8238829b055468d87af21fa3b2a0a5c12b1ba601cc17681551a3601dc7918dc5007a09a41d587b710523fc412d87cb277904ae328879d0ca201dc27d93bc80e7055468d8dcb00e6375c0958dc705b6194435a412b9bae372c039806f00ee08fc09584e509be37746ea82df013a03b2095cdcb22f2372c095814b1b920b346eb841902aa346c03082610126449c40393d7065a1f34457823f1b9a01cc037808700ee05346ea809d01da0b746e783311b7e056c0bd85451bb23d946ed414d9b9604ac0a58dc9059a375c20c81551a3601840a68261847e052c6e482111b9a372c039806f025601dc0658c5f05ba0f7407686db062202746ee82891baa19cc75a423f8296372416681551a3637346eb84191b9601cc095806109ba13e427984fb1bb637546ee814d02eb44240e38dbe829b19cc04993828297055468d814b1b9a09946e28dd70832372c039806f00c201dc8e48261244a13e427984fb07d60f746e88ddb1baa37746e18dcf08ce025416a81bb22fd052e6eb84191b9601cc037812b00ee37340a691c90296137427c84f309f637146ed8dd51bba083404a93fb05aa439c151823e829b37346eb84191b9601cc037812b02aa346c03080771b92024c1669129100e439c0ba814d01da137427c91491bb60a8e88493df1b7d05366e4809d12a605346ea41759b92024c20c81551a36018416f82dd1bba373c62f9124829b190c324868f1bba19cc4aa414b9bae372c039806f02aa346c03b91c9244a13cc6e88dd5017f00fc233814a80e702fc6e9812b02aa346c03b8dd70832118427080731baa46ac8908881029a372404d91bf1b8e1b6c2858ddd1c860b543ea922504ca37120a6cdd30256055468d8dd700e637548d5886921ce138420c81750546371c16693d7029a42cc1968cdf1b7d0a8e0ba8271017e01dc03682db26824e6a0bac27100e637546e981551a36375c23080bf00ee05d46e38f1105b64ef417191bf0d1e19944d58ddc82eb04ac0aa8d1b2356218c8958211059a42cc36d8dcd1bba317c62282dd2315053627081551a3610640308dcd07ba373c62f833123ae201c9eb4073817e01dc04e91bf1b8e375c6e981551a361b6c6ee82d50faa09946e280730616490c842407382aa346c36d8ddd1bae0b543ea82651b8a1b7c3708c0700e61d94155823680e7055468d82d50faa09946e282611b9205d46ed8dcd09c2118420c812b00ee130c6e884011f3e01cc0ae8e3b0c1a302c0a6426185b250b205fcdd30256055468d8c0709ba0a8c3af876304c21e8436d8ddd1bae16146e38f112e1a174c32786650fce375427a8ddb02ea372475180bf0e191f9e0aa8d1b08c210648d5912111022afc2858dd1095210c22c2c28909ba055468d82d50faa09946e282a11b9205d410885848fab055468d84191b0d1e8618582608ba7585486b82be88870bec6e1426182561b6c6ee81551a36375c23084192b8e1374030808700ee110c6e382371b8a37341f583dd1b86373c13081bb2c2a4b746e4962f226a475a221c1551a36118426e82d51b9a0fac1ee8dc31b9e06ec8598dd509ea376c805876923622212151cdd3180e0a8cae386df08850a8e36f8289025613740aa8d1b180e1b6c6ee8dd70dc21d9415182ab1b92371410781750b0b3ad46ed86730b09110e9418dcc875711847af412b9bae04ac36d8ddd0886371c31b8dd30c660eac71c8dd509d6025403782d502aa346c030808700ee301c20c85d305b24724a59831109f20a8415186e11bb637143b28265041a00f43cd8dd90f42449c885880702ba0934954832d0f474b746e147a1837a071c6e18dbf0c2a4fb23cdc46b0bfa49f47af45d3883204ac36d8ddd0886371c31b8dd30c660eac71c8dd509d6025416a81551a36372410886730d5237442078f1f2b5603acae38ddb29660a243458c450ba620646ec93df29891aa6275846723a90eae22b84431b8e04ac36d8ddd05aa01dc037847508e2375c6e886a923920eac6e48ddb01260b421d5c07700de47246e481551a3600fc6eb84191bb2110c6e384e507560274076854505ba38ec87a807c8757375c272841902aa346c03b8dd510ea2d9c20186730bf2180c2458dc310e6081c89a815d2bdd04ae2218dc70c66055468d80770db60c1c6ee8dd705aa18dc6e9806f0756115c23a84711bb2374401f86a9239203b46e4812b013a2d9c1f086031b851aa627c84f31bb6375404a82d08757106403b936507a2055468d80610cae38e427c8dd51bb602547e18dcf0ed207248ee88430755) (ReplayFast.packedGroup 6 0x346c0308633030237540618245049629a20cfc14b21fa03746eb81551a36118478d9178829b052c87e807301ba375c06b81551a36301c340863327c615046e9936f234d052e03980dd02aa346c603814b1b8e1a04395814d1bb214bc3d4915b029646ca0a6c07302aa346c06e814b1b8e1a0439587af021e370c6eb80ef01a603440438c0708d6059432f95ef1b8a374486b8215069e43720a5c87d0f5e01cc06e810f1b86375c07781551a36049c1328dc51b9a04ac6ec846b02ca1f1caf780391ba248946e4922d059a374c27091c30666317a095c07301ba043c6e18dd702aa346c29c85351ba6376c230900a824f01cc06e810f1b86375c07781551a3604ac6ec85390a6a374c6ed846109c206f4040812702ba0b4c6e683291b9d04ae2358165010103760958dd30a7237640aa8d1b01ba11ac6eb40dd8256374c2a28ddb0a7237640aa8d1b1b9603746e3807301de17644408dd709c617f4287412b82561ebc87e814b1b9603746e382c702aa346c03982672202021c6eb811109c2110400b824d065a48346e6414b82aa56ec68d412b82aa346c6e580dd1b8e099c03980ef010e01dc095815b02ba31a4040412b82aa346c6e580dd1b8e099c03980ef01a603440438c07065a1cbc0958ddb0a7e14d46ec84630cbe01fc0408dc5007e08fc82390dd1ba104ae16381551a36099c03984ed024e06f46e182f71dba0eac3f2800925422032093c07301de055468d80611bae118409340dd810e01dc06e8ecf02b5049e92580030755037603980d7180e054c06e8dd30a8215249f140dd82a605746e5807301de035c0aa8d1b01ba1ebcb0e8ec281bb054c0ae8dcb00e603bc06b81551a3643f46e6890329fa3714134961d024e18cc22284ef0c963772039c0731e0e05346e98239033e037427c814b1bb503766eb814d1ba601bc0aa8d1b00e604ac6e382671e0e01dc1088dcf1c4637241308633225244043d780dd0a723764329924c81bb055468d80730256371c1338dd700ee05346e9806f0422373c7118dc904c218cc89491010f5e09e46e8844d033e36fc0df81c71b82376c04c853d0a6203b415b80dc84c3067c6eb814d1ba6055468d80730256371c1338f0704c236fc0e38ddb0a62376471d846b01023c7c20242619bae08e40a68dd30256371c03981551a3614e42a28dd91bb611ac2fe85d911021402108c19f029a09846e9419f9bae08e40a68dd300de01cc0958dc7058e055468d82671e0e021c03b82111b92026c0cf8dd1007e119c13c8ec91a2a1ebc3db8095001e18cc88088a51052375471c824d09e60cb471180ed1b9e0b941988ddd1b9a36fc9f0815b241a0e7c95d419f8422372404d8dd7047205346e9806f00e604ac6e382c702aa346c783806100ee103c0cf9127012a37542798e2301da373c17288d7029a374c04a8dd509e63c7a0cfc2111b92026c6eb814d1ba601bc03980770546067c22a8e2301da373c17288d6833f201c0aa8d1b00c201cc78382390256371c163814d1ba613cc6ea80950f8a1f8c13384f91bb63c34411830107a203ac1088dc900ee0aac6e782d10ece0f3c1968389049a3704009837b033d0b46039812b1b8e0b1c78381551a36018411c814d1ba613cc6ea80950f9a212445782671bae13ec6ee9017051213e46ed80eb042237246038f030d623764336852d0a6e596a155c0730256371c1638f0702aa346c0308239029a374c2798dd5012a1f34457826709f2376c78688231bae13ec6ee830107a21da44858f030bae37346e18dd90bf20634abd42119bae08e40a68dd300e604ac6e382c702aa346c1338f0700c2024c1088e1f1e4a449c3198819226a09e46e8840f054638e49f88dd51c4e3772151c1551a3601cc0958dc704ce375c89a82791ba205346e9845708de176213cc03f08ce3d7a130c1c50392353211fc08700ee05740ad833f1b9908e66eb90ed1bb601cc0958dc7058e3c1c0aa8d1b04ce08e411f84c51b9e05346e9806f09ca137c6ee8dd5013a498211fc361029a14c46e94239829a374c2a28360827b0cb4043807702ba04f4963414d9bae10f4039812b1b8e0b1c0aa8d1b04ce3c1c03b8d890a7611842708ddd029a372404d82e501da01ac6df8239122a05d211cc1c5047e373a0a6c12b1b8e055468d807304ce0b1c2708f0708c21e5c3198d891bba10f429d8211029a373c1758239047e36fc94280991b82070c6ed87770a6a56b42ec866d102a09e211fc08700ee301c0df81c71b82376c36c86d506fa1d942ca81a6847304ac6e3809309c2055468d846100e60b1c1338f0702eb0184925414d8256371c108809309c2055468d846100e60b1c1338f0700c2492c27081551a361184039812b1b8e0b1c133814d049a203488087af21d20024950414d838a36fc039812b1b8e0b1c783832d19bd04ae0398f0702aa346c030812b05860ba417082e71bba37246e780931bae13940ba8dd308c209846e2821511aa053431986b30d5e1da43398ddb1baa4d4c1f18c511ba105360aa8d1b00e63c1c09582c305d237741708dc91bae05d46e9846104c237140a684e501263734204873f0cd505d60a68dd702560b846e482e91bba03ac0398f0702aa346c72e86511ba238e43548dd4829b04ac1748ddd00e6375c1708dc901260b9c6e782c31e0e055468d845704c2371411f814d0556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85403980d704b64fbc32591b91ba5001e00680071b8e003c03bce21018636fc03980ef01ae055468d825f21b237141348dcb021e19446eb8dc31c82374a007c0071b8e00340618dbf02aa346c007815d02be37346e183412465003e007814d0f5e20440618dbf037e370400680071b8e01dc0938dcb0712372494f820f04e5003e00680071b8e01dc0618dbf00e603bc0aa8d1b00c2442c002803d22263714196812a800f055468d80071b8a083403980ef001a003c04387af2202093409e8811027e372c1398dc9049e030c6df8077071225cc0df8dc0827b001c6e2820d001e021c3d79101049a003403980ef02aa346c030813d00ee22e2043c0071b8a08340aa8d1b007a003c00680c31b7e01cc07780d9180e01ec03f8e3b02be115c6e68dc305ee043c13c83ab1b9637446e9819f081e3c7c2968633209e501c08c9062800f003c0618dbf00e6034c0aa8d1b010e052c0af8dc305ee08443d782791ba2001c40690e710d6087c04980951b925a1c6ea421f82aa346c03980c31b7e057c6e182f71c7603bc9ef8ddb0a62374c23092490755001e0078073018636fc0aa8d1b0296057c6e182f704221ebc13c8dd100b6001c0068dcd07be38ec0ae824d065a4652003c1551a3609e46e8807301a60344043820b000e00dc1d5840f1ba5084600681551a36030c6df814b001e01cc0778061220201dc45c813d037e438c70e414b801e01cc077813f1b9608441e887b3001e01cc07781551a3601ec0a680030295084609f8dcb001e00340618dbf00e6055468d8077029606fc0e381b91b82376c6e182f7029a1ebc3dc9101110e08446e98d891bba3f1c19690e31dc5084603980c31b7e06e46e182f7038e376c0df8dc1001e034c06881551a36021c603853d033e084423b8dd08423016c20780370a86411a0cfc073018636fc0dc8dc305ee071c6ed81551a3611ac94e414d80e6030c6df81b91b860bdc0e38ddb01de055468d80811dba11ac94e8dd2829704fc6e580c31b7e05545ab8d1a827f003c0068077024f030c6df8073021e370c0dc80ef02aa346c0309466801f00340618dbf00e603bc0aa8d1b00c2099c1328dcb1b8a043c6eb8dc302be06e403b88b90f5e003c00290f280ef024c0488e1c801f01cc07781551a3657bc03e8dd108c2016c9168dd2801b030c6df807301de03640aa8d1b00c2373c0e2800f1b96043c6eb8dc302be00346e38331252a049c6e2400d801e372c0068dcf0027055468d90d71b8a00f403980c31b7e043c6e1815f1bae0714077806122b6585410f8dc923ae44d489f400f801a055468d800f04d2099c09f8dc5042a371a007c07301de055468d8061018636fc6e781c5001e449c40387d300ee371c198814b00264f5203bc00d02aa346c03b803d1b8a04ae10a807301bb035c12c4077801a030c6df8dcf038a055468d806100e603bc00788b90f5e03746e880d7010e01dc88592dd1b8653f40a68dc481bb055468d803f0255003e0068dcf018636fc03980d701a6021c04980950006003c6e48dd501ba371410b93891ba204fc09587af2202052ca7e8dc682970cc4126413f80e6035c0aa8d1b04ce09646e3412b80e603bc0aa8d1b010e01dc13c807b05ee1e8a06ec00d018636fc6e781551a3609a406e8dc7066224fa06ed4a5001b373c06e8dc7029604fc6e88dd7010e024c6e4821d012a375403980d327123714006832d018636fc0aa812b1b9604440a687af0f9e4f520a6c07301b2053209fc14b001a000c19680c31b7e071403980ef02aa346c09f8dcb021e375c6e1846702be3f5403e413f829602446e080951baa024c6e4800d065a030c6df81c500e6055468d819f05ee370c0af8447027d067e10890fd043a01cc06b8fdf237a067a108c1551a36119c03980d9180e21f47ef8dcd0c8a1cb419e870d2a3a168425495b48297030c6df81c500e603bc06b81551a36018445c91270f5e44846eb812b0296372c6e8827904d237149f78f23033f374c31987d68297030c6df81c502aa346c030807301de22e43d780d901a603440438c070256372c0888dcd067a0d1c0a58dc5029b3f1472e8dd28297085486e412b80e6055468d810f0885049e09388b9224e444c3d78807000a004caf7807d04a6374423086331e3e374a093c0731bae030c6df80ef02aa346c049800d1b9204fc91290511ba21ed4af740dd81860904a1240c380e603bc0aa8d1b00c2021c03b80dd021e375c6e1814b21fa4dbc06192dd02ca1a146e68dd91b8e0d0c29c8dcf1ba606ec169846129c1030e0a68dc701864dbc0a5807301ba043c6e180ef02aa346c0308dcd0686373c0dd82d31172024c6e4814d1b8e055468d812704ca371403980dd021e370c6eb80ef244a3744af786db0f72377444393650256503c6ec4127829a371c0618153065a052c880883f00e603740878dc31bae03bc0aa8d1b00c2049c48d90e3226a37243cc8dcf037609441699125075a18cc45c8ddd0ece363426f86831ba9060630085d6829b3b3c061c0dd00e6055468d80c31b8e1a04395814c818701cc06e810f1b86067c6e985451bb606f46eb84e30a72376430181551a3611aca68814b01de01840618211089a29f4569899f030108465498af113ca060612188b8818701cc06e810f1b86375c0cf8dd30a723764301854529a2376c0a580ef02aa) (q (ReplayFast.packedGroup 6 0x9403481969a37054c0ca88052bfd345616f91509a1756aca2a4cf5841242a266fc05b2459065e09b819689d302442c384e9019d331683b91b6997703c49b94cb7895a137c8864c718b6a06b43f787eb210e424484a4c6f8c863c7a547c16900f22a3a634c39d27991f262df8b910f91317e951904e98b71464a829521040920be0f5882e98a3176c1584c4baa461fba622c2d3059e3e6a61bc4bb036530be8cb85548cf319e45d14c258e561c843354c1d87de2e7a60ac4710a99302e35c96c6899717cc2654c09840a0642204d21b21150ca63958408863f0c7c1944c078372463248bc101122d2eb62d89300972b024cb254b7789ca54725b3c69929b9234e3a188d2964b16fc0d84af189ce4cfa576c4ab228d28a62708a2884b317e412c4a938f064b824e0c10d1381021e0c2808694fb03c4b0c4a798616481252dc03b2c7529362bd966e92f31a644bc493f8d4224fa51dc7272d01289e34c963c9417025cb3944bf8e3212fa4fec3c7217526ae0348dec8b231d1c2c8499f88b2528a4c9c4f51ecd263e3c48d9a92e716fc99949558736579a497c557125d254e2e295a6928b1a64aea493f873656e2490c5c723b124761cb90e4922b16c497649098cda017a482c0a72a55240e11b823b042e590a47bc1072591239608380ae91af015c85b48d580aa10442638434916303d4a2e48af8b3e4112456c2e50d064b7a43bc70329b5087610e8a2708c6117c22d8dac843b087443b846908ca36c243bcfed08d636aa10ec21d1fdd21ce6cf8fe085631e3c15842e785ce097a434c56920f64272432c4752971212e35f8f128be317c494d48438d420c2c32e95b890831a945bd483f83d64e8a113c255044d2096a1890a8902709f41c9480b8d464bda3f4c5611d5d1f9e940812723a11f8e350905c8faf01549ee47d58ae615323e6c78f0b8e18723e5c0a9091d087610e8ff884730e6c3c882388f9316fc0d647b3886210dc02a90408f53098c83247a38e5615423d0c18901191e760de81bb12111e6605085c120260a7a3cbc059086d1c9639183690af21e243a0435d8e4642f41b393711e260eec331853506ba0d6418e8b408dbb1394aa146d79e663b5c0af8d748d6b173484e46b390960cd2354c3af06364c6a1dfc3b5077e429a347c5ed29d91a162e293b08d031464988450b89c2142a0aac1550e0e5822339c3690cbf15e49ab465d846e08ec35091868ca73fdc92a460d9ea23dd41988ecc8c1311f421845d989c239022ebc6dd0dad174e1de8be925e90fde3259604877f1e1c1fb83f5077e1dea155c4f5055515262a48a828b430164a5884368b0b035c95345499512109453f40b3820e02ca29dc5bf2a2d14be02a92568a03136c2e284a709a5137635c8f12898b0eac270894a81b7034406d820489870484ab844778bc21862237d1e52b5a0e32228c69317b1111e08e81cb034d1116083844380a202ba20cc78f266d102e51182031e8110262bb87c8880b1ae41f1c7272a310eb62e688b086fb1a5c55c437b8d3650ba1b0c49924e50d3e3178154868f0134045433f8d3a0a041cc82be86671a7c3c7900e865f0ed4a664329a2da4d041d781231fbe0d8a0a7c14f063645ba17dc6b70c110bde35e925885bf2eac12cc2df04b24742171c1e527990b8628d84510aa1096612c82df8e262ee212cc6bf04b10b463518cb6856f136c26b82ab8822129a151c1f90c3d09ce2df921284b31c5412c8bac84c3036494083cd0bc64dc42b78619298e054c0ff42598e2a1c5cab18aec84a729345ca4251813a13d4762424d872e0fda122cea11c56058c69942439c66129a11fcb410d1108e618583f4843f36ec6de87691b51087651384671b65031638787230f1a42f4062835d07ea3c44acc421185324824192420fa09239520cfc69d05021a320b8c62f050a055624c9278829b1d543a984d082971d1c9b3413f8e121c041ad413d81ca56ca095c4e3039222e2093c2eb1df903360ae8133286d030e08e81a6817703fc0b8408780964a4a039c1012515004e26986a320ce171426d400f8926003634d92c0800f003c19680131b8e030c6df800700e6003486b8dc528a25032006c155001a04aa007c155001a01cc08880131b8e001c0618dbf00e6021c6e7800f1b9251446e282150175003e0438dcf0026371c00780c31b7e055468d800d1b86057c03980ef043a0e246e091e1007200f46e282a10469021e0398dd70026371c00780c31b7e055468d800d1b86057c00380cd019203bc16b912d1bba01ec3d79315287d01de1b6836f0e7e064a009c013000d003e003800f1b8e004e16382d51209003e0068dc3000e03340aa8d1b001e373c1648dcb1bae0bec009400f800e033403b400d800e01cc08790df1b95001e061807301de055468d8007185e374c043800d027a0bdc27184e5001e376c6ee8dc70a6213146e696ab1b9d00360938dcb02aa346c133800d1b8d04f60aa812702570444039400d824e372c00381551a3600346624127800e4d948bc4087800e30bc6e980cb018636fc03980ef02aa346c1968dd709ca137c6ee8dd5082e021c0878dc302be28ec6e893a12bdd021e003832d010e371c6eb84e31bb630bc6e980cb018636fc03980ef02aa346c6e58267101614c471d40879bae003e6178dd302aa346c27184e51bb6377432e840a801b) (ReplayFast.packedGroup 6 0x248c071802903f615cc4e74029804e2764a8985b7133a2262013c02701a601b40718365005224e2036c06d004e24dc493892f2bed01b601380e502ba034c1b980e300da01ac18d83af06c5034e01380e101a6009400d813102ba3eea098c027026216b44ec8197124e2f3449b413d84c62fba098c06f00d604f4a798207004a006c09880d3004e038410089d906e60fc2103c025003604c4071806f00da01ac3978943264a1c2c1b183dd2832256a09ec02701c601b40358025003604f43978207026220b443b83bb1e2650641b1895b0dfe0f942eb4877804a006c09880d301c208042e589d900da01a44a0855710ee24dc0f3909d1ca634a44598265289121deb008869124d20b60718025003604c406980e104022764a0a8d4b128216ec49b89270aae2262103c0e300da01ac1b28877105904f601382071272009c1038025003604c406980e10402276409e83730aae352c2dd89371132249a103c0270051065e0358577032d00a607080252bfa069c39380e301a601bc0358f170e1615442bb820106e6455a013c0e3040e009c1859419286a256a013c0270b8e15bc014495b80da01a44d1895b1a5a098c698495b84ca09a473e402793f2006c1038025025e009c11a80e30dbe256c61592831cd527e600d8207004a04bc013823512b6268a4d4c15f17c9268e03680691cce34ac1338e68930f39f469882651cd1210622e8f48840f038c0fd857a81c7038c4209169040d25a62e18418840f2104a4582069243058c7144207840e248499085c70051081e4d18841130e038406989d9040e07b44b49435135125a64c389a313b207b4070884101a6081c4b4806b00d2357471b8ed913f2099479749f9908200948b249a393462104334892293e744043d790e893c7138422049cb852648524d7c5db2759268e420837701c525a64b489a312ad26a603580691a91268e3348b9892432104491898701c2034c0358069004a006c490496981c61cc44208376924307fc0978d4d1c6d2106071884106d227cc4b48921108201bc036806b29e61cbc41685cb0e160d8c1ce945f134626a24b4c96913c526a642089211e7e24e24d1c921108215ec0f08987280623d442a83d7073a27e4a0188eb00da01ac39483630626430c19349698cca2482420c841124325244d1457b8f1e24842bd49638d460b0249cc0e500de01ac2bb894129e524d69288a7c8af715ec0144841a3e6038a416c06f00d615dcaee40e392c62104493893501c62104416806f00da01ac2bb80e50aa221dc44e896881c7210407189ca926b20b42bd806b032d2106071882d12c626a40358841032e24da420cd730b9601bc035945507de27642f1819700de01b4012801b026a24e474e8e7f108224d431b8b7a9353155c2bb856f126e58044ec496382ba3b2a4a1c06f00da01ac43b9324905b20b44a180e3135a01ac03480250036544c09a81990aae26ba416c0e3135a261c4d4892303c22524a898563181220b44b14c0980da01ac634835893533b0c0f080e3135a25244c38963181220b42ab89a89813038c4d681e1130e2674416d00511ea215441683db04520bb476649af913216dc2b989d8935335cc2e585e3135d250e0358069032250dc49140e380da01ac07188772bf20e82071c98701c603843348c09079e31943318943073e55f24a1c94900da26a499e894298cb19a46324ecd80da01a4ad24c09a0560384069806b00d23b342be944118113b3633489231d970384069943503fe352a762c57520553b0e03695da9d6b3de47a886371f053a8e3c786e29d2f09a46bf484180de01b4420955e877f0e5c1da921b077d3a3e97f83270dde1bd49964e5d8d4a429272cc3cd17d1174e2e983bd07c5393e25688e69c87012c0444e418ae65bda71dc0070352397a719c09929e90ff63a8875d07f938b65db85cd178938ae279965089ab139427884eb1ff90046b7f801109a9166e2cd84f52b69389e1cc838c9c4b137c256850922ce028a277c40100ce13bc8914e21809a085411d45218e1a147e290851f006d387e272850e9c3b013411d41218242534a709c5c30f16176c30b4e0f8c42074430b44cd899a4b22706c19f09ee4b9a705c053047537b60fc81109bcf1a74317827f0d1137861cc82812431377e2df946a915713dc455412d834a1484096422188f2491432880350442035c12d4ddd8136379a6edc09123e1376623091a29baf0e5c1c64d0b9a1640fa06ec0dd01112f3e28c854e97532ea42ae8bce83b307640e6929121ed254e21689529bab414c15d4dd381260b148934dd195e2373e8e589dc9b9b2e342dd930e90bb135c42e84d09b972e1434b8ac49b932b1434a8bd69b8f13dc9f4400d893200326e2c7190b9a42a2359c6b307ad370e861895e9b834dd486642b78ec61d8415b4b738ace2dca6dfc727081e132c22a4d1b8aee054c0ca8d1b0062147408f83292b6136f69849119221d36ee1bb8e569b631df445b8b978b962e5a6d5c55b21991626085858892bf22cc42681ed2162257c3024cb781ee32da6cfc39d0809366e31294e89b1f0dbc0ca4d878ec61d5c30b86210b96361a6c4c4f7093d361e0f093a2935f25244b193a3135d360e69a81631c5936060b08d249aa70b1c081968b04ce38926a7c3d722be433a6a6c1e51a93077c6944d478066008c09b41978036))) (q (ReplayFast.packedGroup 6 0x29625e5cba50ab62f2a096c323025930466088ec29ecf00cc28d957895c716fc2dd8ae29ecb2a9c34a8af69ec3015c01b4f5d8d2a2f627aac02301593d065598695173d3cfe2df85c115b12a062df8a809e4b170458343798b7e0de278cc10705793c5e555869516b93c4609980069e1b20ac41b90789e0f14645a64ed99db20ae277fc717062a3bfa781c0ed03464be277fc56327153bf62128b868fab15ac2af8a3c8d8f054c3ea43cb87961b1ca884c698bda4ad2264d2af099231a2540c5c115012a8e3a28aa29dcb0ddc88e4ee383ba17da11fcfdf047d3b762bb96ae968f07ac5a34ed9960a0af2767c2db2c5917a606c80e904090f3639483cd0bd21df2766c693090e505a765c6a52a212da68418b689d87292c2ad8a3c9c670c6c7194e8985020e747134e538b861d92719d6ad25f938a67ef8f230571388e0fd95589c332acc70bc3ef1575382e38385a29bbb035406c85f69b9f10bc05584d29b9b0f041e180ec9a97352c5ae4d9f8b8a52142d180a70a3d35ce15c8e0b057914be268852f09ad353602490f68c1707ac3054d4b8d262ce2417c82f01d935260fc812698d3176cab547998d2e1e62126c3af049931962ad8a8898171d0c3a28bd89813046c1af4bbd877203b25ccc3992be92d9635295c8966f176c5e74afd8f1e265e2e3862092831e4c9cb4937857a411c705492f8636076c0eb80c706c5175eaad836289831c7c35c8a930982077435086b924e2175a493c30f0dc5038e39380e28f9716ec8ac45e78bce1f2a071c78301c5242639392e49087035c81441ff81b203a40ff477f8be603b2197c32f0b5716ac25684ab1c2d16ae7ed84b51c310cbe70d8fe309623f72136c26d072e0ed44848df52afe1c7c549870f065e24740eb85ed0b550cbe1cb83b52daa37d4abf877f065e1c7c54995490e1e1a84981945303a2252449f88430046016c28085ed0b911dfe3c385e90efe48ec4ec490984da224e1da90cb0cd51dfe18787870efd174e51d85d28eff250c4ec877e905f07f431045ab8b3a069c19190b484db09b45a14555932e1542136cb010aaa20bc44985ab0aae40ac331878309521a7c2df8b5316b629fc2ae81eb14560da44978ad50fde213c18a8fe5048e06cc8b882ed013e5194555826d07324af2449c5ab105e15543c188930bda171460585192d09224e3c185bf0e3e2d4c5a590cd1126222c41a895f2142249c51545ab8aaa20bc59b802916a62ce40f585ab15561a5c57e45ab96722d4c387802907325b444a085c916ba17b428c8693121224dc2d54b5580522c4a4a0c7831816172499b482f8aaa20bc4a0401b803637725a7c01b1c65148600d85208a3f006c28f43bf80360efa46bc01b11ad1f9e00d87e68ca7006c329425180360942261c01b098518a600d8628969b006ca6042f780360bda2e9c01b0ba52d1600d9388824f006c0934b31803658da581c01b2d992bfe00d95a095af006c9324a7b80365bc24fcc01b25ad0c0e00d8302877b006c1de49d980364bd24e7c01b2b9d0ec600d83b0938f006ca3449ad803646ba4d1c01b2985267600d91c892fb006c77249798036388a4adc01b1d11256600d8efe92af006c8e2494980364b424a3c01b24c1250e00d908481db006c0764037803600da4a0d5f716bd038e35c828101c524de0ce8dcc8aab15544d389370e3e1e0c2f185712262263a2aac555160124f60f081b2926f006c49b49398b8e15cc95240e381c61de22aac01b0f06269c5af8555145624de2f1928123a215cc1e492f503f218622aac56303ca178c9409131073a1552497d0872142249e3398ad4924707941ed470387e24b9a2aad52715a9065e35c85df032e15548fc870312f20e24b0349198d46560a43bc39d15251f2e00d938f0d3e1e0c2f491c50dc61ae43e592f4905f539c5a9482d8b8e1a7c1588621091e041c9ee885d004641123a5c6b923a11cde0f085570c411cce3398a2a8baf006c3c1941f2ac1038e93980e312f112366ff8a2a840f006cb0481a52622126434c83890ca61a2c93080a7290903961408b31033d00a6014874316c103866e7848c80530394103806f0e8a03842eb8b03073a00a45aa83c5105e2b5a014c20701ca170c014420781ca1d142eb8b65040e155c5a286e98b864a92103c2070baf03942bdc783181515562e185df0e0e1c042d1867f032d0fc600d8ff6840f1d2c3a28749177a2d920cbc5df26a104c62e2922681cb1d1c3a28b4f0d321e0c0728197109e2c3c09841978e8e039437786e511da20ec39a8b511bea198c1ce83c514f62d3484b8ad082631d1c3a28b4f01c22bfc6cf83d481cb1d1c3a286b9169d038e3168ab081c31c9c3a380d30e8a2d3c1da8a9281a717b443c406f8bda55fa035c69d0ec901a62f6854e805315c495240278e8e406a00dc01b12923d52012c401138d006e013801b01c2255a00dc02701c604c4014802701c601bc03589d900360d945cc894701ca15dc069855b0b6e154428987368037009c4a389d9005201ac0348025003604dc0c881e1040e1ba40cb420780d603944ec85b70ab601bc399930d11d6172c44585550a2614920cbc0290ab616dc0138525112223cc85c87330e2e038c49e897d12b104c60fd857b173103864a3806d1231034e38b893c8053255c013c027135a00a4013951300db158cafb4029804e) (q (ReplayFast.packedGroup 6 0x158c60f51a78b864f2270bd0b50d2e385a264c5730991469639781570a3a50f2712c0f71c49468e3528998a33b0f14719519980be4aba8cbc729152535e60ff847692df25bc6bc8d669ee71d542d14d1b86ca07ec68d419583f6054c0ca85731ee60662354c3650d51465630e852b0c41089e18e8226a3271504b3549af8b8626ba0cac1fb0ae6054c0ca519188f618827e1c3af22da556c88f419b88fe11ec0cd8fc3236d4636a8690a0a3170434160517f876a10128bec793297e1884707917983fa0bda65dd6bd197545be0f981f905ed45a63a58258a2c708b4b5150df8e0a1c2c86f4a518ab629428b0c5d727fd43b63c78e5296933f7c9a24a43a11a43b2517ca431692158c517515f8f26394a8adc7130e8645648abca630d2e2a0a8a4d21109a5444e394959322260d8a84dc5c52135451e90891f70579450e71c93f10d1544fe803955b0a9d44e644690cc9b272a140508a649af325bc6bc82631b2544b65c28bb7090e2f5a894c49301d91b4614781a68d9f1b4436780ec974f2e9c5eb51258d420c143715123978a07ac59550e58502439288ec5192b19446e2dd8bc4a23314540135097a12e2d7a724ce49000d444e28e853f22821df2261c0370986046c2a743ab807a0eaa887c5e30ae62f22885c2f70d1142ee85d90b6a213200c26b5107813a034442e50fba1f65b62881c037093a194a87dc7072bc143d60f281aca1db363475150eb970e1a5c5634efd9dfa2d82872c39321c2030a420d44508ce2102871c0e7050e43821e7c38d079e43861c681d507253d1e7a38f4f08ce357286fc5db2a514376075958e9bdf4e346f750d9acfa59ecb3f50d78e864c6285dcdcb0abe42d285bcb390d2e2aaa84bd097174142d6559869716d942762df85b5171d425e2128b849647079c0f28b22a12b293c0f58a20a04f56ac5064a398b7e28e224bc49724f13f3627a868a94a3158c5284ba9975229727b9c04b204d368695185509b332e4c2128b7c9b2f041c2694a3588ba3e3a509ca13048e28d26c5cf731b1536466cc8d9108d211ac7e64d919b2e11946c84d999b423662845c10121d5421616d93e2a0ff075c2a6507b81425082775c5e50bc2250a71fce3f1a4d28463218a109d5711a46934ea99d523ab422e8eb295b73bac69e487590ea2b6c7554fa39a56098c6964e3fa702099471f4e979d2e35d221ac05b0869386e7d781631dad35de6bc845b1aed03c6a318ec901e2386a7b9cf731afa11a47db4f7388d611946bb4e979f5211847d649bf9d2e26fc6b682671ee53a5e7d18e971eb541de6b68f9708c23e427f0d44f04ca3df62338f8c9e7f3a1c1338e94979b0b1c5e64da1acaa3f4a6c5cd8b1afd36767bc84611ef9362e7dc84671f7d1fd607987f4859b0b3416a8d8a966f2cdc6bf4bcd81f6099c03dc301232201ea59bcfb908ba3ef2150c2a122852bfe6b38d6b08b23592574c03b000d254607c81ee90e721cc4a894431b4125464a884591b392b2e397857302a62cda50cc5e72a751e9e70791e28f3716fc2da8b8a891f123c15846eba69a18a457f46e98e52546a12cc89d04b22bda373c4e30f3519d62af95f684b3286444e8ae304b215cc33a8c511fc119d644e8f3f04b3286444e8ae304b21d142b986750dce3d945728afb073231441588713219e2bac2e5915106261632373d55522b21bac574467595c624e450c4259a0ee1d148ac93930f4e1b9c2ab88cd1596474437486a504b219d42438adc959741dc5654ae9acc22ba2571cbcd113a2b8a5e6c89d179937be6f78ae4a0ef1a4c56e40698a321c9c034506f9c060b02835c57315f9419602f85192c9d41661cc869f20b2418e04d8097057d41661cc869f0e4e28ec5f4954912ae5a44076505382ee1532824c5730f1e3144416503b8c4a1a9ca74502f8d424da2814c0fd00f93f760f0954e9433227450b889d1432158c5724acbaaaa2bea536c693146528667ee90c5143229b4565873911ea215447987df11d6430c0f2892320520caa7eed0c51fba1d3444c8ae49fbb1ce447587451fb940a61348168a037411402f5013a9e258143714fbb84ce3eea807c78308751dfe2fa877e8b0b16144a4500584da2d22499d59112662c72493c69f124d24be1e1892e8bcf177c2f34e1f8206387a709c5711c2506062718180859f040416745d981f21762072c39901c939062f28e4089971c9c2654ffd821a1e825b0c26d16c10f363c283cc8f530e24b334677858e1ea21b3c7450ced03161b380c49fef03dc90b4ff380c2442a0d7c5bb035d0eb62d783ac9fe3018c93b479b81fa1e6a36ec2cb0db92c0e04b8b0293fb039c4fe44bd884a12f2262c46109891f9616387e49fdf03fc8ff4073837a01ca0c0c1bd03013b6e1628eda913f16cc44f4ad7adca2b5a7f6c69d2d950b3e270925c84270b3c1094fe5a43648d24fcd21b13f13f8e3c7843a9487157c2b58a429163023c4584f07a6b63c1a7f0c5bf0b6a2b827eed63515c9256e1e483c712b53f6e01b80ed03e63f0a7ebc5c1170d1d4e3a9875705713f563c9916095471d0c5514bcd95de2f345724fc5973e2f0e1f78bc29f87066c08d81989f770b1ca9c4f9f8bea48c27c1c7170e2a2bd2597cb2f17853dbe0d18f6f0b4e1c2c70a4f6f834616a27b5c95705420a3a17fc2ff16da16cc5c54be987922fa2761cba30ac6) (ReplayFast.packedGroup 6 0x104c46b4677841a19dc1319694a3b329cc1168aa8a3ab15442a685191bb9472e23f95e497075b6c5c151c997562ec45234a878a7a413a502d31d0b15280e50185690ac62a1a501ca030ab628128e3c53f0a8e411a8e2c5430a7a411a8e1d1b32a9a424a8dfc8eb11d2226c80483eca37303d46e951b389be12ac81b51a3820a134a285c4590a15462e3e790fd09da5bf4a444e37807e01f4b4580f91e6936060e781d12afd077e71b81df1b0234a21fbc3f70dc53a9e350918a9b07360c7535197abae4ffa8c5d211231602324ffc9ff0119438e87181a716dd45e617396051be93026a58812f138e30228b4d1b31eed451634186d2a2533a7c74d84591d391e6617a8798a1cb02aca974e3b9c76393286ace492c66116c72550b592920b0278ccfdf2b5e0e3276ccf191db142262e289189fdb4ca485790cc9faf4b8c5d3489f8c4a227a792c7431e071d1c5dc4b7d96c217345a54215842a2df2767c3991de93aa684481b29c2f02a408843b9877205641ac4adb9d522b6a062c31b075e0e5c0624e0b8d360364249885c9b770c6c9714d498c5a342a61ecf891f16118457f4b038e522c0a60ec39921c92f6634f910b05ee0a0c8948686977730f47cc43bb82a63c4c1dd883d2b2a577caf9964697070c6c37542af8d460abc0524b7d96823f443714b6ba9de534a59fc01d005e10dcaf14b03878a53e2573c04f086d294652892da93df0dcc11c49b78d3617dc8a296b692b7180443d48cb806a54f2367c237063d0cfe34d839905020cfc05580a9092e025c4d689f921c2256c36784930d15187e1cc828127320cfc24b8097015626b44fc90dd16051776195831304522daa1d9c6a505da0eca1e7c281079d162e2e295cd01c913263328a2e895f215c91543eda876468c9d340e58932067c0728707040d0f3614092e31c1a4d2c1d843b39bce35ca1bec13318650dc60f58d4e854707d48bc42618066069a052c0a504c22df41f78b6c84c32b9c1b880a504c22e1c39483cd136e0f2ca0f80ed170e2db4903885b167e0a8c5194371814a09845c3831f22d1098618f80a5160e227456e90cf063623d442a88e9201223ac8619555065651b4556839916d62e0c1d98b6d240e352c3328e3317020e741f640b18f064352052c0b1014a2b9c60e8ece81632b9c76780a5063e09645738693076627bc47c8b9f09920e649038bb51a9602c45ec928123a209845dd40b18a2a1c4c867915111d60c4c3f690c3111602c498285cb097624f430f40a5814a2b9c76740a5814a17741b88e17073240bc1be858b095e2e8a2c5c3ef178e12be3c18a3b1cb2255c86a437da19e23d442a831b16d50dc62ee837115961a5c3a5837d1c162b1a1becae70e26433c47587ed2186222c44d837d1c1642d21bed20722a24c1437a84bb095e06cc0f08e0b06fa42dc2c585cb0c3d177605286970bba35241f788ca9a932e4c57281eb2d060e741cf8405174517765738d49240e22745538ad50c5617726a4cf03216925a69cc85dd009225a22eec5dd1fda1c240118a8086e304cc18f873106e2080c4998dba86e30dc45738ecf1c1635221b8cae702660c7c39883711d9e3c9410189331cad3c966a48f03a732177438486db25cd35265738fd6814b0c7c79280a516521a4c7674bbb9a92465a052c31f16163c944c58899177646e47f6833f0d3a4e642ee8023014a1c245408e0d2b963c0a8dcc31f1e4a2aa434b8ecea363170c7f151978ae657aa86ac69921a90a8e2f182a29c170c6c2eec33f1fda4c5c97193991606007c0ea81a72c8a38342ee849b1c152cfe1368b3e96d74b8c5b593989fab0f148cb49998c6619aa311c6231331346e5be8697157525067d081b2832b15cc68d81951faa1d8c4a051a9a56e4b2424151a7946628f42128a2a9faf46a444c90b49d9f4b1437286ef22a128662e38a189bb3099c6ec462b8f1e469a113c62b044d249e3c88926892f18b424b458d8b621632766c7451d9920b63ab882c8f530e0c3d44d9f81a2367a274c1c309d137be080940a9b0b1d346c24dd989c23762581c1091605205e767836288a337bc9c9431f88a20c7c362ca79127e0ed413d94531e2a252436280c0863f114440b884b09ba4dc47898729072e5b6c9a0916d125e0c7c4ec87a91bca069c3ad8c68902f114439886c9876a5b541cb87870e4e28ec2e98be9077e250c1b981f707f116f636491d088a3205c2de8b8708a23f5c60592c4a2c73004669826919390ece8b183b310b629b28b1ca5510b62e7a540c19f1c1a127a2dec5bd06162a049cc8b110e261d0c60e9158a1770d941d78238983b2cbc60e83ef07652a062de8a79127e2a0418586a10f261cc413d90bb06e60ebc8b6945311ca072c0fe8949003e4ae44f481a71fc6177437e85a2a17708e41ce947d11fd2a0618586a10f2607eca29839d292a23fa126c3650499205e2de830b273116f62de91631fae2e8c1f78899178e3b0c2af8d1b16c116f68b18a81155a170440b87311566385c44c85bd21752a0654090cf183f23ac86195328b7b2ab455985bd102e216c68d8c1ea2c7458c5408a9ea2b716f442c4a819502456a8b1d1b115f6458c56351b39ac611747bc51b1a19e23ac86194b7219e23ac8618ae72aaa1a5ca4c51af8f224cda8d5d63908811fee3fd900a9bdb020c6f645a7813202742d351a9a16a)))) (q (q (ReplayFast.packedGroup 6 0xba41ac825882431b6c11a801d0c320ac43c7861703ea029458280b30b8603ac27d84f70d821aec7918121054621d446d832e854700a4052822916662cd459e8b3b0ac614543128a251dce1b1c56641218c320ac4052858902423abc75e8d3f1d6e3a1c74a8267017d048630c82b1014a0484a7b4235856202cc218401d81660ac421882b10f1e02cc30c86170ebe07d40528589003a2c1411487310b861d8cb4d821d2972154c01a8023054608d40fc81fd057e146c2b596a3146228541978349182508d630c82b10f1e185c3af876303ea02cc0528589003a08742e18553297200d401182a30c9213ec58282290e621f9c11a832f1b4615acb518a3117922b62151c21d0c9213ec05287310abe0fec3f38da3046b1b6c11a8ed923ca45bc151837687f707e40fe82bf86ee368a00ec01d005e10cca5c821c83eb18643c786170ebe02cc15f8763056207d436d843129de232c11b8ed929a64614455887483eb18643c780b3057e16241fd82b12d3610c459c81f504390fee3c782bf045202cc30b85c30b5a0ac484b8bb7174214549ce42bf81661e3c30b85c30b5a1d8c3af82b10c32078435283fb212e2e145db8ba10a2a4e9429393bb013e223c56282bf119a09c480a896917ad0fee059878f0c2e170c3b186192d3607d4aae93570a9a1c2c28e81732ab645041c741f5a9724d5c39080330a36153c0b981cd0692056a059c49b07f60ac43c786170b8602cc6e3861911ee07d40ae84f3014a1d8c3af85f9093e0b048fa8669028e11fc8db92051ade3e547c98f9915d2139c93f449f8c3207d40fc81fb093e49b224dc6190f1e185c15880b311ee13cc3b1875f0db6029416091f50cd246dc9028e7687f70ac43c786170b8602cc6e3861911ee07d40ae84f3014a1d8c3af83fb093e02942fc91f50cd2051c23f91b7240a3fd46b3849b1f1d127e30c878f0c2e0ac405988f709e61d8c3af849e87f7057422b85f90ada225487e918b13ba0fec24fc6db05810fee33492051ef605cc76840b38c3207d40fc96f702ba1e3c30b82b109e602942e187630ebe17e40598669090646a40c486db058248147bc8f811eee0fec7bf40b383f2029427d80b320c6255c07682e51db102ce2a984fb03f207ec0598669093e03b41728b85065e19ec1b7449f803a00ac4dd813710e907d630c82b10f1e185c27984f5109204cc05285c30ec61d7c24f884720c61b6c1608ed90cd2199423c810705ca3f7c4a491e903ea0ddc1228a08908f1e3c30b85c30562186427984f5093e154c36d80b3026602942fc866908f2481400388751cd639a473a8e791a5639cc737808f1b2626e4557837707be03ec8d982ef1cda04ac43e449f909204cc05287630ebe19a4241810b256e43fc36d801f00460b049bf849f240a38f443a8e79108e39ca424c133014a036427d84f70cd246a443a8b84908f161c5bc44f585621e3c30b85c31b8e186447b813309e6029422b87630ebe17e436d82c10cd2472c0a392051ce239a473a8e791a5639cc27680fb10c22772279c6db0f1e185c3b1875f0562186497494ef119608dc334866529a651ec76c82171156461411d804d090613ec279916f2dee07e44ec91e489e737848f295532ac62fa41bb825902b60cbc1228a3689372ba493f43fb88b6355443388970ad90ea62cf8ab085071cfc774424d804258aa09fc13f049a356c22f8d5c849b11842318f4e827f3d246ac846b1e9504c68b6819d26820a0c142831b2dc65a641d78397018a0f443c8869909ba08dc09884850d060fec27994bf061e250c5a781a3049a04fc18f87cd108a0ea443d9213219e23ac47687ed053a47221d4c133046e39ec1d48e6c827f1e441fd9341050645b41cb83af0d3204c434194bf061e2d3c126831b09ba13ccb4c8237050a03141e89205027e0ea40998e7a827f1e446498f750eca1664aad83eb09360ccc09f449bab6a154c99243a98cda0cb424d83a889e75b8c1cb8e1520e2250c751449b85ae13c48cf87692b790ea616b866d065a327c3b285992ab63b540e283a9108e212424d84e51f31126e16b831b0d5e18cc78c911e87f704c48b680e909e613d424d91f6827f3cac7c38f850c022f12098c39726820a1418d8a271e325a6411b86990f2245b41d780c5065a3f0c37d87011bf204fc3b2836306ca556c2c081310b2a04cc18f92051cda39ec73c919f07f6241a7e1c39726820c6cb4c82370d321e4414196e322da0ebc06286870d763f0c0d1894301da0fe490489490266521418f920518564ed27e1c39726820a1418d8a271e323f0a909cba911322e8a904c1f70499481654e822d15893d76605945f27263d745635041a90a41046ee52038f1657a25d7c74f175e45628aac2031cad237638d83352b122372706c55d1fd90ad617a822d056929e6123895f9caa0bd48aa45b78b6e157445a895e8ca7091c8aa8e54879b0e746dd43218d320e5c140830b14f237846b994ef1196014c10d832120ea194c70683cd282547fe56a8b0127462d8283bd0772cae11ac22f8d668b2f1a4c2cb5025821640928fcc735219e1c545b151f7aab6401c9924a09973628228f9c36d0e460dda40bc7010e12205c97d4ba994a22ea28f8c9cf02b547ae4d68394a3c71c34823812916892c160838b04a10b53c43279084a3c30b1c1319470a2cf459c28551dd8236) (q (ReplayFast.packedGroup 6 0x12d47d58fa71c5e4fa21aac07103c2129c7d69121226a29f40ae86d71cfe046c51491cd1f4d09e67d982791f3a043c7998067094e3eb41aa900b110221f41d588a50d5a06021d5c4a722423b1a1aacf33011e3eb42538dee84f3023c0338fad09c6129c07780d901aa329c17682cb1c3e37bc440887f10fa3ccc89a87bd117204ac6ed810b0552071c7d28f051aea16ac76b803b14fa3eac091851d02ba12a425a815b1f4e0d54b289047168901ce0648fa91f6201cc7d58407020a35d47d68fb1094e0eac13c8fa6875700fc8d984ab1102217c21542799f56101c0838f33037a04247ce80671f5a138c25380ef04f23e6ca508dd284f301547d58109020a3eb413c9183055335d45cd83ab1ea109e62038fad09c6129c4a54073820e3ccc0de81091f3a019c7d684e3094e03bc03987af0f7244d487e88871ba609e42848e1f1f360ffc25488ab1f6501ce7d684e3094e03bc039850e84f3129c7d684e3088101ce0838f3300ce3eb427184a7110221f4890827929be01ca13cc1091f3a04146ba8fad01b2329c16482cb058a3e947d98f9b0d0609e42508de507fe4f6c15488ef0eea18cc237427982123e741628f9b05963ecc0828d7504f23eb2064cfad1f62138c44a88491f56105c0648e07020a04246ba8f9d05960b1427b8fb31f362204455913504f302a426388ad1f4e2e6c13c40c99f623eb427180c90f82221c27b40c99f6222544248fab082e03440648d75021a3e7416582c51f663e6c45586830952419c98485c51ea239fcb1f82171ec103264248fab1f5a138c4478f9d021e0322447c417094e0b2c16284f71f663e6c44088ab226a12a452d82ef11cd03264248fab01923eb427184a701de223c3d787b9114a221c68e488f9e6600ec03884a7111d21267d684e3094e236c440887f226a21c44248f9d0212043c0868e071e6635d401d888f94fa1f1c44748499f5a0b2416582c51f4a3ecc7cd88672126161c42448db894e3eb40778509095a381c0848edf1f3922567d68fb109c613d47038105020e13dc6ba8f331f5a129c077854102ca223e36b85391f5d1506030888110fa44d4039800300f913de2538fad01de143a27acfad1f62138c25380ef011e13dc76b8063038e13d227bc08f1f5a3ec427184a701de036406b80d109ee3ccc08593cf1aea3e74030803b0b563eac20b88951bb604ac7828fa50a82348c03f45419aea00ec7ce84a71f5a03bc0688b9b0a8229f43d887b90f7a221c447851c8a83048c653815d2b861cbc2a088d71cfd22562538fad01de21f4284888f9c3e12d47d98867828e3e9a2d5cd75007601847ce808f1f5a138c25380ef095a3894284828d10fa3e6c6ed812b1e0a0e247d244f79f6206f40478fad09c6129c07784f709eb22e4067887d0b02142425484ad09e913de0f084a700c235d423c899b0a721862253cfad01b2329c22b84a71f5e11ac232845f1aea3e9c7d4810d020a042c20781471f3a381c7998fb30c060b2c4338fb10b5606f482784f70a82018c76b48679f5a129c7d7846b1aea04347ce845f1f5211947d381471f660b2c272810b1e66180c0828e07011e03bc06a85451dae018c0dc9475095a1eee73f864d8f5a3eaa2d5cfad094e3ebc2328fa708d635d4027845f1f52103c06889ac89ef3eb4271808f01de51d406784a9095a160427ac5531f55129e25384571f5a036427b81470c923e9c29c853109ea38e476b8fb1021a04140858fab0b5638240318f9d1c0e3ccc43087bb10ae22940398aed03020b14336876723ca3e6a27bc4a701b2329c7d984f71f4e3c7c637864d1cfe56148db44f789ee3ec47d684e501de119c6ba810d020a042c7ce8e071e6612d443086012aa113de29884a788ae3eb40778e971f520434082810b00ce138422c8f9d1c0e3ccc7d3808f111e1eec3de81791f660b2c3e2807309ed05e60868f9d00ce3eb4270810b1e660414703808f111e1eec7f78fa50f82221c42b87bd009e03bc43388db1f6205e47d58af10b0246eca6c4179821a3e740858f33020a381c0478fef1f4a03bc6538411112a3e6c16284a70f8a3d440dc913b02f23b5a46dc10d1f3a0414703804f1f5a042c799888f10ce1f0444384e101de180428648958d060e147468a4127d5129e408808f1f5a03641629347035201cc3368f051f62167c253486790ce3eb2447c04f10c2219e25484ad265e3eaa430d3091ea239fc0c2913a90930e247824847828e3ea23f3c5451f511eb60d48f05023a526a3d0c8ad1f3516260d48f048a3b028c14683891f3513de0dc8fb10a6a3b5a27acd751f5a3a5c2338f1f1f4d13ce36b922f1cfd128e43e940e893f0f2c076449b8d4a23fa219c7570bda1eb21fdd2cb280a147a1acd08710a60cac14983da869309ec15e42bf834a440a151c1e71c1908d62dd90a103ce3aa20fac6970f3d049e08587a08243152c2a6851d241900ae7df8fd304ce36d200ec78f0c2e16b41588619016607d40528b05003a08d4015800702423abc75e84b511322cca090c01d056207d405282290166048435c86b72a8a47e2090c02b02421b6c11a801d0c320ac43c7861703ea029458280b30b861d7c2518875166626542b18a2503f65bdc0fc825901da1b0c5e4402b8242186405982b103ea02942c481331a8e534c46d816b00ae07ecb7b81f9006200ac7ed812705ee) (ReplayFast.packedGroup 6 0x3e741f982c904163ebc29885351f523b5c008815d24a5082e0398d75021a3e741e982c90376000c703808f002e129c7d680d501a2180c105815d02c239fc76b8545245e3ea44e3806707fe46aa105c08f0fea26144bd8ded123d01ce0dd80031c0e023c00b84a71f5a03bc030803b01923ebc3e387af117231140d4838b1e09000e2538fad01de041408481071aea3e7479983d3037603247d780730006032a064c53104163ea2039c60302ca44dc3e340179f5a005c13a8e0701923e9c0398ca709ca138426f8fb31f523eac29e8543098e4f2a039c2751c0e01cc7d782791aea041c79981651f5a180c93f80c91f4e09d470381071e6609e46ba80171f5a0344653803d1cfe3d4413b8fb308263ea42ec8ed70a8e14fc8ee44138192219a13bc0050012000c0398faf04f235d413a8e07020e3ccc0b28fad0c0604247ce8017094e0b2c70f948f11023b5c890854508823ea2065c0611fde128a064c0731f5e09e46ba82751c0e041c79981651f5a180c0848f9d002e129c0648e370f6a1ee43fc88871c3e3ecc27b80cb12a20f441e98fa50eee533cabb427584f235d40398faf002e3eb413a8fa704ee386c21487e684ef09d47d3827701a2036400b80d7086a3ccc4be8f9d04f235d40398faf094e3eb453e94650f5e1ee41448291051a215c4438f511f36474c96f8fb30cda1a0c5768faa84eb09dc06880d9002e035c21a8f3312fa3e7413c8d75094e104c13a94648943137c7d5441384ee034406c801701ae10d4799897d04f235d40398fad194e386c73f811b0a8e151429f841311ae0aa47d4427781a2036400b80d7086a3ccc4be8f9d04f235d404780610b96129c7d680ef095212b425b84b9096a3eac7d384112c1a589c1d4866d1e0a09dc7d984e50596128453e87af10de22e435886af038253fa250c2791aea01cc0688ca702ba386c73f80590942046c1f842778952005c7d684ad1f5612d47d384112c1a19b406880d901ae10d4799897d1f3a09e42158f9b058a0a3413b88111fee51ec5cd44a181aa034402c811b23e110d613c8d75007601cc7d78017094e3eb430187c70f72221c0d48f0509423e9c25784a9095a10d2257c4a71f5a03bc06a85091cfe137c32644a184f235d40398faf0076129c3e387b9110e3eb4301801701aa46cc3dd427980e63ebc00b84a71f5a03bc06a81050216381c799860304f23e9c25a81a91cfe3c143d680c308df3eac2c084df095e424a13cc2791f52005c06c8ca7081e11cc5434279820a381c0858f3300e63ebc00b8fad04f23e9c23784a9095a3eac20883a90b1111be7d6810b1e6601cc7d78017059e21fc1d5c871020a381c0858f331cfe03541d581a90b020bbe0618f0484f3042c79981051c0e3eb425a8ee1059d01ce00b80731f5209e470382ef08de3e9c7d684b5021a3e7425384a11f662ddc43f87bd10c112860338fad09c212d42998fa5094e03bc25094d90bf21474284453382163ccc0868f9d011e129c7d680ef059206ec3e144a19f5a12d4253858109423c142cf8dd11f55128608581a91e6511be1778017194e11f4027853324ad0bbe13c8e071f5a01cc7d48017094e036406a80d701a211bc799861112fa0bbc154850b1f4e11ec2508fab04da17dc2c08dd08a173eb4077850b0a3b22048908a2885533e747a882a922ee4c22250c41108f62442177c0d101b2005c06b80731f5209e42378f3312fa381c7d684a9095a12d47d58fa70822128489a82ef05511286254801704f2381c7d684ad1f5612d47d3841107523c14b06859b01a2036406b80731f5211bc799897d1f3a13840338ca70a6614d43868ed70cfe06fc9f28fb288df35d41058fac886b58a47d543ab81aa2bc43dd42799f5a005c0398fa9020a35d40838f33041714d42ec8ed6819304146ba8fa9094e03bc01f807d0f5e3eb487e8a2880e714c400bcfad01b2329c7d880730bfa3ebc00b8fa908ea14dc2968c5e802f035406b80d91f5a3ec43008f331292381c0858d750076043c7ce85fd1f5e129c0648fab041612a425a80171f4e3ecc20882cb04f254e45cd82ef88f610d213ccfad096a3e9c7ce827585120a441468f511f36016c8c0420b81923eac06a80d701b23eb43008f331292381c047810b1aea01840878f9d09c6129c105828905220a347a88f9b115a4b7c7d9866d05961b7486085cf24462212105c0d501ae03647d686011e662524703810b1aea138c25380ef2e22239a064cfad0c023ccc0878f9d01aa035c06c89491c0e042c6ba84e3094e101c06496df1c9d03267d684ad094e03bc06b828905220a347a88f9b25be19b490f40739f5a3ec427184a701923ea40398e0707563ccc085810f1aea3e7401d820b1f5612b42d58e2505de4fda105c10b1aea00ec0878f9d04f23eb427184a701de005c28493f710fe2e6c3de88e705120a343d04017821e3e740858d75011e019c7d684e3094e03bc06c80d501a2329c25484b508564f0c7d38f9b08224fa416284a10cda005c40a912b103244d43e293df14fa0aa40e18ed702ba016c782812323e1005e14682c500ce09d49a3820b002e3d445a294a12372070c0e38f0502463b5a1d5c08f00ce3eb42538def075635d40868f9d05920b147d28f9b07121622215c4a9096a22ac2088fa6875706f47d684e3094e03bc06c83551102229c28484a9095a))) (q (q (ReplayFast.packedGroup 6 0x24703817914fa06643dc81db110e1eb47d584df0021002608080570006025c86d84430952131c7d5809509be1424440887f226a21c43e3962f00123d4424590f1054e4e7c7ce894701963e92040cfad09c6082c7d785fd0b96028c7d38059010e020479990331dae071c0ea81811ae9075622b81d4838f071c02b87cf114a0aec2ea8f050b02111a0eac0fd09c617f48e040818416172c0518fa7010e020460a418188e615320bcd5810b1102067d6820b1f5e17f40438457000602146ba900b037a040402b88811106150489a87f914fa0204b1789511c0e0bcc7a890f11f39028e1058faf1f5a021c22b80570006028c7d885fd09c605e479981811dae02146ba81cdad161ee444380c9206d06060de810109c617f402b8277030217542c081d51e0a0aec3ec88870399075602b811d0192069c28481d511023fc47d287d3074a051213bc1011152220c0e6c0c90a1105e67d680a31f62138c1058faf0bfa015c00181791dae07340e38f05088e072c2c082010baa05f44538d75226a5a2a0e6cfad02f23b5c0438057057606148288fa90f6a5a2c23c8d7482f3000c0b581cd0401028e13b8f33235a000c043820b084209dc79982791dae3eb402b8d752d161ebc3e7885702f2028a13bc4210416021c00182771dae09e604296a684ef3eb41058faf0c0604040438457019209dc782811d03ae40b423781a684ef3eb4064808704163ebc301810108ae09d602b82bb0fb2221c288420b810e15dc09941859baa28a2064c003095212d42218e06810f082c9aa820b03823e9c2bf9035030a3ccc6ba80c9041607047d380871f59032601f80f900ae01f43dc88871f5a03248058fb084870c5478690a084173ebc9b590d88387390c6ba41c1a9d646da097ca7d2822381a092c05726fa17648288f330576111c7824087800611642338fa9010e35d208fc4451c0d03c61488cba81470aec7824073880e139c4a58a7c80af319c73f404b8fb605a200bc12f00a206a47034011895a1422001c0d101aa005c382804b0022381c082800302ba13cc73f80511811000e0088e07020a35d40848f9d00063ec40258f331f5a129c03980571f3501ce0308093058a37ba02bc0111c0e04146ba806102123e740018fb100963ccc0de8fad0c02138c00b87090e0a1c2c0778ca72d920e147828fa501220f4cb1040119cfe012c799801101aa06a4177404b9cfe00440018fb1002e111c78281c30096015c10c823a80af035406b80d91292381c047810b1aea00ec0878f9d1f5a000c7d884e3094e03bc5cd8f5114b603c414887b105960b143de8fb31f36393c051842b1f55012e0878f9d01aa035c06c89491c0e042c6ba84a71f5a015c02c8b9b1ea23e9c52d829122ee482a008c003002e1c2c7d680111e0a16943af87630b8a012c70381a91e6639fc085810f1f3a01cc02b805917363d441608fa7052212d45304073802e39fc08f81368097005c73f811f282100467d680031f62138c00b80d5070e3e941c5831b03923e6c0088e07020a04240838d751f3a3ccc5ca860107a61fe44a8815d09e5004600b83871f4a0e2c6228f9b00063ec40e48fad09c603bc0088f9d021e04347998d750c02018427a91d706aa3ea2008c01707163e6c04983871f4a31140018fb103923eb407782ed051a01cc6ba810b1e66180400883d303de39fc0ae804b20d101ce7d680031f62138c00b87090e0a1c2c25380ef194e01c4030803b28c632dc8868b9b1f5612d48f18fa68023000c7d88fad094e1fea001c0171f5a00447d3800300e635d4b4587af0f7243f43e78857110e28a47d485310a8a3ebc76b82bb1e0a04a473f81251e6605e622385810b3e424c7d541258c0646cc8168faa80e7000c0088fa7094e3eb40868105021601cc7ce8e071e663ea404784b50a8a3b5c03181b90dba39fc7d9804b024a1efc3e982bb02db541c7824125802e1c147d68ca7241606a4144828d1e0a1ea47cd40038006042c79980731f5214c42a28faf02c23b5a039c0111f4e04147038fad096a28a41d58862800705740088fa7002e3eb46ba80731f5213840b681250a6a49ec7d7834d08523e940018e0682db00447d38fad1aea01cc7d480d901aa035c36b89491c0e12d428540738a62151470d40119f5a004427284e1108e3eca008c0171f5a01cc0b68faf0a6214d47d48ed7038200446ba937d20a2082a008c1c11f52129c077810d021611f47ce8f330372004416581791f6507060ae80171cfe047c8e6416d80e6005c2ab816d1aea07040b28e1b1e660d348778e7e82db155c00b87050e160344027816d0aa2103c4d6416d802e1c14385834d024a1514abc816d1cfd07062ab8073002e35d40e082431dae0d3409291b72559090e7d6855703823ccc12187d9110e503a121c20b002d070600b84a701b2035406b89491c0e29f43d790fd0f9e070476b820b85760e1c78241c1802e1c242538fad01b20d34092854524f63ea40fb89e313ba55dc7e383ff1f560e14a6b824280e7005c38487050e16129c7d680d901ae03446538fa50006381c0398f33021625f46ba8f9d0592082c0e081c51e0a3b5c2a28fa904ea29f43d790fd13c627741ff8fab0752478c25482a884eb057418d95c2841735d401d808f002e129c0778ec9173608649a940739f4a129c07781e1037601cc6ba810d009e) (ReplayFast.packedGroup 6 0x200c2ce81db0eca082c09b8c3f186208346518cad17de0a2c2308a5e841b098c10682c7049e201c413830105fa31dc5f88cbd197e078c859420b99362fb46468c971bb232220edc75d0702268a0aac69f0b8a126487d8155069e0d8493c868b057e068c38382f70b46029c82041d58d3e135c42e81cd821257620d4c75d0dfe0e4a0c2c1850932017c2f7869f03520e5c1bf875d030a126402f8e8d030212542488e4701360a1c0108031044a088c0e687732a6d073609b80ed0d3e1714371897d243a0424a97843708f619a49da85472b2e09640ef8a568353061424c85c5032a53542e2869f030a12640c081950eca017c24888e11d1a125497c81a8838710dc3328a43232106a637f8b6f004200c409b8e15071e25e41ce869f2a62172c0d489270dc64ce408481992a5e517c21b922d08f61544b2383431752102a0d4c6a523ca199474886ff16de00840188137071e0e740cc88ff16b23d720ccd205185506562cf805e830b1a7c2e281850eca0e0c8fd41858d3e521437e92cb034a06042e285a30e1e026c34f885d09a2035c06c8109014e06145138285039a00da0c2c69f0dc60a1c01a84370cca17b48f241818d3e17141cc819503023dbc0c287650092066416082b90152006c371419983021a7c2e28399030a1d940ca8199054e52120ccc0490dfe0e64817869f057a389c05489470dc506161cc81a90ea206042e287830f1e57340c28f6f032a070c4ab9201015606642ce869f03aa1cac49b41d58b8a0e64470878f0f06162c3c881a90ea20604ae6818501523dbc0ca81c314f619ec12c8957240202ac0cc82050d3e0dbc11d959f238e19ac268847f0336541c1228a1b1442293c7328a5c839b254c33541c786a60d5a0e1c5c5030217aa0d4c1810b8a1e0c3c795cd030a0e647b780a904f617ac076419987324b2c38588130a3d06060ca83990d3e17142cf8491033206040d4876483030e6437f80491c2a4ffc1c98979015206020d4c491032a02740d485ef12ad06a60cc8495032a167c04e85c507321a7c0d49075006e2d1487241a987320b043a980ab04fa00da0ccc195092a12442cf809d07321a7c018801f06462b5c70a839312f2255c05494ef058106562e285a701ca41920c2c69f290906061cc869f057a0b04a97827d168905e61b2819482db07ac9e68739073a36c4479412f80a25602092c2470005047eae390f71339047642d8a2a8227171cab940cb862a0cd4064cf371071030e507822d140d028e2e380a4812f354477982671ded021e34a8745062a5984545408195421d145898a9680e72f4c1298ea080af0cbc542824715bd005e27e87772b5900464858fef1045000e0018e7e8013025426f84ab2045000e00480031dae046c0088fa7012e3ebca648d7508d2021a004c0031dae00447d380971f5e00242fc80570f6a225ca648d7508d215b404b80031dae00240398fa90a8a046ca6982b10149000e7d680031aea005c08e8f0500223e9c02b92512d15000e00b8003001200448cd817d1e663eb40808fa70192020408e8f050bf209d2040c0111f4e025c7d784651f59005e0088fa7012e3ebc001801708ae11a40e140178276020478280a3002e20146ba40179e66025c0388199002d028e0408f0500ae000c15d90510f6a021c8d08d74810f015c097408180223e9c0408fb1014604cc0be8d751f5a138c04340a38102025c30c80088103026403180731f5200447d3800309f2075c81680c301da3eac2c082c3012a04cc0408f3303723eb426f81012a0502060088fa7001217e40be8fad238635d2039c0811c0e028c0398ed68147025c09d843d00223e9c00480570a9a176c2f280c31e0a06147d640819f5a025c7d780111f4e116c00485f909c2032407b8ee10a1100467d680a31f52025c7d780570006138422f8081110221f489a81131f56032c7038a7d1aea02148cd817d1dae3ccc0dc80108197131c221408181463ea404080971f5e117c2708059001217e40658d7501fa142425484388197028c7d480971f5e000c8cd817d122e3cca040c0971f5e117c2708003082252c47d58113110202046ba96eb02fa10b479992c901960b3a040c0090bf203f404080cb0a11044e04b8faf08be5b72051d1b700ae000c089811b023a3b5c78281bf0146381c23891330fb2221c04096eb1ae902067d680030886025c7d780090bf203f423580808147046c76b811d1e0a015c051845708e624d46ba40a382363b5c08e8f05037e044c04b8faf00ae44cc82887b503523ccc82b8d7514fa11ac7d64097801215cc0994087801217e402b81cc810312a426384a10a1101ce08d941080133eb41058faf01463e9c02c80090c063ccc8198ed71f5a082c7d780090c063ccc0408fb101463e9c043845700ae025c7d4847f1aea04949be858120a20aec782859f1f56374403984a9023d005627e80ec8013028c7d38fad010e00240b68ed7002a13842388fa882db0164819401581463e9c02c80971f5200540df816c819712b4703409781463e9c2388086802b082c7d78fad010e115c02b905500221ebc00a90291ae900568d6800981463e9c1058faf1f5a021c22b805700063ccc0048473010a3ea476b84e10372004443e8916802343f43e78441002a44ca004cfad1e6604040408fb101463e9c02c820b1f5e021c22b80571aea)) (q (ReplayFast.packedGroup 6 0xb0e3318b5a814f1574246404196c21c4c39a88eb113655540538b610e261cd447590c300822d2c04082a9aa3e0292053c6910eba1d8c1cc8f17216e029c5a5831b0e5e14bc9bb8b4280832d842da955506360aa4020838e85531a44389873511ea21541ce88ff07aa1a94154404196c216d4aaa87130e6a23ac44d888b21861fb44d089a5033a2d0c96a96c5164a0cacb269305096601042018794854f2d8447f86a501822c041538b530d422d8447f86a50e261cd447a885507aa0aa61768ea2854f0dc45b0428d96e22bca145ce91240e2e4a13cc3471d4d09de6e68dba84eb0e641e7425394761e0c35c8f9f12ae02c2127cd9d1ac509161cc83050691089e09883af04724062112d3f52bca136a111ce9f0e7e3af20cbc1970bbe4662106c0812035082e3c083a1078a0c6c88942078f0e50aa0e3c5c71015070e17493bc832b0ec46e6825883033cdc45f417194922e3c2b08b5080af015c00141558636458209bd5c716cd021e30a860f003902060c081370eae029c040808700420c6c5b78195001b1714006869f09a1053639795d0814f003483e4087830200342e2869f0102021c42e81370f1e1e0c040802300421e243c8825917ba06043ab8e9100be22bc5b783131b921e7c84392050649021e053952e8103003409b814d026e1e3c3c187910eae1d440c0820a801b021c2e292b5001a060409b869f0f1e1714043885d01b2521402a87571ede3a443c195cd0f221e243a8820d23fa26b44fc8ad70a3206941428f291e0e1cbc12c8bd317ba372447d9009118e2f6c8478bd6801b060409b869f0f1e1714043885d290a0154083800d087a3a443c195cd0f221e242c084a9073a55dc0aa85cb041a146410384370102115c23d945f1ba2591c5118ba91e9905562e292b5010f04dc36c800d087a1e3c0c087830f221e243ab8751093212541058021085e19ac02f88af1d1a2dbc38287090cc20d2c7b8400d826e06043c887890eae1a7c2e286e10db20554010802300b610bc02a866b09ae003402f88af16de0c6c12c808706de48145628b2b05ea3da20aac1550d02017c2e292b502ab055409b86e103021e3c2e287832b9a1e443c487570ea21a7c0e18f6f10ba03648fe81a5041a00dc0b881c6841b04dc3c1878f0b8a1d5c0c087510f22070c7b7869f10ba03648fe81a50a32035c36c8789006a103c21684150cd630945c19002838f17143ab875103863dbc42e80d923fa069428c85cb1d2257344d68037169a3c7c0e389f91eda085c794896f0e5e09645e98a77154a299455088e314dd071e2e2885d01b23c7c28c80d71d220e74abb93b50e5e071c10d852f12de11ec040964728be0ddc501840a82ab04dc0c0878f0b8a1e0cae687910eae1d4434f880309ae12640aa805e8417017c0e1c5c52b9a05520c2c2571b9a57420aac5190bde126424a88af135a568c79340819b922b145ee8b2b13d6020209bc181046e0142043c25914de2a840438a6480a306140aa8137092a017c4578e8d035201440e1831b13020d4c1e0961f038d070e0d4805f1d1a1a7c84283f680a306140aa813700be17b40c0818502aa01442e2869f026e017c24a88af0352512c0e192f923b201cc2e581d52746076eb188a6a838717140c28155026e017c24a88af0352060474685cb1302088c1ce83c52a5e01cca2f820d240901ce54f822d158d01462e2805103021a7c0c2815503b6082c09b805f092a22bc4c083c12a5e12446e683c50352512c746820d044a1994482847b08e24fac0e18b692c8e46dc1bb8eb500e508962e2869f030a05540c08137092a017c4578e8d0352082c4c080512a5e083418d866b14821b8c94c87972701083618d86690e460e8433186310042495a105c0510b8a1a7c0c28155026e017c24a88af0352512c248818103b654bc1128fc7072a47ac1918059009e082c106836f1cd5083633185ed0da64be4421420b8db63f1c106811104150896b63869f0dc617140c28155026e017c24a88af0352512c0c082252aee3482112c69f0b8a0144a9786e3030a055409b805f092a22bc0d4944b0302076c1ca91eb064610bc02c8225021e4e02112c69f0b8a54bc37192b30b96082c34f8e6b06de01dc331873f03c25b4c83b91fe8417151493d90df18b64e02028c20b0d3e17140c28155026e017c24a88af0352512c2e584910302131c401822300a2089c37181091a420e5418987090bb614d42a28e912abe0892113c1810d3e055440185c50352512c2e581db1f8e0e548f58313014e03b42ed85350a8a1b0c7488225843a120c0148f170f3e2d845ad84bf16b9088e09b869f030a055402f8495115e06a4248818103b60c6c4c083c51b9a07340538109044e1cb429086410dc501460c0869f030a055440181370416171402f8495115e06a4a25805102123484943822300ee1834a1b8191142d088e24a88af044501460c0869f030a055440181370416171402f8495115e06a4a2581db0dc63f1c8f580a700a20834111d2f90409083603b860d173650dc0c88a00841706140aa81370bde017a09bc181026e076e34f85c5220d075643d81eb23b104de2e28c690d3e171426b8181030a055442e81090dc6075432581370b4650146cf41378d3e171426b84d100aa06140c0815510ba042437181d50c960fec0d286470cca18cc0a3810701de) (ReplayFast.packedGroup 6 0x48348a0945280b30dac02c95c31c721e34034815b241a450407380e908aa106c1cb942908121b6c75c4069806200cc96783a907ca0f747f24059803e008cacd815a80a701641fb878d287242f438783d100d2077c1ef83eb1b060ea41d582671a7e349419881c5013e014c9ee8b05230a0a2415990891a5e171c109836715a62b3c9af8ad0813f38e469d8d37000e12c42698d3d08ca2b32034c0591c720fdca1c836b217a01a41f583a904520cac41987f10272078404f805327ba2c140d985ad123101a6a1c836b07ee00a402c8e390f1a1c8438783d1072e093401780330046146c227841b2546153c189832710661fc41c9809f082a01a451c81b1036606dc05a83f9015e0ec42fc80ef03de36443fb82670fa60aec69240b5872e0f7406f40af872e0fe41038ee280d301a42d492cb0ebe02bc05a819f039910560ce81d70362069c4d78e90872700a43c682a5070e075c4a19428854b39247559632849b50e43908059072e00a422a95ab204e03a42a78bcf200e0e4c1c783dd075236448c282671a4d04e643a84d31425037e084838f239e409c1528f5480b31c84a1c836b217a3c7c20780df01b203a427c805929d6056c2a78bcf200e337c1d483e507d638fc26684cf02710166126805909850fde390943906d61c3c1fb8447081e11f420a91cc88fb50e41b595e51a5a3a1c742847388d600a2223d43906d657940998d2d1d0e3a0c217c46300510fdea1c836b088e10bc1fb8028885f5ba49fa93b3068e39f4003842f0522399a223c44708df023404580d91819111e6c580288887079c5b944418a3238acadf4435862a1c7441b88bd29f60ce431e851302764342217ce85000e3a0c4cf8e80885b484491c82c0885711a42358f8a885352e406044158236342cac244138582013448143f387e60492205d4ef22c9100e7378e7708ca39d21fdcff9289a3ffa1fbcb371aee11a42318fb4810f1e3438787e30d423f2c18580870dc50fce17394f107e90f3e4a383f887672764076877b05ba1b8a1d5cd3112423cfa1d4c9871f4609a41338e66874b29d40f58a9486a70d4c53440f184d203c21d0c4cb28110e567a38d5b08d23d121c5c73f0bc600748e84383862a54041cf943304c623721a5c1ff06950e0651d8e59093d0dfe212802886e30fbc51e43678ace15845c943619736281a1aac66900510d4e0f58a66869f3704850434d8ab216ec5a384251fb10d2e0e58584841b08349b143498c4e3522182c5c71c150c068e5914885df3b1413642cf8b624caa007c6cb001d0b0e1208fe0857f1e4c41742a785d64492122c51b1b4108c62df918c835f0cf45a441238d3e123a08ec5bb05220a4c6f540a78b762ec2020c03d13e64782014c041155604745808123018a2b54a5e8245005220cc84388910f3e048c08e8b01072e2d0c0208691216e02040898b4b16a6029c866412396c22d7c8a781ae823b09145a1804115562d8401482a70952020408e8b4b02462d7c38990cf22b22dec47586952186222c44d929709d60cac982823127e5048e0208aab14fe0bd40918a2b1246213486181ae8247048c3928ad4854f09140208029216e1e7c84381af80822aaca37832a823b172c1228b4301022df45a982b10ae215cc08e8b5e8247048c2e581ae848b16fc5a141af96c20e7c5a18041155600a42df81af216e27ac53f41af835e2d843e681e107b106be0d78b6082472d840208aab267629fa020cb4302462c041228b5f134e1a84978832116ba1c3c0208ad507322d848508831119a0a9c5a9811322be2ce45a584870b2e0b0a153c1231602010456a824516be42844198891134e1a8497883210b5a0c5401480a7214643341778d4a848b2d8486788eb218601048508ad48247010435089a704da0f441538b5f04b20bec14082cf060209d498b828f01ae03ac35e8305048a442c6f3939900a61c1c380862d0e060afc091918e86030f4402082a716be09645b08ad5073e1c2424d92e6859f09b41e88259059e2b545b08fe3014608a418087091cba4b9a180c78f069209d2167c2810dfe570413a42a796c2010456a839f07321a8401496d10b5a0a9c180901f05da0b3a153c2a71a962d7459c83992da216b43c4870f16c2010456a86a106962d4c7298b4b1d9a0b0a1a5cb61073e2d52153c04115aa0e6435082a686931af4892430180822b5453f8b61073e0e643508315054e352c17d8b5b24c620ec167884f217d0b3e1408399273235cc1148e5d1bcd0a9e5b08113035f39945a94041835e010458041afa17604c40628a2b16ba2d7c167874d10b62d0a020c31b07322d841808b5b0e320104b6881af0b5a0a9c5ae86a70c4a0d241ce838d04e20d9a1a4cb610052434a153c39900825b442d681af16c20c045ad871906361a84014828125c60e7480f83b321a5010618d8b5f00823a2415341af86022d6c18d83990d421c3c3c481af16a6044c7298d4b12d20a0498b8de9065f53bc0d341af87325b4418d86a1065e0a049719317073a0d240d7891286932d847808dc50d4a2d2c2cc868a865f1e245b0871916ba352c353808116962d0c0f583ad0aba1cca180c2fb0cc601060208b5e85df02045a54041854e0e74a00819d16c21c4c39a88eb11362d74167874d1a9601040408b53169624545a142cf96c21c4c39a88eb2d9e555459c80810f35))))) (q (q (q (ReplayFast.packedGroup 6 0xeee13680b3a3a215bc2f180b2876f0fbc68a43ab846e02921cac3991d760c6c1e287290cca3f7cae8434d865e45b21a5c2d101490b7e47a9402853345e4092426187de0cac16f9116847b0d1440d423584fe3872108cbc11522091c57741ab97422edc1a78af882b731045f281631841047e0d3801f04c1025635080a9277d024e1bb80918266080c0ad8e56811f1d0c3cc406f812601bc08f88eb0e6a1c544f2808f0b7a0244332826c812701bc08f88eb0e6a1c544f28739219e27442af89b0812301bc08f88eb2cf61ce2047c9ed00de024c3a2808f13f626d4867869311d6456c4e1408f80de024c4fd915d0122025444d8081011d024e11a89e5042223ac464806f03560f4412c8095012627b431283c51d9619f211ac06f03560f44ab48258842301bc0d583d104b21cd438a956913c906ae03781ab046a01bc0d590cf131227ec4258210846b25d438b873500dd0846a0189e4835723ac08fc7ed0469023e1d589d480df0f94047806f12b9023e4a6822d05ea047c048808f01260a6440f87f1164a08444b5412f903a21448b8411f823e08b44a6411f93ea198c037823713ea1c8c3878091012a023c04989e5023e37cc6fe8de31fbe37c40978e050c6e37ec3348e38825f1a0c3d4805e823f01bc11b823d0356024404a809310060e541a68efb1ec604bc1a58fdf2dc23d5c48d811f1b290d36037880306990e5633489f4869b235471c81ef005108f64fa806f012a023c1b486630cd23dec6fb8e3911aa200c8b4802884230c54047809305ea08b41084235872a270a037c06f13aa024404a808f046a270a037c1ab0122023c037823d1306312c592423d876e16ec11e89f5069a1e04037870f0356024404a92d903d61fbc3f8908710a655d41ed83d704520bb41ce957f07324bdc16085950b264a3c77843b7869a065c0378091011e428441987f1164a2e4a1a6c06f076e27d40d58991077627843c5834c8777312c96c406f876e01bc4fd434d876e0e644fa870f0b860eec405823d0b8226f2037c9f5032e0d344b883c500dd0d362dd823d13ea1e0438781ab07324bdc2e283e712c2259c4b5834d0cd225921f3cef50b2a44c21dbc3b707cb06ac4c443b787ca0edc4fa92d90fd64024387878908760bec4f2871907ce1c2418d92e70d4a55944ba43e785021a7498b92e30b320e749ca868a87cb0edc34e89f50732276c1ddc5c32ae50ede1dd83b713da0e643a189f50e1e0f941fb869307cd0fde8d889b287cf27d4048808f2da2170c4b98b9287cb0f9434989b487cb27d404a809307ca54b44f28667136a00a425e89c287cb23443f992d887770edc3a181ab0122023c4c6897f0d2625cc4c143b7873227d42e288e0823f042408f43aba5aa270a0d5c1ab13ea15c4028439581220eaa11ad2d511461fcc59241ab812a02440d58395046a275c4e692d511461fcc1d5c08f16490ea62e58878846b37fc11a83a912520ea42d7809501220eac2c792ef0b961c8485389d08757024445187f3014d0ea602885571f8108d66ff808f125a031411a896c872b06ac4ef89d300a2155c7e08b92835727d40d58395035616ec11e92f10b8a0ea46ff8928875316ec02885570122023c59287ef111a14a42ba8dff06fe24920d5c0c500a2155c048808f07523a441d581e71ff606aa1d5c091011e2c644b843a997260314047823512d50e566ff893087270d941dd42bd9b962a1415e8b0927522aba1c8c57f0fa2338a1b5c3b717790cc634f86e2857b2c240f58b7e8567103c48042a5926e0ae20dbc1b71e8e11941ca42078e4e0e643c38879076a17b42fa85f3243627f4181877f03ee081a0dbc1b71aad09864fc8261072109fe8c382c0849b15ec071405786de015c5e941cd806a1a74317827f039908660d38037135a5962109c8fd01d200da0f7cc3d15fe119c51a41cd8d12362434641b79e8e11ac1ca41b1807a13120adcb23212904e61328f8a8243117cb19411398661d9200ac1d1002903a610c82170da241d206fc5ff1775014e43d81e7018501460298a8928720dac50380df217a01441cc90890d4629ac54693c702262a42028c669287208dc3c6836b140e42f4014856114d60d3c0288a8c81bf2a24a1c836b140e04cc3348029086215243f440538cc6014a057c431086e01544b140ad9f223e3422c8f96813f08b4556406980ca586a029c66900a5016628c900680a750e485e8053200248a41738dd680a71c84a1c836b217a014c0998059013e02bc390870f0e163a2ca1c836b026601a204fc09f217a50e41b58721026601641d483e507ba02b4abc870b01be15342ce838e81bf0ea4a1c83dd07ca0dac85e95c3071d02b6084801f061602b204fd0bd28720dac390813300b23d9c04f83e507d60f7405a80df0062007c7f2947881bf55e406f85191c7e556c83f40dfaaf214648038e3e816b0c2c11b409fa17a50e41b587210266016438783a9013e039c05a94390e4242f41b581331ece039c11b8399057a514c488838901bd02d6390943906d642f438780b50241039e350823681bf0a9401440b587ce4082057d4ef2af1027e09983a901aa027ca77815a813f0ea42a8870b1d1601a656d802880b357949fa808d01160354085801f2af2146480390d50051014ea1c836b026611bc02990bd287201640348033085101a6a1c836b217a) (q (ReplayFast.packedGroup 6 0xaf611b8d1119c632746598c011a3203f427283dd03b60994039803d05aa12dc1d38cf084bf096c09a804905da097a14dcce108c2337212fc70f046e0dbcb8b866b000633846478577240a076c01e826523b252ac0b686e7286601ca12dc13500921d6c37f870f0dfa432497e823706ca4a6416e917b2b8e5afc33585772c8e3c7ca9781499d221c3c052920517be052415e413580920dac1ae8fd105b6097c12d8fdf004200c41c08577026a0b6c024829b07290d461a283510a6a323c6738cd719ca1da4039429b82da1bfc3ae934121c20ac414d439580921c3c0cc43818e1e19aa1b5c2db0df21bf4a53810d004200b4044906d04be0c440a9883d1dba0daa1aecfd105b6012412f825b004200c41ae83451e3a0e0409a81df018630aa1c0c2db06ba3c741a289c886bb1bfc61981352bfe4a6498d432f90b21d3c48684c0853318cc1f94243848e090a136c0510ae23a42126c095049a554c585424d812a065c3cd816d174219a41368a89049a155c2be8a3d00f207940b487db0fda430c87a90a1065606745728ecf0341093604a872702da2e843c0838b0e8102560b68ba107022c2c14c835d06da0cbc22b8ae51d222a244e287270af2198c5f48b9d048e29e45598095049a2db45cf86930e8a189421a88fa87030a640b6844717410cbe0b6832f17410a660b68ba106ba198c5728a8902da2e8414c8b9c86bb05b45d087810ce605b45d0838106ba2c2a1c0c3cb147a2a240b68ba10f021c3c4e28727078a44c47ea94cd219624bc1c086a108760e644ab8e2907ce05521c0cb9f0e8a2e4c7488ab31e824f02197c66904d905b60b68207072612fc197812311d6430c398845107de09b4195839510f505b610384bf065e048c47a885511e2230c1df83930e4e2e4c5858b9f138a2e7485586250e2a0e743c195110dd205b43528557182218ec31c83810d1e054c120843d291a417a25fc3bf0726081c39384bf17262c2c5ce81eb0e2a21dc97944bf87260efc7ea83ef15de4ebc5e04451840e0e4cb3d872705160fbc22843bf87261994136967b040e1c9c1df8b9308a32c2c3c1816c877f0e4c332826d2cf63a4444c409d824623ac74888590e9212fa04dc09b013a49e21dace9108a10ece507869514a9006640080188727558c3a5832f840e096208fc62517ad00563c383b51212047c0fb8727076a5b541cb8787214e1dec4fe8014823f0ecc1da8f1522fe1e1c393811f12120efc19786c4869715dc1c942afa70a4ba41579062840f081c181c3b524ce1ae408f420790f217cc1da96d50bea0c0c1cb878707f2034c39389fd0efe041c1a58207077e1cc4197c32f2b8902be48880ae877b1e1c3bd8927077913d68628f6489e7242488e838726c113c6371805f1ee513be040820d00be4f6c3938992899f0e6442185e9169e08148cb83c3071d0c361869690899b189431c44cb9a8634d43b48d408993380c49f44c785ca27a48a244c1aaca3f24278839f062a215441a87ab07aa0f5caba907901fe06f4257446f9caa4d0c8b844178e8e49ba04aca3b0e1e0e6484d809487830c54516405784b2015a158c081075505e609188eb10b2555478141238e72433c26084c702460f040bc84c88247131c39a90cf02460ac438a8bd485631a6426384c10f1e1ce42ab90cf0cca289c31386b724be28bc0a98417099611041588afd001e11ba265cacb0d32497c35b8627144e1e3cb2393490aa6114c57e846f866225144be44178a36105cb234123824619941e0c4c703271cd438a90cf17a9048e26384c10e72155c39a87110e62132c09184c709961ce486784c1145e06140a985571c82064cb3683c10c31064e39c84c7219e13042658a2f1c8206140a985570bc20c6c3c783c10c421d7c3b180a311fa08dca778f6b29a611bc0c943c183f2029497480ec830b0c6c1e0825725f9048e18d878f271e02042e382b102462bf470785e1020e06144a444cb8e6a1c5439c90cf16c6157c5d244c789821ce439a8711283e3844059910f0faa09b2260c4c10e721cd438a90cf0e622d643328bca89831ce439a871509822e4c2af826d098719945e044c18e721cd438a90cf0e62156c2b290050cca58420fed38f0b8e1a7c62882b115fa3bac0fe833122fa251c41683f4897f2ebc37286ef225d047e3c38727072e21e448e83b501a627f42fa81a71cc6047a037c06f24d501a60378068802301bc00844bd80de13ba25cc06f1fdd02ee03780ba82eb01bc0ba412b80de04aa25bc06f1fe5033e03780ce896b01bc87c44b380de3b22178c06f05e112be037945a894f01bca4744a380de2d5a250c06f28e9127e03793de893701bc785449980de445224ac06f21e5124603787c2891f01bc893401980de0062246c06f202d121e037904a88ff2c342ac8b1e88fb109456e43a18f021c7c38783a087671c7c028873f077d0b4679e873f027d0ade15b81e703ca2c5215bca1d03d62912054c73f10e5025604a895708fa0adc05880a8856f1a843c0871f01ae0eca054c95701da385c05482d1056e013432e447d92ae1a84421894901620adc16088cb1222140204ac71f283e28642f384c1012a4e3c6c0950901d9021e223808688df380c209444f8e3e0e2c90144478e7e0142214c73f1b650eee5dc83bb04da10563348bb687ef0284a9f43bb87762eac1f2c3ef1715) (ReplayFast.packedGroup 6 0x3e63ad875d0ea21d64627811319b205ac0cd408588d600a42ab80490df21bf42a7854b010a331c619968d0236459401f810d191d0216024846b0ea21d64371875d0e1e0ddc1b9823d065a0d0c1fc808501f230c43f28c2c810b04f404286e682af012423587510aae1d6437186f90e1e1bf466a8c5d02fa33942a58373047a0cb40ab8c43196a45940208c9e82fb33940b78c428127012438783d10126335462e8ce506ee0dbc0b98343190a0f4c679409387a21d443ad85570c2e1c3c2fe8b93028a220489a815908d600a4332809308d61c3cb17832b106a2f1416f961082b3305c5f341458bfa138c287850d08ae11ac23284a92ce1024e0ae85630125021601e8085185504f60a2813d17da099c644413d84d204f20a2c04917e632341328ca4826b0a6c014410d84d224aa07ec049191a03ec38790e900fa32240ae8163191e0dcc1a28c48810b05fc099402597f22fec5f6802517dd01160428bf9008a2fb207cc16f081502d69448a6e810b00fc01e8c9480df05f4619404980de1bec04280b501fa021403786fb01f2043409a80490dfe021437c814506b60fac05a815902a601bc3ad87510e1e114c226854500520c2c30d823712861f4464e894f1276282c1618cb2821b04d402486ff010a1be40a2835b07d602d40a9806f0eb61d44387810d032211342a296e90c361f446004191810a01bc37d80f8828b012409a83dd016a054c1be410d816a021403786fb01fb14e407cc6db2abd02d60428049026a01bc37c86ff06be0f74b354085809204d403786330dfe1bf4325865101f2057405a87a303da527404283dd021a051463f8c87188e31ec16b81c5184e064422b847b18fa320407e84bc832300a42d08840828b05740af8133184104360ae806f0dfa1e8ca4e8be717d604cc4d4410182ba057c610840b189102160428c4e816b012409a8345020202d4647410180920d1407c815d026a01bc3258f130ea21c3c114810106160e4490286cf06a207f2080c66500dd03e60248241026a0bb438780f902a604040dd40f980de194402481350dfa1e8c07c810d032205145fa41918eb61c3c95984810616380c902952f0d9d043603786510092090409a82ed0e1e1bf40dd8365021a323c9078bf481f31bfc09a804903da0904176870f00e203e40dd8365032245ac64741bb94ae281c407812281f31bfc09a804903da03e40dd41ed87d60f8499141bb809204d40a28c7881f3012409a80f9189e05161b281018616030a07cc0f9007a01bc32894970b961bf43d18049026a192c789832d07a21bfc38781b9028a1f4c82887f70f6a254403e85f908ae0c2c2bf920500e63a649894049826a01bc31986fb0e1e0124183830f046e59d42e986650db600a40dd83dd07d60dccb5f81ed2abe114c076810104b6481418f967b00e61c3c9028743219e23ac12890c3111607c212dcc73193631246498ca11912139484541f183b621ec0d08dab03e1094637d837b09ea0ed20f8ca8d1caa2ae20f6c13507ba1bfcb0a8dd6837701bc33280290db659d402482370df61be43878c8f19ce338490281a10abe338c0dd866119ba27042308bf4837704d40248237191e0c3c2e9807300de114c2988ce50ed20ec466b4135826a01240dd41d984ca000a0ddcd4d0e1e0dbc11b8c8f240a47640ed816d2ade01cc1cf8cd6826b353437c86ff0e1e04d416e82db2ba104d602495c7046e4234ae9921d026a5afc0dd8bed03aa2faa0ddc049211a574cae3921d026a5afc37e806f02a60ca40dd8029046e0bb438781d918e6320490291d908d605b4410807283b31bf40378329005208dc0ec8c9b08d632740c38c2a83b34234b5f81d4837708dc63c81d5191d04d611b875b0e1e0ddcb858d0118f247640dd80c2821b15dcb23408597ea057c63c406f80de043409a80490eb61be438786fd25661b6c3358237090211e42a88085186605dc89e83772a5e1b3c5e99205114104063ae870f02a205641b981d880df04d40f8806f0e1e01243ad82371a025c2c1bb920501864764080810f18f206ee0af816503da313c671887b0a6a54ea080c6fb0df21bfc3ac83111a42572c1ad825880df1bfc187806f2dc6174a037c70f03e2012411b806f240a551a037c049026a1c3c11b83070d9e12a40378bed1912326c64780610db619ac07e8f1d07ba328422b8c7319260b540dd406f809204d40f8825100e6068402481f101860cb409a856300de096c00183b90201096e02480c30ac60cb418381350df21bfc3878f1d07ba0d8c0ac810118ea32cc33585350ade32c44ad8cb48203012406185630d9e0f44132810116f6237c0e482d329964444404410184ca00f416a9471101a440443587af0eb61c3c3ac866b26f6115c4a18f1b1ebe112c682406f80921b3c25483070e1e2fbc5fa80651e3a0f7436d866b17d62fdc5ff8c0508ae04043ce82d300dd06ee0dd806e84a31c3c11b837317ea323c001920503b6030c1328eff151107c6387866b0092097c11b825b2cea0c3c2e98307026a1d6c38785771c461b6c0f88bd3240a322464d8ca1193a0a3431b86030bfa325c6398c9f089625f20f8c6db0eb6388c02482372cea0c3c183815d0d9e0af41b581f104a20d7443d4251991231cc301821083e31d6c37d875903e221745ec825100bd0dae11b8cb1193608441aec55b0341))) (q (ReplayFast.packedGroup 6 0x1b8c35280690b961d7438786b90d0602f615c920500fb2dec039407b800a00440348c2b1892058c15d966318c101060068457009201f40ae816302b63134205810d01f9001602487510eb21b8c352800d08e211d433296a9002201a427c84570eb61bec3ae870f09a202f400291ef1fbe0ba403d80450d1a0ae444086d3226a05b490280fc800b012400696a908ae01044409135000a01f403f815d02b6102c09e4005800a011205ec00d00d2172c3ad870f1d2218acb5c87a480f7003402484710cca1d443ac86e300d213e422b86fb0eba1c3c8f78fdf05d21a3405e82b9277a36340b69205193645d464a404180920034b548457008208dc1448005007201ec00684570092334455f8cce8073003422b804901e100163ac875b09a201243ae8039000a00fc32e8ccb19f632ac67c8c531872111426f82c702c6129c63e4085801a115c024808501e3332c7dd8caa810b0124b54800d08ae051403dcfbb195e2afc658404180920034b5484570e1e011409e807f0f5e1f3c03d8145010a2afc0208cb118b205946038bcd065a48846704085801a115c09e807f0f6e20a43d791010f9e315c64c8caf02c60aec76d962518da32fc1c48cec80f7003422b80492d52011409e807f0f5e44046658be119f632ac64a8cf918a6137c1638fbb2c4a058c24389cb00f50106006845700925aa409e807f0f72221c3d791010e1e051455f8cb1193631641638fbb2c4a01040b1807b05125a0c90240118a8a01a2006c085001a00a4008846308d63412042c00d0052004402487510eb21b8c0a396968023003401480490ea21d643718bff08be11945fd814717f100360068c01010a2fec014801117f211645ff4011801a300403480110a6a2f9a008c381086200340788011249e01243a8813d0c960cc2078c63300922fcc03487510eb2015479086e317fe10dc5fe84fd0d86192c04984df11962fbc5f684af036a06e44a48bea802310c4254800d249e2f8c0248bf30eba1d645f682c11b7a0b1c16282cb17de2fc460286b71ed900360068011010a33f4207879718810216298806880230034014846700d214c4688400d8052003404280290862055a006c029001a0044042c4672e2900460ab8028801b00346838049199a03ec3ac875b167e01a43a8870f0dc63414008857f0a6a057462a808509ae340c02a84df086e00d48f68cad04ce521c2518ceb0372251c0838c7e80230044681808588221e5c61d401180d2184463f85f91a0a01243ac8ccd01f653ac25480610b96121426f903d0f66220443f887d07fe1f4c43884b9091233ac2c081dd034e14d48db8c6b18aa38c415d400d8eb21d6c59f802900d201243a884611a2200343088331190202143d98d0d006a0ffc27388cb193600440af853518b10046640804919a25aa4254806100d209a432d80110f5e1edc67788571052251c175848b05fa385c3368287198102162088797187d003601484611a2212a403480490e1e15fc29a815d19a231640068d0d08223c844888c1b01e2326a006c02908c2012466887510eb21b8c0ae848509ce0e04325800d196206d4251400d80d213f435f800d0bed01ee07d807a80d304ac5fa812b02362f9c0428c010a722fec0338bff1806138c049870f02f601a45fc8a2922420dcc1a1834502a22fda034c0850256300408d8be702f62ffc60184e301261d6c3a8870f08f615fc21894eb0bf2187425491410a1a23645fb887d17de0724034412b8236021402487510eb21b8c37c870f0dfa0184b54816b026a050c0ac845708c2119c0b9843129d6051c254854b05363424666857f2282138c2fc8ceb025614320acc0490e1e00a40ac847508e2334c68b8ce319fa138c1b9823d007e0d0c659817d19e1056601480490df21bf42a5847b02b2337466c8cc7080200fc262826904ce323c8f7800282b30124387837306860d140ac8cf7199633fc6748cab09c20b240e4826702e90566024803f02b234246668ceb195a138c0bec1c90592099c2594159807e018402484e11452100489084c502b2054466a8267196905660248ca904ce33220a8c0490392126c24782c91949050e02496a90e1e34446898ce10a7234142768143005211ec1b98cfb06860d1492d8cef1962448424d41439a2613b4670804919a25aa43ad87510e1e115c22e857f19f61874a7588d9228232c46778267058e07244cc8142826b01243a887590dc6046c0b5808502a234442bb853902f604d20a8c0490ea21d64371811b02d6054cb3a8151010a1be437e817d005215dc2a594ab02b22cc40fb83fc82fb01243a887590dc6046c0b580850df21bf42338173028e152c0bd829a82e733f429c815682d71be437e8c59185e525c014814708ce314a0acc16f188104ae43e82c90255055e67b8cfb08c22fe20a2c04919a22fcc05f8cce823704ec02487510eb21b8c37c870f0dfa30bca4b86490cd503e60249162810b1be437e8557010a04ec2a74093809203e2042c0490126021407cd6a902062fca049cc59187e046c07c91cd012503e60b78ce0812701243ad875d0e1e1d648b2942719c2326ca9782c106ee0c7c9024085810a2f9c0ac8be5026601240b7816b07f90216049846b0052055c2fe81451102220c89a88070ff202140ae968b01f205f40b9817f02de311a0b9cc2702e630820bec1bd12a1) (q (ReplayFast.packedGroup 6 0x9fc89e810525d2476c71080110df21bfc4a38363002d00260048003004a006c002818f0029009600880090006001437c86fd0aae11e4882801b800a01243ae870f0eb2484409982c10331004600280490eba1d6400d906f0021006eb508004802300147018005000600440c18009003601246158c310522001a00dc70f158900460048003000a01243ae870f0eb20d1c9fa82c100220662004c003000a00240c4810b00921d6c3ae870f0eb210b4908949f06ee136c3674017800a020c0018177031e01243ae87510e1e363cb3a83ce8013000c002875b0ea200240148017031e060c62086212cf5005e002875b0eb20d1c11280a4801300242e5816d00061a943ad8751002e0044620801b16f61884528401b800600140bb8017000a1be437e96b0802f1204002401583063102004c009000a120400480050df21bf423c854a802300140c1813280130024001802900220014387818f0afd0046b3d8d1119060a2a004c75b0ea21872001c003000a1be437e8479090200242a8903118650026002848108f21d6c37c875d0ea21d6437e91e70225000e00180050eb61c3c3ac8029072233840048cdd028e19240088cd91c72338c29884d1031633946cc860118f1002667080290012116466c4009800a1d6c3ac804f086210dc2088e0309ad000e002875b0ea2000c240800919ba21942988023269e1872004c049000a000c2408029198e338408185f90eb61d6403384e108b233643049039009e10dc254953b18f2104428684d710fa410c25c8cd680073384002875b0ea218847078ce30c2e042c27e801b1972004466e845f001200a4001866503850046002814708f23364006c46500510026002810b0092331c67081030bf2138422f850f110a01bc41492391db6323a002c0490eb61d443ac8069001a0014332801103ba00242b795570bc21b8c24182eb002e282c15f916f0ff9002602487510eb21b8c034801103ba002400686650eb61bf427e8777002e53648fe849d2c120102008c6ff00121d741c7400980d2002400286f90dfa1554006856f0012121403485cb0b3e115c838876707761c3c0b68557175a2e82004c0690022001400684570b9601243a88759004a00ec00a813d008a1b8cb5486a500fe1ee44438085051200fc04986590012325a01fc025001a00fc01d8011002a04f4022845700925aa403f87b9110e021403481d70ea21d6437182e509fa1a94002848312920a24008813d001a01a42e585350aee281c004810118e5005601f803b00d2075c11b918500d2012437d87510eb21b8c00d8111033e01a40068005090614d402487510eb21b8c27e875b230a136437c80110cca1bfc387801723ca0d8c00a8056807700fc3ad875900fa004409e803f001a199403480490ea21d6437184fd007601ec0b691e4807701243a88759001a1b8c3528025002204f4002845700d2172c01d8ccd195a325c163803d2a720a24004403b80920034058806903ae00fc3a887590dc60b9427e80252d5211ec3ad86fb0076252402a8621010226da01dc011027a003422b80930cb200ec01e8c0e8127004409e800d08ae01246678caf19323064163803d052254e202ac049001a02c4336806903ae00fc3a887590dc6006c23d8011027a009422b875b00aa239421c862107fe37742c080931a1a06c464c409389ce0382012c03f00d2075c04c8005001a115c37d875917f62ff42738407004a19b434382f701de2ffc90f84a9095a12ac5f18bf900aa10e46a38be4804b0044006866500d201243ad87510eb2009437184fd23ca05b403d813d00fb232c8c284d728f501ee3878a9c804b00343878005002219945fe845700d21d6c3ac8bf900f604f40128c0509fa47942688bff02da12ac542407b800a2fec0248bf3230a08dc5f1828901ea4afc258916717fd00fe034800d0df6199437f875d0eb21a3401c8017071900e602487510eb21b8a008c005001a115c03485cb00921d743a887590dc619948f786a51682404c7ef82b9004200d40048bed1936323464b8f091916323c03084e1058a0d141a08c49192607146e98491224212a421c8a29192900263878010800b003403485cb00921d743a8870f0eb2001433286e30d4a00248f78fdf17da0ae4008d20502da01f2004c00500921bfc3ae87510e1e00fc00483f9029a5c5a004c005001a11d46008bff007e2fac301875b0ea218840248bf317de0b1c03280930eb21b8c332803917f2115c0348017002253645f3907d089206e40048bfd27b2010645581a8807f01243a88759001a1b8c332803900d213e43ad86fb03a200fc175801712925b6417b952f008229340fb8de1046e0522020c0052e160f7c5fa403f80d21be437f91df000a01243ae87510e1e5c5c1fa971b06e500e6238800c800b003422b806900921d443ac86e32d52199423a84710892001467e8cd31a2200fc01c8c9d01f2043405f87b71a1e20a407882fd002e41146618909098d00e60248cd3001a199422b87510eb208dc10a82891f7632ca002c00d08e2001401f804516d630e2002c00d009211c423a86652d521d443ac801100821ebc3e78005046e53bc10a82890072534c024815b186230fc6a98c2c800b0014006844900921d443ac86e30d4a199403485cb0eba1c3c03d80f1002e411448484c7017903c602487510eb2) (ReplayFast.packedGroup 6 0x2cc5958ac51b962e441fb40e3823a1e140cb8009174214543938b850b661d1c0ab80e317ae2e9c0cc952502f9055e6e592051bbd047649c811d0e4e17142198156823b02cc5958bc516ea00243a391231742034c56286a3073214544fb878314762fa4129895717ae1b8c35f8bd3233a18944678af881a704741848dea816702cc26e86c881672f5c44980b301a60022059c9f70cca2f4c3368581033e0ea4059419f8ba603543488ba71b920e6c186834d0d9102ce31280b30cda2f142d7858113ee28ec3938745033e1e7c896888d11820ef454e86a5174253a484f8af90696295a0d4cc63251a39120cfc58116ea067a0adc15b22362f140c08b2b17b61d0c4fb81a914ae06d46e58011174d06d6a928b9115f22efc5d841a982b6446c0c08b2b17b61d0c0d486a9036906a60ad8181165606a46e541b5aa4a2be20adc15b010218ac5d085bf212e3a3a0c0cbdb030206d20d6d21517220e740d681b3033a0c24a008ac4836b06d41cf8af906360e741e89123178a1d0c5d081bb023a02047eb8ac483771f246ef819d280248120dac3d122461d0c1eb884d0fda430c445911b07a2448c5e28b1301022e145d08c37260901f603e823a823b1d346c2953f0fde1fc48438853065604741ed41b18fde1fc41ac40938126056e2e181010102372a049ca5700122e843a686910f1e06c401c85c7158a024c59581e51b0a3c440d9815b0fde155c89c41b180122e843488b851b962e9c0e68399050225a4114832b1066224416784bb1e220ab46b941a993ee00445ed8743170a2f142dc8ba70e9e20d485d90a115f1067e88c8ba083372e8439387830b6d0666865877d0ef62f4c2e586a5113d063e3078615003a03020a5c30317b60e5c07d911b010200247168ba1178a009c0988af90e362b143a18a9d041e428418a818f1055009e28a8bd71b92052c20b8027033a45b457c871b21ae19c44694191841e2a720c7c743212240241cb86911b92020407d80091c5a2e845e2876b0a2a545435286230ded062e1cc80fa808b16041cc8a9d13e212a40c5884d031e0f5c1ea81e303d20bb417986a1174201145d38281039a35ca022c5b50e86377cb308e8f0ede08ac1178319084601120c7c581073216d41ce839f15f20c6c6dd9401071a2f5c8968ba7033a09c42c8418b89520e6486196cf17ae547c4b44181953a170c0808081158a48140478b8482fb0f1457c40998d46171c04c417b8c8a193c03d41759c2600220b9c47d15c9048671d81211c9502b605681731f16116c7c7417388be11947c4417183064eca0b5d4771a71059610e84830051058e2b8838b20550336066836082b71e9c3104003800613ba0acc00309e5055e001909a82a3000c152414d8006205a0a4c00323890516001835680d7000c0354143800646ba09ec00321d904d6001852e8257000c122411b80064132089c00314210436001900e8207000c37540b7800602da080c0031fc503fe0018b6881fb000c40540fb80060cca07cc003083103c6001925681c3000c4d540bf80064e1a05ec003276902c600189ce814f000c21d409980064172049c0032771021600192a280ff000c1f4407d8006411a03dc0030e1901bea35952503b501b67988eed0b0e3cb2034c69d1ac236ec1408277128e3f3202bc3991ac2373471940558042008c31840498b8a0022022c5d10969010635c9492807f00a444e867515c9006e07f848c802f159c014401180060c849814009802e00240088bb70036113c5dc401b802e00445db800928ae198c546803f003500ee001803a807f2bac1218bb28077361c19940098012291a008c79b00220294114826117150046001816d002205e409188eb0fda005c2e38b8b2bee09847f1855715722bf414b893c804b0e641094009807e002420a8028801305740128457001200ec58d8171213a2e3c0f288b50fb62a3a01dc56b007500fe0368b8a807757dc5c5402582ba04cc01280170f16115c5468079003e15845c5401f9a7e4fd4045808d202227fcb19801f01aa5912012c571002f00945238bab002e00ec0128009056e006c01f8bb90e862a3418d804116e60d52020c5bb0fb61f7c3f696c110a6029ca9f8d8507ae06746bd8ab8807f005c01d802500361e243b383bb1756291c546856708861f8445d8b97226100ee012801b002e1e2401d87670e3e0eec5d58845148e2bac2b38dc3214100ee5dc80250036291c5c48aea804b006c00b8bab03d61c9457580251cca2ee2012c3150e3e2a343318bb30e3a091c359839d1bea2a4c3528bb50302366a00dc009162d005e5d583e5176d002600b80091755005614580288013000c004839706650026012866d0036002400a8bb7024623ac86180a504520c9418983972682085c96790e2804b00240988bb48037006c3c980250073000c0e340258012006c3c9916d002a2edc052895503960d3200dcbab002f17e400a8bb7040e002400b8e9102f1005e2fc874d001200545db812311d61fb48b686a9033a472200ac0c5001300245db801195d62e2c18a83b6801301442b88dff17563a445238669005201442ab8a8d08861f6c86188b521422b82002c0ff037a1232001c039000a1d643ae8003001208dc026823b042e451c00886fd009209fc89e86f92722001400187590eba002411b804d0476085c8a381830092)))) (q (q (ReplayFast.packedGroup 6 0x1a8471382a109e102560b6804501260c6c1cc90cf11d2402435288ff28760e7400480bd012a0c6c719865525f9025618d86a511fe0e747138009010202948c282a104f609f4a0081a5034635841cc816d0e62080c04a80ed0d823c64772409582223634026851f0205024e18d83af22da42eca2981cb06e2080443480c10b9a363432080bd0011011612c947d04b21cc447f839d28a601144f7407780ee024c04c8a83024604c447596cf1535024e0b68a9f0e26024c04c8a830b7229cc44e81eb14d6555497991570d26025204cc09902da2a7a04cc09d013242e204ecc6501250266475888b012602040048dab151102561e68a9a81272a4404985c700ee048c47587ed0f1e04040b6808114c6002479285b5151257dc7d087370365024e03b812311d6430c1544077913a29aa02ec6a31ac20bec140827700d2125c8a184930d7613fa02bc16d1d860094aab403582da0bfc0bc4025804a00d430786130bc201140fc81f302a6015c9c7869f01da03f482482f7128a37340c286e30e0e053202bc0a5014e08da01ac045004a2b2c0f9872f0ae644fc0a9903f141a1b1c0fc81fb024623d442a81e1006a08dc05280a320921a7c8838bd8806b0e64157931727fe06541ce844b07ae00a433a8b0a804b00940b6804502a61cbc01a831b2b0e1aa40c2814f016e4c6c12a85e901b608144ac810b00ba15dc0148057073202bc089887280bb46f48ea4035808a0d9406d80250e5e054c0c682e102fe05b418d8057099e00d406a805d025a469202ec6290162086202bc31b1d22048c474900911d6226c861872f046e0ac4052869f001205e402b862700f6144c33c83ed0121015e7a083ef012100d6022831b06ca00943978153031a0b840bf818902da07841cc84cf020e043c8ea8de1089a02bc02e80130c86194411480bd25fa00241ce812311ea21541eb809d165a5504597402582da011409188f510aa23a480481530e5e07843988077073202542f480250636015c7198107021e0e746f083d72b6206340958631017a0024596954116421dc2012c077008a00840188035063a024c10d80bd0049024e0228095108617a40498077073202943518e33012f073c4ac90b4812b1aa4022409380ee0e6415740779d22011409188eb0fda07841d580770b961a1400487471282386203bc16d008a0784748812311ea215447988b711d2402447590c30e623864048860500ee58445d18a89156e45c47e281311615024643d832a80ef156c302404595c60e4c0f08ae303e607e40fd889d15f62b2412c803f14d601143328af4808b25dca0188f51a9e21541ce9171154e0bdc5cc40418cca00fa017c78102c6155c1b380510cc602445e08abb163a292c53c867315dd009e11b8a3b08ae1c7c3c081630ce6197c2bc866317d23c7c8bc8e3908aa0e84017803308360c4caa4815901da03bc01380650082134c8d18d971a8e069c0db81091b2a01dc4df8d910a8a024c163826701be35bc27480968083198c0b18237008201140488210812721ec048c559049901161618f8d1b5e098c90e8fce808305cc1238b81084a0252013c66322f208dc0138fb91eb60934212809f2346362a013d179046e009c0ed8f5308ca3d62013c163004e11fc4af8abd0ab22ad2013c163004e395455985591575009e38e88311056230c41b863f278a0cd2001c003008202040ad400380822f6c004802714ae000c5e282a31741000e01380090b6a000c595804117b61d0c0498045013223eca928b8521222be4098916d17ae06748068ba0808b000c5958397158a03ec5c2804515f24284418881d01220bb4902907a8123009c52b8ac500062cac1cb80fb170a028400485b5008a2be485088330fe206cc0f0882b106e0c540208bdb0e361e4c1fc839d066e05840d54045872e089c098916d06360ebc397935d0bad009e0018b2b0d522be4004804117b61d0c02285b5004e02445628dc9032102460018b2b0d522be418a804117b61d0c04c8ba72cc22e82013c0090b6a01145eb800316561aa457c831500822f6c3a18bc51c5a2e840138515012207847f690d90cca2f4c08f81a881231c6ca29839d19e901160018b2b00120e5c4fb804502861724008814a808b000c595839701f2000c59589f70022171c0018b2b0b6a1aa457c831500822f6c3a18dcb2145000e048800303ca295a001c09103c20114020818100122e8428a800317b61d0c059827302ae155c57e40b3a0d6372a048c003158a01040c080090b6a2f6c3a183d906122be40d981b1035901160018ac50082060400485b507a22f6c3a18bc52246034a001c04500060a04020818100120f445ed8bc51c5a448c41f8c7115f2067468f400397ae0e64020818100120f445ed89f7008a2f14716912327462be4397831b17421454151901d18e23fb452b8b85033a155c86c815328024184001812b078609f48d28dcf006d0116020818100122f6c0c58045170901060488bc50082295c059819b16550246048804114ae02cc59581e5032e024c00487470b6a06b2048c04101660dd4071839d25020242071c04114ae2be485090c3109a02cc59581e507ad01063c1872701c604740be8199174e01042f683990b9201aa0cccba102fa02cc59580e3178a07ac08e87c9033a04342e485ed0af6017c9b0417d823a2e140718bc50b72) (q (ReplayFast.packedGroup 6 0x1b6c3bb805f087a051c9f883a10066008c189806d0e82263c506813b241a05dc0db802f074a0d4c312871d066e231431c406d8e7e14e42bc82030116033202fc05d00061c7c01383c900f61ae403b877700be19a401b839d0012024c02d807f0e7e01b49b68029046e080caf2824f03aa3cf2036c73f005208dc3a3808303de200c8408ef900d9020e014887b23b207542dd85790152485418088f880ff0174001871f007e009c1e4807b0d7201dc3348029006e024c3c18741131e0254001871f007e024c4c787830e82009c03d87770842414c001803f004e1ae43348029006e08dc1ce80090e8e024c02d907710f6076c04183151e8215641bc407b8f06000c38f87790b9619a4014803f004e0f241ce80370126017402d807b10f6076c8ec81d50b760f5c42988b70c0a181c2ab856708be119428385030e82263c04c809b29d6069c03f82d11006060c090407f8006024c3c18669004e0f1c01b908d00fd026e7a1818902c902661ce83d7109e20ec38e8dbf07420c4c1c38119066e1acc777824b2bd901ee3c180030e3e1de43348029006e08dc02e803f22f2009c1e383c9012601ec6df8e3909f2195c2988545074203bc3a0898f070e0e140ae8099100606240c193808133362c04c842b1ad235446a282cd1ae213acaf640999f2e3df46b6407b800619a40148037046e017401f91791d6a1cfc03d80290f0641dc959807fa9ca1b8a03dceb50e7e02b2013c78325d600dc04c807b00fe1c9c1f195490812000c3b186d5147600dc02e86690e7e08dc0148027013602b422a8d470805026e0148f1f08620aac8849076804f19a4014876314761b542e58093006e017402d887b23b207ac0138f1f08620aac26b885d020a1f5c1684027806e016c43d809323b207ac748866900521cfc393803f131e00243a38095087a419c01392cd11f242b42828a82812b087440181890306435203fc093007e1ae404a407b880a1c9c04c807b0646024c01f803700b61e0c00186690cbe0bbc815927b040604cc298807f225101ee3c1877b276e01ec29587410005026602e81d7080a1c9c03b40959bea0dba049c037060500fe02a805d0cd61e0c898831b078a024c02a8fd5006e0f2c394805d00b60e8401f873f1606031c2ce814481271e0c1e293e6810721ec58991d880ab19a4001403f80521ca433580510e820da4101803f0116008402a91ed041500fe11b803f027d01a609982031266398201fc05320ed00de01b927104a500de393803f006e416201fc10d00b61e0c2e48909021a016c2e485f12a92020c1cc86a100ba1e0c1e4800301da255c334803f0052024421880688123115471c841b02b101de0d39007025201da041c399205d01fe11b80290b42472ca1b80c3049d01f60998e9a80ef420c03d402f805e26fa034c0a904390176331800280b7058c00140578a0a00a201bc399205e0204a7788cb01d2083401b80ab00b6134a022c3990d420c3419f805d0c3d01061cd86a10082132201fc105082500d60f580d2801f003c05a4025801e481200ac00f1b95004600784a48007000c007c035001e00540128f8300222274564803f11d623d48a890c310aa1772008c03507320abc0088014807f003ca018af4804b048c47590c30552005401a8025024623cc45b88eb111605b41cc8a0501f6002433c8c11219a2e4c35a8a3c804b00fc09188eb2186005401a8399008a0094041847900d255b2022c035055e0054072832706263072020ce03241e08d2012c153004a45ca01ac077008208b40b6800f0069010611b80a515663864afb85630f1e155c5078025132d00fe398800f0cd500d6aa28192801f010418d8015001e0a042918014801f005401a8627017a1cb403d8513008a015c03e800f0c4e026c396807b01ae095c01f8dcd232501f600a85c70d361adc3c78331232a01fc8464057824623ac8618090808b005434d8627001205b409185f9237e19e201ac0150c4e02f4396807b0a26011402b816d0012048c00a86270d3200d468d91bf21d5015e00a8627017a02fc5404045802a189c05e80bf1502005431380bd0e5a01ec00a86270d9e289c3c781372b6900fe31386cd04ae557a00ac16d008a01dc00a803f0b7e555403e8093046e028c02b95f6807f2e8c01f90ce81273a44aaa8678808b00547a080451c321a547e2404591f21d34824885b076500fe60f8ab2802b05b400a8ba300fa19e4022803e80fb19d40144045824623ac8618ba32bee0cac11480a300ad00fe0b68015113a2bea00ac015173e00545e18015008a00fc01440458cea2e7a00ac015219e23ac86181012a3e028a01fc03f0e5e0c6c08080a30d420e6409e878f0cca085407f8155073a0f0c47f96450d4a41cc751403f820209640c780c116ca514a00ad0cf11e2230c03b8045002a00fc577903b098500561cc801500fa2c44597955480fb0c6c86788f111861c4c0408009172616348a685cb1496054ca79843d089a2f0435384cc808b433c474900911da1c4c0b68c0b0732011418d807d001250ec14e866f0f9501f604a816d008a024c04c807d073a0c6c1cc8e3325fa14640bd407d808a05b4049809501320204052831b219e23a480490c70b961cbc28c80bd00fa4c9c08d80548133020405290cf11d60dc443485690b96146404c839d05c65b3c58340998636) (ReplayFast.packedGroup 6 0x48f42684031810e00c423980831b49021e6d38fe7085e3faa018cda900fe3fa2016c031005a00841f882850d1100ae7cb842f1f1d004e06b8087002601540b8817f030e00ac05289970c32351c66280dd02c900ae0438013030e00ac0438013030e0354069809a81ab01540e0801281a7003c06c409b8026021c0c380550382003c06d402b80ba00ac04380ab0d223a4400786a10d322a8c0374097801e2a7a015c087002601543b080ab01be035404381710d3e039c0bf809b05661b7c350802b12de025c069842f1ad5035602a8087002605c407380ab0ec2037c06a800c81bf3f7c17392290719035606a8db51afa00fc10840db810e004c02a817102ca319c50380db02fe18646a380dd80ba56aa06dc08701ae02ac00840d980aa021c0098171013a035c0b2805d01b2351c22a40d9810e02ac02e901302e205fc0b284f909f602f45b5809b01aa36d46ad8da71b7236dc3b485ff178d035e099801281ab01e4a27409b9b5a04e47db40118022026a022c011008901a6008806881a700440ea40038852000a068d36d00050336008956e818f00448f940c58506000a060c011261502fe0088274817b004486e40b7802224ca05ac01103fd02ce00891d881630044b7940af8022571a056c011295d02ae1b48002815315f400140a58f16000a051c7230005027e3908002813b1e24001409580222ca2048c01114e5022e0088b0a811300444c5406b8022287a033c011164d01660088ac8809f00441b6404d802229c2021c73f000500ce0088aa8804700445964013800619a4003c003010e088c0118eb3085e34f400991cb02ee38d48128e5f0372380c003836925663a4c03380331d0a0b1c9278e7504c619dc04888b08067013cb7380dc8047004c0118d3d00ba02740758cdf1cea00cc1328e852dce46f2019c0110006004c207805d2b563afc043873d1b7e008c69e809d028e3b041118a9f0ed20034752806d21ba0da45034023881e2b9a009c00304463ab403c805f1a7a3acc1108e031d0a008c74986631c72134c2a482631cea01344658003010e088c75680791a7a022c0bb8e350112036406a80d102ba017c75982211d0a008c74982c71c06001c04a873d0e761cfca5c84551d8218cc33b8e75046e53bc11d8903073201ac0708149002600cc02c84d52bda3932011c0031d5a021c11180791a7a380c003804300be3acc1108e8500ca5ba47fe8f3902ee1b6c72f80231c6a3b040dc80f305aa198c00880071c721154ad5887509aa571c144910c813b000c1118079085e3ab478f8eb2804f1d0c47d8837073e009c1974099837e0aec08a9188812f3cd46ad82671e7502362bc8002810f000c9b681331d3d005e0368017172501f6008820280e701fc7c84057807e0dfc02b95fb215e182a020c571000500961a78014801b003474885b5002900365448011004a2c2c0068ae500822e4c20f884f10760044001802516160e7c3318027173901060088003004a2c2c572839f0ae2198c5ce824707063f7404c400d800600443348789161619cc51e813303ca01dc0398571003e198c00680411a79003680895e51cb6003472f4073800600445858a3d03ca19a401287431726080c01a8d29156601461cc82788083000c0088571001a020c6bc8d371e3e34e201bc00300223c3c8aa401582ea000a008c003088e000c008809f026601442b88669172601040f38e5720b601cc04f813300ba00dc00a8d3280e7000c04f813300a2155c111404180061e34008809f00ba281c51f8397018a0a6450a4011800619a4008800300a2027c09985570446000c04f813300a2017401b8d330e4201ec04e8e9b0a5a3c7c66f80eb1cd605140ec4037abca02340458e9b1d3e0364011808708aa3a7200ac07b013a3c7c03e4011800600543348010802b09b40014011872e000c0078011013e04cc11b8e6b00e600540288557014200dc99886912a1500de00180510aae22d4459805310f64ca402491572a150046001809f02660e6c7e586a100820c2c11c93852b0600dc699801120b6025c74f924f00f601f2050cf0f0005027e6ff8002813b34cc03f8e9c809722d4025409b94e62a445358e65153d0026004810081330c5438d86b2812b03dc07a8e928127115c213402988da00a2048c43f0051021e22c80288107117c014408188ba00a203fc461005101ee233802880eb01d4014407988d200a203bc079005101b62b0802880bf116c014403f8ab200a2004c5c3001100de04380028067107422040278e3a4262012c24d174500560998c3480231d54153400f80ba016c01b803f0126003c02a80290022000c8bc8015046e2c9c8ec8b1d159214141238f58802b004402a800f004e00dc01f805d00b61e0c38f91790be20244012801515822f040f5846e804b076c5778aa703d6028434b82f5025e0a7a00ac1250e7e535a008c00f007e009c0408093006e01745838b81155a29e456e400f801e024c539400f806e00fc01380810066016c0498011002a00941b782371922003a019c027010200dc02e805b0f061c7c33485f1012200a48ab8a9115061414a6b85570e7e308c218854919b500be02e8a98804f01740178a9900ba00dc01f8093004e0e740178af515820f04593402f800619a40148037046e017401f91790e3e009c1ce809300b61e0c03d86a50d72))) (q (q (ReplayFast.packedGroup 6 0x5244536402b801a0086010805500ed006e00886331512025c048801b14d6028c0508a07004e16fc0f283990636034c45a87db109a059ca2383d68037024400082092ac9004600d800d012e003c3a1809114c600542df80a1002201bc53580a90076455a00dc00f001a006c563803300aa090c55380a1141e00a601380770041006e02a80150142003401487190002006c17a8059048e3954b3285bf106220cc37888c3112208c4292805f0c7d006e00a80a10036194c02c401b802a028401480010e8608b400682370c66429419585bf011e377c01a883115ba1a447b28aef22a60c142e380a904de021c00d4029801e008c53c8afa804f015403640218b7e07940254013813e4c7c7e4813b2295002ea8586ed0dde4de2002c05d000a00043b386a51532279c009802100162f42010c00100ce0e0c04e80a70b5a009c3498b81007201242e68bc080272a6403382b515810016000800380ba2bd2000c0550d4e00040018af700060004002801300e2010c04d843100e2026c927804503b6006e015847300e5004e31980550d4a1a9c00080030ece2bdc71c809d0d321a1c34586e30e120b6405f8050800b015435286330d4e0004001800500822bdc71c809d00861d9c34c86870d161b8c316834905b256ac05580b1015a132a002c00300021a9c57b80130452000c00087670d4a00140ed401380261a9c00080030ece2bdc97482370d4a002a009c0130006035a009c00300021aac356804100aa027c021801b014a00dc0588e031ce2004c7978ed31c0203cc24c40138106004a00dc6331ada011c6b3825d01a2017c01080f11ac9000e02186330d4a028400d80290006015434c804f046e00c401680c300a6018c0234053846e010c239802a805b1a94319801b005201540018031046e028403681a1005a01e42178e710b423e22016c0290036000c02a806d03421a943198031046e1a64027809d008e5b0c371400380aa00a400d80a1008618cc35280030d32030c11b802d1f2200c618d8050805b010c31986a50c6e018c7ad40038052006c00186a50d32013c02180770c660c6c016805100b5000e352801b0d32013c01480430c660c6c0288031000618dc0318d7e80a31a6404e809f010a1b8c0578454806301d401486a500361a6402780a10086000435586ad0e320144018807d00a6019431b80811f7216847434065846e3e447de80c5016651c40af90e707ae127c412405180c2006c34c86a5005a00a411b804300021aac356863300ca3e4405983a3091e201ca3880511f79019602186330d4a01fc1fd8063805a0142018c0430061016e6d986371afe01460608349047d013e02a80a1013a5ba437140298d4a006c02a80430c6636ec97380531a91006e02a86a71536013c353801b046e00a2027c6a70142295200dc6a701422954319801b00a21a9c54d8077009e016c7ef8e2680a30284028404f8086018c31b804f1afd018e00d80a1008618cc352804f043e36ccad594b11a7d013e036800c80371a9c352807d009e014c00d8a9a808f357c31b8d6680370154050809f0086006c11b8a55005301dc0218b9f158601b41168e7701aa35b200dc0a114aa01dc050839904f20284319813302d6077c04280b508a9000635386a50002006c04a8699013a0a2418a80b301220c94123883122a62c3c135401b8e32006ca9187190d5a1aac00080650c6a0924064931f0c6e0e7c18a8743109e243c1eb83d51f9206f417c82f10176414442f80630f3e07d41498295064a20c4415886d0dee045c24a81412162058425080cf0052145428b8093008e12d2031c1bd062a17ec850882b0dee160c067401b873e032a000c3150d4e1a94000801b073e498c41d884f07aa0bb403186a5013a1a84371406385da2b0c04e86990dc5006e196876701120254019800b8d322e6497383990502001405e87070e121c047b58150800b4e645cc92e705020334384828e8003024418a86ad0e320e7c00280630002002c05c960b236a20ec119884f0ffe59041ea4005873e0c5435586ad0e32001498f954b07ae006c1ea40d782ba010200dc1b9003500163d5883b1226213c85483d7000a0f5201bc127006d03560b880368007000c01b40c7818e00da062c0c5006d034e0d7803681a348a401b40c1868a00da058c177006d02ae0b78036814b060c01b40a1815600da03ec341006d016e19e80368087010c01b4053868600da027c33b006d013601f834e8083013c01b4017806e02a46a3879702fe11dc0c1805d08aa026a00ac04d00b6005c00a82890266015411b8053001a2a7c03687430b7e079403e804105260a44a544041808239da03ec5bf03ca0f6c45a884c80a70a2411b8055002e005409982f500ee014c0d081e500da1f748b840539cd25ba4695404d802e0054099807d014202941448053009902961448237045a3942050c289046e3a440588c291ca200d443d40178266281c1168017009b01f41448237016e394200bc015140e0bd41168289026608dc73480c1006e08b41958831103a41ec519804315f900560358015009a08b419588330fbe015403b8017016e05a2026c037002a01f4099808b016202840264015812208b402a832b10662244045806d219a005200fc041003d02862ae80431cc1026e01b804302c900de06880a1026602dc01b40879c72) (ReplayFast.packedGroup 4 0x3400080090016010c0344011800200240078011000601745ea8e651781000e000800280230004004800d00160094001400b801e155c036803f00ba294c5e08bd5014200ec57a40098002017403340018022006c004808b0b7e4284418883311862244045800f0046000402a82470e3a002a008c09d0012022c00d80590b7e02840358133004e015403b804b003e02da005c63b0c7e1bc4292805f0a4d002604e800d00360044007800b002e05740508afb062a1c7412390a1105620cc41b8891067200745e3803900122e1c167805506fd007600690a110661fc45c6809900aa013200bc00b001e003400d8a59004e0082005c09d001a16fc008800b2186222c8509305064e1bd429280170142015401391a7007e00e45254017801a015404e803f06fe2bbc01c8adc801702740008719001a004448695650eda002c05080a7003a015400b8aef00ae07ac1d6804915b9005e04e808d0142003401c8add0862005c1bf8eae803b1c64000890d0eda002c3b585cb2aca004404e85570142003402a803f15de00e456e8431002e0dfc00e8eb0801702741ce800d0036004431980c70082002c0138055007e0e6418d80a701a636ec9ff8a4b06c603fc0e99644801702741ce800d0b7e002c01583990636029c0698dbb27fe0d8c52a80ff03a6)) (q (ReplayFast.packedGroup 2 0x20ac77e9009000a5592005c00900020c54850823106f220ac2898557201220dc02e801317a9001e0008009001a002c34f85bf0022028c0508133002a005c2e38225000e006c030807b00fe0de4294853b0de61bd418983170632222401e8135090a103400c8029003b0174529401b808634fa00bc0110142) (ReplayFast.packedGroup 1 0x550006000400e800d00120004014802e8007003400380090142003c00190a10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44274 : (runProg 6 (evenMask 217) (s44274,get4 s44274 0) p44274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h50 h64 h78 h84 h90 h93 h104 h106 h107 h114 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s44274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u78 78),(R Z4753 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6955,Z2463,Z2463⟩⟩,⟨⟨Z166,Z3691,Z166,Z166⟩,⟨(R u93 Z1058 93),(R (R Z5138 u84 84) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u116 Z1864 116),(R Z6330 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2758,(R Z7099 u10 10),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),Z3876,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),(R (R Z5592 u50 50) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2031,Z6626,Z2031,Z2031⟩,⟨(R u121 Z2955 121),Z7319,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z585,(R Z4430 u106 106),Z585,Z585⟩,⟨(R u93 Z1479 93),(R (R Z5738 u50 50) u114 114),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2295,Z6818,Z2295,Z2295⟩,⟨(R u126 Z3291 126),(R Z7528 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4836,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z6102 u10 10),Z1712,Z1712⟩,⟨(R Z2506 u104 104),(R Z7038 u10 10),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u14 Z267 14),Z3739,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1103,(R Z5188 u84 84),Z1103,Z1103⟩,⟨Z1920,Z6398,Z1920,Z1920⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7133 u10 10) u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z3998,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5634,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2128 121),(R Z6726 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7349,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4489 u50 50) u114 114),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1562,(R (R (R Z5777 u50 50) u106 106) u114 114),Z1562,Z1562⟩,⟨Z2339,(R (R Z6843 u28 28) u104 104),Z2339,Z2339⟩,⟨Z3326,Z7582,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z4866 u106 106),Z917,Z917⟩,⟨(R Z1787 u43 43),(R Z6154 u10 10),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2640 116),(R Z7056 u10 10),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3787,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1128,(R (R Z5298 u50 50) u114 114),Z1128,Z1128⟩,⟨Z1949,(R Z6474 u104 104),Z1949,Z1949⟩,⟨(R u120 Z2857 120),(R (R Z7166 u10 10) u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4138 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1372,(R Z5665 u106 106),Z1372,Z1372⟩,⟨(R u107 Z2230 107),(R Z6745 u10 10),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3120,(R Z7449 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4566 u50 50) u106 106) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1590 93),(R (R Z5838 u50 50) u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6885 u10 10),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3380,Z7637,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5062 u84 84),Z969,Z969⟩,⟨Z1825,Z6238,Z1825,Z1825⟩,⟨Z2665,(R Z7078 u10 10),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3833,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5465 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7235,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z553,Z4319,Z553,Z553⟩,⟨Z1392,(R (R Z5697 u50 50) u114 114),Z1392,Z1392⟩,⟨Z2257,Z6795,Z2257,Z2257⟩,⟨(R u126 Z3208 126),Z7504,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z758,Z4671,Z758,Z758⟩,⟨Z1640,Z5923,Z1640,Z1640⟩,⟨(R u107 Z2432 107),Z6906,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3439,(R (R Z7749 u28 28) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u78 78),(R Z4766 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1674 1),(R Z6031 u10 10),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2479 u64 64),Z6965,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3707,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,(R (R (R (R Z5151 u50 50) u84 84) u106 106) u114 114),Z1076,Z1076⟩,⟨Z1893,Z6350,Z1893,Z1893⟩,⟨(R Z2767 u125 125),(R Z7107 u10 10),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5606,Z1222,Z1222⟩,⟨Z2052,Z6642,Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z7327 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z589,(R (R Z4447 u50 50) u114 114),Z589,Z589⟩,⟨(R u93 Z1487 93),(R Z5761 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2313,Z6826,Z2313,Z2313⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7539,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z4842,Z864,Z864⟩,⟨Z1734,(R Z6111 u10 10),Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z7042 u10 10),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3754,Z289,Z289⟩,⟨Z1110,(R (R Z5241 u50 50) u114 114),Z1110,Z1110⟩,⟨Z1924,Z6414,Z1924,Z1924⟩,⟨Z2838,(R Z7145 u10 10),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z430 65),(R Z4011 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R Z5639 u50 50) u114 114),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R (R Z2162 u10 10) u58 58),(R Z6733 u10 10),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7391 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4494,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1574 u29 29),(R Z5788 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2346 u125 125),Z6852,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,(R Z7590 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z4881,Z932,Z932⟩,⟨(R u107 Z1793 107),Z6178,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2645 116),(R Z7060 u10 10),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3803,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5437 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,Z6498,Z1959,Z1959⟩,⟨Z2862,(R Z7192 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z520,(R Z4162 u84 84),Z520,Z520⟩,⟨Z1377,(R Z5671 u106 106),Z1377,Z1377⟩,⟨(R u107 Z2235 107),Z6753,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3181 62),(R Z7469 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4574 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1595 93),Z5845,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6889 u10 10),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3386,(R Z7673 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5095 u84 84),Z982,Z982⟩,⟨Z1833,Z6262,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7084 u10 10),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5472 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z6570,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7274,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4330 u106 106),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1430,Z5707,Z1430,Z1430⟩,⟨Z2261,Z6800,Z2261,Z2261⟩,⟨Z3231,(R Z7512 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z4677 u50 50) u114 114),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1646,Z5966,Z1646,Z1646⟩,⟨Z2437,Z6924,Z2437,Z2437⟩,⟨Z3449,Z7778,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4782,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6050,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6986,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3713,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5172 u50 50) u84 84) u114 114),Z1088,Z1088⟩,⟨Z1899,(R Z6363 u28 28),Z1899,Z1899⟩,⟨Z2772,(R (R Z7118 u10 10) u28 28),Z2772,Z2772⟩⟩,⟨⟨(R Z386 u104 104),Z3884,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1229 u84 84),(R Z5615 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2056 u56 56),(R Z6674 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3018,Z7335,Z3018,Z3018⟩⟩,⟨⟨Z593,Z4467,Z593,Z593⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5767 u106 106),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2320,Z6831,Z2320,Z2320⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7548,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z881 26),(R Z4849 u106 106),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z6126 u10 10),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R Z2556 u114 114),(R Z7046 u10 10),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z296,Z3758,Z296,Z296⟩,⟨Z1118,(R Z5270 u106 106),Z1118,Z1118⟩,⟨Z1931,(R Z6430 u104 104),Z1931,Z1931⟩,⟨(R Z2849 u56 56),(R Z7151 u10 10),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4023,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,Z5649,Z1358,Z1358⟩,⟨(R u107 Z2220 107),(R Z6737 u10 10),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3071,Z7408,Z3071,Z3071⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4511,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R u93 Z1581 93),Z5821,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2354 62),(R Z6864 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,Z4888,Z942,Z942⟩,⟨(R u107 Z1805 107),Z6198,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2649 116),(R Z7068 u10 10),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3809,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5446,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u104 104),(R Z6514 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2866,Z7209,Z2866,Z2866⟩⟩,⟨⟨(R u107 Z526 107),(R Z4170 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1384,Z5685,Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z6765,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3200 126),(R Z7491 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4587 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R (R Z5853 u50 50) u114 114),Z1606,Z1606⟩,⟨Z2415,(R Z6893 u10 10),Z2415,Z2415⟩,⟨Z3424,(R Z7718 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨Z1023,(R Z5120 u84 84),Z1023,Z1023⟩,⟨(R u116 Z1847 116),Z6278,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2731,(R Z7088 u10 10),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),Z3862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5489,Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z6586,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7301,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z577,Z4343,Z577,Z577⟩,⟨(R Z1443 u90 90),(R Z5715 u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2274 107),Z6805,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3235 u64 64),(R Z7517 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z790,(R (R Z4685 u50 50) u114 114),Z790,Z790⟩,⟨Z1652,Z5982,Z1652,Z1652⟩,⟨Z2441,Z6946,Z2441,Z2441⟩,⟨Z3456,(R Z7808 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4809,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6078,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u104 104),(R Z6995 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5178 u50 50) u84 84) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1905,Z6378,Z1905,Z1905⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7128 u10 10) u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z3978 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5628,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6698,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3029 57),Z7339,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z597,Z4482,Z597,Z597⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5772 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2330,Z6835,Z2330,Z2330⟩,⟨Z3319,(R Z7558 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4860 u106 106),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6138 u10 10),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2634 u52 52),(R Z7050 u10 10),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3763,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1124,(R (R Z5286 u50 50) u114 114),Z1124,Z1124⟩,⟨Z1940,(R Z6454 u28 28),Z1940,Z1940⟩,⟨(R u120 Z2853 120),(R Z7160 u10 10),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4046,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1365 u28 28),(R (R Z5657 u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2224 107),(R Z6741 u10 10),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7428,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4545,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,(R (R Z5827 u50 50) u114 114),Z1585,Z1585⟩,⟨(R u62 Z2362 62),(R Z6877 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3359,Z7608,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3621,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z4893 u50 50) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,(R Z6214 u104 104),Z1819,Z1819⟩,⟨Z2656,(R Z7073 u10 10),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5454 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,(R Z6538 u28 28),Z1975,Z1975⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7223,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4186 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1388,Z5692,Z1388,Z1388⟩,⟨Z2253,Z6786,Z2253,Z2253⟩,⟨(R u126 Z3204 126),(R Z7496 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4650 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5859 u50 50) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2427 u43 43),(R Z6897 u10 10),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨(R Z1049 u29 29),(R Z5127 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1854 116),(R Z6310 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2743,(R Z7092 u10 10),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,(R (R Z5497 u50 50) u114 114),Z1196,Z1196⟩,⟨(R u71 Z2021 71),Z6606,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),(R Z7310 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z581,Z4362,Z581,Z581⟩,⟨(R u93 Z1474 93),Z5730,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u107 Z2278 107),Z6811,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3258 u125 125),(R Z7524 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z802,(R (R Z4690 u50 50) u114 114),Z802,Z802⟩,⟨Z1656,Z5998,Z1656,Z1656⟩,⟨Z2454,Z6950,Z2454,Z2454⟩,⟨Z3472,(R Z7823 u104 104),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u78 78),(R (R Z4758 u84 84) u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1666 1),Z6018,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6956,Z2472,Z2472⟩⟩,⟨⟨Z185,Z3692,Z185,Z185⟩,⟨(R u93 Z1064 93),(R (R (R Z5142 u50 50) u84 84) u114 114),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1866 u104 104),Z6334,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2761,(R Z7100 u10 10),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5594,Z1210,Z1210⟩,⟨Z2035,Z6630,Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z7320,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z586,(R Z4431 u106 106),Z586,Z586⟩,⟨(R u93 Z1481 93),(R (R Z5739 u50 50) u114 114),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2296,Z6820,Z2296,Z2296⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7530 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4837,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,(R Z6103 u10 10),Z1717,Z1717⟩,⟨Z2507,(R Z7039 u10 10),Z2507,Z2507⟩⟩,⟨⟨Z270,Z3741,Z270,Z270⟩,⟨Z1104,(R Z5189 u84 84),Z1104,Z1104⟩,⟨Z1921,Z6402,Z1921,Z1921⟩,⟨(R u126 Z2818 126),(R (R Z7134 u10 10) u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5636,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2157 u58 58),Z6730,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3048 121),(R Z7383 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4490 u50 50) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,(R (R (R Z5778 u50 50) u106 106) u114 114),Z1563,Z1563⟩,⟨(R Z2342 u125 125),(R Z6844 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R Z4867 u106 106),Z922,Z922⟩,⟨Z1788,(R Z6158 u10 10),Z1788,Z1788⟩,⟨(R u116 Z2642 116),(R Z7057 u10 10),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3789,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z5299 u50 50) u114 114),Z1129,Z1129⟩,⟨Z1955,Z6478,Z1955,Z1955⟩,⟨(R u120 Z2858 120),(R Z7167 u10 10),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4142 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1373,(R (R (R Z5666 u50 50) u106 106) u114 114),Z1373,Z1373⟩,⟨(R u107 Z2232 107),(R Z6747 u10 10),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7461,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4567 u50 50) u106 106) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1591 93),(R (R Z5839 u50 50) u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2377 126),(R Z6886 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7638 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R (R Z5067 u50 50) u84 84) u114 114),Z971,Z971⟩,⟨Z1827,Z6242,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7079 u10 10),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z3835,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5466 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z6554 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z7239,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨Z1393,Z5701,Z1393,Z1393⟩,⟨Z2258,(R Z6796 u28 28),Z2258,Z2258⟩,⟨(R u126 Z3209 126),Z7506,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z4674 u50 50) u114 114),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1642,Z5954,Z1642,Z1642⟩,⟨(R u107 Z2433 107),Z6918,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,(R (R Z7754 u28 28) u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z811,(R Z4774 u106 106),Z811,Z811⟩,⟨(R u1 Z1675 1),Z6034,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2480 u64 64),Z6976,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3708,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1077,(R (R Z5155 u84 84) u106 106),Z1077,Z1077⟩,⟨Z1894,Z6354,Z1894,Z1894⟩,⟨(R Z2769 u125 125),(R (R Z7113 u10 10) u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5611 u50 50) u106 106) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),Z6650,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z7328,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z590,(R (R Z4448 u50 50) u114 114),Z590,Z590⟩,⟨(R u93 Z1490 93),(R (R (R Z5762 u50 50) u106 106) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2316,Z6828,Z2316,Z2316⟩,⟨(R u126 Z3302 126),(R Z7541 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z866 26),(R (R Z4843 u50 50) u114 114),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1735 u50 50),(R Z6114 u10 10),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2548 121),(R (R Z7043 u10 10) u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z3755,Z292,Z292⟩,⟨Z1113,(R (R Z5252 u50 50) u114 114),Z1113,Z1113⟩,⟨Z1925,Z6418,Z1925,Z1925⟩,⟨Z2842,(R Z7146 u10 10),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),Z4018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5641 u50 50) u114 114),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2216 107),(R Z6734 u10 10),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7402,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u14 (R Z674 u10 10) 14),Z4500,(R u14 (R Z674 u10 10) 14),(R u14 (R Z674 u10 10) 14)⟩,⟨(R Z1577 u29 29),(R (R Z5817 u50 50) u114 114),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2347 u125 125),Z6856,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z4883 u50 50) u114 114),Z935,Z935⟩,⟨(R u107 Z1796 107),Z6182,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2646 116),(R Z7061 u10 10),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3805,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z5439,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1960,Z6502,Z1960,Z1960⟩,⟨Z2863,Z7204,Z2863,Z2863⟩⟩,⟨⟨Z522,(R (R (R Z4166 u50 50) u84 84) u114 114),Z522,Z522⟩,⟨Z1378,(R (R Z5681 u50 50) u114 114),Z1378,Z1378⟩,⟨(R u107 Z2236 107),(R Z6754 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z3182 62),Z7470,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4582 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1597,Z5846,Z1597,Z1597⟩,⟨Z2401,(R Z6890 u10 10),Z2401,Z2401⟩,⟨Z3388,Z7675,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5096 u50 50) u84 84) u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1836,Z6266,Z1836,Z1836⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R Z7085 u10 10) u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5482 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z6574,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7283 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z573,(R Z4331 u106 106),Z573,Z573⟩,⟨Z1439,(R Z5710 u106 106),Z1439,Z1439⟩,⟨Z2262,(R Z6801 u104 104),Z2262,Z2262⟩,⟨(R Z3232 u64 64),Z7513,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4678 u50 50) u114 114),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1649,Z5970,Z1649,Z1649⟩,⟨(R u107 Z2438 107),Z6925,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3451,(R Z7787 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),Z4802,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1694 65),(R Z6062 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,(R Z6987 u104 104),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,(R Z5173 u84 84),Z1089,Z1089⟩,⟨Z1900,Z6366,Z1900,Z1900⟩,⟨(R u62 Z2780 62),(R (R Z7123 u10 10) u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨Z1235,(R Z5616 u106 106),Z1235,Z1235⟩,⟨Z2083,(R Z6678 u104 104),Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z7336,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z594,Z4469,Z594,Z594⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5768 u50 50) u106 106) u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2323,Z6832,Z2323,Z2323⟩,⟨(R u126 Z3306 126),Z7549,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u50 50),(R (R Z4853 u50 50) u114 114),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1760 u106 106),(R (R Z6130 u10 10) u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,(R Z7047 u10 10),Z2613,Z2613⟩⟩,⟨⟨(R Z297 u78 78),Z3759,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1119,(R (R (R Z5271 u50 50) u106 106) u114 114),Z1119,Z1119⟩,⟨Z1934,Z6434,Z1934,Z1934⟩,⟨(R Z2850 u56 56),(R (R Z7153 u10 10) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z4026 u50 50) u114 114),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1359,(R Z5653 u106 106),Z1359,Z1359⟩,⟨(R u107 Z2221 107),(R (R Z6738 u10 10) u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7413 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),Z4527,(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R u93 Z1582 93),(R (R Z5823 u50 50) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2356 62),Z6865,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z4889 u50 50) u114 114),Z943,Z943⟩,⟨(R u107 Z1808 107),Z6202,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2651,(R Z7069 u10 10),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3818,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5447,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1972 u104 104),Z6518,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2877,Z7211,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z529 107),(R Z4172 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1385,(R (R Z5687 u50 50) u114 114),Z1385,Z1385⟩,⟨(R u107 Z2240 107),Z6767,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3201 126),Z7493,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4623,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R (R Z5855 u50 50) u114 114),Z1614,Z1614⟩,⟨Z2417,(R Z6894 u10 10),Z2417,Z2417⟩,⟨Z3425,(R Z7723 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z153,Z3665,Z153,Z153⟩,⟨(R Z1044 u29 29),(R (R (R Z5121 u50 50) u84 84) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1848,Z6294,Z1848,Z1848⟩,⟨Z2735,(R Z7089 u10 10),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z3863,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,Z5492,Z1187,Z1187⟩,⟨(R u71 Z2016 71),Z6590,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7307,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z578,(R (R Z4346 u50 50) u114 114),Z578,Z578⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5716 u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2275 107),Z6807,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3254,Z7518,Z3254,Z3254⟩⟩,⟨⟨Z791,(R (R Z4686 u50 50) u114 114),Z791,Z791⟩,⟨Z1653,Z5986,Z1653,Z1653⟩,⟨(R u107 Z2444 107),Z6947,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3458,(R Z7811 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4811,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z6082 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2503,(R (R Z6996 u28 28) u104 104),Z2503,Z2503⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3735,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5179 u50 50) u84 84) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1911,(R Z6382 u104 104),Z1911,Z1911⟩,⟨(R u126 Z2806 126),(R (R Z7129 u10 10) u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3979 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5630,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6713 u10 10),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3031 57),Z7342,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z598,Z4485,Z598,Z598⟩,⟨(R u126 Z1541 126),(R Z5773 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6838,Z2332,Z2332⟩,⟨Z3321,(R Z7568 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4861 u106 106),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z6142 u10 10),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2635 u52 52),(R Z7052 u10 10),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3764,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R (R Z5292 u50 50) u114 114),Z1125,Z1125⟩,⟨Z1943,Z6462,Z1943,Z1943⟩,⟨(R u120 Z2854 120),(R Z7162 u10 10),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z493,(R Z4124 u84 84),Z493,Z493⟩,⟨Z1368,Z5658,Z1368,Z1368⟩,⟨(R u107 Z2225 107),(R Z6742 u10 10),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u116 Z3106 116),(R Z7439 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z713 7),Z4548,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1586,Z5830,Z1586,Z1586⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6878,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3372,(R Z7613 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4896,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1820,Z6218,Z1820,Z1820⟩,⟨Z2657,(R Z7074 u10 10),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),Z3824,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5457,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1976 u104 104),(R Z6539 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7227,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z540,(R (R Z4230 u50 50) u114 114),Z540,Z540⟩,⟨Z1389,(R (R Z5693 u50 50) u114 114),Z1389,Z1389⟩,⟨Z2254,(R Z6788 u104 104),Z2254,Z2254⟩,⟨(R u126 Z3205 126),Z7497,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4651 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5862 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6898 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3433,(R Z7742 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z162,Z3677,Z162,Z162⟩,⟨(R u93 Z1051 93),(R Z5130 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u116 Z1858 116),Z6314,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2744,(R Z7094 u10 10),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R (R Z5498 u50 50) u114 114),Z1203,Z1203⟩,⟨(R u71 Z2022 71),(R Z6610 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z7314,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z582,Z4421,Z582,Z582⟩,⟨(R u93 Z1475 93),Z5731,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2286,Z6812,Z2286,Z2286⟩,⟨(R Z3259 u125 125),(R Z7525 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z803,(R (R Z4691 u50 50) u114 114),Z803,Z803⟩,⟨Z1657,Z6002,Z1657,Z1657⟩,⟨Z2458,Z6952,Z2458,Z2458⟩,⟨Z3475,Z7827,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u78 78),(R Z4761 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1668 1),Z6026,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2477 u64 64),Z6958,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3694,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1067 93),(R Z5146 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨Z2764,(R (R Z7102 u10 10) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R Z5598 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2041,(R Z6634 u104 104),Z2041,Z2041⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z587,Z4441,Z587,Z587⟩,⟨(R u93 Z1484 93),(R (R Z5741 u50 50) u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2304,Z6823,Z2304,Z2304⟩,⟨(R u126 Z3293 126),(R Z7534 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4838,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R Z6106 u10 10),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z7040 u10 10),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z285,Z3750,Z285,Z285⟩,⟨Z1105,(R Z5192 u84 84),Z1105,Z1105⟩,⟨Z1922,Z6406,Z1922,Z1922⟩,⟨Z2825,(R (R Z7140 u10 10) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4007,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5637,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z6731 u10 10),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u121 Z3055 121),Z7384,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4491 u50 50) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,(R Z5782 u106 106),Z1571,Z1571⟩,⟨(R Z2344 u125 125),Z6849,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3611,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4876,Z924,Z924⟩,⟨(R Z1790 u43 43),(R Z6166 u10 10),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2643 116),(R (R Z7058 u10 10) u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3792,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R Z5301 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1956,Z6490,Z1956,Z1956⟩,⟨(R u120 Z2859 120),(R Z7169 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4143 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1375,(R Z5668 u106 106),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z6750,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7463 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4568 u50 50) u106 106) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1592 93),(R (R Z5841 u50 50) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 Z2382 126),(R Z6887 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7639,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1829,Z6250,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7081 u10 10),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3837,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5467 u50 50) u106 106) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R Z6558 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z7243 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z564,Z4323,Z564,Z564⟩,⟨Z1426,Z5703,Z1426,Z1426⟩,⟨Z2259,Z6798,Z2259,Z2259⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7507 u104 104),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4675 u50 50) u114 114),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1643,(R Z5958 u10 10),Z1643,Z1643⟩,⟨(R u107 Z2434 107),Z6919,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3445,(R (R Z7759 u28 28) u104 104),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4777,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z6042,Z1680,Z1680⟩,⟨Z2481,Z6978,Z2481,Z2481⟩⟩,⟨⟨(R Z192 u84 84),Z3710,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1079,(R (R (R Z5166 u50 50) u84 84) u114 114),Z1079,Z1079⟩,⟨Z1897,Z6358,Z1897,Z1897⟩,⟨(R Z2770 u125 125),(R Z7114 u10 10),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1224 120),(R Z5612 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),(R Z6654 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7331,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z591,Z4455,Z591,Z591⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5763 u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2318,(R Z6829 u28 28),Z2318,Z2318⟩,⟨(R u126 Z3303 126),Z7542,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z875 26),Z4847,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1739,(R Z6118 u10 10),Z1739,Z1739⟩,⟨(R u121 Z2550 121),(R Z7044 u10 10),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z294 u78 78),Z3756,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,(R (R Z5262 u50 50) u114 114),Z1114,Z1114⟩,⟨Z1928,Z6422,Z1928,Z1928⟩,⟨Z2843,(R (R Z7147 u10 10) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z436,Z4019,Z436,Z436⟩,⟨Z1341,(R (R Z5642 u50 50) u114 114),Z1341,Z1341⟩,⟨(R u107 Z2217 107),(R Z6735 u10 10),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3059 121),Z7405,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z4506,(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R Z1579 u29 29),Z5818,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2348,(R Z6858 u104 104),Z2348,Z2348⟩,⟨Z3341,(R (R Z7592 u28 28) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,Z4884,Z938,Z938⟩,⟨(R u107 Z1799 107),Z6190,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2647 116),(R (R Z7063 u10 10) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3806,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5443,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z6506,Z1968,Z1968⟩,⟨Z2864,(R Z7205 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1379,Z5682,Z1379,Z1379⟩,⟨(R u107 Z2237 107),(R Z6759 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z3191 62),Z7475,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4583 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1598,Z5848,Z1598,Z1598⟩,⟨Z2404,(R (R Z6891 u10 10) u28 28),Z2404,Z2404⟩,⟨Z3390,(R Z7707 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3656,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5098 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1843 u52 52),Z6270,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2719,(R Z7086 u10 10),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z3860,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z6578,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7293,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z574,Z4339,Z574,Z574⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R (R Z5711 u50 50) u106 106) u114 114),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2267 u43 43),Z6802,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3233 u64 64),Z7515,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z777,(R (R Z4679 u50 50) u114 114),Z777,Z777⟩,⟨Z1650,Z5974,Z1650,Z1650⟩,⟨(R u107 Z2439 107),(R Z6927 u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3452,(R Z7798 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z4803 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z6070,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,Z6988,Z2493,Z2493⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3725,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,(R Z5174 u84 84),Z1092,Z1092⟩,⟨Z1902,Z6370,Z1902,Z1902⟩,⟨(R u62 Z2781 62),(R Z7124 u10 10),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3903 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5625,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2089 57),(R Z6686 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z595,Z4472,Z595,Z595⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5769 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2325,Z6833,Z2325,Z2325⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4854,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1761 u114 114),(R (R Z6131 u10 10) u28 28),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2626,(R (R Z7048 u10 10) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),Z3760,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1121,(R Z5272 u106 106),Z1121,Z1121⟩,⟨Z1937,Z6438,Z1937,Z1937⟩,⟨Z2851,(R (R Z7158 u10 10) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4030,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1363 u28 28),Z5655,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2222 107),(R Z6739 u10 10),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7418 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4531 u50 50) u114 114),Z705,Z705⟩,⟨(R u93 Z1583 93),(R (R Z5824 u50 50) u114 114),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6874 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3355,Z7605,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R Z4890 u50 50) u114 114),Z958,Z958⟩,⟨Z1814,Z6206,Z1814,Z1814⟩,⟨Z2652,(R Z7071 u10 10),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5448 u50 50) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1973 u104 104),Z6522,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7212,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z531,(R Z4176 u84 84),Z531,Z531⟩,⟨Z1386,Z5689,Z1386,Z1386⟩,⟨(R u107 Z2241 107),(R Z6783 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),Z7494,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4627 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5856 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R Z6895 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R Z7726 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,⟨Z1046,(R Z5123 u84 84),Z1046,Z1046⟩,⟨(R u116 Z1852 116),Z6298,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2740,(R (R Z7090 u10 10) u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z337 7),Z3864,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R Z5494 u50 50) u114 114),Z1193,Z1193⟩,⟨(R u71 Z2018 71),Z6598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z7308,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z579,(R (R Z4347 u50 50) u114 114),Z579,Z579⟩,⟨(R Z1445 u84 84),Z5725,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2276 107),(R Z6808 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3255,(R Z7522 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z794,(R (R Z4687 u50 50) u114 114),Z794,Z794⟩,⟨Z1654,(R Z5990 u28 28),Z1654,Z1654⟩,⟨(R u107 Z2446 107),Z6948,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3469,(R Z7818 u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4830,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z6090,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u104 104),(R Z7017 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3737,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5181 u50 50) u84 84) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1914,Z6386,Z1914,Z1914⟩,⟨(R u126 Z2807 126),(R (R Z7130 u10 10) u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z3990,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5632 u50 50) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6717,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),Z7347,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨Z1553,(R (R (R Z5774 u50 50) u106 106) u114 114),Z1553,Z1553⟩,⟨Z2334,(R Z6840 u28 28),Z2334,Z2334⟩,⟨Z3322,(R Z7578 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4862 u50 50) u106 106) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1765,(R Z6146 u10 10),Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z7054 u10 10),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3784,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5293,Z1126,Z1126⟩,⟨Z1945,Z6466,Z1945,Z1945⟩,⟨(R u120 Z2855 120),(R (R Z7163 u10 10) u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z499,(R Z4130 u84 84),Z499,Z499⟩,⟨Z1369,Z5659,Z1369,Z1369⟩,⟨(R u107 Z2226 107),(R (R Z6743 u10 10) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u116 Z3115 116),(R Z7446 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4551,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1588,Z5833,Z1588,Z1588⟩,⟨(R u62 Z2365 62),Z6880,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨(R Z967 u84 84),Z4903,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,Z6222,Z1822,Z1822⟩,⟨Z2658,(R Z7075 u10 10),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z3825,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5458 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z6542 u28 28),Z1977,Z1977⟩,⟨(R u120 Z2913 120),Z7229,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z546,(R (R Z4231 u50 50) u114 114),Z546,Z546⟩,⟨Z1390,(R (R Z5694 u50 50) u114 114),Z1390,Z1390⟩,⟨Z2255,Z6789,Z2255,Z2255⟩,⟨(R u126 Z3206 126),Z7501,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z5871,Z1637,Z1637⟩,⟨Z2429,(R Z6900 u10 10),Z2429,Z2429⟩,⟨Z3434,(R (R Z7743 u28 28) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,⟨(R u93 Z1054 93),(R Z5131 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1859,Z6318,Z1859,Z1859⟩,⟨Z2745,(R Z7096 u10 10),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),Z5504,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2023 71),Z6614,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R Z7315 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z583,Z4422,Z583,Z583⟩,⟨(R u93 Z1476 93),(R (R Z5732 u50 50) u114 114),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2287,(R Z6813 u104 104),Z2287,Z2287⟩,⟨(R Z3260 u125 125),(R (R Z7526 u28 28) u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z804,Z4702,Z804,Z804⟩,⟨Z1658,Z6006,Z1658,Z1658⟩,⟨Z2459,Z6953,Z2459,Z2459⟩,⟨Z3489,(R Z7834 u104 104),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,(R (R (R Z4762 u50 50) u84 84) u114 114),Z809,Z809⟩,⟨(R u1 Z1672 1),(R Z6030 u10 10),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2478 u64 64),(R Z6961 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z189,Z3696,Z189,Z189⟩,⟨Z1072,(R (R Z5150 u84 84) u106 106),Z1072,Z1072⟩,⟨Z1879,Z6346,Z1879,Z1879⟩,⟨(R Z2766 u125 125),(R Z7103 u10 10),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3879,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1217 120),(R (R Z5602 u50 50) u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2048,Z6638,Z2048,Z2048⟩,⟨(R u121 Z2961 121),Z7326,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z588,(R (R Z4446 u50 50) u114 114),Z588,Z588⟩,⟨(R u93 Z1485 93),(R (R Z5742 u50 50) u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2310,(R Z6824 u104 104),Z2310,Z2310⟩,⟨(R u126 Z3294 126),Z7536,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z4839 u106 106),Z859,Z859⟩,⟨(R Z1733 u50 50),(R Z6110 u10 10),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u121 Z2544 121),(R Z7041 u10 10),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z286,Z3753,Z286,Z286⟩,⟨Z1108,(R (R Z5216 u50 50) u114 114),Z1108,Z1108⟩,⟨Z1923,(R Z6410 u28 28),Z1923,Z1923⟩,⟨Z2836,(R Z7141 u10 10),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),(R Z4010 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5638 u50 50) u114 114),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u10 10) u58 58),(R Z6732 u10 10),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7387,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4492 u50 50) u114 114),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1572,(R Z5784 u106 106),Z1572,Z1572⟩,⟨(R Z2345 u125 125),(R Z6851 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3334,(R Z7589 u28 28),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3612,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z926,(R (R Z4877 u50 50) u114 114),Z926,Z926⟩,⟨(R Z1791 u43 43),Z6174,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2644 116),(R Z7059 u10 10),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3801,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R Z5302 u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R Z6494 u28 28),Z1957,Z1957⟩,⟨(R u120 Z2860 120),Z7176,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4150 u84 84) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1376,(R Z5670 u106 106),Z1376,Z1376⟩,⟨(R u107 Z2234 107),Z6752,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7464,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4570 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1594 93),(R (R Z5842 u50 50) u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 Z2388 126),(R Z6888 u10 10),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5089 u84 84),Z976,Z976⟩,⟨Z1831,(R Z6254 u28 28),Z1831,Z1831⟩,⟨(R u116 Z2700 116),(R Z7082 u10 10),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5469 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z6566 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7253 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4327,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1427,Z5704,Z1427,Z1427⟩,⟨Z2260,Z6799,Z2260,Z2260⟩,⟨Z3211,Z7508,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4676 u50 50) u114 114),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1644,Z5962,Z1644,Z1644⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨Z3446,(R Z7777 u104 104),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3512,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z4778 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6983,Z2484,Z2484⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3712,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5170 u84 84),Z1082,Z1082⟩,⟨Z1898,(R Z6362 u28 28),Z1898,Z1898⟩,⟨(R Z2771 u125 125),(R Z7117 u10 10),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z3883,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1228 120),(R Z5613 u106 106),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2055 u56 56),Z6658,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7332,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z592,Z4462,Z592,Z592⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5766 u106 106),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2319,Z6830,Z2319,Z2319⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7547 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z878 26),Z4848,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1751,(R Z6122 u10 10),Z1751,Z1751⟩,⟨(R u121 Z2551 121),(R Z7045 u10 10),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z295 u78 78),Z3757,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1115,Z5266,Z1115,Z1115⟩,⟨Z1930,Z6426,Z1930,Z1930⟩,⟨(R Z2848 u56 56),(R Z7148 u10 10),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4022,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1352,Z5648,Z1352,Z1352⟩,⟨(R u107 Z2219 107),(R Z6736 u10 10),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7407,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4510,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u93 Z1580 93),Z5819,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2351 62),Z6859,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,Z4887,Z940,Z940⟩,⟨(R u107 Z1802 107),(R Z6194 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2648 116),(R Z7064 u10 10),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3808,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5444 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z6510,Z1969,Z1969⟩,⟨Z2865,Z7207,Z2865,Z2865⟩⟩,⟨⟨Z525,(R (R (R Z4168 u50 50) u84 84) u114 114),Z525,Z525⟩,⟨Z1381,Z5683,Z1381,Z1381⟩,⟨(R u107 Z2238 107),Z6761,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7479 u104 104),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4586 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1604,Z5852,Z1604,Z1604⟩,⟨Z2411,(R Z6892 u10 10),Z2411,Z2411⟩,⟨Z3422,Z7708,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5100 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1846,(R Z6274 u104 104),Z1846,Z1846⟩,⟨Z2722,(R Z7087 u10 10),Z2722,Z2722⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1183,(R (R Z5488 u50 50) u114 114),Z1183,Z1183⟩,⟨(R u7 Z1996 7),(R Z6582 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z7299,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z575,Z4342,Z575,Z575⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5712 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2273 107),Z6803,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3234 u64 64),Z7516,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z783,(R (R Z4680 u50 50) u114 114),Z783,Z783⟩,⟨Z1651,Z5978,Z1651,Z1651⟩,⟨(R u107 Z2440 107),Z6931,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3454,Z7799,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z4807 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u104 104),(R Z6993 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3729,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R Z5176 u84 84),Z1095,Z1095⟩,⟨Z1903,Z6374,Z1903,Z1903⟩,⟨(R u62 Z2792 62),(R Z7127 u10 10),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3951 u50 50) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5626 u50 50) u114 114),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2100 57),Z6690,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),(R Z7338 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z596,(R Z4474 u106 106),Z596,Z596⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5770 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2326,(R Z6834 u104 104),Z2326,Z2326⟩,⟨Z3318,(R Z7557 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4857,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6134 u10 10),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2632,(R Z7049 u10 10),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z3762,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1123,(R Z5275 u106 106),Z1123,Z1123⟩,⟨Z1939,Z6446,Z1939,Z1939⟩,⟨(R u120 Z2852 120),(R Z7159 u10 10),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4042,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1364 u28 28),Z5656,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2223 107),(R Z6740 u10 10),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7419,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4532 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R (R Z5826 u50 50) u114 114),Z1584,Z1584⟩,⟨(R u62 Z2360 62),(R Z6875 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3357,(R Z7607 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R (R Z4892 u50 50) u114 114),Z961,Z961⟩,⟨Z1818,Z6210,Z1818,Z1818⟩,⟨Z2655,(R (R Z7072 u10 10) u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3822,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5450,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1974 u104 104),(R Z6534 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2908 120),(R Z7217 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4182 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1387,Z5691,Z1387,Z1387⟩,⟨Z2242,Z6785,Z2242,Z2242⟩,⟨(R u126 Z3203 126),Z7495,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5858 u50 50) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),(R (R Z6896 u10 10) u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R Z7737 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z160,Z3670,Z160,Z160⟩,⟨(R Z1047 u29 29),(R Z5125 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1853,Z6302,Z1853,Z1853⟩,⟨Z2741,(R Z7091 u10 10),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,(R (R Z5495 u50 50) u114 114),Z1194,Z1194⟩,⟨(R u71 Z2019 71),Z6602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7309,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z580,(R (R Z4348 u50 50) u114 114),Z580,Z580⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5726 u50 50) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2277 107),Z6810,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3257,(R Z7523 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z801,(R (R Z4688 u50 50) u114 114),Z801,Z801⟩,⟨Z1655,Z5994,Z1655,Z1655⟩,⟨Z2451,(R Z6949 u28 28),Z2451,Z2451⟩,⟨Z3471,Z7820,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z4832 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z6098,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u104 104),(R Z7037 u10 10),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z247,Z3738,Z247,Z247⟩,⟨(R Z1102 u30 30),(R (R (R Z5182 u50 50) u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1919,Z6390,Z1919,Z1919⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R (R Z7132 u10 10) u28 28) u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z3997,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5633,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3045 121),(R Z7348 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4487,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1560,(R (R (R Z5775 u50 50) u106 106) u114 114),Z1560,Z1560⟩,⟨Z2336,(R Z6841 u28 28),Z2336,Z2336⟩,⟨Z3325,Z7581,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3606,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4863 u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1771,(R (R Z6150 u10 10) u104 104),Z1771,Z1771⟩,⟨(R Z2638 u52 52),(R Z7055 u10 10),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3786,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z5296,Z1127,Z1127⟩,⟨Z1948,Z6470,Z1948,Z1948⟩,⟨(R u120 Z2856 120),(R (R Z7164 u10 10) u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z514,(R Z4131 u84 84),Z514,Z514⟩,⟨Z1370,Z5662,Z1370,Z1370⟩,⟨(R u107 Z2228 107),(R Z6744 u10 10),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u116 Z3117 116),(R (R Z7448 u28 28) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4562 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,Z5834,Z1589,Z1589⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6884 u10 10),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3375,(R Z7623 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R Z968 u84 84),(R Z5061 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1823,Z6230,Z1823,Z1823⟩,⟨Z2659,(R (R Z7077 u10 10) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),Z3830,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5462,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z6546 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7233 u104 104),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨Z1391,(R (R Z5696 u50 50) u114 114),Z1391,Z1391⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,⟨(R u126 Z3207 126),Z7503,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z754,Z4667,Z754,Z754⟩,⟨Z1638,Z5899,Z1638,Z1638⟩,⟨Z2430,Z6903,Z2430,Z2430⟩,⟨Z3437,(R Z7744 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,⟨Z1056,(R (R (R Z5132 u50 50) u84 84) u114 114),Z1056,Z1056⟩,⟨(R u116 Z1860 116),Z6322,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2757,(R (R Z7097 u10 10) u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),Z5590,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2024 u104 104),Z6618,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2953 121),Z7316,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z584,Z4427,Z584,Z584⟩,⟨(R u93 Z1478 93),Z5736,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R Z2294 u106 106),Z6814,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3261 u125 125),(R Z7527 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z805 u78 78),Z4730,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1659,(R Z6010 u104 104),Z1659,Z1659⟩,⟨Z2461,(R Z6954 u104 104),Z2461,Z2461⟩,⟨Z3491,(R Z7845 u104 104),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44274 ok44274)
