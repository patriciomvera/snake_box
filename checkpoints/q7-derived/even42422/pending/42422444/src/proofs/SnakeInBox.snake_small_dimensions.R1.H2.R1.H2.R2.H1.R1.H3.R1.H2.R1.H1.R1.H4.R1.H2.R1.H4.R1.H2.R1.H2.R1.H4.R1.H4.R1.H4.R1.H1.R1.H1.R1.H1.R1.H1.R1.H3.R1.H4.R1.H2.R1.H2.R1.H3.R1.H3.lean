import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s35970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 101166881570864) (lf 90117)) (node (lf 10671579287) (lf 981870486713974812) (lf 10671579287) (lf 10671579287)) (node (lf 14295802051) (lf 134699301863432) (lf 14295802051) (lf 14295802051)) (node (lf 7047274569) (lf 7010456379322219577356) (lf 7047274569) (lf 7047274569))) (node (node (lf 9731907717) (lf 85770967089180) (lf 999917878088810570) (lf 9731907717)) (node (lf 95668720124038) (lf 954873077803057192) (lf 95668720124038) (lf 95668720124038)) (node (lf 14832722117) (lf 1103492970386636836) (lf 14832722117) (lf 14832722117)) (node (lf 1859795) (lf 972874286467776532) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 105562444922932) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 105557411676212) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834291348) (lf 8190984947447971807240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 7010483408616565243930) (lf 3195149) (lf 3195149))) (node (node (lf 14563942537) (lf 981901276059746388) (lf 14563942537) (lf 14563942537)) (node (lf 104466222563482) (lf 7822320312737077985344) (lf 104466222563482) (lf 104466222563482)) (node (lf 6376103969) (lf 765686708812726280) (lf 6376103969) (lf 6376103969)) (node (lf 3424565) (lf 8560036937906308562980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138823) (lf 3285391) (lf 999903583229689918) (lf 1138823)) (node (lf 10805813393) (lf 8043735265026314502172) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 134699570298892) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801099) (lf 972868788372684812) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9887652990688889487364) (lf 1116978478555529244) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10920940892388331929636) (lf 1053962166686400552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 1103492970789290026) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 972886381095862292) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 128649974415371) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 109956934729780) (lf 16040583343) (lf 16040583343)) (node (lf 51133398212635) (lf 7010438362724686807048) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 891797393983979546) (lf 3211543) (lf 3211543))) (node (node (lf 120407194837147) (lf 136348502523990) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 8634058116775067467840) (lf 4228309023) (lf 4228309023)) (node (lf 15772442819) (lf 7453340364479616499720) (lf 15772442819) (lf 15772442819)) (node (lf 3473729) (lf 7305793448880598712356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 122058139484240) (lf 1409392645)) (node (lf 11476983971) (lf 864785690750451752) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1103472078725873686) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 972859992816402452) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 116557292929064) (lf 647179) (lf 647179)) (node (lf 8633859947400709554314) (lf 954857684640120876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 134706147819630) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 7305631311597431685142) (lf 893021) (lf 893021))) (node (node (lf 14295408787) (lf 126453166161974) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 1117012562409111604) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 6051252706886319079432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 972868789714862112) (lf 3178785) (lf 3178785))) (node (node (lf 10478164982626875768844) (lf 774704900767809564) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115557171377) (lf 9150639012831959007304) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 909801896888844296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 891813892429758502) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 3506559) (lf 891820483728162884) (lf 1105927)) (node (lf 11544076450) (lf 136347495333928) (lf 11544076450) (lf 11544076450)) (node (lf 1044945627757707400) (lf 1103509462390210586) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15973810352) (lf 828752501322055700) (lf 15973810352) (lf 15973810352))) (node (node (lf 1695879) (lf 900814492534374444) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 8633977040986658373676) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995624981) (lf 134705074339934) (lf 51132995624981) (lf 51132995624981)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578662) (lf 1117002666804314166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087639) (lf 7305649318299359805448) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 972881983854592032) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615890572) (lf 8043555121041219354652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713411) (lf 1117021358502264918) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 909818389563260966) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 882802289357127728) (lf 155659)) (node (lf 14966579351) (lf 7379562406379015110684) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 1103463281961631756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032777) (lf 972862191302819852) (lf 8121032777) (lf 8121032777))) (node (node (lf 106507) (lf 864776894657298443) (lf 1044957173837004894) (lf 106507)) (node (lf 1035923583015338118) (lf 1053952271081603112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765605060) (lf 1103509463061299236) (lf 14765605060) (lf 14765605060)) (node (lf 2040053) (lf 891813891221798932) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 116553870114827) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 119852807667764) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 828743704423596040) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 7305649328194964455450) (lf 3326221) (lf 3326221))) (node (node (lf 972865490509791368) (lf 1053958870097805396) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581245) (lf 8633977051981774651456) (lf 1581245) (lf 1581245)) (node (lf 193520355475488) (lf 792708306576998408) (lf 193520355475488) (lf 193520355475488)) (node (lf 3359031) (lf 7305703376888051138596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3359091) (lf 118760410644548) (lf 1204363)) (node (lf 864779649745649808) (lf 981870486714236956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 1103469879568367636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535475754) (lf 101164465651724) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10537279629) (lf 94567328481320) (lf 10537279629) (lf 10537279629)) (node (lf 58827026571307) (lf 1117021358502264872) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 1103492971191943216) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 8191264177221939052564) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 136348770959412) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 1117002666804314164) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765570287955625001034) (lf 675614716265152520) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326231) (lf 999917874867585050) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 1053962166686400523) (lf 14698111123) (lf 14698111123)) (node (lf 105565935485086) (lf 9150639008433912496192) (lf 105565935485086) (lf 105565935485086)) (node (lf 7315677221) (lf 8560145008904202862600) (lf 7315677221) (lf 7315677221)) (node (lf 3178821) (lf 972886382169604132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 127557845844072) (lf 4630683653)) (node (lf 15235113123) (lf 981879282806915112) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 134700241387542) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927727) (lf 693635711844433940) (lf 7449927727) (lf 7449927727))) (node (node (lf 647215) (lf 126450682626059) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 1053936877918666796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 134704671522884) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 8560009908611962896406) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670533) (lf 136347495350283) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405347) (lf 900825483422728246) (lf 3691405347) (lf 3691405347)) (node (lf 6241869909) (lf 828750301493461000) (lf 6241869909) (lf 6241869909)) (node (lf 3309861) (lf 7305676353091263610912) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230805) (lf 900805692213231644) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305118368) (lf 1117009263874195540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 1044909887320621064) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 999900283486847014) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 9060122635) (lf 909834882237677636) (lf 581639)) (node (lf 11544076420) (lf 5771804712) (lf 11544076420) (lf 11544076420)) (node (lf 12175256455500754599946) (lf 1103489671583268896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 8191093040436098662420) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 94567060389932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 8486457131592242069548) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456545771540) (lf 5460866824533992112136) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3350935) (lf 1044936278686892054) (lf 3350935) (lf 3350935))) (node (node (lf 10805764233) (lf 109956934729735) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 1053958868151468086) (lf 16711688377) (lf 16711688377)) (node (lf 6376054815) (lf 6272640657369000624136) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 8191237162221244547104) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 85765531271196) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1103458883646619656) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 999917875672891430) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 8191246178216592326704) (lf 548883)) (node (lf 35736342749213) (lf 8633941003393546321948) (lf 35736342749213) (lf 35736342749213)) (node (lf 47834058006599) (lf 1103472078054785036) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757367775272) (lf 7305631306099873546252) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 1035944469373550632) (lf 26940786663433) (lf 26940786663433)) (node (lf 14765555852) (lf 134702523793446) (lf 14765555852) (lf 14765555852)) (node (lf 8121147495) (lf 7305766418486741418004) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 119855827861556) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 900825483422728244) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038389123694614) (lf 972858892499451912) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260687) (lf 7305703371390492999706) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320413320) (lf 1117009263874179083) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559197) (lf 8486457142587358347328) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 882806691161735176) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 855785095276511268) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3506547) (lf 108863999836230) (lf 1597587)) (node (lf 2886000675) (lf 8486484144393913319452) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 134702523645972) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 972886380558991372) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11610988677) (lf 3624206347) (lf 11610988677) (lf 11610988677)) (node (lf 10994736874783047434250) (lf 954857684640104492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 134702926594110) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456473) (lf 1071938082557263892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004465171) (lf 109960223064118) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 1053958868151468084) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 6272586614173472079880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 7305649331493499338784) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 1053968765702455398) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 9150539933640156676168) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315431461) (lf 972885280778911752) (lf 7315431461) (lf 7315431461)) (node (lf 3227975) (lf 999917875538673700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 882809985938522174) (lf 11074084997)) (node (lf 3557072931) (lf 3624304680) (lf 3557072931) (lf 3557072931)) (node (lf 119310502125705) (lf 1103472078994309146) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 7010483405318030360596) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302673) (lf 136347495235595) (lf 1302673) (lf 1302673)) (node (lf 59926403915789) (lf 8043645201829859950636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 1103503967784779846) (lf 14698586323) (lf 14698586323)) (node (lf 210014640652350) (lf 972867689532129302) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47832446984211) (lf 954868679756480523) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347856932) (lf 1035933474257109046) (lf 169328347856932) (lf 169328347856932)) (node (lf 6241820701) (lf 7453205256490795139080) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 972874287273082912) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638221) (lf 1035913683047612444) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 8634112170965712289876) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 1071975467697684488) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 8191210143922015158310) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 9060401163) (lf 999917877686157380) (lf 1630343)) (node (lf 56628003282983) (lf 136347495350312) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198019) (lf 1103509462792863776) (lf 13893198019) (lf 13893198019)) (node (lf 1666396739890462770) (lf 747678907372978196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1053936877918584839) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 1035922479141011500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 6124949611188743929864) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 972886381230080022) (lf 3383707) (lf 3383707))) (node (node (lf 14563860617) (lf 981894678989979720) (lf 14563860617) (lf 14563860617)) (node (lf 12685041835) (lf 128649974693942) (lf 12685041835) (lf 12685041835)) (node (lf 6376087631) (lf 7305658325498614562824) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 909815091028377632) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 85767678754844) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 972858892767887372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 891813892698193962) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 999917876343980080) (lf 1138821)) (node (lf 4362346513) (lf 8486403079600620503068) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 1103486371706159116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 738667310071709708) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155085) (lf 1035913685262712860) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 126450683002920) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 1103503965637296166) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 972885281584218132) (lf 974935) (lf 974935))) (node (node (lf 5570224147) (lf 126450682724363) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 1035933474257109044) (lf 12819226795) (lf 12819226795)) (node (lf 16711885001) (lf 5903633718300100444168) (lf 16711885001) (lf 16711885001)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 119856096297046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 1035933474257289280) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 118759604944904) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 118759605174308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3408249) (lf 1071965575314260038) (lf 872488965)) (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 134700107169812) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 999917873928060940) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 109955994943495) (lf 253969) (lf 253969)) (node (lf 15772000427) (lf 1053936877918650412) (lf 15772000427) (lf 15772000427)) (node (lf 5436416017) (lf 16443179088) (lf 5436416017) (lf 5436416017)) (node (lf 1121531563521933528) (lf 7305604289999667413014) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46732801122309) (lf 119855827861558) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460909) (lf 128649974693940) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 7453178234893030866952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 8560027928508030550048) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521677) (lf 1117019160754192486) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421857) (lf 1117002666804428872) (lf 106115691421857) (lf 106115691421857)) (node (lf 1603340847549022244) (lf 891787498379329544) (lf 1603340847549022244) (lf 1603340847549022244)) (node (lf 3424585) (lf 972874287675736102) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 8191246185913173721150) (lf 13221601413)) (node (lf 3557138469) (lf 5771788328) (lf 3557138469) (lf 3557138469)) (node (lf 128106595131529) (lf 1103489671180615706) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927409) (lf 972865490374623252) (lf 16040927409) (lf 16040927409))) (node (node (lf 1433739) (lf 94561624227851) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786243596) (lf 7822320301741961707564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 16443441232) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 8560036930209727168534) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238822162438) (lf 1035933476472012864) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307680279) (lf 109956934729782) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810645) (lf 8560009900915381501960) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 118759605141536) (lf 3457321) (lf 3457321))) (node (node (lf 8117288054694580748428) (lf 774704901438930972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 1053962166686400598) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 891803991053746214) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 85771235426332) (lf 1044943972181082182) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 981890277923356712) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246211) (lf 134702523777060) (lf 15772246211) (lf 15772246211)) (node (lf 2007219) (lf 7231889370199221420052) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 8634058105779951190060) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 7231754255613330292744) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 999881586957221910) (lf 3260681) (lf 3260681))) (node (node (lf 12416360585) (lf 1053952273028038728) (lf 12416360585) (lf 12416360585)) (node (lf 12819259547) (lf 1117012562409111606) (lf 12819259547) (lf 12819259547)) (node (lf 14967062686) (lf 8191102041038283653128) (lf 14967062686) (lf 14967062686)) (node (lf 3309873) (lf 6494001601647080685604) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 1116978477548339228) (lf 10805829787) (lf 10805829787)) (node (lf 5704818693) (lf 134702523547656) (lf 5704818693) (lf 5704818693)) (node (lf 9076870068535266164902) (lf 5682272791614206427148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 118758664962090) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 118759605272624) (lf 155653)) (node (lf 12819095707) (lf 1035913683047727132) (lf 12819095707) (lf 12819095707)) (node (lf 14295834821) (lf 134704671031304) (lf 14295834821) (lf 14295834821)) (node (lf 7047274537) (lf 7231817308207136849932) (lf 7047274537) (lf 7047274537))) (node (node (lf 13490069641) (lf 85765396856843) (lf 122060286967888) (lf 13490069641)) (node (lf 1035923583015338118) (lf 109956934729768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713357) (lf 134701180911652) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 8560081965106489327636) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 109960223064116) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 109955995058228) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 5903624711100845686792) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301))) (node (node (lf 14564139169) (lf 981901273039798283) (lf 14564139169) (lf 14564139169)) (node (lf 104466222497946) (lf 900825484362317888) (lf 104466222497946) (lf 104466222497946)) (node (lf 6376005665) (lf 8191120055436793167880) (lf 6376005665) (lf 6376005665)) (node (lf 3473717) (lf 828755800930730020) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3309935) (lf 1044939579503476798) (lf 1204359)) (node (lf 12953329821) (lf 8486457122796149047324) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173379) (lf 1103503963892465676) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076604459) (lf 8191120057635816423436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 1116978477548142603) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940888539839889416) (lf 1117012562409111592) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6375989319) (lf 134701583564842) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 8191246162823429537812) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 136347495333895) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 981894675969933364) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 7231799291609604079624) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 8191246166121964421146) (lf 3227927) (lf 3227927))) (node (node (lf 10537361555) (lf 136347495612427) (lf 10537361555) (lf 10537361555)) (node (lf 11732417495893667069982) (lf 9150566950839874437184) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442787) (lf 855758701360300040) (lf 15772442787) (lf 15772442787)) (node (lf 3506497) (lf 882795692287361060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 127555697705040) (lf 2483134469)) (node (lf 12013854883) (lf 900814488306286632) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 134702523662358) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960551) (lf 828747003763834900) (lf 7449960551) (lf 7449960551))) (node (node (lf 385031) (lf 5771689991) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 94563771793452) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 134704671473726) (lf 5704933443) (lf 5704933443)) (node (lf 25502253148) (lf 720658409120333846) (lf 25502253148) (lf 25502253148))) (node (node (lf 117108525670547) (lf 128649974431751) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1053968763756265524) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 6125039683181291503624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211553) (lf 8191102054232423186464) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 85765396955164) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171361) (lf 981901273039814740) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616103) (lf 8191264170624869285896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260747) (lf 909828290939273254) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 3539327) (lf 972886384317087812) (lf 73735)) (node (lf 94569074278532) (lf 105557411676200) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296258696) (lf 1103472079396962336) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1900720) (lf 7305649324896429572116) (lf 1900720) (lf 1900720))) (node (node (lf 1433759) (lf 900814488306286603) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 134705745428584) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 101165136740374) (lf 3260675) (lf 3260675))) (node (node (lf 10805764245) (lf 1116998268757737483) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578646) (lf 116554004594742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778331) (lf 738665111048454152) (lf 778331) (lf 778331)) (node (lf 3260715) (lf 7305793446681575456800) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150621008329054142554) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 118758396526630) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 972885283463266352) (lf 286731)) (node (lf 14966841503) (lf 7822284264148849655836) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1103464381473275916) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 8191048000041778364428) (lf 8121032745) (lf 8121032745))) (node (node (lf 221195) (lf 900805696441352220) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 1117002666804314152) (lf 26940786663461) (lf 26940786663461)) (node (lf 13557596300) (lf 1103512761596231716) (lf 13557596300) (lf 13557596300)) (node (lf 2007253) (lf 101165002522644) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 9060401204) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 126450682740788) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672326) (lf 7231790284410349322248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 972878685320429716) (lf 1053958868151468043) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1548461) (lf 9150485886046581620800) (lf 1548461) (lf 1548461)) (node (lf 1585318752055590944) (lf 972874285662470152) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3408183) (lf 792723699739787300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3391859) (lf 999906881764573252) (lf 1335435)) (node (lf 1335331) (lf 1035913683047989276) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 1103472078591655956) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355938164705535279146) (lf 1044936278015803404) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11611021453) (lf 9060122664) (lf 11611021453) (lf 11611021453)) (node (lf 58826892337187) (lf 94561624293420) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972619) (lf 134701986218032) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 118757188567060) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161240211) (lf 105562176487478) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 116554004594740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765570287955625000986) (lf 972859992011096072) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 828752502127362080) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 1117012563415990362) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 954873077937373256) (lf 1581121) (lf 1581121)) (node (lf 7315726405) (lf 7305793433487435923464) (lf 7315726405) (lf 7315726405)) (node (lf 3195205) (lf 8191246171619522560036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 1044957171689521246) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1035922479140667432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147973) (lf 134704671146006) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503516619794991923246) (lf 6051252713483388846100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 126453166161960) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1116987273641377836) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 1103509465208782916) (lf 5839151123) (lf 5839151123)) (node (lf 16376365244) (lf 828752501456273430) (lf 16376365244) (lf 16376365244))) (node (node (lf 954848892909928580) (lf 136348770959414) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691405331) (lf 954868679756480566) (lf 3691405331) (lf 3691405331)) (node (lf 6241869853) (lf 7010483398720960593928) (lf 6241869853) (lf 6241869853)) (node (lf 3162407) (lf 828759099197227040) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186381) (lf 954848888546983964) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305052832) (lf 8486484175180238897236) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214782563847118798918) (lf 1071931485487497224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211601) (lf 1044936279760633894) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 9060139019) (lf 118760409792580) (lf 1122439)) (node (lf 30239321546787) (lf 119852807667752) (lf 30239321546787) (lf 30239321546787)) (node (lf 12175328513094792527882) (lf 1103490771094913056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 6494001592850987663380) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1035922481355735084) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 8634031084182186917932) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544200348022960848916) (lf 5534653800828964536328) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3449251) (lf 8191210135125922136086) (lf 3449251) (lf 3449251))) (node (node (lf 12416458903) (lf 109960223178824) (lf 12416458903) (lf 12416458903)) (node (lf 16644571321) (lf 1117009263874179126) (lf 16644571321) (lf 16644571321)) (node (lf 778319) (lf 6494001586253917896712) (lf 778319) (lf 778319)) (node (lf 3391789) (lf 891800692518862880) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 864776894657495068) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1103463281693196296) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 8560289140584953397286) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3211625) (lf 909823887121399856) (lf 548899)) (node (lf 4362346527) (lf 9150449837458353291292) (lf 4362346527) (lf 4362346527)) (node (lf 56630151028807) (lf 1103473177566429196) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016103) (lf 720652911562194956) (lf 16712016103) (lf 16712016103))) (node (node (lf 1269899) (lf 85767678558219) (lf 1269899) (lf 1269899)) (node (lf 57727649128487) (lf 1053958868151468072) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1103490771497566246) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 855765298430066708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 119852807651339) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 954868679756480564) (lf 12819243183) (lf 12819243183)) (node (lf 136903762026697) (lf 8191020976244990836744) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1117009265149542484) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 8634031095177303195712) (lf 12684992669) (lf 12684992669)) (node (lf 843875) (lf 891813890416492552) (lf 843875) (lf 843875)) (node (lf 3244351) (lf 882806693040783396) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3539315) (lf 118760544862278) (lf 1597603)) (node (lf 3422871587) (lf 8634058096983858167836) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 1103486372243030036) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139946) (lf 8191246158425383026700) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11611119757) (lf 9328574504) (lf 11611119757) (lf 11611119757)) (node (lf 11745468587) (lf 94563771777068) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 134703329247300) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456441) (lf 999917874464931860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801122323) (lf 116557292929078) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 1117009263874179124) (lf 11879702701) (lf 11879702701)) (node (lf 122610379350171) (lf 828747002958528520) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293467) (lf 738678305187987488) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 1053968763756265483) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 981894675970048072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603340847951921220) (lf 8191237149027105013768) (lf 1603340847951921220) (lf 1603340847951921220)) (node (lf 3260743) (lf 828755801064947750) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 972885284402790462) (lf 13221568645)) (node (lf 29140078370853) (lf 105557411659816) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 1103473178505953306) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 7231844334202947633172) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786292772) (lf 8486367059599694495788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 1103509465343000646) (lf 14295916739) (lf 14295916739)) (node (lf 210014640521278) (lf 828753600967917590) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47832447049751) (lf 105558888153095) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347856916) (lf 1053947873035026486) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853205) (lf 720650712538939400) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 855785095008075808) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 1053928081825529884) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 9150621005030519259220) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 8560289124092278980616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 882796791798988838) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 128651921014795) (lf 1044953873959944260) (lf 1122313)) (node (lf 56628540153895) (lf 900825483422728232) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698537163) (lf 1103473179177041956) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 972868788909555732) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123788) (lf 1053936877918928940) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117112149942421) (lf 6272523563778688778248) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761))) (node (node (lf 14564139159) (lf 981894675969933323) (lf 14564139159) (lf 14564139159)) (node (lf 12685041819) (lf 136347495612470) (lf 12685041819) (lf 12685041819)) (node (lf 6376054863) (lf 7453232278088559411208) (lf 6376054863) (lf 6376054863)) (node (lf 3178801) (lf 118757993873440) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 981870486713958428) (lf 4228112407) (lf 4228112407)) (node (lf 4899512387) (lf 1103473177297993736) (lf 4899512387) (lf 4899512387)) (node (lf 9076870068535266394278) (lf 8191020978444014092300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 101166478917674) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 891817192172601406) (lf 1204357)) (node (lf 10625612834976808796176) (lf 8633977032190565351452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 1103489670241091596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 972867688861040652) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 24740957921293) (lf 1035913683047514123) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112224777) (lf 128649974693928) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 1103478677137915946) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 8191237155624174780436) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 126453166161972) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 1053947873035026484) (lf 16040452267) (lf 16040452267)) (node (lf 136354006204616) (lf 6124994647185017716744) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 7305793443383040573466) (lf 3227925) (lf 3227925))) (node (node (lf 10404368998033204142090) (lf 126452897726550) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4362592311) (lf 1053947873035206720) (lf 4362592311) (lf 4362592311)) (node (lf 6913024035) (lf 999900281473581064) (lf 6913024035) (lf 6913024035)) (node (lf 3375425) (lf 999900283352629284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 111063023091786) (lf 1409359877)) (node (lf 11476967587) (lf 9150638988642703196188) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 134704671129620) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 828744804740546580) (lf 893035) (lf 893035))) (node (node (lf 647185) (lf 109960223064104) (lf 647185) (lf 647185)) (node (lf 11745452195) (lf 1116987273641361452) (lf 11745452195) (lf 11745452195)) (node (lf 1513254010252492816) (lf 16443441336) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933496) (lf 693636811356061718) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182836931262867980292) (lf 119852807667723) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 136347495612468) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253867210) (lf 693629114774667272) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 828753601639006240) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875818004) (lf 1117021359509012586) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 8486484168583169130568) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603340847951675428) (lf 972886380290555912) (lf 1603340847951675428) (lf 1603340847951675428)) (node (lf 3457353) (lf 8560081975002093977638) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 118760007139390) (lf 11074183301)) (node (lf 3557072901) (lf 119852807651368) (lf 3557072901) (lf 3557072901)) (node (lf 128107668906121) (lf 1103490770692259866) (lf 128107668906121) (lf 128107668906121)) (node (lf 1949928) (lf 8191075026037589147668) (lf 1949928) (lf 1949928))) (node (node (lf 1695883) (lf 864785695515344940) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 900814489246040108) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 134705073340496) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 792716003158392854) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 1035933474257109003) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 981894675969933366) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 6125057697579801018376) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 999900283084193824) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615939732) (lf 7084324429206577840156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5570617411) (lf 1117012562409111638) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 5903624713299868942348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 972886382303821862) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605864921497911300) (lf 774704900767711239) (lf 999917877820375110) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 1035933474257109032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772377291) (lf 1103486373316771876) (lf 15772377291) (lf 15772377291)) (node (lf 2023651) (lf 8191120062033862934548) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 9060139060) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 7305541231908302716936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 999917874599149590) (lf 3293449) (lf 3293449))) (node (node (lf 14563844233) (lf 1117002667811340360) (lf 14563844233) (lf 14563844233)) (node (lf 12819194011) (lf 1053968763756265526) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 8560036922513145774088) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326257) (lf 828753601907441700) (lf 3326257) (lf 3326257))) (node (node (lf 10805829783) (lf 900805692213346332) (lf 10805829783) (lf 10805829783)) (node (lf 11953868501719538221060) (lf 1103486371437723656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 675616915288408076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 999892582073499690) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 1044936280431722544) (lf 286725)) (node (lf 14966579355) (lf 1053928081825644572) (lf 14966579355) (lf 14966579355)) (node (lf 13490495621) (lf 1103503963624030216) (lf 13490495621) (lf 13490495621)) (node (lf 66527500754985) (lf 7305604284502109274124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900799099506311300) (lf 85770967105564) (lf 127557845188688) (lf 900799099506311300)) (node (lf 126455045701766) (lf 981894675969933352) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832722061) (lf 134704671260708) (lf 14832722061) (lf 14832722061)) (node (lf 1728691) (lf 855785094202769428) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 109955995041803) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 116553870131252) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 6124985639985762959368) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 720660608143589402) (lf 3260685) (lf 3260685))) (node (node (lf 14564139145) (lf 1035944471588290644) (lf 14564139145) (lf 14564139145)) (node (lf 103366039781530) (lf 8043681241621995257920) (lf 103366039781530) (lf 103366039781530)) (node (lf 6241787937) (lf 828759097586614280) (lf 6241787937) (lf 6241787937)) (node (lf 3506485) (lf 7305676355290286866468) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3342703) (lf 891820490707484740) (lf 1335431)) (node (lf 106113677893777) (lf 8634031075386093895708) (lf 106113677893777) (lf 106113677893777)) (node (lf 927851487757353094) (lf 1103509461450686476) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 58830516477995) (lf 828759097855049740) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940485) (lf 1116978478823964700) (lf 9731940485) (lf 9731940485)) (node (lf 10920940892388331913224) (lf 1053968763756265512) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (node (lf 16645021926) (lf 8781541973183208931348) (lf 16645021926) (lf 16645021926))) (node (node (lf 12013723795) (lf 136348502523956) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 1035937872303685684) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 118757591220250) (lf 3277079) (lf 3277079))) (node (node (lf 14698127515) (lf 1035947767908483083) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 8634112159970596012096) (lf 12953575599) (lf 12953575599)) (node (lf 1053968771877191842) (lf 972881982243979272) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3522881) (lf 8191237164420267802660) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 130854232637520) (lf 4630618117)) (node (lf 15235080355) (lf 954857684640038952) (lf 15235080355) (lf 15235080355)) (node (lf 99135754491495030974873608) (lf 1103489670912180246) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449960527) (lf 7010456383720266088468) (lf 7449960527) (lf 7449960527))) (node (node (lf 385055) (lf 9060401192) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 981879282806997036) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 1103490773510832196) (lf 5704933395) (lf 5704933395)) (node (lf 2007261) (lf 972865490508840982) (lf 2007261) (lf 2007261))) (node (node (lf 14295474325) (lf 128649974431755) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 1117019159478976564) (lf 3557187619) (lf 3557187619)) (node (lf 1810525) (lf 6272613635771236352008) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 8560036935707285307424) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682651) (lf 85765531172892) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288670369) (lf 1035944469373567060) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 118756383260680) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293515) (lf 101166210482214) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 85770966892555) (lf 8191246189211708604484) (lf 188423)) (node (lf 11074289796) (lf 109955995058216) (lf 11074289796) (lf 11074289796)) (node (lf 1044953874296242312) (lf 1103475377931894816) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 738671708118220820) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 954857688062918700) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 954857684774584364) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995510293) (lf 134706148081774) (lf 51132995510293) (lf 51132995510293)) (node (lf 3285391) (lf 118759605059606) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 1116998270033264704) (lf 12416376981) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 981901273039798326) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054863) (lf 972867688592605192) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 882793493264105504) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 9150639022727563657306) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 999890383050244134) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 891809488611885104) (lf 548875)) (node (lf 8191210140627843104918) (lf 8043645193033766928412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 1103466580496564236) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047028777) (lf 828750301761896460) (lf 7047028777) (lf 7047028777))) (node (node (lf 352267) (lf 954848888546885639) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 116554004594728) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765605004) (lf 1103475378334548006) (lf 14765605004) (lf 14765605004)) (node (lf 2023543) (lf 999900282278887444) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079361672) (lf 5771788299) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449600047) (lf 128649974431796) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672278) (lf 7305577260705321746440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 7305658335394219212826) (lf 3211535) (lf 3211535))) (node (node (lf 972878684649324680) (lf 1117009263874179079) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548445) (lf 954868679890862144) (lf 1548445) (lf 1548445)) (node (lf 193520355377184) (lf 8560081958509419560968) (lf 193520355377184) (lf 193520355377184)) (node (lf 3424567) (lf 972874287541518372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1044942878038360132) (lf 1597579)) (node (lf 2617548835) (lf 1053928081825906716) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1103473178103300116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355929156955920744490) (lf 972885281047347212) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 95118293049477) (lf 3489988619) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 864785690750517292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 134704671359024) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 999880487445594132) (lf 25233924214) (lf 25233924214))) (node (node (lf 7748434236364146507923) (lf 105557411676171) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 981901273039798324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287955624935450) (lf 8191029983444245594120) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 7010501426313609642016) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 1117012562409111563) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 8486457146985404858440) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315726373) (lf 7453367386077380771848) (lf 7315726373) (lf 7315726373)) (node (lf 3162439) (lf 118758262308900) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 1071984267011932264) (lf 9463472261)) (node (lf 1351717) (lf 1053936877918584872) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1103503964563554326) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943847) (lf 6125039689778361270292) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187979) (lf 128652189450280) (lf 1187979) (lf 1187979)) (node (lf 59926672416805) (lf 7379562415175108132908) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586627) (lf 134703462613062) (lf 6107586627) (lf 6107586627)) (node (lf 7449862207) (lf 7305649325995941199894) (lf 7449862207) (lf 7449862207))) (node (node (lf 1237015) (lf 900825487650652224) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 105558888153142) (lf 1466531) (lf 1466531)) (node (lf 761941) (lf 7231844327605877866504) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 7305703374689027883040) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 85767678656540) (lf 88521223348365) (lf 88521223348365)) (node (lf 869298094524989600) (lf 8634058127770183745620) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 108203214782563847118798886) (lf 999917873659625480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 1071957877524906022) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 105562176487435) (lf 999906875724660804) (lf 1237127)) (node (lf 56627600613411) (lf 126450682740776) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175328519692063694858) (lf 134700912476192) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531274456545656852) (lf 5682227753418909384712) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3514795) (lf 882787995705966614) (lf 3514795) (lf 3514795))) (node (node (lf 14563942551) (lf 109956934729739) (lf 14563942551) (lf 14563942551)) (node (lf 12819341483) (lf 119852807929910) (lf 12819341483) (lf 12819341483)) (node (lf 778271) (lf 828753600028393480) (lf 778271) (lf 778271)) (node (lf 3440941) (lf 972886381901168672) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 900805692213329948) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1103464381204840456) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 8781695105466144456742) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 118759067615280) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 7822320292945868685340) (lf 2214830097) (lf 2214830097)) (node (lf 56630687899719) (lf 1103475376589717516) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257865) (lf 828752500785184780) (lf 15638257865) (lf 15638257865))) (node (node (lf 1400971) (lf 981870486713761799) (lf 1400971) (lf 1400971)) (node (lf 57727112241161) (lf 1117009263874179112) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 134701315129382) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 126450682724359) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 105558888153140) (lf 16040468655) (lf 16040468655)) (node (lf 14564368585) (lf 8559955857719852957704) (lf 14564368585) (lf 14564368585)) (node (lf 3326223) (lf 101165405175834) (lf 3326223) (lf 3326223))) (node (node (lf 50029859676187) (lf 119855827861590) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 9150539929242110165056) (lf 1564735) (lf 1564735)) (node (lf 876643) (lf 909828288926007304) (lf 876643) (lf 876643)) (node (lf 3277119) (lf 891813892295540772) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 999907981276201030) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 9150566931048665137180) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 1103489670777962516) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857655943338) (lf 118756651696140) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 6346382602072256233604) (lf 105557411561483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 981879282806980652) (lf 11611234467) (lf 11611234467)) (node (lf 1071978770998051014) (lf 134703463465030) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775325369) (lf 8560289130689348747284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29139004465157) (lf 116557561364534) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460911) (lf 119852807929908) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066955) (lf 7010456377123196321800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 972867690203217952) (lf 3326235) (lf 3326235))) (node (node (lf 18143888187405) (lf 1053968765970890854) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1035937872303800392) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603340847951921188) (lf 8560172030501967134728) (lf 1603340847951921188) (lf 1603340847951921188)) (node (lf 3293511) (lf 828759099599880230) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 891817185193279550) (lf 10000375941)) (node (lf 3020234789) (lf 109955995041832) (lf 3020234789) (lf 3020234789)) (node (lf 128107668906181) (lf 1103478676064174106) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 7305631310497920057364) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695889) (lf 94567060111404) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786292748) (lf 8633941012189639344172) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 134703731048522) (lf 14295916691) (lf 14295916691)) (node (lf 210014103650366) (lf 747680006884605974) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10256632915856606773254) (lf 105562176667712) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1116998268757737526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810651) (lf 972865489569316872) (lf 1810651) (lf 1810651)) (node (lf 3326247) (lf 891813892027105312) (lf 3326247) (lf 3326247))) (node (node (lf 121506572181645) (lf 1116978477548240924) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570601027) (lf 9150639019429028773972) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643239) (lf 8781650052977196253192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 972885282792177702) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40134925950981) (lf 136348502523915) (lf 8781650085962545086532) (lf 40134925950981)) (node (lf 30239724199971) (lf 954868679756480552) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772278987) (lf 1103475378200330276) (lf 15772278987) (lf 15772278987)) (node (lf 2007267) (lf 8191102047635353419796) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 1053936880133685292) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 1116987273641639980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237829) (lf 828739306377019400) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 8560181045397803286550) (lf 3211529) (lf 3211529))) (node (node (lf 12416458901) (lf 1035937874518523976) (lf 12416458901) (lf 12416458901)) (node (lf 12684976283) (lf 1035947767908483126) (lf 12684976283) (lf 12684976283)) (node (lf 14967062734) (lf 747672310303211528) (lf 14967062734) (lf 14967062734)) (node (lf 3211569) (lf 999887084515360800) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1035913683047710748) (lf 6375596055) (lf 6375596055)) (node (lf 5704818755) (lf 1103475376321282056) (lf 5704818755) (lf 5704818755)) (node (lf 8781695141208057757862) (lf 8559955859918876213260) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 1044936280029069354) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 104465953325118) (lf 1335429)) (node (lf 10805829789) (lf 9150485866255372320796) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 1103490769752735756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 828753600296828940) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 1053928083772227612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 136347495612456) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 134702523826218) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7453376399873705295892) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 128649974415367) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1116998268757737524) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 6272568599774962565128) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 882790194729222170) (lf 3277077) (lf 3277077))) (node (node (lf 10404368998033136959498) (lf 126450683002891) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362592303) (lf 1116998268757917760) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 1044936277747367944) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 1044936279626416164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 1044946176573243466) (lf 2483101701)) (node (lf 12013838499) (lf 94561490010152) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 1103503964429336596) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 7305586274501646270484) (lf 7315742765) (lf 7315742765))) (node (node (lf 253963) (lf 109955994943499) (lf 253963) (lf 253963)) (node (lf 15772016811) (lf 864785690750533676) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 134705074077790) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 8191048005539336503318) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981046450943836164) (lf 126452897726518) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460881) (lf 1035947767908483124) (lf 12953460881) (lf 12953460881)) (node (lf 999920078253867162) (lf 972862191034384392) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 7305658338692754096160) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875817996) (lf 1117021358502264843) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389089) (lf 8634058121173113978952) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 8191246156226359771144) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 855785095410728998) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 1044939574134571070) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 126450682724392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874296258756) (lf 134700509823002) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15973810352) (lf 8560009907512451268628) (lf 15973810352) (lf 15973810352))) (node (node (lf 1302663) (lf 864785690750451723) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 8043681230626878980140) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 134705744511056) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 972874286601994262) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 1035933476740448320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1035937872303685686) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810589) (lf 6493992579054663139336) (lf 1810589) (lf 1810589)) (node (lf 3162411) (lf 1044936279357980704) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939724) (lf 7379472334386467536924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6644359235) (lf 1053968763756265558) (lf 6644359235) (lf 6644359235)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152082650513412) (lf 774704906874748956) (lf 1044953874094161990) (lf 9740205152082650513412)) (node (lf 88859811084653856798556166) (lf 1053947873035026472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 1103489671851704356) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 7305703368091958116372) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 105562176487476) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 9150620983040286703660) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 630578719991365640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 1044953870872936470) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 116557292945492) (lf 14564139157) (lf 14564139157)) (node (lf 12013887643) (lf 1117019159478976566) (lf 12013887643) (lf 12013887643)) (node (lf 14966964382) (lf 8781397851398063046664) (lf 14966964382) (lf 14966964382)) (node (lf 3375413) (lf 747687703466000420) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 954848888547098652) (lf 12819112095) (lf 12819112095)) (node (lf 13490495683) (lf 1103489669972656136) (lf 13490495683) (lf 13490495683)) (node (lf 1908841) (lf 972859992279531532) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 882806693846089776) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 7305766433879904206896) (lf 548869)) (node (lf 12819095703) (lf 1116978477548355612) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 1103509461182251016) (lf 14295801989) (lf 14295801989)) (node (lf 57731273269289) (lf 693631313797922828) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1138699) (lf 85765531074571) (lf 130856380121168) (lf 1138699)) (node (lf 126455515504774) (lf 1035937872303685672) (lf 126455515504774) (lf 126455515504774)) (node (lf 14832672909) (lf 1103503965503078436) (lf 14832672909) (lf 14832672909)) (node (lf 1108019663920054450) (lf 882806691967041556) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805715081) (lf 116557292929076) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 5771804724) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 6493920521460625080328) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 828752501724708890) (lf 3293453) (lf 3293453))) (node (node (lf 828750302433935496) (lf 1035944469373550603) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104465551409306) (lf 8486403099391829803072) (lf 104465551409306) (lf 104465551409306)) (node (lf 193520355475536) (lf 7231916385199915925512) (lf 193520355475536) (lf 193520355475536)) (node (lf 3522869) (lf 828759099465662500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3482023) (lf 107764488208452) (lf 1597575)) (node (lf 12953329809) (lf 9150539909450900865052) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 1103512759985618956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164705535475786) (lf 891813890684928012) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95118293082253) (lf 94560953106443) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103490772168654896) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 909808493958610964) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 136347495333899) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 1053952271081603124) (lf 35737416605713) (lf 35737416605713)) (node (lf 50033349713947) (lf 7453160220494521352200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 999883785980477466) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 1035947770391609434) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 9150620994035402981440) (lf 12953575583) (lf 12953575583)) (node (lf 7047241797) (lf 8191210127429340741640) (lf 7047241797) (lf 7047241797)) (node (lf 3547567) (lf 891802891542118436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 122060287705182) (lf 2483200005)) (node (lf 12013887651) (lf 94563771711528) (lf 12013887651) (lf 12013887651)) (node (lf 12101532526851584983048) (lf 1103490770423824406) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927759) (lf 7305604288900155785236) (lf 7449927759) (lf 7449927759))) (node (node (lf 647199) (lf 119856096297000) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1035922479140749356) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 134703328395332) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 8191075027137100775446) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 136348502523958) (lf 14295408773) (lf 14295408773)) (node (lf 3557187603) (lf 1117021358502264884) (lf 3557187603) (lf 3557187603)) (node (lf 761947) (lf 6493974564656153624584) (lf 761947) (lf 761947)) (node (lf 3277089) (lf 828755800662294560) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 864776894657396764) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 1053958868151484500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365639) (lf 999873890375827464) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342667) (lf 118759605190694) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 9060024331) (lf 8560181070686570725444) (lf 319495)) (node (lf 94569074278532) (lf 116553870131240) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 134702523744288) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 972867689397911572) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 954857684640038923) (lf 1695919) (lf 1695919)) (node (lf 103915728511141) (lf 8043735273822407524396) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531274456545771588) (lf 1103509466953613406) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 14563860629) (lf 954873081225707592) (lf 14563860629) (lf 14563860629)) (node (lf 11437512784544503480342) (lf 1035944469373550646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778327) (lf 8560027915313891016712) (lf 778327) (lf 778327)) (node (lf 3326251) (lf 972885282389524512) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 9150639029324633423974) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 1044926379995037734) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 972886382974910512) (lf 286739)) (node (lf 1318945) (lf 8486367050803601473564) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 1103469879031496716) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500509225) (lf 7010483400919983849484) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 614411) (lf 954848891969896476) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 981901273039798312) (lf 57727112241189) (lf 57727112241189)) (node (lf 120959836651660) (lf 1103478676869480486) (lf 120959836651660) (lf 120959836651660)) (node (lf 991351) (lf 1044936278552674324) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 9328836660) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 136347495350324) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248573974) (lf 666607517010395144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 8191120065332397817882) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320429704) (lf 1117009264881107028) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559213) (lf 8043735284817523802176) (lf 12953559213) (lf 12953559213)) (node (lf 193520221159456) (lf 855785093397463048) (lf 193520221159456) (lf 193520221159456)) (node (lf 3473719) (lf 8560081973902582349860) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3473779) (lf 909835988728627270) (lf 1335443)) (node (lf 2885984291) (lf 1116978477548617756) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1103478675661520916) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 891789697402585100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10537246853) (lf 9328558120) (lf 10537246853) (lf 10537246853)) (node (lf 90068884478223274941366282) (lf 900814488306352172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1103503966308384816) (lf 14966972615) (lf 14966972615)) (node (lf 25233924200) (lf 1044916484390387732) (lf 25233924200) (lf 25233924200))) (node (node (lf 1220629) (lf 109955995058183) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681310224) (lf 1035944469373550644) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12765561280206010400794) (lf 5903651732698609958920) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 7231862355198526914592) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 1117012563684425818) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 8634031099575349706824) (lf 175926223028272) (lf 175926223028272)) (node (lf 7046996005) (lf 882780299124572168) (lf 7046996005) (lf 7046996005)) (node (lf 3211591) (lf 1044925280483409956) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 7305793463174249873470) (lf 10000343173)) (node (lf 2751766563) (lf 1116987273641295912) (lf 2751766563) (lf 2751766563)) (node (lf 128107668906183) (lf 1103509462121775126) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943823) (lf 828750302298767380) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 59926672416781) (lf 7822284272944942678060) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586579) (lf 134704671539270) (lf 6107586579) (lf 6107586579)) (node (lf 210014640652382) (lf 738672807629848598) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 47830836371475) (lf 954868683179196480) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466515) (lf 981890277923356726) (lf 1466515) (lf 1466515)) (node (lf 761885) (lf 7305631303900850290696) (lf 761885) (lf 761885)) (node (lf 3227943) (lf 792721500716531744) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638229) (lf 981870486713860124) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 1044953869933412360) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342673) (lf 972881984257245222) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 109960223064075) (lf 1044942872669454404) (lf 1368199)) (node (lf 30239724216359) (lf 128649974431784) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 134704671227936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 7305658332095684329492) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1035922481624170540) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123812) (lf 981879282807259180) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311307530437) (lf 5903588682303826657288) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 891795194960723990) (lf 3547567) (lf 3547567))) (node (node (lf 12416376969) (lf 109960491614280) (lf 12416376969) (lf 12416376969)) (node (lf 12819341467) (lf 126450683002934) (lf 12819341467) (lf 12819341467)) (node (lf 6376087639) (lf 7231871349203642138632) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 8191246169420499304480) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 954848888547082268) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1103469878763061256) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 666609716033650700) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 7305703380186586021930) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 999895880608383024) (lf 1106053)) (node (lf 4362346525) (lf 900805693153017884) (lf 4362346525) (lf 4362346525)) (node (lf 56630687883331) (lf 134702523580428) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835915977) (lf 7305649320498383061004) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 981870486713761803) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 119852807929896) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 134704671277094) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 882786896194338836) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 126452897726516) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 981890277923356724) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 5682272789415183171592) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1044936278955327514) (lf 3178773) (lf 3178773))) (node (node (lf 10404098780955983101962) (lf 119852807929867) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356211759) (lf 981890277923536960) (lf 35738356211759) (lf 35738356211759)) (node (lf 811043) (lf 101164197216264) (lf 811043) (lf 811043)) (node (lf 3309887) (lf 101166076264484) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1044943977549987910) (lf 1089541)) (node (lf 3422904355) (lf 8634112140179386712092) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874311) (lf 1103492969312894996) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207784521898) (lf 999876089399083020) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139275) (lf 105562444922920) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 1035922479140732972) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465225) (lf 134703731900490) (lf 5436465225) (lf 5436465225)) (node (lf 136904835801273) (lf 7010456384819777716246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46732801187861) (lf 9060401206) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 126450683002932) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 7231817306008113594376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 8191093047033168429088) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521685) (lf 1117019159478976523) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421881) (lf 1053952271081717832) (lf 106115691421881) (lf 106115691421881)) (node (lf 1603338648525766692) (lf 8781532959386884407304) (lf 1603338648525766692) (lf 1603338648525766692)) (node (lf 3342663) (lf 792724799251415078) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 972886383914434622) (lf 11074117765)) (node (lf 3557105701) (lf 116553870114856) (lf 3557105701) (lf 3557105701)) (node (lf 119310502109321) (lf 134702523695130) (lf 119310502109321) (lf 119310502109321)) (node (lf 1076488969238724782) (lf 720657309608706068) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302667) (lf 94561490010123) (lf 1302667) (lf 1302667)) (node (lf 11068532857727317475340) (lf 9150449846254446313516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 134704671572042) (lf 14698569923) (lf 14698569923)) (node (lf 1720439936224313406) (lf 8191102048734865047574) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10256777031044682629126) (lf 981890277923356683) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 954873077803057206) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853149) (lf 8191075019440519381000) (lf 14832853149) (lf 14832853149)) (node (lf 3408169) (lf 101165807829024) (lf 3408169) (lf 3408169))) (node (node (lf 6936696433977169445004) (lf 774704901304713244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6644342851) (lf 1035947767908483158) (lf 6644342851) (lf 6644342851)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473749) (lf 8191237165519779430438) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740061023700435124228) (lf 85770966990876) (lf 118760544010310) (lf 9740061023700435124228)) (node (lf 56628540137507) (lf 105558888153128) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698504387) (lf 1103478676735262756) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 8560036929110215540756) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 8486484153190006341676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307415701) (lf 7010393326728413020168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 118757322784790) (lf 3227913) (lf 3227913))) (node (node (lf 14563942549) (lf 1035937872303685643) (lf 14563942549) (lf 14563942549)) (node (lf 12819259563) (lf 1053962166686400566) (lf 12819259563) (lf 12819259563)) (node (lf 122610177917086) (lf 972868788104249352) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 999917875270238240) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 1053928081825628188) (lf 6375858207) (lf 6375858207)) (node (lf 5704851525) (lf 1103478674856214536) (lf 5704851525) (lf 5704851525)) (node (lf 9076843046387410583718) (lf 8781316788803793485836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440993) (lf 891806190077001770) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 118760007991358) (lf 1597573)) (node (lf 12953329823) (lf 954848888681562140) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 1103492968776024076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930564976683) (lf 747674509326467084) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 9887580933094851559428) (lf 1053928081825431563) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10920688686960707141640) (lf 1035947767908483112) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6375989323) (lf 1103490771766001706) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 891794095449096212) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 128651921014836) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 954873077803057204) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189267) (lf 828744803935240200) (lf 52233044189267) (lf 52233044189267)) (node (lf 3162391) (lf 7453376403172240179226) (lf 3162391) (lf 3162391))) (node (node (lf 10671595675) (lf 128651921014870) (lf 10671595675) (lf 10671595675)) (node (lf 4362592287) (lf 8486484164185122619456) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 7305766411889671651336) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7305766427282834440228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 14497022032) (lf 4630585349)) (node (lf 15235063971) (lf 94561624227880) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1103509461987557396) (lf 44535120437257) (lf 44535120437257)) (node (lf 892973) (lf 675621313334919188) (lf 892973) (lf 892973))) (node (node (lf 385035) (lf 109960491499560) (lf 385035) (lf 385035)) (node (lf 15771984035) (lf 900814488306368556) (lf 15771984035) (lf 15771984035)) (node (lf 5839167571) (lf 134705745166440) (lf 5839167571) (lf 5839167571)) (node (lf 1121530463204868280) (lf 828750302432985110) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10537312403) (lf 126450682740747) (lf 10537312403) (lf 10537312403)) (node (lf 864788446912544912) (lf 1053962166686400564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 8191047997842755108872) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 747685504442744864) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 1117021359777448042) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 9150566955237920948296) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273482311) (lf 8560181037701221892104) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 1044953873557291070) (lf 13221798021)) (node (lf 94569074278532) (lf 128649974415400) (lf 94569074278532) (lf 94569074278532)) (node (lf 972888033719779464) (lf 134704671178778) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 8781370836397368541204) (lf 1949872) (lf 1949872))) (node (node (lf 1433735) (lf 900814488306286599) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8486403088396713525292) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995625029) (lf 134706147213392) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227907) (lf 882806692101259286) (lf 3227907) (lf 3227907))) (node (node (lf 10671546515) (lf 1053947874981527616) (lf 10671546515) (lf 10671546515)) (node (lf 11437260579116744491030) (lf 1053952271081603126) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7305766425083811184672) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 7822194192156302082076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1117019159478976598) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408215) (lf 8560181054193896308774) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152083120300038) (lf 774704900767711243) (lf 8560289158177139441734) (lf 9740205152083120300038)) (node (lf 88859811120685952352403462) (lf 1116998268757737512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 1103490771363348516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 792714903646765076) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 105557411659787) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 9150638997438796218412) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 972854494452875272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 828750302701420570) (lf 3178765) (lf 3178765))) (node (node (lf 12416458889) (lf 116554004594699) (lf 12416458889) (lf 12416458889)) (node (lf 104466222563498) (lf 1117021358502264886) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610177917086) (lf 7305676339897124077576) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391797) (lf 972868789983297572) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 85767678771228) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 1103490769484300296) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032807) (lf 828747003226963980) (lf 8121032807) (lf 8121032807)) (node (lf 3375461) (lf 891813893100847152) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fe04b847ea43b0264246521b80de0c44074521783de022c90b520980c6482290cc35d0ea5485e08b835d2351485601c80a0a4270c4432f52118dee1d82906c49500c60f64906520f80c6483621c841aa26b032c89a870aa417032c38786f700f5482600380788e2b1c54065520780c6055a902c62308dd1eb689a87aca4071bdc3e646e180c61b82900c70b019509a6134827c905721344158670a3ff018c146803d00ed47f619c83caa3f71bdc3bb51f9a30201fa8fbc0f505220bf43a9519180c600fc2208078a2db0eb4197475380c646443f8875304f6003c002916ca323018c37d872723211e564108794a3eb0b0c19f51f38e461cba8b9c015019645cc36e47658fe21d928f8c3150cad47be130826523db08ec17947b78f321eda3a5c74b019547ae02b82e323d308ec12f470d8e1a032a8f3c3150cb547968e383b4a3c7041419f51e1a356086a8efc33905e5477603180ed013a01e48edc6f70e05476608b8154a3af151c26385610a55455e0379156a3ab02cc17a42ad811a0ab28e9c3250769474603180f503ce086c0aa87230e89473e4108762a39b1f3c3cc8708a3971d943f88706a3930414174833ea343024408282e92341471e41d879e85030c4414046ab8d5647163618839109a212a3acc8270eb14576065915d00f1058e0b281630791455e1889156a38743ac2c451c18d1e1aaa8dfc3210cbd46f642d87e7909a1f9a8ddc56f167146e65f2856f17c146de2fe91b58c82197241dc83d10751c4e38980caa3671f8c3fd88608fa721343e951b18d32159c369485790b2215c89d51af896615ea374c1010dd146b6191865e8ebf032c8b9875e8ebb21143ae474f906a1d3a8d5c7450def20d437b51a580ce0a448d251a980ca032c8c6815ca34f44e435547758ebe1dd419551a5807601da380c8470e01457e8af832aa14319c436190a110511bc637886d2a3471bc489d51678ce2459c3ff51a180ae02d28cbc08d00ce08c48cb82af233f1d348cec8470ebd462603391968e971c2c42286fe8dd3024402680b48dcf1edc06586e90e291b6e3a587530db61b9c37987b52311466e38780ca8dc3032c385870f0db61b8437987b12313462403d5199906a1ec28cbc23104f946561ec8507083d464e08b86e4a32301dc00181548eeb211c3ba518fa31a032a372c6e501951c8e41a8722a31b1c8c41a870e8dcb1b94388518b81961c4c19687798dce1de28c4c0070835461e3218ab68e3f211438f518580ca00f407a918380ee4606065915da2ba1bca8bfc31d22fb01bc140517b90421cc2392d1750e811b96372872502a945a68b4874aa2f307b40aa5177908a1d2a396c8470e5945d642287aca2e7211c386517181a20cfa8b7c72510421d428b6c15500ee45ae38f9169908a1bca38cc8470e31459e42c8828a18b025c86251658dce1d4a8b1c85b102f213440b42698ea6032c373871284c3098400e8268a2c308c413d515f81961dcc8aec8450e15456e2fe865ca2b301bc18e915784720a028aac06f063a08e41415153a12a1aa28a8c07107be10a28a7c01f0066097a8a6c3950da1452e36886f190ae1bc4424c8490d8545262fe865a8f231a2c201855909f51bbe3778790a28f090c1228686a1e70e442ae90f2a28b1a241b486bca2871a2c36551418152124289fc3f1092144f60978188a2771a3c369513990721dfe426877e8dd720ec375879f075d44de19183aea26b1b6c899c7c9097544c634e84150a154456361858b222a212a376c7f90dda1e8c1d851018d124402897d0c9006944b62c484bf0fee44ae3ea84e8a2531a6c36951278f361e2642c8788a24b039c2be5123871a429a890c51921fd447e1c6911d8d12429a88dc6190cb544662ab86caa22f161c3e99115909a1fd2889c21707611e063c083b10dd61e7a888c85710b21df2887c35321971b0c8658780a21b1554365510b868609cc1b0482d905a19c2884c73b0fab20f43ea47e58fca216439b51078fa2441642c87e4a2071f9442c8836a203184c35c50ff8d12186435c50fd8dd61e341b150fb8a161f443eec8590fb943e61c08383069a0b0287bc83d0f0143d619e833501d1169601780310b4943ce11280a903b943c633a90a88f530c5c16044cf8982133c1fd80150f52211436c50ef8aaa11ec24450ed8b0e43ae41d883d0fed43a634d839b06c1439e25f84e6a1cb08f411d8384a1c70e041c2809504760c6416050e1812e12a41f3847ea1bf371421b8dbaa1bb0e2c1c250db81a203542bb50d9895e08242bb50d7871e1b2a212c071084943564108724a1a7109c868c5d30bba1a1a867c0db01c200d2866c6c31006432e41e884ea19308f411f8686a18f01c42548424a18b12ac23f50c380e21ae4351842ca183196c3318315217f12cc07444db8242136a85ec1ff0aed42ee2b1858aa173033c06e82288d7f1a2435f50b781c608a285ac06b021202122bcc06b08b202122bac57901ca15d2859c6c3075e212c426879ca16319dc857c55d215b0e4c36550ab8cee42a61c890a78aba1b2a852c52921471b0c3f290a190b2212284fc6ab0b6a427641c8801909a200284dc5ed051142662a3852aa12f1b4484ac8372127216442b46af825606aa307c60f0d5d424634a86ac89ab134c26a80348513090418b8288a11f151c2b0908d898e14a2845c2730541) (ReplayFast.packedGroup 6 0x4c0e04580892603085c0de52ffa3ae4bf697b87e8a5f704dc48c52f9841e0f2297bc83b0d594bd62ca862ca5e7130429752f180ce1ed48cc916525df466c005827ca5db023c25087faa5d7024408180e8a5d3006c12f52e78aaa1502972c3df08921092971c5cd10532044414474384361d0c04e4f1980b6099275bceb71d7b07b49714eb79d7a3adc0fa8f189d7b07cc0f781f71d794b8e0f881ef1dd54b861ec843b25bf106c96ed22700f54b6e38f86fea5b306d404e52d785fe0eb41d152d58b3a18c2969c03f086a106c357d22700f114de29b86aea5a3170432552cf821215e60298578a59b07cc1ae8154a59703cc02280a0a5931bcc03d524d8b4649322f4c51d0aed178e018811f024210b42f185e90d0d0fae1f583e90d0d4b1e8b4827ca58b0d748ec916f04f54b0e1df8228a583439413252bf845a47fc8b4827aa57b112c21352bb89321fea95cd0cb06a94ade036820701d14ad61e086caa55f00e421f92aea56700e40d8809ea563151c418523b80da48ea957d19500f14ab62c985b8a5571d943838824a553045c0cb52a783de065a952c2eb0d954a8e1d380e8a17f082c85f52a187a2106294fc64f01d11d0e3808742a53b0f94204529b895e10b285fc321217d4a66257842aa52f1c6c38152958e3204f2949c4af08494a46381809ea51f00e403b528da32a01da945c55909f94a260198264a50f1c5c3a0813b04364a161a8877f0f3a0eba941c44b08494a062ec842ca4ff45bc13f527d82ae49ee86a801485db0bb4365527987be109293bc7fb0e2a1bcc3db807b000e106293ac6890d9549ce1058576a4e31c7400a526f87be10b2936c02504bd49ae2de842ca4d3156436552678dee01ea932c6e30ef946168c28760a4c70f4420d52618f4a1b0a92fc4b101d1497612f823f0c6d496e1ef844b081107460e880b4a4b30c841d45257a19a16e291fc50b246b1f8c4175233827a137428d5215a42a1bfa90bc3df081148563958196a41f1c0405052078d861e941d843e587ca0f8c343520583e21fea900c1fd045147de24d84baa3bb1e243be477585f60b141178775055d465e42787f90b0d465637a8701013d46163a79160a2db467415847638ec61e541d1457183ee15c2869c089246509a60338268899f133426750c380e2434a373c49d0dcd1b6e03486da90b3079c8c2485585fe45b2429c08f240921461849216909b127c8ca484b81124772423c689218521160f3923e8e2301ac388483d80e248d241ac1e7240d20b60f391f6904f125c907482581124852411c303232d01ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e832f022c0cb427b80ce09ea050c08901410abe04682ae8333022c0cc419d8116067220dc06908350276044809c88d7023c235441980d2106220fc069083d1076034841c8337022c0cd427f80ce09fa13ec06704f90576032815c82af01940ab415980ca05620adc06502b50556032815488d3023c234446d811e11b204fc089013d0ac604682b088df023c2374821907a20b2407c83d101d1f8641e87e08f7320f43dc478d907a1e32401c83d1005207e426884a8ed721343b54739909a1ce236fc8350dbd1c6e41a871a8ff7211490046d9908a1b623dec845103d1e9e42287bc8f4b1e9c3d247878f4e1e1a3b8c7a70ee11d6e3d3875a8e7f1e9c39f47f98ff61fe23f6c7fb0fd91f8e3fd87e28fb31fec3ec473d8ff61cf240dc8271035204641388108f77209c3dd4805904e2012371c8590dc5205642c88149017216440547998f3220923e7c7990f9d1fc63f888228e931fc43a4474790421d1a36ec8470db91eae42387aa8d872154361484f90a61b0a425c84b0d8520ce42886c29063213c3614671906619c2417c8310ce120a641786708dc720a433840158dc6005236fc6df00291b7636e80148db31b6400a525381ea018c929525583de0c141d1516180ce45828bcc11700ca45e2927c1e5249d0a0603782808f5302543d4509b80de426a142c06f05090a0e0378282850f01bc14342c1812a0b0235cc6890d7113f634584fc884f01c4213416180da058205ac09101691406345850089f71a2c27d44ff8d1613fa042c06b01091aee34486ba8d7b1a2435e46af81261aba0d5c093035510a60388428885701c421551018d464402863c3e7218d42d602890b4851301bc1445253a3c201da928c2c304bd493e0458113035e065a926c5a100691dbe413876ea34b03dc8d241d9871e0bba0ebc1d90d92075a925c2ff01f60eb4194524985160caa8ecc1ef00ce0d748ec45718ade15c48d4442d80e210b2923c7230f2549160ff857ca39f0e2c1c14731a39e1cc23cbc7f10f2d490e2b38aee8f8f1e643e352418dfe1cae422872aa47f04440aa523d84ae427a91dc1fb01d148e611c8262a46f0c6c32b452780d6014404245218a4e148485047118c2a0212065c711019548d62298084a4671d2c050471d90421c72918c2c3065548be1d6821aa45b02348d4522b86ba1b92914c56717ad489e8ba86f28dcf018c04786e72419489639687aea40b0f649024bd98ace2f628b0c30322c1488e3d787bf908e1efa910c095061e03a2385c06301961c2c42286f300f60014134521f867603a28c6c063243d1ec6065918d02ad1c3e065870b0e1e211441a86f30f62487e03c80070831)) (q (ReplayFast.packedGroup 6 0xb1c802540d8fba14329fac097012a4fd2a05c097012250262ac848ca80f09542dd54058b2642824ccc5631331500e35186baa8030f648b953ff805645f29fed37f0b114fee41793f98fb2139a9fbc55d09194fd633d8636a7e7190436853f1903e4d329f7c2d110714fb640f883923814fae7278e43036237929f4c3530f0e210c35653e78122006404a802b27894f96305909ea7c7024404a82f2a7c316d49efc8050f05383e1c78e0ea7bb0d0c1a953db8122024c2ad814503bd4f6609781dea7af1fc438953d5a35a0b4a298c5310d854f4e2ca85b4a7a3130427453c9812e024c2a993c8a79f13a49e6c35327971e1c3ed53c989a215029e3c0d7005205822e8c5d10d0d4f1613282f4a78720cc40285b2a783206c31452e1893a4b829d9c2f5263300640158264a3bf4c643144e0f812202548ef41638d92058a700ce0f1c0143f634a93c09c1f4ecc72881b31c1d3c0687e885c9c03380478053c186c61ab43778842a77f158c29553bd807201e48ed8824a777088c1e453b9836a06bc70353b790422172895d12b10614ed69a484e69c8b1b241e64e019c8a06d470053b3835e06c46f353b1a2d605529d7c31127494eb6332866b0a150b463bf881f05a20d5a9d5c24704921a1a9d4d08f0ac21f9c3fa8588a74f023417d8712a74b08e414153a380ce08b436c52bd87be4af29d0c10b078a0cfa9cfc5c908394e7608b87b0893f023c24f87faa7370a747e55399861207dc8cd425d851a08b412e53978d2e1b429cac10b03fa03a29c9c10b272307fc074538f896210aa9c6ce2b00823a3a42bc857106d4e2e84e86a8a71316542dc5387a6fa03a40498384a38b471484846af8d5e10629c2d1bd0a554b760818dee86cf125c21c92dd08390d7e1af866906cd1dd63118774a7030b1c9c0538384624e0604e91cb05594aa60f692a8a407480c25d537f8ff2213a9bec095063203a29bdc63321c14de608881171bb14dde36e86f48f6301943d8537583da065c8f98156a42348441565373858e4dc611882aca6df08bc16482ac866f0cdc1c7936d81560bca9b4c4a50b82106a8c7c201024605823b6c4a90ed9056e0f3918f02b54d9e314935d872a0a9c1bf535b8cca1b3a9acd0f70f3d4d162ae80b303c14bee84986cea5f30e5497c49b7841e16224d9c805134b164c2da499d897e13a24c3c80b0ffd23b625f88ec92ef159c8d8893f8b1224663fc886091db46c427487d510b9226e30586a889f313e444d934511d9226e39e808b0112246444d9345037e04bc3f6808f26b24cbc4c38c1f134923b639e80891232226c04581bf136626dc28b92fb130d13e6476898710c225dc27c935b136626dc35f899d236226cc4db8369127d4d6e4d98619136d4d669a2891926ba226a4bbd3451232226c045808926b64d1439d873f0faa1f843fe899d0ace12fc87389770b0d4d2e39c87f491db4d2c2ac88eca697213c9a2d34b123315749a248ed8c7e24644764977936626dc34c850b086214644bb531789a21e424adc3190751232626884fa8edb0f9c21344f992b604bc4bb808b011e022427c8545262e261c2ad85531136269499787ef0a631cfc0df44f9936626dc344935909f24d9c4c384fb0a621fac3b788c889f3256c4d989b70d121db44769369130e13e4991536b900620629b4c76d11da4da44bb4919936626dc34493228edb256c1f8812f0eda2462464c63f11911db631f8089011a096416b876d21ee200c1aa866d0b7142b634490ac9193022404688c892b725dc4ad898726d64da61c5931726d14dae4ad898726ce23b29b4c9b324ea26da9b3c63f011a02242a688330ede23229b2c3430f0e0d429a4c7d9109d4d164d989b726631a241c686caa62f022c047933125e64c5a998d3170fd21f542a284c121030fdc273495b8ab2307c4d2808f011214044ce856f0aea42042418e38927f256c49f532d8ac630de2a38588983f154c26884fc93674d3440b8c1f136618ec9854c1f8fce022c04793650d82307c2aa9330983f4d9431f88ed07161f9c996808f01124d244d2934526ce261c3658c37183e2464059813711354d9e9b2863f11da450e1c59142a693022c04792f326914d963f3881f0a8e153c2a689a51136261c23d853126c7069497345318116023c25e84d10a6226929b0c4d109fd4d7e0598490a6bb022c044935ba5f606fa9acd32311d94d5e2aa80b3034a077a9aac34307360d8a9a9c7d509cd4d46419934f903618b23b4c8150ed14d3641c9328a65b4cb49a6854d130d4d360a2932d2697153c44d45318a6215bc4ce5349a286261a9a3c2b921b94d1631d847b1365256e1cd895aa67b0e541c0532da67a4cb44c353438aaa11ec29d53418aae4cda99fc73d109d4cf6097808b0112051444d81bf0e764cee41d9328a6730fc427d5337834a14f299ac6cf2667190432d5331934a4cbe2b1852ca65b04bc99684e9097e2672996c68f0fb22104356532b898244ac3f453298d1e1ab2993c8390d594c0e2a79302a27f44fc273532589a214ea90fc333243d4c8e1c586caa5e715249795321a38e0ec298fc14509f94c7609b81bea6371dc416b5319903620ca98bc55513494c5615c8632a62705f40ed531185720dfa987c3390cbd4c3611d82c0a617023c04692f491930b5c12a88c8a61320ec40c5307a38a1ab2982d2f70e75) (q (ReplayFast.packedGroup 6 0x21bc303807100de01b40358061004e005c45d861311ca102413985931f8235b47698fbf082e03e40a8882f007e0d249bb8078a0ff1f4c3fa8fdf8a9a16226e9c013000a4b7a14fc607053e222e48b8dd2853f222c7db80e101be037414f83a91fbe23aca40894c9fbf14647db4fa18a9a01b403587d90ff226742c4812f1367083c0c3429f91163edc30386b50a32145c4a68967126225ac48188bb0a9a0d0c25f825706a21e143ec87f909ce16243be80fd12060d0c1a887830eb21a8445d886f00e201bc03087890fba142c286849702a60a7c4ba85f70b221b8a14fc27306c20e5c1d687fb21160a7c37991909363009c00b840891d30e347ef488b86d23edc28b8fb70c0e222c35d86a3122e374c47288e9290523ae28c893091d301bc83f8fc891cb14644ba488b8c26222a470c63f280d222e4458fb702ee04bc28c85fd11ca259c4b589750a9a343425f84e9117623843eb863f04aa26ca472c88b1f6e05dc09786070a32009c00b84090bfa01c4035802511d226144be84151a1a230413188e504aa3e8421f8d6091d315341fb84ed0fae1f4440287dd1a1a23ac2c985b30c7e23a425f913091d7266c475863f136134361c78339079926c625f913107ee181c07080dd00d616cca1393ad136210e487785771b65222e7db85191116181c01380171a1a10246854d0d911601b40358967030e15344b5820f2259222e7db8d0d00d601b40c382230a32181c0388917206a10e44458966a91310e421f8409204934367db851900da01ac6868967030e088c4454d0d80d6009c00b8d0d290f10246c84d0d8c0e01c403584311b25342e0388d0b087210fc74a4d0b80e201ac68684311a1552162a386f0a8e710e421f9024a0ff17148254dd380e201ac6e9907f088636f26e9c439086e374aa36c07100d6373421c907a9f6f245c303807100de01ac00b80251b9a3fa483d84391f6e0a341328fb09f6f01c40358fb711754a161a19284a8d7245c6de52d387a24b4a7dbc61908c53df6037806b1aea3df414b8fb68c0f245c303546185160a346c55337a7be0d428b7d1fb0655421e06e807100da3bdc83b835d0b92416c92c90868c0f181c8414fd180d637326d4c8c5126e242c148828d06ba0d6e1ad928492b30e6c7e8491781c2226606e857c82bb09fc8b7815c8c0f181c06e80e10afa1adc820460781be0374038806f0a32145c44c83690d6a05f40c1946b0752245c4ac86070bf2190434d8da88c0f51b43034da980d61b3c43087f90b0e15344a78907073636a24acc07100de24cc49b893d0a9a1a642fc85870c824bec3f949178b7a181c139893328e624da44cc5170a32500c44c946112792266a0180dd01c215f428b851901be520c44c83a92042245c4ac869f082a52124acc39b1299245e1cd895891330374070857d2906145c35d868d0d464cdca429487082a26142a6858707121fd41e487d30446267444c8137122d521e28b851912ce15342c383890fea0f243e98223133a222e44581371205521606e80e10afa01bc4cd897d0a9a161c3f990930d9e17242e08feaa66f0374070857d072a4cdaa41c07120694cde346867d0da621843fc85870a8a15342a3854f13024cdc4475481873615f4810547f871615143654da986861a6c894885b10ba1dfc3c6835106c20a341478da8a8fb0e6c894947b875e51e63d288629b1b0a2c6c65475872602cc17b534587264d127efc5571e8b06940ed4e8385b60cfa683ce831a0e0a547354ed985220a347c3460780de01ac3038975130a266c49e854d097e1a842c387f50fee1f4c3f084e70a1610cc21a8d7a8c0f01c4037806d28ea25ac438897d126e255448586070a9a1a7c1a18f451db23f7c73b85870432084c08884130fee1ec43c69477872e0d82a3ad47512ce51ce2a694730b0d51d6038806f0c0e10547ef5473897e1fd43fb877f0fc244c4498890328e30d0ca37c25706a15186498893728c224caa36c985127a256448b854d0686161c3fa87f70ffa1dfc3f087a506a20a2c1d7899b097e1a841ae850ca8d7231445d88c10a9a161c3fa87d328d30fdc873546780e201ac6c982911ffd519600b9463804a099291ac69d246a44c2a30c54d097e44c42c3945f8fba1fcaa2ec6c72789463637c87b30872463296bc1e925ad516e17e82688db71b6c13e54598d021a14125544f87160e02920c0f303e206cc292809f2482513aa2bc22d28ab0c2c13e5267a4ce1f32a29c4b1084d514606a80d30cad4b0e08592c2a89f044c0d98198a89b451c8be544b88d6192c3f887c4a7030b1ca2581970006003c9c0544b8e6645ec3b28705055a001404e54498a4a0672a23c08d011636041bd8d3aa7030bec9c0544580ca07d43895443860609faa20c1f302b950fe08080848ecf0abc3b3943d8f32192a9ebd3d70c9550ee99091c0a87320cc40d8626a86f206c3f545a78efa1e1c37188430b4e1aa2a1ac06f050600ac0745433907220042d947e58a561f940de543187121b2aa17c6910d5150b62898790a8574f7c1a954298cda0d52a13c3f7284b16542d953cf8cce19a49e7542383fa4df2a10c66b09c616e2476c54d11d9507e23d848ea83b151c2b18528a8371ffc40a8626a8330e4c05982f2a82f0e6c1d854159f663f0c3118fcca82700e48695411906243dc1a852c7a58e01eaa07cff51c56) (ReplayFast.packedGroup 6 0x501e038806b21be373aa00c439087642129f7c23104d14f46181936ea76318fc12c835727be16ea9d6d297199146261819188a57f0a3495f539d90ae4702976c06b1b31104e17e822d0596434c05084130e061d3c13e52c38516516a94bc027002e1a2c20452538bf6266a843c54927a141967ab84391ea940467b184391ec93d6e0be81771eb53dd67ba84391edd3fc66c884311b2d3c8e1468f969d6b10e48354ea59b763a76831843f20ed3a4e3bf93dc9cdf0d7482a491780e201bc7ed4899a0ee110c83e423583623c8a119c23504661b8a2fcc06b0bf2226448b8d129c8f1ecc8cc90d5233600240ab4e3d8f061d641514d8d886636ba6bdc5950c7616d244cc5f9113123566c68d7a913301d40358dc500d601d40be8d968bf317e444c817d11a9226644c85fd0bf201d40128e472382210442187f90f4a16342c3854f1e3201bc71e8e6e9d23164c2d94e6f81ea01bc0368ef71fc63eb40f3803d045a01dc92986f3075645dc73783af1cfb0c2490c4e6f80de3f8c0368ef705fa20b4843827c9c8f17e403a829f00de009478c88cf1c7b3eb4713c28d1fc522662fc88d500ea22640be807120ed226646a85f902fa10ec0708899211117e671385f90876245c75a4e338efe0d5a2fcc0e101ba01c42be8ea28beb17e433d85f49c4f01d40388e9f11aa01d471394651cc9389e0378e7100da38fc2fe829f051a389c73f8867119e470432c88411d621fe4252830b10b21632713c06f1ce20a3401e8eab00da38fc14f8e270756233c8e088410ff216342c381e70a9e494a713c06f1ce20bf407b822d051a01b471f80dd0306395c0f391ff24321bcc749917724b209f42e48eb091ab01d474588d502ee01d481f48d580da01ac0c7842f053e146c27b807100ea1c7681883b7886a409a03ac42f053e01c4035888b00ea364ca399033076e3a2427b851a876f01d4038888b00d6364c819947300da3b840378fc1096e12e4217829f01ba04bc01d8111076e1bcc37a86fb0e3e1c0438c8779259a406c38e8e2711aa061c96181ad2465235603680711dc201ac097806f1f82033c03080171ffe519c17e832b058602d4241902f011e1fec0f6818703863c4a38ec06b00e2364c01d80dd013e20940d681b503663d54789837b25863fc41638ffe876f01ac0388d9300de3f048ff94651f2901d6445807100da0edc03a8e3d252e3bca03ac42f053e12e44458d4b076e235428d8183096e038406e80710e3a342c7518e5509ea15dc28e8e3300ea004400181171c8e14e474e84690f821f1c37b87091cfa027c6f5407580e239540f3806f1cde018400b80251e4637ac74891ff1cfa398c03a8263268a21da748c51d03ce01bc0388e6f01ba018437986f90e3e1cac3a392cd0332086c7488e470756496429c8ea51d3a0c2c9764e7d80de01c47378017004a01dc8ff82911cc639f47d5c2e904c53c8e0448039013e1c0c37f86f70e461fec03b826f02a938ce3458071035a38cc6f581b11c8e14e42464e33819e005c99180b48e3b10bc14f84b91116352c1db88d50a3613740c1843f01ba01c4011803b02224a5c7b7906503ce13bc27a86071c661c740d681af1e46120c29d81aa8e3b01bc0388fdd0076037c09e871b0e3a1d1437c821b23fe46941d58fab23924042303c1b50c0d4a5e6a5842f053e222c1db88d50a361a2c0c1843f0886038406e85770aa61b2c2a980cf002e0e3494b92df871602d294bc071091a14e423d92971e074b7c78181b31c214b7e0da81af1c094a5e450889d2382165431d943291ab10fc21780e101ba01c4013801728da418c2bb8c1f08110ede0ba8d4b087e110c44584b7097210bc14f807100de01b40308027002e05f48318ef11fb63db42c2929711aa21c47d0905708120edc0a28955042e224294bc0e101ba05f4a368577111601c42aa8ccf0d952356038806f02fa3f6c0368ef1025e23543ef88392382249491583530f0a1e1c3ec86c321ce263c0a288a1042e18fc4b0838f11ed48ae33786690a1523560f3812f0efe1f4c40f90e711aa0d5c1a991ff06860d1c9d848d5920e051444082170c7e23f41c788d4a447121c952519190ce1fea896c68f0d9d3ede23d86309f430d74184815a9a97222c035807128d5236e14f851a9117236c4454d45a44611a246dc43108720a7c07080dd00d6236c6d88d911b6635142bb84d10aa605f427f4d4580d610c421c8db1085e146a678c3d908d1236e217829f11b6146c6784cf783da4e72679d1230355236e46d8cf1922e51b246dc4f5086210e434584b709721b2c1c688da91cb20e4470c77f06a1236e14f85fd09ea23ac34586cb11b622848e08839100221dc470838b10f9236e06e80cf045213dc14f838b019e005c05a80dd00de01b403580610046236c472836f06ea06ac6a28cf119d633cc6778cf70222023418281e724553516037806d00d601840448041036a355c6a18d191a8a352c29c8111060a08c40f994011aa1236e2a7806b1a0633a410b896111b623f49f791c091d71a2ca1848e591ca33bc0d98d2e91cb06d40d78cec90df096431f85ba8c0f027c94b813c882f21c43d8429f8c0e3edc14f86b7082e145c217807100d6009c00b886f2912364a437c42f00d6009c00b84390862521a417d4731b25105e7db88eb053e18644b586a10a2e259c25f86b71f42)))) (q (q (ReplayFast.packedGroup 6 0x403c760842f1d3a08d46a7803b004e005c07b8eef02223ae448b829105fa469437a86fb0e321de420480cf002e137409e81ad1cfd3ae607b803b00e2245c8d286f30dea1c7c38094651c6201c404f80a1036638fc1638eb91e120dec7c24eef80e201b47784ec1830621f204ec2cb01393ae6038806d1d9a3e7c08892cc9d3b21f46a7807103063a72635c42f00e231ac1e280df01ba033c66286cb27420e4c1144e6f8d0218ca708c1f31cf9331606e80cf0aba08a2635d297198921f66a7823500e221f47aa8e6f1e9a38440388c6b0826121c7774e1180e200ec70880ed1d724a4475c807100da3b04088803b085e1c6c09e84dd13623bbe7b1843f1ed53ae60388e1101da01b4760811100de3cf406f80cf1e063bbc7af81f306120d7496692190e4e0a343cb8f3107460eac19f82c305b63ae47a44eef81be033c03883bb06f63d248fa8eb980de01c479e8231060603b495582ac9cdf08d4038806d10fa3b04088806f1e7a353c8d282fd0de61d7438f92cd1ebe39bc75c8e111e060dec9b98f489d7308d46a7887d00e239bc0d6806f1e7a469437d877905fa0a4407b80cf002e39fe91880b49cdf01c40368ec1022201bc79e91a50dea1c6401d813d09ba3dac038842f004e005c21f8409202138be1c681da90fb39fc43e8d4f046a10bc038806f00da49047ec8eef201a469414882fd20ee219c2b248db80e201bca338fc090fb3e2446d8235025e037c067887d077638ba43ec42f046a353c73f8e6f087e21f446d8f1f1e36044478683ab1d713c7e038806f1926429a78dc07100da311c8534f0d81ea00ec03881e723a2086c1ae8745209e1c6c09e84dd136139be46d8e7f1a9e08d4038806f00da40c47ec8eef02223ae41d583bb1cde474275cc12f01be033c717d345067d236e1918e7f1a9e08d4097807100de01b403580610312236c9208fd91dde3c8495481e7022203d401d872f0e561bdc38d872323fe04ec966884506864a1a46dcd4f046a10bc920886500e201bc7ec88db06120c0c82a837b1fed236e03680711dde01bc7ec80f50076005c012856523fe3e9c12f82c305d20b6c71793831fed15960f3811101ea00ec03086f30dea1c7c3fd8719106a04f426e856511b539fe6a7823501ea033c038806f00da005c0d681b5035e39fc7ec8eef1c5e3c840f380b505863ae48d082df1f4e3fdc8ff822d0606484275cc06d00e23bbc0378fd9201a3ae48d2829124321bcc82a875d06f64dc47fb4e7f846a03740d680231a9e10fc73f81ab036a21f40388f0d183a4432788c55509193c3643e8d4f1e1a037401181ab0aaa01c42418cc50d953c3606e8023035615542178489252e1b2a75cc07105fa0c24181900706f63fba73fc1af01ea01c4037806d00c2316c7818f0d1e263ae478d81e7090e120c78f8413011e125478891a505fa460243ecd4f046a04bc7c4887d1cfe02640da81d7248201bc0388fd910ee4b7c1488dbb05ce403273fcf8900e24a9443e86c90d8e353c11a8e7f24824b7e038806f1fb23c847d381af051a0e3443b487d80e2072c43e92a5a48238ba7c4c235025e01b4035818690fb08d40da807124820e341c5837510fa3e247fb41cb819e005c0e592de9f130b1c1648f88a4db1c8c088884504d61b7a7c4c6c90d8e01c46dd8d931f1149460388017004a099463f4dbb802e49b26c9c0df019e4ad419f4d4f80d601c46c98dbb1a9e36e4920c58300e93a9e0da8ea6a04b033c00b82e301693fc604682310db93ac60208ea781de027a6ddc07100d6060c6dd4e958092490273fc017004a0bb412f4e718082181e07786069a1718f498345f98ace0a7a11ac5f9046a01c40358d0b1fe2364a685c2350bf2342a6a6c07100d635346a984311a9d3996038806b1cca36ac6dc843d1b7d39966888db508623722685d48d1a1536362188d7499f333f42188cf89b0f361c2188d889a4701b40358d23086234a2688c4371b19342e0358d0b1a1d340e2ae84fe8bf3340c21f85f91a2201c4818817d1d3d20b61ae882c9c7f0b2c0504d0380e208d42fc90251a2205f474a45f9887208d4038871d1a2208d421a843902fa3a5a11ad4871a2205f4681948f0bf201b411a85071c7d08d668185f9291e128ca43842f252e3444037806d292610ec7578e3f1ce207d411a8def090e120c75384131cfe023c03094808827037c06792b5254a0cfa11ac42f252e00e407684131cfe08d495a806f1ce2037c0678061067e19641618eb10616434a11ac06f1ce201b471f80dd00c2008c2ae8555030606ac72b82351c91104e076803900de39c40308017004a0a4417e841321a64944732549380d6343a681cd11290e523c03584390bf2160c0c18d02a91f521c68885f900e2523c74f858303063952a48c4f50d95523ea43948d82fa3442a45c0dd00460e340d5423581ea08d2a44c78706ad521e688807100d6521c27b8d091d1210e47455487885e26c2a41c4151fb5516e34986ac846b045c11a4d118bf201c49768d1102ea516ca419076a8b705d4037806d004a516c21c8fe31dee3c642838fad051a2312a41c5831ed944e6354913906a5520607b829105fa1fec3d886f3000601daa36c6f300ed34460388d111d4210e47554d1180d63442976c07125da40cca35c439207d501ea009406998b333421f8cc4a8b701ac6aa85831b89) (ReplayFast.packedGroup 6 0x3fc43681f503da355c6978539291607840d5486d808201ac0378d4305fa018486982cb28ca35023a0c01509060d6c0358741248233f23a1c53903551d060f3835b046a044443e806f00d601840da80ef1d621c0492083c11aea0bf46c447198d16146a1dec1e701f61ec200ac35b10fa01ac38c80150112022c67c81cb1a7610c469b40158e3221f41ad83bd00d600546c382fd027a07440c18d4d01f6079c11a811100c20f043a08daf0e860f440248ff08e8701ac0308daf1b020f4402486dd045a358c1708dba8e3321f41ad83bd00d600546c382fd027a07440c18d4d01f6079c11a811100c21d046d783d100921d0c43687190782086c7f886dd035a06d46c0822d19f240946b1486d80d60234045886d1b0234ec1bd83ca8e870ef417e80fb00d60eb46d1944700d636bc02483d103ce0ef4088806107821c047f886dd1b0208b46b18ea723d633e21e0c72107821c323a0c35b027a07440c192411a991c663a287410e461fec1e0c41102ad00561ad813d03a2399435b83c1002915960da80ef0e850056035835b03a204f40c18d4d002a15922c6c3bb0751005643e806b06b6074409e8e650cb216341de86b71a22060c6a68323086230043658719002a0fdc2ac88c08e3301ac044808f19fa12146e04015846a012443e83d1094a0c2c0f3835b00c20054936919b042a1574450458d9b9610c46db4565a48236ba00ac11107a201248e0883f0eb20a94116801521aa236a1dec06f00d636346b7435b90fa10e421a8235007604f40e88183085e0ef42c688ab01ea0d6c2b2871900ee104ca328f7c8e3310e421a806f1fa6044407080dd0de61c7c3d38917106a3f942068411090615dc7f0851d08d1159607a842f086a10e41de80610aca5194445871908264022445d1ff08263e2a38cc0610aca10bc21a8439077a00ec08886f30e3e20d420684830826404c7c5808f274515960f380f50222469414882fd0de61bdc38f9177106a105420892ee86b7519407a843b087200ec088806f00c215941ad8fe711163eba2b2c0f50872038406e806f1c3e38648ff86f30e3e245c2be8e3686b71adc07a842f086a10e41de803b022206d41ad856500ee1bd438c92328acb15947be435b8d6e03d4217843508720ef401d811100c2222c1ad91a51f16159636583c187820daa1adc1b50112079c07a803b0222018437986f50df2159438f87190e8e0bf4184884502760d6c10d488b8112222a455c42f086a10e41de803b022201c4037806120223cfc4558e13011203b4a328f33111708b444591ff081a4dda455c8ab28ca3cca455c06f1e7e00ec030822d0906104c7b88f4f011e0f649bb91a4911708b4146808901da47fc379871f22ee4e8c0ab840f018a09f22c6c13d085e163443bc4f51361163643e843b087210d409e81d1085e41bc35b85590a350f0e4608877026e22aa1ded297198d04f611a83bd10fa10d401d811103a204bc21780dd019e01bc036806b004e005c44583c30a0e245c39089a103121c641b4822912aa06b409e8da909ba10247ea43c390fa222c21783bd086a4eb411a843903a204bc036806b053e0624107858d0ffa1e941e188f7198a1b2a47bc06f1fc60f1480a8291119d0f0e10780dd019e0f0c4b08229072623dc8e988ce91b7245c966939c911708d41de887d087610e401d8111025e01b403591c10312210410787f90b1a163c48b854d0a9e4a54390486b873624da38ec06d00d606221dec235025e01b4035818903a221f4a03888b046a04440358dc5092e0ef407080dd019e018411481ad0e3a21ac46d80cb0f6245ec2838fd1255242f40d28d3c91b701ac6e281f51a95222e037806b1aee0bf41858d8b0cb23742435c06b180603cc07f8cff1b163314209471d8112022c67f81c31a790ef6037806b1aee01841e283bd1b16369417e80ff06ba07cc43544178ff21e8a0e8c87d046a01b40358017004a074468f81111b2e125c44581f50a0e105c6c2871d0082011c67a8fab1abd1c7603581d1085e08d40368d1f0222365c43e84970862364444581f50a0e105c6c2871d0e421c647c489b100d601b468f811100de35b406e80cf09ba04f40d68229077e363c1ae8936882f01ac0368d1f00de35b417e80ff082d222e0e8806b10fa222c6cb471d83a201ac43e8d97046a01b468f8111122e222a13ac041011204440f38ea701de1c0c37f87230dbe1fec13a815483a3236c07b887d0872400446d80f501da21f421c80cf00e2005c38e8cb91c52419424386cb05d6074246dc87d087201bc46d8fc523fe51947cb48db8dea236c7c48c6b046a21f421c842f252e1c0401d8481090638a404f81ad286242e2635c23510fa10e40368ee3022201bc7e292ed0dea1c64379803b085e018481d808f07b24e8c7f88f971fe626c426e84f5027a06b4812848c922f07d4283815691b721f421a8439204d21f60388d4f122e21f4a39903090fb353c48b8071046a01b4770903101f201bc7e080611cfe40d40fa849910fa3ffc46d82fd234a4644379487d922e353c11a806d00e23b84088842f10fa31ac81880f91cfe40d40fa84991d3a32d406e80cf077e08a41c6949113613a7603680711dc201bc7e0806120360c241ae886b90d61b9273fc91700e240c42af807498d708d4036891700d604bc0c6491790fa353c0388c6b1d82)) (q (ReplayFast.packedGroup 6 0x33d45cd50a7944a2e4c5ea8bc722261a4c97b879ea0cb41945ea8bc718522da2832d04f20ca28b46148a04a0cb04dc47684e916e241563ed878727b9413e51d8cf517c1409634786991675406e42f91b0a027085c808d321212130a68d890952121033e06780ab1851403e0fc80e882b701940ad500d8b8a23da804c0151205401e347909e9e7328945498bd5042e095c3058f389fff159c59c4e4f9d16393c2c18e8c9fef04dc7fac4ed27960d5a4b3c01512cd3fc609b8fef221213b27f7c21703753f9e50d8b5f1fc304dc10b839b1ca13f6604281889f4f04dc7d34fd5810a061a7d5c31b0cb93e9e10b858f269606ea7cfc137042e393a7c5c137042e39627c4c11d0295339e1b5818a987b198c32f8c338c2a48da40cc30921a50b96172855508e611dc153809705860e2c0d4837b056a1b2c40c8f7d185300d45fdc49100be0cec17b4be9987a30e42c18c28933f31c4673858319b920662338017029601c4037806d00d60184344849107e24a5c217881917d2267c6198bfb026e263c7c2c68f0c764c1a5fdc06f00da01ac425888517f62fcc1ae8bec986730f461c8c33185a2fac24c80f303ee0c24a09499f931222744cf81370ace30f25f4cc1917d2302460e8c211846302c60981f701f2128c088850706121ec240cc9071e1a247c48585950c5a12fc9a9881885cb155423980ab05c93df615981a701d13d7e5988f498c763d7a172c2e505be3d227b8c4e91ed719bc1a94f6390761cea7afc59526a13d2604b8f490d9514c609b85309e9f4fc45d44f4986f61a24331865f0636195c30a8f490d12069c11487191e9b3c8466c4f49879607e4074801512f225ac4bd863b1e7f1a4c9834f3d8c762d1a799c63b16353c86637858319c13c7e1b58cba9e37085c4364f0d8c76247a3f2c54b0fc93c26250944a9e070bfc9c0440d8bfe103204ec0fb01393bbe07c918c9dc303fc1974edb80ce4e621b3c0f906cd3b5625292d09d9f0c2496245e38962178a373c0f90dcd38fe0218e3e9d8307c4a244ebb8c76509a75cc555283d097601e825c9d6312949cf4ea781e6027a74ec313272939fe08b93749ccb010496c4e378a8e4cba70fc38d26ad386607992ae9bf70c14156485581f62152429c49d10a52136034884c909700e44254dd38a8e42ea6c6c5571b19354e2a98d52998b017c66248db892a236a445c20511151d0e10287429ba301047534dc18aba4d7a6ddc63b271136de1cd91289b53082c92c4d4f8a9a2672422c065108920f6084883c904b03b441248e7809a50fa29bc2050a6d227e44f8089011a262c6a788e6913f0964473481d8112023444f881d10fd364e2e486da9b1b069429f4d8b834a362629e86850709361e2598d81863603a26bac4af25c935be361873f0379358e12c82d69aa706946354d51847245f240ed30b04b24c6c40e4d4f85ae1da49854d4d8c06095431f89a49a970c441434d47805e006c132470f8e1e000400686ae9a870a1c18f92129a8308e41424d3da6121ab269bc6830bed34be07b86da9a5745ac03c4d29858a492a36dcdd30db5348e3e684ba9a3f12cc9394d198462510a688c05b029533fe81e904d0c463fd244cc89921bd33f61c282db21c533e66e78899a802226267ac13711d933be116830904f5331616d91e898d7134429e49b18d0e0f942cf803491ef1a3c8a986ce91b70f4c23448c187520e241c248ab8bb2514a3d4c2410f51222e255887d8a7215ea43bc5a108f218c23a0c74104aa095c4eb4741938209644e14691840e0ea2303c2b905dd13d608b85670ac65104209d1f30339103e02c80b4881b1a442c994330d5107461a190a083971724a2a401580da21f400a81cb03a210e477b41d180da01ac69541cb80da01ac00a81d110fa072c20681831a31103621c806d03063b0a0e5c1cb002a21f4217840f086a13d43658559085e26c4206440f802a01b4035840e846b15740f041cb83a2060c036806b002a21f411a81cb1a32103e9208d288397060c36486c700da01bc01d84391daa5194767828d1d8603d48ff86f30dea1c040e58edb0826364c6fd82c325b1072e8bb806d00de3b5411682fd04fa103c04e8dfb03963aec0458113274502760da809c89eb01b494b8c44881b01b4691843508723bb21e0c55909fd0d6e2a484c109cd09d6367813da12a1ab203ac22d2585005609e842f002a21dc206921d10fa08d40e8813d06b600542068275030601bc03580752482350a03ac87d046a074409e835b002a103413a8497085e4a5c0c1811100d60f046a88cef011e121c03a84b903ea141c3d882fd0826351a1e0c23510fa074409e835b002a10349208275885e4a5c0c1806b004e005c20484f504ea181c6e08d5319fa0f0407d874087830444035874103ce0f6424e808f01c20374035806105fa0ef41e085070f7e371c2f484688c0f01bc0358d7484eb005c217802708121374088806f00d6010413a86071a8509d6035806104ea354a436d37f0b1d09d602080890222079c07782751d4d1d062098d88881b0054240886d0e8109d638187010e460f040ab80c9081a09d2436c42f002a4a5c0e892b501be033c365838b067d1d0600a8483027a0d6c0e8818300d61d040448cfd248233ba3a0c0150906120409e835b03a2060c43e8235025e037403580230e82354c6a38cef092e) (q (ReplayFast.packedGroup 6 0x44fa7afc0b3054e119c7af91f5242713042ae8e3b0fd21f5489f52119c76158c3f688610d9d393e2ae8e4f07e24d7a8facf49167d471e34792fd1c7546e651981371fe1441e1ce90d2a207085489a50fd8bfa470283ac4c10d5a20e442187d30fce1e9427492f3035e0ec2838c39b16193fc63568fe790721dfc3e98f709fc34f2c2744fa5a11e441c6a74fa3a60a3fba7cfc78127b93dd672a8be49ed347d471d4f5ba12227a279ccb1b13ee085c7cf4f37842e0702797d32b1c753cb69a484ea9cab428c71d4e4da86e38ea6a4c6b71a9133e635185f097b343dc1ab4bc38efa0d42544c5630ace2f0a27ac2e5054e119c8f984f501aa039425684710902197c32d822906460b6c2fe8a8919f220667a48bd91c9a2062728ce331071393672684c1283a1fa43f7883b0f4a47041da8217147539365198be5042e47948e04bd997522e4c5ec8ba099f317f47a48cf89c771304a0e4cf996622cfc5a38bd989825074347921095130b6c19180e501aa08a425682a708ce184c30c8bd91e922a225dec4e70a1610c42c34a899c76206471d8a89177a3cbc7f04bbd94362ef409b82170ac63d6c72d4a899c7633e41fb8a1b1512085c12b8f349c772e4c53e8f2f17112f667af8bd91e9238ea67cd0711ece160c8354bd9962e2c6c5888b190ac60fdc321907488e312b423880e501aa197c8f982a708ce39347288f4917b1226644c8cf897b308a416f8bd90921394e84991b097b3006c1f882db06460e2c93a840917b23cb4729834f1caa513c1ca83af0f3a1e6c3e9909309da46c409b8a2c9cab064c72a4f2d9e722e4a72acff114761a3c7d34e53942229f409b82571fe92f661a7801b071649d42fe92cf08aa2f64a278f8902460622728c2df09220a9c1f88f5f1e92393e59f84c1283a441c2734e4da3e606ac159838b0d9619e41d4944e97b30e545ec4e439eea355a5eccbd9214d38ee59f89f7164e158c10b83f71ed12f66827939d0ac62f6240ccbcd144a2a4c10b856304ae3cda27ac2e523e60a9c04b846708fe009c018801f07da0fbc1f0814b220638ec19182df05b6487c7a786c51c9a43f427a839506ee1a1c3468f491c9e0ebc3cf879b1076424c36886d30c82196c2fe86a9237113d623f8031003e052c153846706d63d2415a82b322fa078c23f83e121c2119c1618e4f1032083c0fd84f51c8520667968fe11032095c51985631f35393623f83ef05b6009c04b833b064600c400f814b07da0acc87e921308fe00c400f814b07c20a9c233944f068219fc8908f491f45392e15384671e91206609b82171ca2392c7298ddb1cb6395c72a8e4d009603cc24c806910313e8e9258fa516d23e8c5e64fa59f4a083c7f083b50f3e43dca374fe194de3e8c5504fa59fce3cbc7f04fa38ac651f2797c3f704ae3e9479785831f453f864e98fe114dd43f623391c721f9484e1bb92b70d0e1a8c91b865b0c321acc0429423030d43f623382a71ebe2cfc58d84c10ac650743f68b0d10c236da7a7c47f07c20b7c2484e85a56e487271dc2b505ca11fc00f826508ce0b948f9847f004e00c400f814b22060e2c15a921305ee025c15980ab1c7603a2734d0931b6d393e5c98a11174204dc2b18f4f1cd216c474d4e3b83c60e2c17b80ab054e393c107942303f60dac87e8e3b24da3d24721cb690736429a71dcf4909eb49cc27a813714664ea451644f59d1a38ec7218e85073613d287ecf491f3f2cfc9d48b389c9f0a9c7cf820d072a0dac9198e4f1e922f545e690fd1525393e7a48e4ea0cb03fc89a4e4f9c9e04dc51984c120c948ce1538f49167e297c5a390fd8ac6182c9ce4f9f854e0534103944f06820dac9198f9f24da3d24796cb69144a2a4c1cd821704ae3cb27cfcf4924e63e7c51d90fd140948ce7a48b1b168e2c3487ec39b21f9484e93a848504ca0bda881c2e508fe00c41f083ef07da47cc87082a708ce0b0c0c9837d06f606ac06881e3040207e491982df05b63f6472ed103054e124436286871e9239728e3c2a71e91397e305923c9cbb1a341918031003e052c72e8bd5144a2e4c54982170c160ed48e386a89cbb1a349398e5f1cba3e9e51d89d30c16484a72fc5fd0cb2484c09b82171f4e3fc46ed8e551cb6397c7288e4b01e6012c03484a3061a434a939ca11174229f42b1813704ae39a272ec137042e3fc472585af1cb9440e1f083ef07da119c24886c50d0e1a347a48b31167e297c5a392f32206226a7ecc47f0062007c0a583ef07da1a2434386a3246e196c30c86b11fb149b67a48b92a4670b9415a838b2466498617b924108fd496688287f2a49728445c98ba1171204dc2b183f71d35490600f8264a4670b9423f8031035607e410080d1003e052c8f9838b090a1c4632f86630d9648dc3448711243b0dac0c35213946628ec9799211a2061aa28fac595269e1faa3f2cf4916622cfc4fb8b1b0982085c2b187e4a3e70e2c159833923d611fc0138031003e47cc8fa82f7056a09928fac33923d6025c055848501d2435c1d38679289d47ce1bd81ab03f20f2a8f5c4ad0cbd0b9685882e4a3a349841d950b18aaa0694858853c90af215c35651a5882a172a8c8d1b112323f7a8c6c1371a9d460630c866285cb0b948a9460f973628b45db8a9b17c2183c8e39112a2a7155429e86772645442602f8490a1bf101424850bb9422) (ReplayFast.packedGroup 6 0x4dc2a88e089fb3190432f4fa7864619827d1c6150cb53e7e42788310fb2200c2dc866b09cd3e2612c8f7d86860d426c5c557071a362a7b1d4890d853d3e4c48afc9e7320cc40d89889e670e2493a4c2984b20d5a238c0e701aa11c24c4c5990c86189a447c38d034a14f4439c6770d9514c69b286c288e30cfc8f540cf88e611dc298854518b60e2c93a86c1012e033c6c481a7034a15342a78a27144a223c3478873243e0d34177837f0b2a0934238915b213d033e23984770a62151462d838b24ea025c15a90b1019e3ccc2a78a27111e3df44c48395143e30a44fe4f338a9a14c2786c217240d397631d86c29c974f7c1aa4e0b8bfe50ba704d3cf1fe1381e1cd8f9e87671cfc3d28217071643741bf8193072a4c041d9809906460bca702c3230765380e30a85f49bf3190c3584d6f93ee2c6c8098b0c98bb1e241b04c5b89b206a429e4c5984ae26925ecc25717b131567b584ea98a7184c67c4be98ace41fc6a74a89a69213b24c5c56727f9262629e895f8d0a513a440cf49168d14c61c5855505ca362c1e14471812e12b4190847087870b941e182ed071614c424282f305ea0ccc44083a901ca080c23f90e5248122061bf8383069a4bd413247e58c76207a38ec39b16c91c465968b13160a2ccc59885630c760e6c8d145318a620e2c172871104061c72388c38b0e220dfa298c38b05ca14c438ec3850e2319e49914531871649d417283c305da064c97a81ab069e0dfc1ca8531214e1c4431d8a8923451c465e78bc90ac61a644af453188ce0b9438e802f0fca14c438883230c7642ca298c26505ea026431d884f0a621fb49798a0c8fcb42ec827868f237241d47d3471d9e7200bc388832304ca0bd404c871d11021a3c3f289f30ac6257e31d86f08fcb085c98087e5076522064fc8b411e7a085c2b193fc8e3b2c54799931a8e23351c17742ed87160ce417782f323d61214176847f0cf200c486e85a586fe080c0d543c385ca0e2c2aa8d89034e06a40c9927508e611dc38883c30716025c2d28881129e223c38e8217013218ec6b748818716025c90f847110e60bbc11e824d06fe0c8433085fd17f51f9639c879c8b4b26245ea8a251726487c179809915264c04305898a87870b942aa838b1b121c443f2819324ea220400b8f890786169238ec017004a4f121e1d0b900e201ac00b80250e3a146c13282f5090611842fe86cb17d20f0c44ec25717f5169644e895f137604dc2d24881812e0b942398555071636240d381a908ee487c43982ef047a22041bf4bfb8b2a18ec52fd0cd0b69262e7b191c091370d0c4724881a43e46fc23847e58716155493a87e51e1a4fc449247e585ca0e2c04b847708e6155493a8d890352069c388888106fe1f940c9921f08e20bcc19080990cc217f444d898b260227e44d4c63b27d9262e39d873f10761b0c8e08f3c91373ccc9f68b1c91030e2c1a6888110e7487c01a881981620bca3f2c38b0aaa49d45a389f716361a3c1c5855524ea2d1c48f8193034e487c179809926021cec41d889b14bd1c462aa84730716025c86b8339066e19dc33c82ef05e614f41bf80b1034e0e94a3180e88d63165431d943888e3487c9b680e885cb21cc23882e51c9626a4952898a8b4b1a3c7d144718b4a21cc87082e508e202dc00680c10116022424284811c0a381c7058e03086212ec3e691990dee10642838e091bf202dc000808b011205c403c8cec88e3169443990e105ca02dc00680c1017a02fc04584711e9e11fc1f0849105c6197c3319323246e176c62c8c5b18ba314462a85bd18a610c414592f1083516964398bfb10e64bd47c4915325fa0df4172808b01120a9c23387110d8a3974018812b024611fc256865f0cb60c8c16d85fd0b4a20643f245a58c2618642d280850d0e1ac40c44e5d8e2212148a9887325fa4bd41bd837d004e0ad417280bd0116025c16181ab006a0394100926105b63f641f783ed0902121487082a708ce3972930c0e5056a0e2c930471190e64bd47c4915325fa009c1c582b3012e11c423f80e907c2080424882df0e21454e43991f297f7034497b4873a2a606a42aa847308ee0ad41c582e5054e025c2338873006a3df40588bfa90e73d24439532b9ca21ab2990c9190b0d4c6e40f885b23614c2e07283a8a613199c36950eb8b1243ac35452fd83f208a497bc1ab01aa00c423f52f58036007c0d580e508fd4bbe1f092dea5db0e3c93a52df8a2e13ea96cc55922854b4600a897a929b00544a64881910223f449288fb042e40461cd9010a58b00544bc52c38a2a1e4295bc1a9056a15647be80350156101c248523d825e0d4a8fac34306a914be05983930aba4d140ee812f03260d4c337852e804f009c8fa51e586460ed2172ce4b05c93d7e8f286ac954318ec97a44f5a47a4c3a172c2e509ea15741c980b324ea3d7c2338aa1254a2f542ae8563256e38dca0e81930cde077c0ee812f041e0d4c3c287f90b114ade3f4883b23824abe3058a92a557064c97952a58982119c2b1941d0fd21f9c3ea87f50b1213a41079295825e4d12550c55d072602cc93a8f5f179a2f943478aa125231ab441c913f0efe19bc1a84aa184ae2a82943c3f11b8149ce34d839b0da149b634a86a8a4970874074523d895a11fc1f08dc0a46708840ee51f581c211fa727ce4f166144fe2ae88390fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x381435891530bfe182c3208a851f462a7a56ec5950c761a3c35688391002205c83f89890c4e2b748538af6978f0e24233863b178e2d047b48595098238ec2b182a70fd21fb44308b0f22521a6c1ca904f10412f1e2a6863b071243842338bc6a1fb13042ca868f1c76158c3f487eb0fda208440d886106822a849ae913aa14f19047d14d0b9c1614a40678467214e342c72ac5491ca9435ea1090a09a17119c2a68f8515f628d412c838d1a15429e2a690a71cab18ec72a50a78a9a18ec9f88b409c17382c19c854d20370f0c17294189c17382c80d838b019e119c2a683c305ca02cc17a824d0c763954685c63b17462fec42485fd102a342a827c34106fd406e347838b0a9a0f0c17280b305ea0934797c54d2521382e1c580cf08ce15341e182e51c1602cc5a082f51c7609343f48803250e36ea705c68f0716033c23383c305ca02cc17a824d2426296c31d8d3d8b2a4f92294ce0b1a7a033c7978528a02718fc72a4f63a20a38ea797c551026e119c7b18f2f15f13dc630c86be8a5315442338b3f1572130431f8849220a46ec2944e0b8aa206b41e14d3d9a7a15440d683c31fe2382c31e8f4f8aa220c43ea90f7026e3dc2729c1930705382e2a884670d62190423385510c76212440a88310faa200c87b8f4e9c0b09645fd4d3d8aa234f431d846710621ac440186410cb6190432185fd1d7638143098fa3165138165a2911b16492f1e2ca8f490d6220c442482a70c82200c882907f0d1e38147d18bc716464aac1c24e05906220ec7054df9a1fa196a69ec55108ce413a5e3c3410cfe1a0c41085f109821854591498d8a0e37ca48fc6190a321afa447d3cd09d91da62b386ce85530d0c34f86e2819f0aa448f8555019e119c6fc8769111e277c512863d04b226342ca85fd0c2616d498d8a228ed3155448f82a90ed228945ea838d034a1a3c29e8bc70d0a0e0435683951ca620da3b4c467019e247c15485551bf234f44478555144e1a3c993825908ce20043b44d3d95d62bb44ef868f1b160a9c69e4df9966227bc1c681a51b1614f459582a70d0a2a841c0881b072a406a6c4c5990c864692685c6c30f4a1e1c1a8866d06824d4431382a70c820dfc330889f872a44da193c54f103d0aa648f8555019e119c154868928620c9c5898b93159e18fc12c854f24c10c9e193854f113d278e6fc8ae8931b16543b490130cb5227e44f8aeb0c7e085c36187a523a62a4a44fd2fd0d62190432190a715d10c9e598854f0d62190432190a7165d0aa623380cf123e0aa444f854f23ce0c9c2aa8473012e119c685898f172a09647a486b107122fec153864113c6362244fc467019e247c2aa82a908e6025c4838b31162650c42a786770d6214f432090d685530aa4702486da7be0d5a154c54f23ce0aa4193d2f717a90aa68f3863d113e213c41987f9100a4fc44c682591e921ac410b858917f636ec154864510da15b4366843d226a0c9c8e851e795d63e145764e0595622cc4599863f0a9e085c35886410d861e949f693fd0bfa1b347028660a323479c3315181a3e2198a5dec7f90fc61f6434c84bf0ace2ef282ad0551a9d3e7e2b39190987b262431389f51853190485349e38bfa069c87a865c923f30a448f8555019e278c7cf838d034a49d429e8be115fe1a1434c85670c7e153461e4f9f93ee279451d854d04b218fc7cf86c307e20fdc3b88a1b23021244191809905b1278e614891f019e119c91989e2a37f46c459d49e38aaa119c8df89e30a9a4bf2997c59506861a6c7be87830efa201437184df1b754c6e3ff881513114bf612c863b24c1278e31d854d0d6220cc3208643100a278c75d860d138146fe31d89f90a9a1ac44198641100a446c4f68ebb0c1a270a61ec381072a1bc2614c91f08e6033c61e91bf0aaa30a497e489b9136424297ec9e50a9a4bde31f93f0a5eb1a3c472c2590686239435649e393ba3e8c4f15261906620143b44f5ba38220e44008f5aa467362c153854d1e9146fe31d854d27e130a60d28d8b0a7a1a141c6838106320b040128c292846076c097914d8a9a382261ec91f0aaa30f444789f69eb71d042da4d3d9a7a2a8261ec91f08ce165431d854d10624d4441d82a71b163d6a3b4c5950c7636ec2da83f10bfa124432d86630132190419186270ed20b62614c0a92465247e067891f185230f285dc2590c7e04dc1ab8551219530f609b8551187a3d8e12c863f1ec530f609b8a4d04ae0d5c3c287d91a9e2bca614c0cf123e04dc2a88467187a18ec35888311066190487b88030faa206c6148f4f826e15447a7911b27ba2afc1fb84eca0eb085c7034f4f8c763d3c7d190bb15c535be2d786a8987b033c7f8891f8aa21554239809720ea2ae431f8831103e1f5442d8b0d123e2d1c3449431163649cc320911b164e0fdc8738b38923f2c3434d8551103e216c48f81ad0aaa454c5938d6f16360e24a1886770cf214f40d390f50cbe30f4320914d06fd35be1d590711add46e610783b4a2a718249f650d7834e43d432f4e0b9c16424458550bba2923aea858c6431689429e309865aa0ff182475d507588ce41d431d85510d6220c4320880320fe45247d18bfb1d76429c12a8a54a14f2aec88d8aaea0ff19043218b4522362c9475d860d14b941d62a8904f8d6218ec320855122924fb2685c68f1a15404e320941a9fe3) (ReplayFast.packedGroup 6 0x9c1f9855310da20c440184d108e64b7c1f891810bfa50928ddc39b236146068c0865a90db009c1f98d530aa61a2c89b83f12646153c28b886d183d44de2a984d125bd278e57d8f8916f118f687b942887e7009c2ac868b2646278c89b83f3157618f45a0854708ce2124882908f167544de013868b224644da8dcc5631b6d469612c8530a26f009c4f183f325b243f47ad84670d62190489b84d308fe464607380d5067e197a89bc46721fa1ac4320863b1062200c89b83f11b76450612c8257149d44de2ac84ff0922197c883c055020a02d287ec5470a9e28d24f1c02713c643b63459122a14f0e141c083190581278e4f183f30c764fc47b4c5470a9e27ca7adc68b0ab250c258fc68f04b24caa4f1c02707e62c7c345912313c53cf63048a729e73182484f4f1b84b229224f1c9e30b2a18ec3478e5f0a8e273a72ac547141937e62ac814509fd33ce1ca8382963f153c4f1c4671bf12206341837e903b470c35643f3804e1a2c2a9943107e51fb609793dc87e7009c26885530a7a354c38883f30fda20746a989e704b2284c4f1885b145e159c6db8a06903b153c40e487ba18e17d240ec0271aa61c4426885530a7a0fcc3f692c3103a287472a860d13a9207631d881d15ae2e2c12c8831109e381440187f91b7610f42c3856717392076233855309a214f40c9863b1062213c3588f4910061cf418393011fde04bc09a84ff07e23c6c6dd80f304b24dbc8e580a08fdb064c2338abb0fda27e458e8f3d1062213c440821710061cf40dd81bd025e0b2427f83f11b750fce3888f85163e1b040138d5319e6207426892c308ce4d342ca855309a220043bf881713c62a84313825104b2096c183887b13ba0ab43048761284a0fc41f984ff0dbe04bc1a3835299e7153c7c249e38aa613444f1486d825e1d044368dba93c720043bf8dbb13c60d5a58fc02709a2354c961854f13da18242ca86c11eb528ce10b868f0d5a20e442088430e721fe43d28fef260216242c79113026a12642b680f3220d278e1f8812f09fd26269f083568fdb153c4fc4711a5b2009a27ac0fb00e90f0e1cd9091202220dc2c0909322510bb610b941685cb017c02d84fe819f44ec0c9933c804f0b940138b31019e2f341768689224628942a583c315d6096431f84f485db0b9401382ed17aa033c575863f179a14be2a393f085db0b940138bd5019e2f342a382e5004e1a3c17692af0d510bb642187a510721f9c3bf82e5004e2cc406782ed17262f34233852e89eb14c45b443ef873642ca013ca3309ea0b94067802721c2025c38889890fda184c32d9191095a11fc01983ef21f91fb61c492750a8a119c3f684ad0cae11fc0188b1e8fdb196c2fe87ed0c7a278a4c4c711146613d417280cf21c211c423f803307de262430986a318a617dc32a917c93131a2489190a308ce262432086b098530c9485949898d12448c88d84672146278c31e898894673da427a471189ea1a2489182e5019e119c59689ef0a960f0c3888c290d6126263f68f39152218345d647ed9e7238145744711965a2ac4597863d214d13d638882e5019e119c4c484f5179e18ec3f644f5819e0bb4172802721c2025c27a84ad08fe00cc01883ef07c228cc58fc38901c60e9418d837f070619e46794a338cae43f458f8545214650c4519867921d943f6331833d050243b433f85f6963f17f458f50ed871203a416083a706fd13d606782ed07120b9487084670cbe196c2fe8b1f0d821514851943121e219e433984f506fe0efc1dd8c670b0232f280dc54716c913d615387a909ea17ec41c926d21d92f1e2a38ae6963f43f434a86a91072200458f863d103d2c7e522863b178d13d640b8aa085db13d48f982ec93130b940678467165a2ccc31d85950a8e158c4c4901b165e19047d18b1f0c1226a287ece05158143b65b38b65214f158c4c450a38a8e153c51046eb8dd61aa27bac64123591c461728711019e3dd283fd0ed2381406e313916322593dd631d84671eea2f3c3f6c547109e1fb48478bc89eeb3dd423385471bf1404e1cd92849bf318ec3588831107619046fc4f758c76404c2a78a210d1e165431d901b07e23dd4827c63b2716509280dcdc115ce09647ba909ea0271a3c418883b0d523dd63058a8e8a5f0f0c80d852f1e5f0c8c8dc471185ca033c59685470e2126264c4916315b93aee31f881e9c9f2f848478be49c170fdc75d93f9100d2a1612c8257148128ce2ae91408a534334a1242e5819e2a1417286890a52119c70591230a9a28cc80989e49c9b18fc8514e0b9ed20b9654280cf05ca15342338e4d238e2bfc31f8e0a9c9b153457c92f717c9382e8e38f7485cb15340678467150a14a47058e4d01660e2c17282f5049a4a945f2868f1e5d39362a68e4e9c1728cc8e38a3a950b2a1429480cf209e1a2489184670b2a18ec8708e4d1c16196c8c884ad0cae11fc351803307de3d8e8be85f69c17165431d85fd0e8216d42a687ff1ec6382a726c9f31c9a30f2827ca851ed31a2499185450aba0f0a72ace0513cd382e70289e09a17200c3cf4bc78b2a095c2da4af780be102256ec6430d2e1b3a542c529019e43842338e0b1a162f1c5428e5515f628d412c854d0d622fec32086430bfa43c42ae8be3286219cc2f84a858712119c87e8a84953f0d0c4159326950b18ec233854d15ba)) (q (ReplayFast.packedGroup 6 0x6949ec83811ca20e5440f885b23622bd29ecc68526b9394688f93cd271615343618771034a0e341c282a71ca22d1c5d4937f155139461c692330aae06944ad8e5107e614fa3b5c76b0f394f3631f863b15fd4efe2a68563254a46f4894538ba23e4eec57693cd16662dac12c8bd506864e2c9df8bcea71716541c681a527160e049e9c67922454e2e0d2898f13260e541d383a521e603a423992e7179212f49c5885d23614f3688f8bd50b2a4eec1c693cd179e33cc2908bc8a79b447c5998b9517aa16545768b6b04b23e241a1869b26de1df4371855f097a4d029e2c0ff09754f0631f93c12557096495553c1a38a2c229d4cb471f122dfa4f1c63f1682432c4f152af8f4e1bfa938d3a9238135be07f830122bd169e1a186e327f6169c41b8d6f06a12c7e31f91c4953f1a5454f49238a9a2cec5a0892712462d1c58784bf0ac2475c2ca86a1255e2c7c3f483f507f205443ea882124e2353a9dfc54728214eee31f863b15d54eb635493a9a13a4f4a9d0c6a30c261aea9cfd3cb09d549969328354a733131c58fcb1f0a554e5634c84c70ade4e143695375903e216c34d912921420e549ba4f1b84ae3c6a9c5c3430d4220829c4c61923494e0e49f86d2a70346c48948b6ca2c70da49dd46d5a6ce458c36a537f84b20c9416945218a8e2124882881f10b61a648d891d70a420e540c9937586820e029adc5630a8e0dfc1c2839503261bc433390989ca7158c40f8e5310b64d6a729c5630a8e207c424885b220a205436a92a50c520e54729537187e216e216bc25905ad406e2a6901a978f15345e352438ac6490a9b7cdb7222344447be536d8d321a6c58353678b2a18a29b2c25726a1009e013853ea6bf1dc4404535d834a0e34973934108e64a142be53578a9a151c596535387ee0d6a9a8cf7d27be4f4a9a7d33727a54d36419859527814d2e13985cca693100c87c4b1f963e143292fc07124bd4abe99392aea12f425c35652ff8d264bfa99ec79d23a54ce640f931b90b64c6a99ad1050a554c9e3f487d506b54c6e34c85672669469628c91a4a62701640ef5213a42615024adc38512b60e0297ec69717694bbe0c19312a5bf03542be52c5903e216c3675271869249c409d52b78686443a957c4c121314aae361878706a219a498352a589824efa948c325075d4a1e4738186a50b035c728526d8aea411a930c0930042479a92cd1cb06fd0aee012824b057603a291ec547179d48ce049802b214d14b62a3858724b214b2909c4ab0af947ce2b38563166947c60fe81daa3cf0e041c180952395474604980950705472e1a6834f0069471e18782c0a34b0da435f48f18ab623c28c9c0652325454e7b5852aa26f16643219367272d394e1538e52a1f3156c0a285150a01393625e866f1c99427ea3d86d09fdf094c1a845f38bee17cc734c4b108493946071820b21f133ce2a38849220a20cc40d85631c6e50740c9866b0cce18b437882a719e5393e09793e89c9b48f427f48f18a2e23c2721c1370b3d0b5e418883321ee1dbc1aa82d701324f626a9c2531ef9316e40f8c3d8f3a0ed25e6c54d0a8e2f325ecc2cb06ad2c7e3f087e8946f470484f88390cda2382516c669266d1c4602a80b48c1f186422e44719ca247020dfc71107e6009c0df847108ce28b47ad860f0d1e4fc431f8ad515f2158c3568837212636dc5644a339cd220da307c5471eb6183a516cbe515fe393c2a38e4c91e30514280460f97420f0c5bb41bf804e154c6a983f30d163d6c99181bf163627dc55c82170a9e18fc4c58b38837f06fc013855309a2354c1f9868b2646183c4f282590a2e50b450d91010eda28dc5168261082a3ea2307cf5b0aa6134429e868b2646064c478863f0c1e2b542cf873b17b22932478c54f106243dc40188f10aa613443078ad504b20d5433685b90a2e4ce2478c54f109e1cf42cf860f825e145c60f459f8a9e3fba0dfc3f3004e3d6c26885531aa614f496192c508e611dc04b81bf0906167c3078ab9168e27dc593863f0a9e454a307c55309a214f40c9860e881b18fc206460f8c1e28ec57f8b7f0a9e21b631f91a48c1f183c2a78a1107862812307cc3d27e2183c31f89e48c1f1a3c10b93f10d5a20e442187390f4a4c041da82cf11e228ca2cfc1a70716487c95b82f2837f009c1f98d530aa6316c268853d012e11dc2398f5b25864b1427f84fb0922015401a817b02ee431c0df8b1b13ee2c9c59c82170ace390a0dfc34d09a2154c27f849100aa02640978f5b034e064c345886d0b3e1a1c34681bf0716487c95b82ef06fe09341ca860e837f2c7c2a781bf0e761cfc41d86c30d5a44da436c1a703261344345886d0716487c95b82ef0d4a4322436c099016a2c7c43680d3020a06fc32b86610e761cfc2fe883b0d86470489bc63f15fd183e30791b11c66216a61ecad5171218fc8a94b1f93ca2c7c51d486d8d82153c51b89e51476286c2c9869704b23ce21f9c3f3004e21b4238c68b0ab211c423f83ed25dd11c6a18932308e121b631d802709a2154c29e868b07e61b2c1b9942d18b6025c4368c3d0d464b7c2039009136130f6013886d07e6354c2398467226e0fc48c085fd0b2a50943ff8805102a20cc2a78c3ca26f009c89b83f290db009c26885530a7a1a2c1f986cb06e6119c43688331036471c30986a30d0e16449998626a38f) (q (ReplayFast.packedGroup 6 0x26542a99430a893159c4b55447802a25ec33e92c2a887159c4d0543f8ace24da40ec54d103950e6038806f1f82141c7e45437930e173a964c03d27464b229bbd37700f550ce28386aea85f18ec4008817134a50b6851824d054e0bbaa14c3390cc5509e19c865ca84b20e4a11c7d321cd4c461c59310a83f4c5415c8880a8371bdc03c536787e21182942c5ed25090276020809c9dc30c0477050f3816643ca313c63b0c4d428e31d936693c715644f14fa18a9a428a777c63b2849181e1c586069c7f03c471f4e6581de3992464c5531191391e0338fa08dcb01943724c3d80ca391a5ecc1e726b520d621f803f00f11abe777843921aa20d400880030d5d0b46028912e859f2f6416782d118792f6640f88310f3a43dc5ec83b4a827161c48c86d2a82321bc586540d862a4e4aa03c2170a9e1622a00c56322514fe604980970a814226844907b0876373232ac6550cc14f9633e867f025949861c680d701b20ea49304f0381e23c0a9eccb870c862e229e9c72d0de947168e5855b09aa471401a41a3806a068c8f353c18ace465a993d3271c754eb61ad8ad0a75319343195337854e4cda9c5c093012a0e129aec09726b94e161058380a70315342c7537f8d9a408a9bac57d0a7d4d7e073935ea6e30c3c18a8632a2e3038c8b8535f81aa0cfa753c0451d4d4ba601792e8a6bb0f8401a535b8222055a9aac33905ed4cee2b1856717b51e063c08350a66f190431953358642195a997c69b26a933de2838cf6a497041492552f788ee12228eecf7d23ba4d520d0c1a10a794a8e2e492d2a38b47140a1838d034604b40b681da9db300ec03c4d859b0a357c76c8f7a824f049c343524ba8a2197a80ed01d208136169258d84a50b0c7c14150978d1e425a13ac68f04e941160339480a03b4114366901ca4970a5c1458d6ca467367480282911f9547162ad84d5006a050c27e51bf8abe23da8d9c0b327ed44de2b38563152d36167da8ed91b091c3e034870ea22b1e3442e4121823e048434351118a321ae2110c221249542c68588fb5052a3612879c55d091d438e8889272a1af09cc87440a7814e0772858c293053a35b280dc39b160d3e1605382f2874b0e94951498984b2262279cc4c10a923132729c259146d18b615384670c59394606980d10751189e2ca86269c0b357c7658f7b1f0e3e444168f2a9a7b0c4c1d44cf387360eba338c85d24e5147e12c869b0a623e249b783430f0e147c3384c4da66a21225e6c699027a1b3a5b6d35f05b12c7e30b86b895ff1a642b784c7270a1b3a57cc20f23852bce87a83cc95df18245884027a7a6009a516ca2d0b69278e20184888b4f1a542d34857834a0e0215dc40109fd04f68d9850c804f009c15d813d0ac61a3c2a3838d10ae151c97b485795e6131c42b49238c7e278a42bc0cf0d5914ae26080cf907220dc3f39093019e14aa36ac63b04aa34f2297c0fd226914863478856827b18ec013852f0575009e0138f5b057614842ba813d0daa2f3457c8b1f16ed1b5631d868f0b2a397c7c286698a9a2a3a09ed1f3167e165455a863f0d1e0e345848669231e04f49c0839506fe1ea48918c9906ba3132334cb09165a2cd425f9357071a4dd2308d1b126762172290c52126b90fcea068836804f1b5415d868f004e156c491857507e62be45688ac50c760f0c57f43f38c7e096433485951e724bd45ad840307e61222013c2bb004e184457c8ae715de18ec2a68f3e8c234f042a686108dab0aec5b68923156a2c5c584863f0da92db615d8027165a15349e08ab4804f0e340d2855712b64a1401348e5a66e36ea334c66911ca2dda57fc669260d278e12c8831100643dc1ab8351025e19b49b884fe857743b415d492389a24d72409c63b27591b561e191c48cd31a4c34a8b6c8c23151c80d83c3171d0b5e99785308577447c9e6938b05762aec57f859527a6447c2a6838d05ae2bec26085630c22064c95287e9159618a61a1869b104118461c08acb072a0d0c34d93b722510b5e88f854d071a0694565935d15ea12f42b3937485774f4c16b938b0a9a447c9e6838d057618445f28563103e212442d9105254a064c1c08b7f072a44a2308c595223e4f342a6838d035a184412c86c3109220cc3c39105100a18a4153935b16f20d0c34d90d706a918a612c854d106620146dd83f907ea0fdc4248815220a1b0c3c387710b2a3d243148d6305a61914078809f0dfe1c2439587a70f9e11a425d8563254a445492783568c23447c9e6838d035a2c3c5a086110326248a308c56307020e141ca82a722521b5442d864121621f4c7d1935316510aee1c681a5070a1ea485390e3246606941c6838504920e041d3855721e60aec23985410a4319dc89142d7a23e4f341c68e5105ae2bfc57d859519e6148457a42d79ca2447c9c5854d279a1b0c3c3861106824ea42a689e310924414952819309820e342ca90a10aba33cc729869b0c460b5c5874611a23e4f349c5854d0d861e1c9d4838d223e4e2c9e68e510a9a212440a881f10b644dc4198805220a1b0c3b881ad0cd2064c9528b41174609647028dbb07ee0fe430882a706fe0e548d88bda8c2309649bf8d6305a61844078809f0e02204a334d11f271639449e6854d071a0e14153881f10b60e041ca91b10aba2f6c2b186f10cd20b5c8df4e51a23e4e2c2a693cd071a) (ReplayFast.packedGroup 6 0x21ac1c48145035623149ee83810efa1e1c3419093108644b435486410c0a494a2fcc39f28aa0a7c07080dd0afa17e43c889ab098e1a6414f812f128e0d0c9ee877d2126441437186cf211e1644310864108ce18c44dd47918bf23f4434c812f01ba01c4037806d004641ec7f48efb0a0a0fcc3c881ad03563ca48bc872722ca1484995828d19dd1e4634c806f1fd201b477d807120f614141f980dd004605140d58f2903da045c8bc87210e5a065a2fcc699053e01bc4928911098e1e447f4439f81c203742be807100de01b41cf829f10ca1a642fc892520f63fa477d85050f230fcc47d45f989a217e414f879125a117e634c84d10aa614f40c9812f00e201bc036907b1fd23bec28283f3110a17e49f48521068e0c240f992cd248e0e8a442c4d1263e2212432c4d11256242c2a9812f11d6255410b8e07126d17e6982859e873f134400a87912891033e49c85f9019e2194499829f10ea1a3403088a112e225344c7851b0a9a12fc217850b0fc61f8443087f70da61b3c2c48587073a0e7c24d8219226925ee28a92d092e324cc14f80cf0bf2219407080dd0afa25c44acc0df01ba01bc4a383a912b125c6070893901ba15f4499829f019e17e4432892510ea1a3406f806d00d625344c7854d128e0ea41cd947d26de369c7758f9f28260a4417e894f892e21624a6c5f9019e24cc14f893925a21454450c0e101ba15f414f88650cfa01bc036897b1fd23bec4c7948910c21fe4a03931f114124e60678933053e2682499c5f9019e219406f80dd00e201bc2b389a10d460ea4a1f899b07360054a248519203e415c7e786b30b8a417a432c96112660a7a067c5f910ca033c499c56712a921964329455019d21960678865042e157c2b3893890cb033c2af88650a9e24cc49cc67d125524ce2b380ce92574d0444848658d1a1ab442187a5076a21043fc858f01fe01841d882ff03ee126433e855f10721ce4432801522692196981886491fb1ab442087f9106e1f7441c87e70a8e131c97f908f0b0e143404584952325033e34686ad106e424c47e80cf1b6e23ea067c0e1130203742be868d0d5a21043fc88fd280e00542fc867f0cfa25344988885125624cc2a684bf071a4d040678938929b23f43468a330d59132e08884cb0a1924ae036806b0a2a4c7c85c888503120d0c72748fd930217e4346867d00da01ac47e892b129a0d0c4b8894f0a2a4c7c85c913d27d125c635386ad10721f4c036806b1a9e20740978970930317e434686ad10821fe4353867d00da01ac485893706864fa4097936712fa3f7c4b8c20f243921ae435895492cf0694481c38d07011a9623386308bf3259c07080dd0afa519448185f90d4e0eac346806b00c2008c00b89711d7a146c35285bd0d5a20dc42090930ff2148413a947b08aa26044388e9b12f926061d5868d0cfe1c944c08547098e0e240674ebda90e24cca47893692e3038406e857d0cfa524c96180e101ba15f4353868d00de01b403580150d5a09d42908971107220dc420830d072a151c26392ff0fce1f743fc8ebd211e143428585870d4a24c42de835d0dce35e2a49d4930a2a00544b55493926e521ea488520a63f156c98f496792ce154ca43549180de01b47f4835d1df5259ea3289030bf21a9c038806f0d4a524c4b3949104e9524e35386a500e201bca47801504ea25aca48c6411c05523e35386a50b7a0eac34686ad0e4b12fc2a68839106e21043e990930fba1fe45de8d4f21ce44ec896850b0b0e162409b83d103d2129407e821b0e4a106a6eac07100d636f42e48dd4a91b04dc9ee54878ce650c2432d34110c94d9e00a92c312d53fae09b812f12fa145460f4fd7897e142a481c5f91216038406e857d0ace240c03780711fba01b4779852106ba23ea481c90b0ace038406e857d0bf21a9c037806d00d6521c7f48d791dae240c7f588f7094a01bc0358d79201211547f28fd70d4a03e42de92d29207242c28286a70bfa10ec481890b0ace14549b38906a90f1a3447d83f3097e1414a438906a917190413a548780da3bec28a9008a01b172480643f38a420d741f9945aa5df01b41ae8ee68bf34bbc49285f912155206036806b025e04dc0c38223114151be09b8139235703d410d91ab00f1511e41a8d78a5df511ca3789a1131e12fc2a6887507561a3407080dd00de01ac0308023002e15f4a219481135625ec28d842f26ce115497786d30d9e0c3474d87f50fee1f4c3f387e11a9e4a94a0e850d0a1604e40f6849d291235e47f280f922b94bbe2a6806d00d6216c43087d30fce1fe46a792a50b1204bc09b8193041e22840c383910aba4bba4bdc4bf0a9a01c4037806d00d63fa477d948910b621843e98bbd09ce25ec1f8845ea903511ca37944301c203742be898f134219f4037806d29023fa477d948729131a34369835d128d5206a23946f2886038406e857d1342263c25f887507561a3433e806b00c2008c00b851b26ce1154a4386d30d9e3a6ca4087f49d370c342a685870b12126c07e81e901961fec3a386f3043606b409b814b1a2620d474d548790b652063e98d4f026e4d0445053678a9a01c4035947b10b61f4c9b384e6a8f71a34038806f0d9e19042fa86a4a8df519414f54678aae49d2a32d4550ce6518e2aa9430a8ab159c2b18994a8970054a245447a88e0a7c2b386730ac6)))) (q (q (ReplayFast.packedGroup 6 0x46c42b3813c946f1b241794a3380ba13ea516d0e7133712fc87d49798b3a4ea24bac99b12ea25e24ddc777065526ae32692d493431b1c36281da933706d44bc4995894a364a4c7c0ed00f526160f480fd0e2926062ac850092fb51e4a0b497b8aa2207a4bcce0d035e37fa4bac1b31dfd25c65308259149d25ae12b8255155525869ff80e8926f00f449b4959853a01fa4aac03d00f1253e08b8156929b432478c49478722077249ec1e7235524e628e81aa865347ec1944937852e01da499c3d9093a106a498c03900f124ae725886e924b090418b917c922312a41f3842c921700340098268920f129c24d858691f70194033836489931c8c36f84c926b523ae23d92e6919f0c7c14348c5946e199451648bb81ee45bc03d48a18ac230da448c83728b5221624a84ba90eb153c9fe4871a76e1b4a435c559092120a641485ca90d3204442f47638c824c3a11bc2370ec60ab2432c595100a206ca1685b4905b0e3c8fe479180be4d72392d42526511c3e34d91dc8c430bf469746058d363c0489442bd857a0acc01343f380c6482a1eed14705090ee62f092bc873f03fc19584bb0f9e1dea14fc03b022606bc07a819927a601e2135c3e721c24dec119c59d0859061e24e83d908310546091874282730ee436540e19ba24b6c42240dd8aa631aa067cfc706ba407a030c0f700f5005e14692c8802b038406e857d0466054400b801528b620dc84991b10ace09d4186900910d221043fc87dd10721f4c349806f00d6018428a89070a9a12fc6a790e7103a161c286850b0996079c07e849723361b9437b83f3288d0056067823302a2005c09c826b28b60054353856704ea19040c383ab06d509ae135823302a2005c09c80e101ba15f40be81830ace522c00a806f00da01ac2b38275053e3b5c7a18d7904de39d214fc07100da17246ea8f6f1de63a8c137c0f5108a00ec695426b819e08cc0a8801728b620dc84980150d26038406e857d00e201b41a18567236246ec13a8641030e09ac1ae85c91de509ae038806f00da3f7476b85c70a0a1b8a0c3c5670d2601c40378725030e22ec4ba85fb0b3a16444bc863b1cbd061e038806f0a2a380c4c24139a8b620dc84980e101ba15f409c80e101ba15f400a807100de159c13a90351f921904806893d1c0624c209cc06f0ace1e448d8401782a2242c00b812f265220e43bf93dd126d04ce2ce9314802f08cc0a8890b002e255499488430f4a00544b5887100e201bc036806b00c214544be854d1c1204cc09c81870ada15ac43583b1212e0ebc10c83010f62466c8cc86f700f2346c7588d24830f4ca441b90931b6e24da00bc0cf04660544485801512d621c407080dd0afa01ac0308023002e0eac1358515030e25f44ca932904ea148441c88410fa61fe41ad83f11d3509ae00a896b01c203742be9455030f14544be854d04d6061c038806f097a1a042fb899b126e164c54f426b8d1e17f435488390fa6061c25e84e91fd622442ab822307223d120c3ce091fd624aa0a8c1510c4226820a8c23301c203742be8151030e0a7c492894702fa04bc416854d0e1e23b4137835d2871061e119839f2885054611980e101ba15f40c3801502a20a7c28c944882a3060c06f80dd00e201bc036806b00c2510c43a892525a21a6428a898f0a9a1814137815112c209ac4a3839b26de51f41d4941305160bf482c894f1b4d09ae4ac896082a315341378875002a01c4037806b00c20eac4a388cf02a605441ae8d7928de39d20a8c151068612fc2a68cf511da04e4135426f897e1a64038806f00da01ac2868bcd1a5a3b5c77987df094a172407a87d325a6439a135c153235636f46bc81530d320d74137826b2362504c42d80fd092e20ac1ee91728c0b355c72d8f431ede3b1c01d81330c09061e11980e101ba15f4036806b030e083c3109443124a1c3c416c97b131d1c3e34c887500c2153425f85890fea1fdc3e987e121ce353c286850b0092520426589610c0a2562310c233053e0e7e28c944a84670e7c07080dd0afa01c4037806d0c421a3c994883721261c3c2b391b120f63fa477d8eb329220c24282900d022207cc0aa823324fd1c3e310839f01c203742be890b0e1e515460f897d0a9a00544b5932910721f4c038806b1c123fac22f83f109ce12f4495470f802a01c4037806d20f63fa477d8eb304ea148480684a5083a04440f987b321aa055a310c39f01c203742be80cf0c42268400a90ff12d51886038806f00da01ac03085670d320a7c7e8907b1fd23bec7598875007614140888189041e18144c78c1f1356151c2c487f50fe61f9c8498233211e475c8d883d924f64762302c5050d32159c2a685890fea1fcc3e990930466439c8d883d124f64b322fcc1a50d0a0e021cfc12f01c203742be806f00da008c00b8025073e052c0d685f90ace3f4414f8fe91df6411c0ba80151eee03d43029491061220b495f90191f62097c16182e9109638e2302c5670a4223b44c745f9873e04bc067890b12fa17e42b6856b229a510c8a280df01ba01c4037806b0c0a05d400a8937075221ac4628f6120ae3f3c6d2826f01ea1c3a302c0df01ba0ea4435901e8bf3153414f8e0913410e7e067839f28aa0a7c2fc890b134224dc30286208f234bbc7e44621825e44ec749885a8c0b24dc347812f01ba01c40378023072a) (q (ReplayFast.packedGroup 6 0x19e4363833b137e26d424682f50c5e4a5c2568ceb244133b631786790d8e01c425880e919d733d40df49bf9996110c5fe8cc9030a32ca4dac6c50d16017c24683e1081100460088418935f26bc7ce8fcb051a36724d7c9af052a0a3c6af49af9ef60a6c6b649a79a9624944bc4999893250ca4c9d0dd04060dfa4b0d0b12465252e31f83f7275923562a6854f13951aee68386bb1a2a0a4473b46bb8d760a4c68248bf91aa258445f894b11aa258445f8d5c92fb2a14529496191aa0a6414d828f1ad5252e1498d5a9253131c28548f5a6e2194432e48ef8d324bf2469c1172429231e08488a980a60212452c43d20ed189600e803308110086010860b115e008430588a5115218942a385ff2556025431d863f11ea25e447748a58122006404a802b04ca21361c582f48c4b189442648798ace142a426c0210c16231a2bdc097012a024c1c183870d921a142a0425f826e35e2119c97d1b6d0086a05802104be036c01682330f85097e12f857b0c4b155406bc0db01ae025c04993748af726fc06d80d7135e15ec4c984c10ac6213443c88d3114a264c04b8029003202540498383070a24a40a5894b072a0d0409b869b10e2189475448d3914a02440148019012a024c7878e230366052c73d4879812e02449fb484d812e0244364848c84bf008406d802d04be10b235dc295053a39aa12fc02101b6025c048910125ca122a06cc67f0d0617c204dc54f1e19008604d884d11a6036406b85fd0d76097c45b88b312ca21e401083a90736024404a8093070e380433f81830d71008609788b3116e008406b80db019a03644b085fd115e0d0c1a9877d21261e2493990e90c82170c2fa88ca92cb00b400c926084bf008406b80db019a03644b088d3003200ac1d48d71067e097c45f46bb81ae03644698095012617f41d486bb0cfe0e1a469c0d701b217f404a80931a4a230433f89a6917f0a5414e829b1ef1147e07693bc8137026c28f884d91a626e406d80d901ae00840668095012617f44b087c50cfe34da28fc0cd003217f404291210a324fd47ef865a833737742d78de88137026c45f80d901ae17f44b2819b0b8a26e44a0899919d626d431d8595109a1a1428f83a9134f0da435d451f9236025404983831ae2349436488ef12ba4fe428f89a699d7025c04a86349333036406d80d7012a024c4cc419b81b2036c06b80950126066c4ccc6570f861a0c3e2419b81b200ac14180971ae602540cd8d7d0b8218d44da49658cfe213606c80d7012a024c3e2c8c1070d1f0e04b80950c6d066e6b486231af9026e06c80d7012a024c04d819b0cfe23020cdc09b01b2035c04a809303361a0c460419b81b200ac2fe8f62813722fc03480970122021c04a809312ca4f1c6908d8f1d6e213468b8ceb1a3a34b4693852509460f6423483050a4a1f143e187c70eca45ec38a8ec10336026c0078dfa909b35fc9e38d2103e616f403480970122021c04a8093109a370c6808d3f1b06127418289990f5e4664396919b255203bc0d98d5702ea344a4ccc0971b860f6424e802d003217f420d842f086642246d98517081121362de8097005a00642518507109a33b420f841d07a210bc6d6840927922662676c093012e34e408b87b321aa245a426c5bd0122024c42687af0e5a33ec69a8ced022e3b0267dc095012634c408b8cfa9a6b16f44269199094607cc034808701260c146a2919b01e634ea690c5bd012e024c6d08d351b1e34846a28da69b1f036c06b857c9a8b0f6424e85251a8a21326bfc6a30bfa1aea4b2c9651a4a0daa4b2c94b1afe34944b24d7f8736363a692c095012634926b8c0950126473a692c389070533ee04a80931a6234746c1884d244a3b0245fc8bf0b7a0364015917d1ae200647f580951afe0a3c67d919f231133ee04a8d7f01224f4467d48bf8bfa402446986030c02036406b802900560a0c45f8d7102c222cc692835d1b3e46941d448d38c06234a804c8cb01b2006401582831ae20a3c7f5c2651ac13f7e06d80d92202195a71ece3d06a93f76305825708e13f4631d93649417153c5054fcf87160b7c1898385040603a27c7c54d144d34be3058d2e9cab153c72a4f81806a06a48f3448f880211dc2474131868e04c41a94ca58d16329492d8ca699a7301c6698cdc9eef476c4124e938882110c21d8cc71d2633327b7c43918fd3d8623a86309e8b19e4363938a9e8704dc4e24cd38872334a794c439199d3c66470866d0b6d3c0629c90bc9dff1b142484efb81f203dc6554ef3a3f60cba0acc11102b13bae65a8ed7892e12ea763c695234e3df275ec05f25121022759c2e904c13a8e33683509d370144132823b04c21b1c47390b505e516ce8b385b29d27017c71c4e75845a0bf413e4e5f8e02374272dd22700f9394e2c993c29c9f03e441a4e4b8d121a2c5d88b29026e2872294c63b0a5138e634592169c1319048964e0794aa04dc4e44e038d8a19dc06d93f90aed37fe2ac92749bab1a7c9a54dbd919e352c32e4d9390161df26bcc551221d14d612a8d7a87db0fb429a847e8243048401a4d67856a4372697c2571189346e259940c99eb08149c248d599ea23546b34cf599ea0a441468f8e99eb3e0414b8fba99df00cc0158025003a0e3492c4329926e0a5c1944c6b8d1e18fc7294c378d16154c3654c1f8ac644b209ec4bf0d32) (ReplayFast.packedGroup 6 0x212c60080f9096a1c6498c813f066630346058c1b106a1bf43e784bb0926126424b8c2324a24e4a605c4b50e32300460680f90d16017c13282391826302c613865b0936496c25d8c1d0f9a17248cc86f7182348244134c0b896a1c6402f82650472304c60086c5091a009407c9319027e0cec1998659095a309491d815f1d3a0a5460581e31cfa3062606cc01058603e49de4c01981a3002607c2c32779303638c84b51095300625a89a198420b0c28f4719896a0b0c60880ed277a12d460880ed01121b1c17a80630d8a1a2419d82c3085e26fc30d86591906322c21c849b18fe49442f0848d18e62094254830b0dfe48840f187fa896b0ba44d084b50e3210bc21f8ceb18f91c6605884b500e2268438c82e905be31d4046813f00c61b1434583331802322432c925b1916122424d8307095244d40f192ea980312d403889a10e320ba4048813f024617f4606865b0932346c64344b593421c64174807302461a2c63f8439096a19646448c0f08c230546008c2b186b01540a54c018d16392c3058c00982b04fc16f867903864372607c439092e0ba402c8c0d8d1602cc25d814b0f9a30ac37b8ed8896b26841748c7f0872125c38c82df18ea322c25a84831902188c1ec89b5936a12ea25ac2e905be31d464583070cea18cc4d08c7f0872125c38c808d012204fc1998c7d007e0f446068c81096a01bc9518c72896b12d42559392981b221431189b58f961efc23544b5990e26d463d8e9d037e12d24dac06303ee45724d0c2e919051c6617480f9190504fe1998339027e03d40768c632392303a09fc13f0e3210bc4d082e918fa320c6758f6e934310bc362884b190610e424690c718fd212e21786c5136a124238cc33306720b0c38c8c8323924ef46104719827e048c34582c30e3226846068c691836212c0d681b51a2230d2606c6c50586123460693bd181d303602f8265047208ac012868b05b6340409182c3198e34449de8c1518263024181803b00f21bcc37e875d0f9e0abc2c184bb18a2187461180c7181a431428e829e998f1a2419c82c3035a212c1b58c1698a3160c25d8c23092608140af49a18d16318c63e8c11109606b40da8c2b133301740a54719827e0ba463e8483027e0ba463e805902461a2c640828f00f200ec61580b302950a3e24a9202827f0ccc19c82c307e200fc09f828f05d2320c21f80790dee1f3438c888519011c6617480790de61cac64181230d16160c6438dc10162052c3a18c2b249e31422d3c5c518e50a3e1f88efe827f00fc6318c6d239210fc607813f2595057e363833b243e488404893b2827f506c381412386721a241b5828f024603e465c41238246046c14783390676351c63c815f004600a490f813f00e61a24345818f1a5a32e209fc13f0451057e07281230236310c08e8c571a8e31e41478073004600a401786c50cee0ccc0af820b1d3a32f429e8c67031e1c6465985a7045a0a04648471981ea00c400d868b0812112465a89991971169e147802300520ccc01781230236351c63c811d18ae057c74e8c6701ea310c045803d00c6043c01887190de61be438f86d90b4e245c1e981b1196a32dc60b842d21c20b7c4bc4719906a32e22d3c1ed21aa45ec0ab85610331057e6218cb122fa3244146822d1d9d048e09186790cee057c09683390d120a3c03981f92439048e68a828f1a8e00bc344868b06661c640b68173024645f463389a118ae31e46188c91035e0a344e589c3139a27544e284bf0d42153498385a90b4d1c666a3828f1a2a008c014921f1a4e124c6638c83185600ec67686890e31331e1478d15004600a490f8d270d121a2c6638d2d8a360a3c01e849319db10bc66ed20300f1331e147803d021e345419980230052487c6938031003600bc19d8c491a5a1bcc38f8cc719ba333448b8cdb19da12ac30a8cd50506023c1ec93a319293376258844f0cb5331e24980630d121a2c2048cc70b5e337432c861b19be16f49698ccd095212bc2f08cd519b632540fa830b093d34b6147803100361a24345895523fe10bc4df8c950812186c2f08cc7086a3332693c0f901ea31b40c18cb89a2b0ce4690428f80360cec19c8d15010a0a3c22d8d209a4b1a241b54d218d123c7a147c33b0036345404283390cea19cc344828f1a3a17dc2288f1e9a3b00bc140428f867234141478333005e0a0c19c8d1d0d120dac65a85c51921347632d803118bd0a3e32d8031051e317e258842c851f34546a3828f18be061463c4c5f9a8e3214147c33b1a2a0a3c00d808508ae06142d78cb2851f0ccc01782830676345462f828f199d317e0b78cba851f1a2468e8c4b0cb6008c014850719c2325c86090bf040a08b41478cc31d9e317a68ecbdf0c162a6268bc1831805345619c8d078d120dac5fc4ced804600a433c867721820824102812c99a7473425d4c019c0e2a024dfc33b085e26fc6838cd319ba331c666843b11523002669cd150042334c68389bf085e1b14363833b0666196c6008cc71d2633ac17a8ced091934564df8cdc9a0f26fc683844119b9344e25388589a0f26fc6698c009a0b1a241b58cbe9a0300cc00f945c99f71c044124cd3937e33640c28cb8937f26fc21e843f19c6301c0c28cbe937f10bc4df88e719a633ac665844317f933ae02c8e3899a7334c21b844317fd26fe32d842f0d8a))) (q (ReplayFast.packedGroup 6 0x264e18e8c8b1bbd179614b8a42824f02342f68deb00d2176c6fa80eb01aa034406980cd024e33a40838d731bde376c6f1849705f60b1414c899322bd049e2f68deb0bb637d4075803d08760a6c03d86f30df6049c3bc8de306cf0bec162832a824f37bc0938497093637ac2f68df6824f042c6ed8def01d60354068803d0b7a02346048dad1bd60d9c4df83071bee17942f581271b86375a093c161024a049a4dfc06310b21fec4df8dd69b5b37bc06a803d0bc237d42218d150b7a093437991771b4e377c2f08df503364b946f84da7845e0c0c146827c9b4337bc6d380eb021233a46f7810b1bb636846ef80d31c0237ac6d682829c03042c6ed810919d237bc07580d501a21abc6e1c5071b6715f46f94dad806603542164da7892a125c6f689111bd5368604681e706060a3442c8e7d0932126c6f28de71be637dc6cfc3bb1b51367617d82c50559127e2838d2682d307d40f58dd71bb605a424f8ce89b1f45d484d82891bd616f42ed841d087637d26c1c20b0af935fe8ac8ddc9afb042422986629af319646fa4d7380d604240744d6b83d20bfc3fd4d69811a0c148cd4d5da5ba355e24b84991bd6303c6f9499383ce264c6eb4d458cb237da69fc5e911b534ee6f98d39996e34d62c18dda893f341c0348de301fe0a5c01e807b0de634d46ef82fd184e37dc25984ad1be637b424f89a183ea07c44d08dd69a6b341c6f180ff052e00f403d86fb0ef21bcc8ba8d350b7a34dc6fb84b3095a37cc6f681870a0e375c0b68df09a6f378c14b80ff06020a2419582c51bc134d69068ded095a0f3c6fb4d31820e4b746748d07052e00f468a4d2d87763792693c1611bad34962c18df29a4312c432d4d17884a0354042498da17e263268ac0f900f5341e21c877b996e33a22b4c2c524910f3e21c84a5104e483420e877b1bda15a41e78df299db10bc21b8cec8ecf0c1c3b34d018d9a379a67dc4ab07d933b68638dea99bf45e46ec4cc7811a4fba65bc17f1bc932766f78c8b984e320662b8ce898d306146f84c579be231460c28de4984f03fc1858291184b10e44ca482385160b144114c238a724382610c49b1bdd30762e18293182e306e046808b1bc230661bd8dd8982f0bf403382690e26457c11582310fe20b0c6f0864b06da0dec30e8377214d3056000800b258d304e04784950e15303e0ff84af0af91ef603f8ce882a348646eb40c5981203146f381ef03e637646eb912302a1031625580b9018a4cd430e862f097637848b687ca879f125c3de8301092e192c30e8c0f03c630241e790c50aaa14e46ec81ef03ca379c6ed831d02720ea2606cbef1bc91dee006830101fe125c0349134865b0c0407f849700d210dc3bd8c0d1dc20a74149829919d237946ef8ddd02fe45646ed8de703d20cb49b4800d22690cb63bd8c0d1dc20a646ee829d19d237940bf8ddb0526377c8ac8de703d203fc180832d0586125c03487b523321fc48cd8ed5011a18743d48de0981b303414e8293053233a46f28ddf1bba05fc8ac8ddb075a379a606c5c1086e125c6068c0f883646646074c0d886e125c6068c0f8f9a4f12606c3d11bd2004c003830101fe1dec19582c30b8210dc24b86f70e9e01ec13e8ce91bbe014c91c8ddd058a37843d4861d1daa1ef63de87c927891dee21b84970ef61f3c9e24c0b9bca05cc6f84c01892e37ba5f7c16b1bb626fe0f289a1a31e37624c9c16f1bc923f634988fc8ba3175c2e84975889622aa425d29126b23fba3afc75f1d6a36c23afc431086a37123a6c97527d51c661c589928e132e545098137163906862ab81a0824703e49338884809b048c026870917de345c0918bf90e130134384817f030a31ba384c04d18ce060465d404d82460ce4683804d02f63482026c3390d120dac61882c3009a305c0918d071972399438487cf01de1a241b5868b1a42146c228842f1dd5013619c868906d630c40918d0700d60cec16f82e911ce013464e8c79011a08bc0238d2102e2114422b8c430e3232e465a8cb300ca079c0888cb101fa125c1e8830522e51cc602984908e330614042845b0cb61c6465c858319791c6685f820b1c0512d625892850bda00cc216421d82e62fe20e6c45b1975057e08886e482471a2419c836b024504fe7948cd882471a2c09184b502be073416f813f06660ce41618c9d045e30c438c81ad0386087462b8113075232c46fd8731254d1c660af833b06721c640fd82288e331a2c09184b502be073416f8c9d027e0cec19c8073031a08bc0468063058632e4693822903c607fc0fe8cbd19621264182875f1bf507360e68c3482bf319c07a813f096a0b7c64e822f00c61c6414d828d197e324432c806f1972330424d815f0de6255441a842f08721d34659415f860e0234161875d0ff60abc0f181eb0c46057c65e84ab196d1c6663380f5027e12d401e80770dfa1f3c38c8cb3090632dc65c8495097610bc21c874d99d632d238cc5af197e196465c8cc1087e47da25ac339096a349460b44b58e3203e425a8c0e8e33268425ac6c7027e093417a8689058610bc4df86590c3616f425a8c2119be1c644928c948e330a34a2b8cfb0e9912d6344842f137e186c32c86c7027e093417a833901f210e425a871923fe2494344836b19211c661618f76896b16f46138c1d0bc2304c14691ff22d2515a09fc4b50e32) (q (ReplayFast.packedGroup 6 0x34a4046808f1bc237b4187823b095237746b98ce9051a09f48bb86f323fd34a6185806509361134115812723361d3c13f835d1bca379c189858c804b00ac01281f503ce07cc6f98ddb1bce12bc74e43e5889a302441a8de907ca01e42178439088637ac6fa85e10851304624d830d233520f66f381f31bae07a40b58dda80c30a4403047558962049c18a8d730032008441e8df480fb1d548bb87b70de6106c003807c90a326842528307011a214460885c91a27352c6ef4c11811a0c1c2528069089a1c543db87fb0de610e4608485180d2113438a87b70ff61bcc21c85bd18210fb604682c522bd09c694983e707be122a093cc81024e37bc4288deb01ca10fc6948df0824f37bc22688511bd6049c6ef82710936126424a8df71be637b4104820b040a0f9c6eb8de71bb20d741f68ce91a2645e414a90d51bea1be44ba8d25906a37a21f6cdef04e212546f688511bd637c422890c684e337bc1f68ddb04e2379c1058d2484e337bc22682711a5633a41f68ddb1af236846eb4d79824e377c0338def089a35e40f1830923361d3c1ae827f001e1b926bcc8511bd603940478ded07ce337c2124d2b9bde11340938ddf1af2022c00080091bb208041018dd71bce34ac9664d7987da376c6f7844d024e377c6bc8df5052a344c6924d79824e377c6bc8df71c0635e46fb8def089a09c40938ddf03c61c2c1488e009af337bc22688511bd6049c6ef806703c60394185919b0dee20d46f4877b87be4a0a1f6cdef089a049c6ef81e303f607e40fe83ed1bad113607c80fd0ef509c62de88511bd609c4674844d19bf11446f8444d90a237ac072842a84e316f44288deb1bde049c6ef806703c609c466f876d1bda023c89a4271824e377c184827904e2379c6bc844c99bf16f46f888511bd6049c6ef81e3089e11246fa8de9052a00fc1f9808f19bd34d669a8df29cd710c495048519bde21446eb81fb1bb636861048d2490a337bc24b81271bbe078c4288ddb01fa36842838df3041608141f6cde71bb24de4184835d07d936866f788511bb6125c07e86af190121466f78497024e377c65b81f903fe07f46748dd91be6379c07c850710a135e68b5807e9a534b946f44d13824e377c0f182090416375c73e8de699bf24446f645eb888617aa49bc0fb01ee1dee3bd8dda90b303dc49b444d840e080c66f8dd6824f320442c812703f6376c07a8063041237cc1038de7089a078c03b86f7124a37846b48c69893237ba42cc0e3007a0ca2093cc57024d066e2f08282824f375c093819a8bd712641f9419b8336344a106c6cd1bed066e6ed81fd03f2090c1208386824f33a422680f5033637dc6898239048237746f0803d00ee1bcc37d871f0ef2049c6f3820d1a5235e2093c1e30406049c9bc81568337066c226cc5701c60a1c2268df50bb637dc2f58dd7040e082471c8de68bd711346fa80e322fa08e46ee8de50bd6184c1b545eb99d2379414b8de3078a0eec2f58dda889b3684674419b8c820344071917d124a0a1c11c8de11bba02341838859089a066c6744859924a3784183808d01c645f411c8ddd050e37946348ce9041a21646fa84a50bc237aa2f5c20d1bea33a407a8de703c6038c0318d51124a0a1c6ee8de10bc2176c6f58df7094a35a437b8955087237ba1f6c08b0dc9083667480e3041a0a6c194cd511bb90836194820d1bee33a407a8de703c6039407180631812455c6ee803d119e45f449280770b7a17ac2f6822b1bc21bcc37b91471bd60c146b4875d25c2128c6f68df307da18741584329841a37dc0718de319d20a746f383ad05fe03d46a88ddd007a0ca416182c51bc2090484d8289058237ac2de862f25c237b2106cce901ea379c1068dd9040a38e63668df298a32164370c925011a3782106cc5103c633a4045820d1bd61704252843b0dc23686689829b04723772106c20f029a064c106808b18a203943208ce91812344c0198245047209046ee842d053617bc42c9147094236846f64d1381c645f2628c0e3060e3784120917c987b09a43fd800528d9304e1858295095e12a46f98def1bda110c07c856d182523060178e22889b07f41058ddb1a2637ca0cdc239003a02144608deb0bc211340cd8df491830074042842f048237846fb8307011a08e418e802f0b7a1294460841d187a388c6eb4c3d996e376c0f38c3d01fa37ba460c02f1c46375c6288507041637ca0a7c2411bc2023411c8ddd1bae38e418e85071be6082c11585bd18a223046f6814f1bdd23061208243063a082c86d85391181368631983ec98a337746eb8df10a0e37cc115802b004a03a42558def1bda053c4c6cc5119d1053e1ec8069007a483437387af029e1b72093c2411bc208e46ee802b004a36842f68127131a37aa6d0c2411bc208e46ee80330056009462f8deb0a0e37cc25990bf1b4249140864e398482378411c8ddd006600ac01283071bee38e485f8df30a0e37ac725c5ed18bd38e61838df705f6378c0938da09c47081c0b04e0782aa37c40f381831bb5380e17e8e018cb2378a6e1c42f0882109c1ef8de89af335e46f14dad8b7a26fe6f783171bc202341888de3063e37dc03282f901ce038c07f849b0e2a1c343cc872d0c96188c3668ded1be615fc28e85391bb24de40ce415d83e601941ae815d233646a43a7800f04fd0576004800b02b9) (ReplayFast.packedGroup 6 0x379a094c0bb1bee302c6eb81ed011601846f58065017e124c25684b30e2a37b46f98def0f6e0f64283846d0831030e49b80bb1bee02e46ef8c0b1bae07b40308deb017e043c09380e706420c6c6f38de106ba1ccc094819d0946147406140bb8172377c0308deb04e2083405c8ddf1816375c1898de706ba1cd405d420d8e6a01846f580b91bbe0834138cc9d1bc508366058dd70172377c05d8de506ba379c096c1270b1902ee030812d1bd502e605c802f050902e605c8df50baa176c05d412d894a04a66058dd7011607b406cc10f017e1b9205dc0611bd637dc2528c0b1bae07b40458065017e043c018802f024e34746f1893722fa249438680e70e5a067428e863308fe37b476080c28173302c03081930bfa02e418f83a281734f9406c85f10d0204b2030c27119d204a42de80611816375c05f8031004600a41068ddf06ba379c05d80b903ea079c0f68df31bb63764257837b1d3a37846f18231052209f48bb86f319f902ee6058dd700c208346ef8de506ba379c1388ce9017604a42de80bf024e108423784bb8b1a378a237c27119d202ec09485bd017e00c449b829108de12c4212842f182a1c2a237c0bf126e02ec09485bd04e233a41488cc71bc2302c6eb806106ba379c6fb8c1701163062210c3130632378c6f089370522331a106c02f050224948be8de31bc20c7449b820d1bcd09c609485bd00c2302c6eb802f196e376c0f3842104e2379a210c46f1816375c65b8ddb03ce02ec09480230052049c21084531afa37bc6fa80e9089a0c84189831d1bee378c60e8dde88df00c400d8d16817711bc05d8de688df031c09485bd00c2302c6eb802f04e30d746ef89bf22f902ee05d8ce90926008c014812704e203a4190879684e335f41388def093237ca05dc0bb092604a4014802f024e12ec069846f1bea0a7414a8de32436377a25dd17d1bbe0a546fa846f8bb21e5a05dc46f0176124c0188cfc88df01cc249812900c2302c6eb86f322ee37bc24d84991aae37dc6f9846f0bb2377c6fa835d052a12ec6f38de51b3e043225dc1290b7a01846058dd70046049c1ae91891bce4df46f04129806204a421643b9889a12ea135c37b1bc104a66f7844d1816375c0328493095e37cc0fa80bf095237b404787fb0de600c42148df1089211446f4883519d1018603084af1be6302c6eb849303ea37bc226810f017e12a46f6808f0dc901860188425085e09ac86a86f919be33a40308ddf0252378c6f78937106a25646f483b91be911be24d846f1bed04a60178129062215ca030ccdf19d209ac86a86f90e4e459421780bf00c215c46f180bb025115c621780bf0ae20a546fa844b1a4a37ba2b8c57100f5018614880610ae3001413d426b9816375c13581f50bde37ca135cc0b1bae043c0aa412b8bda1982094cc0b1bae019405f803102520c44189830f1bbe379c6f081f3011a15c439a919a8253302c6eb80bf021e00c40118029024e30240748d7301d6042c6f78ce91bb6079c0aa86e521aa022c00086f91bb201e4094812b085e110c8618df4841b09ac6f1820d1a3a377a2b9cc211bee17b414143a3805e45f2106c20d1816375c1ae823104d6378c0f9808d00ca02fc01880290ae21d848cd82b10c3a19146fb83150eaa195c67485d91bea23043a9426b9816375c0f9808d00ca02fc01883a31bda09ac6ef835d041a15c48cd84951bdd09ae135820d895e12c41068df284d730241358dd9025204ac2bf8d2a874709ac6ec812b025200c460484a9074634a46ef43a3895209ac6ec8c0b1bae07cc0468065017e043c018823106ba15c43b0879323360ac415683a30c3a0c9461191611be61d442b990d5288115c63a7926b1a3109ae0878c0b1bae07cc69c819d017e023428e85e704d6377c1ae85711be600c421685bd1a321d44607879525ae376a2f3c4af095237cc2928dec84d702fc6058dd703e60194153826b274e1fc40188d3b1bee34ac2de85e726f637b4311864a84d700c4249826b1a7717b4216426b892637dc250826b1bd934e66058dd703e6023403280bf22f6032c3998ddf092600c421685ed0f2f30846fb47338e661e5c3b2872f0e9e08c41ae8dfb04f60c9492a4d2b806210b2694c57f085933f603f842f084932066f685bd12212656683899519d1317e2558dec9183049c14982951bc635cc6744735889a37ba2f7c1270af915fe2f385ef0d0d02fe17c802f22fa02fa237c0311c9511b621c8c80818715fc6f940bf85f2008c014802f024e377c17e83031bc6378405f80c3243e0b02061cddf0612379c05f80c31b0637ca061cddf060637841858df70c5e37b430e83091bce0dec6ec80c9021e149476087350f8e11b205fcddf061637dc2568ded096237ac1ec84b31be6008c1818de105fa378c1848de70192030c05f810f0062006c01491cb06f60db46ec85251d821cbc39a87c708de187467e8ddd045a1b7c01e8c808bd700cc216891118be10a42578ded1bee023c6948ddf19da09046f08307047237746f9844d1bea34ec674829b007a17ac0fa81f71bae23046f34d29895e37cc6768df5182634e46744c138b86304a676c44f1be11f263118de0804b00bc0938d27093611342de8065004a34a46ef82410bc237846fa808d060e1c4c3fd87f10f92192c3118ded19da12ea694c025089a08ac01581270616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1134016848125a637a20cdc30f1d0505a66f5802d004a37d40b486c9041a19646fb8def033609046ef42998f5a48320cdc2c30926315c674830b04d60a346ee82db1bc22144118819a84d7315c674844d18490906492915705e90836012802d1bea19646fb8c5719d237bc21c844d26be124c031820d1bbe09846ee8de5078a0eec6ed8de703d224946f089550dee35a2106cc5719d20c2c6f283c50776376c6f381e90dce37b42558e3882d337ac604820d02d24d7a106c2c3004a00b42498df518ae33a460486591bee37bc36582dd05ce37846ee822f10a2066e3b38df30c46317a0b4d2b51bc9057621c8d14824710fc091402d9bde00946fa802d0cb237dc06f8ddf0b9237ac2de81690eda37b4250808f00e20c2c62b8ce900c6049c226815d061e488419f84af05b637cc6ee828d007a37c48c181eb03ea376c0b68dd682bb11340128df50cb237dc06f8ddf0b9237ac2de81690eda37b462b8ce91bc205748a88de882bb12840ae4169804a33b46fa415d87a6188c23587c10dee20d2016c0df1bbe16f40128df50cb20cd46fb85c91bd633b4093802d095e37cc6968d00825b1d2437d402d80e203a4016842681bf16f46a54025804a16f468980250042049c2e185c51bee37ac18a925e804b3794012815d01be04b20aecc5719d201bc6ef829500da1cd46f383090171009662b8ce9004a0a5414d81691bbd00960ae8df7004217f462b8ce9024e066c0128ddf0bea083491080e91bc21cd4189808d2312379c3a791770de601fc62b8ce9088237a46f88d7518423b6c6f94025833605746fb8021024e486c0128deb1bde11341208168804b124c01184231bde09ac01b8025219d09ae62b8ce91bde110c22692031a29066e0cd8d128483315c674843b007a124c011812725c201ec6f686f3095645d46f9849f0839066e0ae8df718ae33a4093830b041a48846f08735231245dc37982411bd612940cd424198ae33a46e18c570f7908361858c5719d2124c39a819b182637aa0cdc43b0db505760108127062a03a46f78c5719d212b46f684b11bd648343db86fd088611340ae8ddf00f2315c674803d02d3455c6ee415d98ae33a414a807e82a7049c2c18db282a30c048cd4129892e10c4931410f9bd6377c17e8069089a124c0118127191637dc25684b31bda37cc04783d908da26848cd9199093e106206cc3231bee12cc6f98069089a124c11c82411bba378417d816907d903166f18937096212a46fb8ded050608e41208ddd1bc20a643ba40c38bd6066a05fcdf11aea02fc94c8de91222113c01f8ded1bea352c6f1829d024502fe21784431bea178494c40bb852224dc37b807e8173375c0f9815080c30f7c4ba402380c237ac6008def0046030c6ed402381b21cd40308deb196e341c67480230f6e1bf403f402380c237ac18b8ddf1a0e00a401180bb1bee04a46f98d1b1bc6036465b8ce90c4216f46058dd7017e019405c8735041a49dc0c384191bda004c06240d9817637dc18b8ddf025237cc01180290186376c65b8d1b19d20a446f140c3817637dc10687350172302c6eb80bf021e079c3d840bb825237cc05d8735017201846f58c0b1bae02fc0878029024e03646f18def0186376c0f386af19d235cc2558ded011e1ec2061c0c3017604a46f9802301b2378c6f780b91816375c18b8ddf0e6a02fc0308deb0b9205746f38029196e4e4c1df8d0719d212ac9af8eb1051a37b43da8ddd0fe20b6c3e4864a818737bc0308deb062e377c2e487350172302c6eb80bf0186079c6ed8cb7132903660308deb062e32746ef40bb81720c5c6ef80611bd6302c6eb80bf0e6a02ec6fb85c902ba379c1898de3132637ba05dc0b9062e377c6058dd7017e043c190831b1bce37840f9835d245902e639a80611bd6302c6eb83171bbe04a46f980b91bb2043c05d81e702a6376c65b841f19d209c46fb8ded0b920f646f788270f6643547038de481770c5c6ef80611bd610846f380bb06260c846f18c9d1bed02ee1d18c0b1bae0c5c6ef80d91bca10846f380611bd637c403280bf024e466c37b846f04d612ec14880ba84d70c5c6ef80b91bb202fc663826a88df09cc20a807f131910866058dd7062e377c1ae80d981b2302c6eb80bf021e1b941d1c1291be602e46ec80230052049c0478ded095614e486d80e881b304a46f980b91bb2049c07380d9011e21f46f640d9981603646eb4317825237cc1d183171bc20c7c6fb808d017e0c446f189371816375c032831d1bce07cc38a87c70842039c0938576884302e46ec80611bd6147429c88531bd9107e259924484e312ac7804129805e04a46ef917f1bce04a46ef8c0b1bae07d401782851b5a45f2094c0611bd609c46fb85c91816375c28380b91bb202fc094808d016e37840ae837b1bcd04a639a812884e3302c6eb81f500c237ac28380bf021e1cd43d8820d81723764018808d011e37846f684ad0c5e06a423f41299816375c05f81f500c237ac283810f0f61030e978890b083d02e60308deb1816375c05f808b0172378c49b80c31be6128c67b40c380c237ac60080290172378c0618023024e24dc09480e91816375c0f6808b00ca02fc087870d0e5a067428e90da8177061467440b9817637dc05c8ddf1816375c0f6808b00c237ac05f810f0e6a37bc24b8de519ee1b946f9835d1b3e) (ReplayFast.packedGroup 6 0x1f3c0168deb184e36a46fb402d8046302c6eb81e71bb64b741dc80231816375c0f38ddb25ba07d46f98c5719d210fc0168de880db008c6058dd703ce376c96e81f51be603ac62b8ce9106a01fc6f48d071bd600b66ba8df0804b002c6f180031816375c01180eb01aa315c67480630ff6466c8c190450de61d3c002807f04fa10bc20a85bd085637aa005c0030012306c003cc0b1bae008c0858ddb03ce37bc07580d518ae33a403187fb23061bcc01f800b00fd000e0048c0b1bae008c07580d501a6033462b8ce900c60a444608de31bea042c6f78ddb03ce306c3fd919b0de6466441a80251bd2001c00186e504e6209c3bd8dea804b008c07580d518ae33a441a8079001737a421c8df125ca37aa004cc0b1bae008c07580d518ae33a40318de703e6002c6f18def004a377c1ae8e7d052a4afc6fa80091bb900966058dd718ae33a4011800b1bc6042c6ed8de722ae37746288c5719d2455c6ee803d0046352c6058dd71bde07cc075806305360a044928df5048637842ef8d690dee0f92005cc5719d2002c14b8291005a377411c8dde8017008c0758c5719d2302c6eb8de703e6002c73e8dde8017315c674800b001f00f46ee82390046034c8be400b9816375c6f381f318ae33a4031802301d6460c6f38c0b1bae008c069808d0002002c6f0800f1bba08ec01680250de645dc0368d511bbd01b61ae827a805b008c0698c5719d20a448be8dde804b008c0758c5700ee33a2007cc0b1bae379c62b8ce9052e1b846ef835d1161002600487fb23361b94379874f0006003c41a807904fe37a421c85bd257a37aa004c0231bde302c6eb80eb18ae33a404680091bc2055466290d51bd21be441a4023804637ac0368025095e26846f94025804637ac62b8ce9004a00b46ef829100da302c6eb81f31bce049c038937d1bc20bf449b806f0de61bec8bb877923120cac2b485bd058637748a7842c80df37bc0118deb18ae33a4012802d1bbe0a4449b80b900fe37a4217927880db37bc03680231bd600940168ddf05fa315c6748291126e01bc6f4803f087e0fcc60a808f190101be0618de1012a01b40118deb00e200940168ddf05fa315c6748291126e018c09383df00de466c0478ded095203a418d8df7017616f460a842f218d02ee0118deb011e37b4254802d1bbe4af427c85c31be901be0118deb0176109405d80231bd612a46f6808f085216f403740c39bde01b40118deb004a00b46ef82fd18ae33a4148893700c602341188cc7274e466c2de87650dee02e46f483df01761db4a298ded1bee188c15840bb98ae33a4012802d1bbe10bc05d40b9807e10fc68a406f80da00940168ddf05fa315c6748291126e018c61e406d9bde31a46f98025005a377c17e893718ae33a41488c0b0172379c0118deb00e2126c24a8df71bda025c85f40239bde102c012802d1bbe0bf462b8ce9052224dc0938c27021e10e424b8df700de378404a831b01d201b46eb802310ce030a011c1f30046379a037c02d1bbe315c674802505220bf424b893708721b6c2de8c271bee102c087823100de379c99a80bb0c3a1d8415840238046049c60481ed03ea079c6ec8df31bb60dbc36581c5018b14cc0d540c380c647e2037c02d1bbe023424b8c5719d210e401282fd052224dc03191f903e60902016c025005a0c7c8d6402d9bde01bc012832318ae33a4093802d1bea008414e80e9018603146f5832d01b20a0a061cdf5004a0c8c061812b1bd5030e2de8c5719d2110c0128937065a37dc2568ded241a1edc37e8958805b009462b8ce9005a37ac06185bd0bb637dc180812302ba0a5c194415d926e315c674815d006e001c01e88271bba1ed411c87792462098a091cc5719d21bcc8ba83ce818700b46f580250646315c6748127274a377401e829702ba1bec3bc8d3705060364a1a402d8bc2030a012cde3004a37d40b4802d1bbe17846a5402d9bde378c0b48071024e09a4016849b092a37dc6f68315012e03a2016cde3004a37d46a28de3005a048c6f083031bde113462b8ce900c609ac046919b0e9e3464134816900e2008c093819b1bda025c0748313041a379a0cdcde3005a048c6f083031bde113462b8ce900c6066c135c269024637841188de51bc605a4038802d004a37d409380c7107a0c4c1dd80e90cb20cfc04b8df7058637b4311876684d3048c6f0830318ae33a46f28def089a378c0b4802d00c6124c25784a9096237cc6f68df703362fbc0fa8dd68337188c04693d68247315c67481231bca0a346ee8def1bc605a403881272442066c25783c51a69048e6f7844d1bc605a4038802d024e379413592210246124c25784a9096237746f98ded1bee08b4047945706164594173826884d737946f7844d1bc605a4038802d004a37d462b8ce900c6049c6f0808d060646243a79165053209ac0748493095e1c4c6f982e797de51146eb426b9bc2025c465826b1bd90a666f0808d089a315c6748063062a0c4c6fb8de7107a3042135c5d30bb218e46fb86231199048e6f78de302d201c462b8ce9024e488466284a91bd237b401f812282d337ac0168c5719d237bc2268439092e05a414c8dec848330346eb420d86ba349a0b4c169024e025c90d8ddf1bd6315c67480251bea19646fb8def061609ac1468ddd1812083436582e704c1083662b8ce9092e)) (q (ReplayFast.packedGroup 6 0xa2431947c187160ae417947bd812a361a3dac08b2409188621c86208eeb164c12b87748f671a2c93447ad87120dfa3cbd091212a49ca308c1bf0c211e563ca89d50bfe27423cac6030c1628e2090c1eb03ea3b22035c06b009e04823c9c4b30cbd179e1fe85e68ef7023417d919a8bf7198c2468105081d167e2cf854f267d054e31f832504aa054a207c48d081e1222117c22f0bf51dd630185b68ed3131c2b092348177145405d42b185620ec23b3d3cb210d1d960c480850212405228fc69522710a9628f82a48ec33e64801828b1f8d085610a91728ebf00c400f814a8ebb182c79e475581da4a3a0ddc54b03761cec39b90f7220a454a3a9cee91d9616bc76f45f184ae17c23a8c21710e91d262a68a0a8e6b04dc83a4733822239c2393c309060a3eca285d3cb06a904960928e2280e30d340384123898e15bc28540718a2a109403880db0e2e036c342812323951c5e0a0814700690ca634b83288e270bf49b9429f83ca0a7a385c54d21011be634c8768891f154c24746e18aa24c7236dc54f26011b260f78f028d5f0a449cd4665893a33c20aec67502b9191624b8e6a8577156415d463981da24c20ecc33903b1188e01c898e8c23154c99245f581f6348a168c06b05a1068e1c681a28be318ec9a745ef893635ba2f6c63b26a117ae31f8d628bcf155497b45e1871e4d522efc549254917562b38bb28b1b431c246457f8c6218dc2588d808aef0e248f3457384c2099411d8a368ae3016c897456983da253a299c06503e61c4a062c205023a0724062446d8a724312206c31b0c5e4c321f2c75f1d490f3e417903082bb19ec341815c84330c7414342139ffe2ce410983e508da2d1c58d83c31619084e2368b47089a084c2368b4707ca103459c421387ca2c6c10b89f71672084c9a48b268427159c1f28b1b042e27dc109821908da2d1c304939d073a0e6c47e83cf167d10362b3840c8a43159ca09446d8d12448c23644f98fa64c6a265c78d06c111b64fb83e516362ce4586841d8ace46ec48c940687db0df440c91ca87cb0fb420e8b471672159c2368ab90c7e3aec1f293ec883b12ec5a183ed27122ce4593869d082a159c7ad841d166112ee30983692805128620a849f8ace28b2237c63f219a3532236c3ed0d1e1484a1483950bfa20b457c86a8889b470ca2d442d8ac6504a211c33923de4d52210c54f106110365988b39097e1a4c2a6891d12422c6c356881d107220dc42082170432084c3e987890fba1fe44ce90e70a1a142c265858700920f4409d84970e2e45d438f86d90ff604a44228277069251da1f2c5fd26350f3e5a3945b10821fe4308841f166213440a28df907e20f3c1f6907116350f3e304891d124216241f2820f081a0f3a20fc54d177910761fb8a2c87e7085c11943ed8a9e0fb41c889f687db15342a38b31186e2cfa1f5cd4d1a16474a1f2d1c110821fe49ce88f7061a41fc1208589287a26121e7d34515710f0635191448773164c6ea43a38fe2192a1b2ce090cc102fe1c780be865b04dc2a881ba8653166432185cc862f07ac0f4939c862b156427d4313a5d23442187ca43155e2afc1a1812f11be238c18787830efa1d644088789062617f43098adf04ae164c139869f1c7a0a846ea85cf06ca0d8417f80f7094a07cc86b918a86270c3c3c287d90efa1e24097831306d20c5435f4313955e2afc1a1812f159a0c4c18acadb0a2e353c56c4313a202435c56f430f955e1fb455f42f589364192173c54f13b90ac68938360853b153c4ef429b8d2a1aaa14cc25704fd0a564078dd484ff20cc36188050f0e3a8c2da427b8b2219949f9863284d7008c34088ea83c3156c1c681e084d343d40034263a49a18da121c4970d5d090625b856b20fd08e62ed88ce845f0fac212420d8aa23fda0e2c059253901560ee805503b5066e1c78c3682d304740d5415d87d610a206cc25701b20d5a0aac5a30045054e5b685b482a30ae4426414f8c764d32095c64d0265049e328929e8247101c1e0410f8c9a3e8a06cd3df0b6d032604b84ab2721031e1c483c881871b241e440bf86720f1a05dc403130102e61ec8f0880df432c6a9406d81f6457a016c39b2521009615c8636804711ec31b400f8a9e3e3a005c54d2479002607d8150800f0e441e5400381fa4aea000c0011bb6008c6f780d502a5000600080230216378c17d8de1060237dc17e8ddf0192302c6eb8c5719d2000c6f580070de6363c283841f1be5001e011810b1bc6000c6f5800105fe379c17e8ddf1a6235fa001c00105f637841808df705fa426c6ef4001804600046ae8c57000604340114003800230046f580c71816375c01180eb01aa034c0668c5719d230846f78df7093212540018df31bda377c1f38de51b3e379c73e88c1250237d2001cc011bd6315c6748499093637cc6fb85ed017d000600480011bbe000c6058dd7004603ac0698c5719d245f414391591bba0a5c14d8de31bea042c2f08def1bb637ac0a786ae8007000c03686f30eba302c6eb81ed1bb200240008ddf1836001c6f1837b1bc235fc1178d9c800700240008ddf1836008c0758c5719d2018c00791828003000c01180eb0016378c01683ab1de6000c01180eb18ae33a403b806d00020092016c00b1bc6000c0048c0b1bae008c62b8ce9183600940fa81e71be6376c96e806d0dfa) (q (ReplayFast.packedGroup 6 0x234e0488b4283df07bc469457b81f635aa001c1eb00050c162bd8b3e846f0c1411b48e3a3a22ce2316c8e30c5a43ca54fd1c110721dfc4008595177a3bba117c67d045d037606e8b76952f153c51248bb8a9e27623cac18f07fa388a329c54d0a9e288a1fec1910236063a00ac3fd002a17f428a8364896f0bf445d43fd802a194c25b8dc1080a0ff48d985fd285200841c98b0d037e11b454b46ad87362942329c4b70ca6034406a8c568ca71e5432986ac92bf069c4af853f0d0a33d24afc1a70a8121e64fb82db0e311ab62fe9181096e00842fe86ad13ee3202356c68f0d5a20dc8498a9f22b619043688395096e44b42af895f10f12a7e25b838b229212dc0268641153e1b2a4afc1bf034e257c2a14a9f8d1e1ab441b9093225a155443c4a9799ea256a3cac5ff0d4e182c3ca8a5d1fe22a424c7c563245125562ff860b14f5226e2a68b68896f009c25b48798ace2a5a3aec54d0a9e27f2285c50b2121184631f863b1591182628a88c8897312fc43c44b7896e12e4305854f138112e630584b925ea153c4e144b98a9e271225bd3f10c7e182c63443658806278c98b8cde8337154409b888e802b00540cd855b228612da0cdc4b70c12005434585fd03360d943608545286212e21b2c5fd002a182425b819b0d2a4c1c31d85ad1136084a0cdcb5f13f6300431d88492126066c5a4821706ca157c2b1861116b5066e0cd942716b6190460f44b78c12263c0138955096e12e63ae839b0c16026c4e444b78c1633da1ccd09110861e9442087f90d2a444c10b854f072e0e647af858f097212dc8af49559eb60052452c551196d1e5e3be878921d11b562a294308a17210c3d28796802b182c3048a810daa18243058a650d1e1ab441c883710861dfc84987a50a1622946db80150ba922963048aa115de2e2425f8595153d142e30489550a1615444b28a088dab2294304860b131e009c3478a810daa27242a88f3e8f2f1e5c3208fa719e501b684888430f4a1e5c253901119e607ac0364cf78c122992678c17702fa0f22676c54d0a9e27ba674d0930df1337e870845c998f159ca034cc581aa03941144cb7826e44aa4d9c8ed027a3e7c097814d1365327662f840e991718fc4184c5b8b5a1e021b2c81f18b6216c19183648dab2b6c5db86d51505320632a80e898d318ec5264c5f81a24b7a211c38f08452a5e60f8a9698af00842fe89f70cc528ce519803498a30c8c1814c3da846216a329c653229130de29d86c50d0d309e326865a952f182c54b44018ab2309c27e84fb08021c5a613c55909a6135438b84070a0130962be82050a8130862aa8f110a7602943f6430385de0c0c17941c5891207142464c1d809a45c260dc63b042528ce51984fc954318245c14725841603a2285c693260e16ac392444d8a8e1132274c4bf026e142c2744a158716507a4b2d2731eea33ca42bc54d0a9e285202ac1b905b1005641b90931072205c3bf81a50aae25941c68db70abe4d046c58d8d0d0a0a9c233885712b62a840fe885100aa04bc00a93dd042523862b183430d2a500460a939d10b616b447045df8bbe4cb40d7908690cb18ec43245d58ac6175260cc393182f02cc2ae81dc982b158ca424c138ac608ca43dc92510f5303e17990c9060530361c787b2981720046bd48158ffe20548514c0989aa13f2600c54f13f52fbe06990b697572eac52a4bc39efa4f74126812f16d92ef61f88e4d153d2eae12c8a4296db4d147979474968f49c410948e387264752117c6810d0a08ba428c20323e11d6e12a8d4d064a20243ad8850802b005447147bd802a1ef241ac01510691fb600a87ec8ae300542b84717802a1c5a2bbc0150aed15fe00a857e87db00541f64263802a098a064c015019109a600a8268824f00540934791802a1e425a1c0151f9d2cfe00a8f809673005492c4b31802a346a0d1c0150345088600a8220964f00548e24b1b802a4d721d2c01507492bce00a8af2961b00548e549b1802a26c257cc01524412ae600a937c946f00549c34a0b802a3a724fbc015243d26fe00a92ea9343005485f40e9802a03a201ac0150069135600a84d4932b20346ea444d8ac211324c9c2570b260d0c1548bc2931f18fc31d8ae0931b0e4488e4985802a23ac0d4934308f60dec1318635217e029478848818572220401245f9871a17e49b14981871a44624bac68712b30054926495596b22c8450b948d17551bb6376858e8e27100418a4475a30a1c4a0efc015016651d4199833b0aba4d140ef8835236611d425581be929f0f441fd4937897e44aa498c24d113524861458bf2923b154c9b0491987260bba28fc3430a3d242e2c980d8819f033c77248fd8d461af247bcfb70d024d0a112c2971aed029e11280a691c71a143f688cf857e0e12466c05d26250df61be86869183159c87548a58bfa50a2433cf870d6e3e32429d0cb06a619bc79644478b26183422348518c06422a313d36b0c4d21362ae8490907b20f40d981b11cad20f600081af1c2520d6049900e81e303c471480ff1c4903c607880f3200120be71581b51eb9209e21988a4903b41cc83e8431210917d624d85f490330e2c1bf47ed89b2135c01a47bb80a2099226dc4f309b5111e40287bb102216dc223828d0b9d12b601284ad26290c0e02b8264855f08c418182ae8f93168c15b86328f8f) (ReplayFast.packedGroup 6 0x50724c2c47b004a136c3408984866f0ae498884ad066e0e9252dc54f14b52ad62a3854f13c1296e2a38a009137276456085df1589204e409864d261e204c4d584670b3a19347db889b1eb631ac8e088390fce1dfc7d08a5b1d8e51c478d8e3b1489296e4ec8c811581226e409859d0c9a3edc7d191c110721f4c7b48ebb155e2ad49a98f5b1561204e409838f11361ecc19c8a5b1a0e3b1c12686069a0f0ce48e088372126341c68ecb651fe2280252dc38f11360ce48e08837212620fc4088d1d1a0e2cf452d85931baa190415c87c9060534766838b089137443433b86751a45204e8e088391136207c68e8813118934767ad8cec9137470441c877f0c7e226c68e8ec728e24f743a081371eb6291268ecd1d13b1226e31f91c110821fe441f881110721f9c3e989d715562adc51e85931baa3d6c3208ab11136177c55a489b9136155469186752861348e7db93430c8246fa68eca3f15563f7409b8f5b1581346e10b943a9a33159c5144d178c820ee268ac4672839227e988889f0c0d315609b83570b623152375c3230dd52b5652c8ab31a9a2cda389c59315a90ee630183b88c430a4431044798b4211e2269c4d30e2514ae2a4852a899301942644c21819a3082274c55109d1188624b86208a431a6429043ed81260fb2469c10511a532b66018cad052e3212689d30f0c822192685ccf50af9341e7ec8c1e9a030e543208a1490df4f7c4374cfd8bfe29744368a6c99ef17fc5254cf382f2140266fd2f92659001e1118006996f0914319453f8126025c29f46a58c821a923c9c7930af9320609b93cf1fce1aa21fec45908aa06441fe89988eab04dc9cf948c83f73ddc3aa418d832206340fd8160977b115428d4b53897e27325a1c641029d0abe8b0919f055d1dae169876b2521205640a8d7a967f1c640d54aeb8c2a198256ac69f04e6180ca1b8d4c95430ccc32f499584aa297a2a5c6030b2a50bc4ca4135826a152c2a88a8e952f153c51d49a9803a02d24a2c1270c65250e04b80cd081d23de47b87c2926300d423e826291ef1a049fc47e58fca1222479cadd0c8650bc42d48c18ac60fca435c40310d522ee2af864111ed226e3408fb691030dfc1d4887b86fe080c1c248278e3a2e3a073c0e72615132e34d86d10996217240ec81d104e41ac21b9062884310845e7854b144d11e623c86369077484c29e47958622513239cc0310811189e3138739087a10fc6e747399b8a110484246db8c9a26ac43d89788d571aac6b645c5a2aa4ebc1e345c18b82170c2e290388b833f042e08fcc84bb40cca358d98825b04b412e46ab9f8210e47e246938c6618d404b89588c4f41cc83584431b61089611294611aca0a447c642259f7208947bf458f80ba102203bc2fd00ed058e711816280ef03dc148832f23f601da238d0211dce0d747e4444d8f2a0f221e7c6271af50ede01d803900010e661e78399076e365a210c5510a9228d21ccd473086236420efcd591a92355209ac9cf0a92272a02ac6c123a60c94129805481bb0e6421081df140a2d4c00a821318d63fc45b482170a9e250c4a28015238250ec41c884110861ce43fc87a50b1e501c1da849901fe157c0fb82ff0e1a1c04238813521a62dc436d844d032603720efc399084200545b886930d5220e440086ab0d82226c2a3814516ee24741f885bb049a077ca088ac88d5710841cc8b710d26005435488390fa620ec5af86ab28d22da2355c42107322dc434980150d5220e40a286ab0d2600549a2820f118120ee1cc842110764d245b4483b8d260e6421080150d5220e43e990e707e23704355cebb159110862108399002a470441c883b004e22ea210c6ab0732005436084210d821a3c44046ab802a26a2238d1c110721ce42388e3f03811a562a68a9687331aac4988aa104260d0c00a8695227204bc0138695002a1aa441b8789068623ec41c877f18d651c447989e51fe22bac05d839915c12a86355893115aa0054635821292631aac109834312621a5400a86a9227220e43bf92d9154204dc6404aa18d2a005435488390efe084c54fd47113a5259647382f689d719ac27549318d561a5400a89310d5220e4421877f0f4a2f0c10949318d562e6c3558695002a1aa40598931172612fc59f4931828a077c498821291031aa441c8817100216548278b431af51c5e2cc86431ba91aae34a86ab002a1aa442187a5106e424c4b24169828a0e2c9c581690e2d204e2a787408fcb244422f46ab9026005434a86a910721f9400a8695110227ac2a786aa910300542ac8a9e8fcb1d243f246ab8c761aaa0b4c34d056a0e1438c81689027220400a86950d5220e440b877f0c76204c5508bbc910300540a2855b0d2a18ec54f904f260e0fc42a38880990351c45494421a38220ec2108c81150a2712640c5950c76095c8034c69a18a06fa62bc273163112de14884b6980301343654a858a9e4fb24beca8512fa095455648bb802a184440f88bb18d610825decacf1f122c4a409c63b102616548278b43849a0fc43164421884227a2440c91d162d0fa621483e909f5077e1c981de814f0e3c05341238d32048a121c0f50485136e1c5888087c70f8c26d42bb89a60aea264c11909912cfe2a6913e9673018c8c14aef80c64dda16bc63b05ad0ece2a783b287db0dcc1f64aa18a9a1aaa17ac30105e9)))) (q (q (ReplayFast.packedGroup 6 0x8fe1c482b906720764181823f069a0cda022c0450c9a0b4c5108bb885a712ec5c18b21008a1904541825721c62d62022c2d30c160112169c0450b3a26ac8638c52808b011454142ab802a401a022cb2116b20d0c5db8a210c76095c5dc869b0c2601145c19013073617b4298936f05261baa022ca2117722d6434d8b2104ae2edc31d8595068625b44b4942715b63e243c1877d11ca1dbc37183891f4e0b4c16c82ab008a133c5d987c98aaa49d2375c5810561182e5418bb90c162e3c56d868f0f92307c30d94271706285415c838b072a1bac1814c1f971e04ac56d4b8f8c1631ac5904b478a2e4402579c1070af10ede1db807895a32c341c34abd81ea01fa55ac069011e12748cd4a9f8f9e275a36dc6130db52a164628b469443043406e4827904e2eaa4f2cd951b36149469949e38a9a2daa40dc9a10cbd18b631d852917f620cc1f8824d103618b24f0d3470d0600924efc2592559276e2ec938e93af10c476b40118e3e45d428384a30022245a4cac519250d1dae192876a8e73006c39c44f1885240ca1f1c4f107c6117a4bac62f0cad256630a85f692ab0e5405f494b88564e3c8c84947842e4e0241ec83d1e0a20f49dc8e48920726fc17b48eb8ac63462470c563222e421a469c55525d923362b3869915ba21a46c448c18d2e4e0a2bfc4a90afd22ee58d848c914b049c32d489b947604dc5ea489597a604dc51c48778dd21f92421c3f11d71210609b8a94907f2bb409b89e6867b18fc19e48379b8246cc1f88467264d209e12b8255155d19a62a386688cd74ed433593c29027159c34c898b25f21bc2398c55b0292233468146a787ee1282352c54d166518f62a68b948b4318fc2d045fb897e382a2efc4bf114916a661e86f88b43096452f455d897e1a749fd44a18d2e1282295c4bf0ace44c228fd3431f6e008c4758c5f040a1ef219ec25906790a762a6829c8a17067c01344d591ce1cc4042440791ce12421fec2b519dd0fb607180e50cad0f0e5fd8212874b0e9402380af876602cc1c99475015e47ba1d9c04d215d0e9608680dd076617f40108047071a0f0c4bc864d0db60af443b8661074a45c41d481348787043430585ff0bfa25542858a6c8767011c08680dd033e1a9c1b58575076632f489143b3a3e631ac92143a780a61022057c55d015e44221d2c55d015e437a133c267047649720cfc55d071a21cc0cf433d906218f452f42a989aa25d214dc0ff01ee365a086c0470446011c08680b30aba251c19c882d06f6506211ac25704250436023810d004d068e43b8633057e00d20cfc47b26c5043602380a9844643c43e18391033e0e9c0d180d501520cf40868af302f208d20d1c3a70f860e940938f60833f15741c886cb0cf2001c481833d033e068a134ccbd18ce160c65c41a3a1e21f0c0938f6104d105460199240826b204c0d140d78c7e2652023c13501ba035c3269149008d035e023860b0bfe00842fe813501ba25540a88a6d05360aa41a1839b01ad0aa64ef8a30853727d44608b3c82a3155423d89850bf5035e1e1821718b64fc2048c38b0572181c0a88479012202c458688e301ce234a036c3ed0705011e02392d9053604d402380dd02561a3c3548839106e210442190930ff20aa409a868f0d5221043fc8837212620e43bf838b0586035c0368d1b1fe2085c996882680db20dc849806d144246e44fe406d906e424c41c87e70efe04d406e806d0ac6130429586830d4901b668e8895112e28c493994711b6e192403640d781ba035c2b18c1f1a024e72154c7e70fa604d43d280dd05720e2c15483fd042e0ecc1da834d18a10ff64f491b913e50aa65898b170bbe27aa14dc135008e20fc06e4241a4e622ec6db42158b260aa2098c2b91101035e5c78b4f291a2832023c29b0ab204d434786a910861e9441c87e70efe20dc06e83fd01ae2ad49f68407008e100c4f18e4d08ce04c476383430b521b8a098d41d1589011e09a86a910861e942038ab527da21043fc88370f12424c41c877f0b42276c28f8ec7068604c402385a904a21b8c47d82150736346a10acad1159a237460f932d099a0904470830d062e08522d0c9d9157a2b142b19406880f2aac4a589d681af156406b80dc87fb15646358ebb1ed2035e06b84d121de23ac69184070352256214dc5a1026a1a3c35488430f4a21043fc88390fce1f4c3bf829b07fa226c4ed894b291a0bb456749db93b627844eb89df873623824a5c2ed15590ff606e855508f643bc246840f020a040c1fe866290270afc47143fd8d4e0dac1fe45a1826a1a3c35488430f4a21043fc88390fce1f4c14d881327da168444d894b159e0bb44ef494b92962abc7f889dc929727941cd894a93cb4d4c4a58d1b13c1168609a80dd0aaa11ec877848d00b216842044813826a1d241e1875c853718fc635829a8b43168426b8d22826b204c2fe94291eb6204c09a8813002a17f423d85550cc60cf42074135802a182c2fe8c2719ee04d467e429b99da0a6c54289e8907f155406b89849027470440989e5071e2a7c41f4d07871e2a7e19c8d129027204c1098a9f238220e43bf8d07291a51c47ad8a929a0f3fc47ad8b68953f204c5028213238220e43bf8a9e93cb204c8e088390efe27947ad8a8518361844a4693ba93cb204c8e0883910021d046bd821318d62792352cc1f0d4a) (ReplayFast.packedGroup 6 0x431c14e437786861e5c9ee42cd9f8e0b1c0bb8f3b02ce3b4c0bd8d6d01ea0ddc7e08fc50d56125c12185071f92163c1f085751f861474166866486ef017490b82c79f8e14547e284f71f7e0acc26e817b1ada00fc72786f50f56253c1fd8fc107a6431c7e142b3887e05ec6b6422f941619820f8c0f319a6027a0cfc16d1da5065e24d84991f9a2cc47e440a198be3f2405083311e75028662f8fc901aa034406989bf021638747da819f1cda08bc39780a1058e3c2c0f881b30226065a050c22f0e06034406980d5137e38740838d6d007203ac050422f81a2034c06a89bf1c3a041c1598d6c833f08bc1bb819f047a09920cfc0d101a603544df8e1d020e35b401c810b1f6a067c0758d851ef6188c165920f0de90dde0858fb501a2034c06a89bf1c3a041c6b6819f1f8a016c02e8d851ef63efc31182cb23b64b2a198c5831f890b1e11786830cfe1a1464882c706fa3eca117cc5f045d0bee54f86fc853b22147e1422f9f8a035406880d319223f2424c85831e763f1c08389bf021635b470e8fb505f63f0414e844f13b610ac11790d0853b067c7e280eb24060a7217dcfc905f63f0c06880d301aa3f142c18f3b137e387404481071ada018c0858fb5033e0cc416182cb058e3dec7d9840d1f9a15b417a433181a2034c06a8fc50b063cec4df8e1d020e35b424c819f01d6334c41242fb9f8a160c79d810b1f6a034406980d5137e38740838d6d0932067c1ec82fb104a1c0c37f91990f4e061c2b0846885f73f140cf80eb01a60b0c16582c71ef63ecc986861d13690b363d391328567067c37b8638853b1abc311419f9f8e3f1406a829d033e3f2c21e82b2833f0a7421789db053a03547e6819f05674b947df419f833e3f247e2843f056635b20cfcfc509360a7421780eb1aea431c7df8fc3087e023c6b68181021204040b88f3b1f6a3874769819f060201940f3874a853b3f1407586ab1f820424080810700d2125c21b8fb51c3a3cec7e58089033e1c0414e8fcd06020cc214ec1091f6a01a47e28497020e3cec0808e1d0112067c37f857b1f7a1e9c38082cd1f920a747e186650a3a347a14ec1091f6a041c79d81011c3a02242bd8fbd01d6324414e8fb305f60cc638681e702e23b4a166cfc50567041c2c18f3a853b18bc1bb8cfb0ba251420cfcdd102f639b2053cc3f0d95003e1f890f28017029c161800f0a8a0e3428583a524ea002a053c29d014e19a400540a7801e06942a2800f059a067c1c88c17014e17b42fc8331056650622fcc0c9236517b60cf800f0a8a42ac29e419f853a0b342fc800f07261534329800b0c7a2dac352819f034a387c2f68bd48ca70a74166800f016617e41c985450d2a194a334c6c10cd1194e36088c526ae470484e86528bdb305c09785ed041e4f74126877f28ea1e748f24669a6ae34bc3344695849a3004a3a46538d8216ec4218a848bf30e94005863d0042003c1c989e3034a387c60b812f041e1a949ee877f0f3a0ec41da83950646259c2fc94750d0a19e433f834f08ee15c2316c0b308f61232166c00f0a162f1a14ec689001e151414e90ad001e44645e3429d871a003e2a28047001e1a24166932305390b36023800f1f4218b4320875d059a1d241cd86bb04821a5432186530c26197419183af0f3a1dfc7c48cec859b011c007854524ea0b3446a8047001e18b4320911b10ae1d74a38860d0f063f4440286951a9a1b6c329462d808e003c2a2862d1e661d22316c75d24e61aec14e838b008e18b400746bb90c61e943ae802d11a918b62a29274859b0e44676421fa5ce51643f640a981522f9c5a2862d043e225451c8bd30aa218ec95b8b7c81530b3410f8a3901522e9c4dc898517c6158c1f98b7c8c5b4b64166c21f1472153c31641c1859e070439d873d267e43dc3d18357059a0ed2316caa701522e9c10f8a3915fa18b410b91d28c5b2bf475d879c843f2d1410f8be30ac602a45d38aa704ae4dbc5be421f833e087a113c2b9071a3004a0c421f804e2f9c8768bd30a9a448c0268595283218b415385fd236a053a054c0a9261e087c5a2822714722df434d83950c821b4442d877f1eb620fa113c22301524a545be8b45044e1904054821f0d360e5419c83430da2216c3bf8355049a51d2113d30f0151087e054882d017e0ce45a28b7d1372088c10f822702ea05fc55386bb0bfa197c0938fd117cd239615982f28d772a9c0548339168a36f435d8f5b112920fea468bd2907306a4498442d8a8e10b2054cf5b168a2f4c0548a3915fa2df41a1883917bd13ae3ec84ea907320e427440a98152009a41cc253154d1bae7f190150522371218fc5db063e4e9227cca07026e2daa252c56726421be20e5c4f921cd004e957809e800b12942e4807d0396004c0028e5b08351aa607a91e11579182e28e85748bff20fc55d45d580be122a2cec261191214c64b8825522822aea267cf1121b50cde28b8a8085b31a6c1b0911522510b4e3e9877f12f6154462a4045964201145da859305a62edc31d8a8304ae180c2da87ff10161c5c5ac42d3808a2ed41698bb90bfe23bc35488390efe2a0ca388b5885a72a0c12b868905a62e0c16c8adb071644342ea936f16b10b660228bb50c06164c31f83eb02a60a640dc85452662285a169ca8305a604345dc42d3871201145da896f24ea151411f846f15b5)) (q (ReplayFast.packedGroup 6 0x186a0c3c1970716155429c847303321b2c1c58679009a33d4a278385157202ac0c34199832e11dc2398539012e0e2c017801b069e0c1467a8385157227dc0558d4705ed065e2aa853f130a06fc2aa838b10e614ea0c3c38b05e60bdc24882b50f2104ee34c8567097e262c49b93c1109e4b1437881e901fa1f8c24d830d02be1432094c015209d03ce1398020815b1afc30c80850036013c711818a814302b417940998aae18b203fc3250736427a03cc44b22a1018e52c82551565017e13f83c2808312c422e402180fe35b4010842f000639b401d8fc501f201e437e87cf00120a72010cfc500123f0c0108fbf00fe35b472786f30dea1e9c03188db0ac63f22010cfc700820f7c2128e6922a2008479d816d008212bc7e4807f1ada3f1407c8fcd092616f40018e6d007600247e1808f1da607d405080991f6a0c043668b391f7a36141bd805f06da4b02050c07f1ada03e47e680091f86023c7d99415060e0e8ca2240999f9a01042578fc900423cec04c86cd1f7902661df80e68083010403fc02101323cea038c4b3266901066b686ab000639b401d80091f863f0424e8fc501f23372010c3311f8e3f24020802100fe01c405086aa81d321542bd87728143239c70e407f9f9200247e180411f8212741ec807f0f963f1407e888480ff1efc0048fc30c1611a2031c7bf0c16236a010c063085e00247e180411f820f6424e8069000639b4050845708aa3f146b68fcb01fa00ec03c802100fe1bcc3979175083617044d08fbd03d235a47d987bd040a493c78540639f7e01047e08fc501fa018c22d8d6d01930bec72740639f7e00247e18fc501fa10bc7e08fcb00c63c2c10289d70f9a1f2c8cc87bf0252236c2e0851d235d018e0048fc31f8a03f40018e6d13ae06bc0f2811300920f64034808f0f9a1f2c8cc871b0dbe1cb40c3812902760d142cb8199098e1a742d585852141010610780091f8635d47df8fc501fa010421784511ada0a3c727405d984a15d2020c4af084a000c6ba800909160aec28d84890aaa43644ca4009800639b40318f3b0012010470e40099f8a018c79d81c700123f040318f3b1f8e000c73690c700ba10bc2288f0b1ada182c14f405d840a0172004c0631e763f140048fbf032e3c2c04581e5033a067c07980c9012e028417c80e904163ef4186872705fe3f347da862f05be26a4160419f8006018c0cb84851c5d0676218849700d214ba0cbc0c901e6081443e40f39f8a018c0f840c99f8a018c79d84ab038d018e0048fbf1f8e025c0508fc5013235b403180f91c9e1bcc39580f3033e3f0425483e7032e03a4064883503c607f47e48f0b1f7a12643da830d0e4e3f34317819d0a3a11fa0cbc0971f8e3f1404c819f1f8212a448890c7089e05b476980091f7e35b472786f701c63f146b680f900c602840d88fbd03e619540cb8af91ad23eca0d8c321045d067e0048fbf013235b472786fd0f9e03e400489d71f7d03ce0018e6d0222067a04cc1811f8d00462188497122e141c39487b7254100267e380031cda120c70e81b11f823f1400480f3036a06cc79d8f0b030235b435583b70de605b4769801104e23f22038c0031cda01060da80099f8e00247e2809900823f0403881811aea07c679d81c78b063f22038c451218e122a020cfc5000639b4020849700e23efc21881f080e300240508457115100260018e6d008235b403880088363112486340719f8a35b470c8fbf192210bc35584431f9645442ee85d30c260f7c28d84ef00e21a1a0bbcbd91cbe1c82076c0fb245d0316088891680bb12bc43e40098c7203b48ca40039f8e3f14159842f014205dc0bd81671e7635b476980091f8211242278fbf1f96393c01086f30df61bdc3d387790b063f2402e8f0b00063ed44b088551f7a17d44d08fcc80bb12bc44582051a7e3f0a001ce4f0dea1bcc38f8021007e3f040f3806301fa0284648808b022e15a48bc86a100ba000c3fd8fc9093612547e68fc31342178c1f38fbd06b2031436e822b006a016c2d78f7a818b0f541eb923e80bb393c379871f22f200fc05082f900ba3ef42c18fc9095e1c9202ec0a1072e1c9c49e81ad0362387416f8710801305dc79d81671da6079c0bd8d6d00c63f1407e82b3085e125c12185071f92031422a8fcb0042071c785808b00fe1c0c8cd80091f6a01749598e1c8013028400482ff1f9a26847de405d82f635b403181771e76059c76981e71f8a03f415982430a0e3f240628455038e3c2c0458497085e01fc8cd81171f960fc428285090a320b1c00582cd157a1bcc8ba871f22f201747bd803d04ce120c7e1426780160f644998aef0b7e0d249fd86e311222a5202ec42f157a1bcc38f9179064601740f391a105d206b424186a904ce0e5c8598015279901fe6b686f70c7201fc70e82cd12c1071e7e58d6d056610bc44582051f860df437b863900fe38744b089af038e46821bec02101421f3455a82f901d212cc8fb8fcc818b059c76981771e763f140bd8d6d0486141c7e48497081603f41598fbf08c200fc72783d125a617f437986f50dee1c7c1be8f0b018a222c244437d8486141428481e700c603f4045811722f21b741a4859b10564b8c3c58c1106c10b3675989ae85673f1c15981771e750ace7e3817b1ada0b347df8fc505663efc7e28e4f0dfa1f3c07a8ed71f82) (q (ReplayFast.packedGroup 6 0x31e47e8b36815b23f459b806b11fa02b44fa85510ace353c47687d3072a1fd406340ad80d60e44476839522c501ae0358567001249b2035c06b025e23f405682c7178902b647e806b166e04dc1118a2a80d7069c35e867f11fa01ac05682bb151a09cc10c802085771af409782c083234b3c57983cc815b1af4097867d251601ac0d386bd0cfe19ec47e86bf0432008413980ad0c82190c2e48a930c3218c48639032815b0e2405683c90016083c2b3893f0df102b61c4812f072a02b4107800b0ace2302056c0ad0321086614482190f59030e10c8d4b078d01ae26e81a70d7a1afc2fe867b0cfa23f400580c3057629641398619008a0fdc162806b04260b3411c87c6859b3fa428f8574858b157c8f98e530c764d0c10942bb826e030c0d388fd027a088c4e6413d84e6095c0108d411f31030e35f8619027a069c25f80c313260842061c12f09ba002c06142238722088c8b1844d015b0f3408480ac8187159c250841f0a560fc443087e123621fdc1ca8589041e06440618406827b13740058567097e069c35e812f0d1a19ec47e82bb0c82190c10982c5027a14341ca87e10fee031e2c4820f018d0b160a6818b041e4e0c1ae87c71f8d0aee2b386f9179a21840a687f9136e062a0d3c6bd025e1a3447e86bf0c320aec5838b0b14a22c0c20a82c7160a0b1425f83f70aa2139c0d387d6857704bc35e867d25160aea163c6bd058319f494542bb8d7e18642fe86bd0d1a23f41638b6316ce2d5c20a898d13fa0b040a6800b0ace143c15d87e3072a21848d842c78d7e186435e868d11fa04dc344898d138a280c4ff89fb082a0fdc0d387d70daa439a162c98d13d10b0609788fd0d7e0b045828b071616062c2a8820f0ace16243fb87e10a56186458142c18d7e17f447e813716ce002c13e8ac1126a299c44e823f16d10aee13e80bf15810ad64d083ca85670d94435861510ed04b60968858853f3c8c6cb429d86864dbc1cd947d05160b62147cd850d6e22fa014c02f0052100439c427d8b261682138c6a3163d09ae2c9947104ae180c9f042678aa2092609b824784ae0d5c06c84eb0f09090e40082571e3108be3b393dc80ff1a6c03f40ed83d203b2050c393014108b631f89de82c71f0c4a2411b8236058a08fc11f1a21087e2a8875484230824344912314ca01144e48211083a29ca108c045139229541088a81026e154445c88bd0d32159c25f88ed1a9e1f443e990930fba1fd4367850d0b12161c483830d03ce440a108c2110412137419b421184120f0454383690d7e164c2fe804514ca1a6c52a83431392159c2a782111502087c3788a5f072a02fc5d5421f8c7e303452142118a9e164c25f855d280a16c42744209874a2a2a0ffc1310ca22a820f8cd47035507963b1939683c702fc10c8020838f002c41841c58d464482098c38b026106de3098c268367180c6a689870e2d06c61c5833311c906a674586b71d55069e1fb8446833f2b2c55d8aed0eaa279a06ec00918d102ae269842920f600242ba40a58772261c7484095826e214a03ec4f9161d00260558261001101ae56e8869065101864b58a5104b228fa004c095014a018423981bf0afa155404a80a500c206fc23b846d030e50c467d84730156009c0cf80e3041608240ff9171070e037433f8683069a5134331865f0cae184c1b5853100121ba470240098012069c03587411e0e3e447c18f870d923852035c74d00fa01ac70241a79ea63cac7a38ebf1e9638341ae828b08e901860558095014a009c030819f8aaa250a0ccc53118f105567c886cd1f3504163a0807d842e25f2030c555091a02ac04a80a5004e103c082865f0cc606642ed80610a76516461040618aaa12342448059012a02ac0528027081e041432f86630332176c10f81a90c26175c30a85bd00c2040c07583f10dd2157c29b819f0d9605541ca81a70e8214c403e87b3029501f603e8cd51956328c6368c39192a208c0db861f234501f60d88ca51952326c6478bf7093a0a3421c807d1b4d06c60d88c8d19262fcc16284390bc906c6145822d05fa09f43a78777065e0d9c6328bf5193e328410886e6834f320c5f88c7718fe1884639419f8d8e0dcc4d841558d9619e41bf40a58aaa11ec47b826b02aa18dc31a8839034e1a04093853b014a133a0ccc48d2496103a0cbc4d31465061e3638679070902560cc838906e21b1c04a847b032e06fc0c380ab08e6067c8b8857c833f11ec2398cfb0cbe174491b41998aaa025423d86cb037e11cc0cc419d8aa232020ccc6791a15065e29c81be830f02ac04a847b0aaa11dc0df8cfb0abe061c123801d08e6119c32d91810c82065c41d8d8319ea15dc36393ab01ba1a3435193cd2586002c96241978492091c05587a9054e15f4055850b0abe33d41c485f301ba1a3435193cd0d9e4b1442d8a97102e18aa0c3c2c1238e3eaa04acf110aaa02ac0c38981081e061c2aa86cb06ea4b9c26884d909ae19f41b8809501aa041405286630cbe00d40e282bf1865061e788867726c64b9c0d480ab0aaa1a2404a840f0912034c06a8105014a198c0c389ab057e066401a41878cc6197c34582c1006630cc20440ab8aaa0e2c0cb818712be1b2c026819d05ee0bbc05587bd0cbd06760c3855507161b2c0cb819d05c63c420cec04d0cf20e2c9f382f3103202ac40d41998bce) (ReplayFast.packedGroup 6 0x412201bd0051c560b0c165940f23d23e72009c00d11ce38ac0428527009e3e747478013209600dc81b84a3018a1c0c3a2904902e2060477481211eba20bc088850701de0274732821b0f62401416183ab05f20cfa01bd0490026412c042804f1d1e22a4816801f11ce38ac0c0882f084a431c060903d20863a5478b401391ce02140278037002632fc89140379d1e05244174013810a007c0a18013084a40da009c085115240b401b801b11ce38ac1e881491eba03bc04f8f17040a06ac3a1851d207a12740098468813f00344738e2b010a0074454902d009e3a3c0a48f5d01de0f442938f9d006e044c82481711dd2027c37f81ef2746408c8bf8020828712bc0a14149830241220a1d0370286410a062c723209205c40628ee882870034454902d07a201a4042804f1d1e149c7ce803711ce38ac75384310e06084482481710ea6093c08886de8183124c8168e2b095212c4257903d209a412c82183d31d4e1bfc3d3846b19fe0dec9bf40bd84461eea05bc8e702f638ac9c685651d1d023e4208a60811b18fc6a680a912f2193415393d481170a2465b82848113180c62c400d874a0032043c3b328310036043800d116a021c00688ff125a02dc46e8089011a03046a94087816e022c46b80b70116229c05b808b11b2021c981873b21ee51c2045c08726061cec87b808b11623e24456408b810e022c044808d064a02f404782d50d8206f439e87a323a502f610b8086811f1dbc3d091d2810f021c4418087011e002444b408f810e02dc43f808b011e02240468e37017a1faa05bc149010e00340a18889112e02dc44341438292022c047823d26061cdc8828e3712260e2c0a18983026e41d449d423d87160524006808b011e022447f89571c6e1fbc39f86e112a2050e6ff814282930e2c3e48143801a258c04388a301164c0c39b91050012050c4d64087a23e021c4a44143a3ae268a043d11f124e447c043823d11f209740058547135a02cc70f848f034a05240a1821884bb447c047808d04ba3d244de425da23e00344b18099016e26b211ed11f0112023412e80c18f0602f63b785ea816f0e6c045808f1c6e46f4a00400d801208f44d18009047a0aec047808b135a3d6c4c892f30fce1fd43f7873f0fd21f843ea84c10a8e0eac05b800d018202f40448aff0d323e94873852d1142048c9cc8431124e1b8410d874523321c8c20d88450b8e18a215dc009047a26b42b089a284bb354c468423d847a244c0018517130614644b9899706d21a2404685750ace107c43091b1072a0e2489183c919e224ec44b816d08e204dc4928e7a847b000c28b85190d12022c044823d0fde1cfc12e82bb12fe1b84891889285770da40018517047a0e243f387f50016022c66f939484bb08f43f487d5121a241448484c70e1508f6045808f25e6423c4bf423b981e0bba111d1ed05ed086601a8b0d1acd078e1728264836729fc04d89d4834f0ff4013419198621b2a0c7c50100a630220c6cdc71fca0a4480b4155847a08ec59f90e4827b04f4949400386d2000a09ec4af2536185c423411b8d3a1a8453640f390de3e2202cc40900b20bda031c25700c5033e44c91510c4d031e0058a5e818722ac98740ab85ee01442b9406b818603ca001c0030d7e031c035859314b22c1c139890f0bfa1af433d88fd01560984559806315aa06cc3ff821310163754320863305123dfa055c38f067208fc10986430a9501ae35f8619018e000c03585fd11fa046c10884150446033c4e18567147a153c31f80ab126e295a08dc6bf0c32031c00185fd11fa088c2b380cf04c2046c2c9813d04e62aac4f4896b0c7e153c52f413d9fd23dfc94c9483104d046e1c480c2819f159c1c7833927ce08fc4798212818f1af433e80c702361afc30c800300d617f4346867b11fa063c9fa823f04c2033c19e8257027a2afc56184150ace3ea494c8fb0819f06341a1861d0bfa0cf40aa86190422164c06787690a3e29220c7c19111fa1af435f85fd00d6000c30c867d018e046c0c7868d0bfa0cf40d3838f0672033c54d863b0c86219441941a7948e2334526418d8bfa063419e8a3e832323f435e86bf0bfa01ac00186190cfa031c08d818f04ae04f419e8bfb16e21a9c5648c0d16d1063e108889d16be09cc19e81e315c106360678a68818f000c2c983f100d61afc2fe80d911fa1afc30c80c70422454412e4155948e08fc54d40c787120642056c38f078e0b6c3d640038d7a19f4001811b015a01ac35f80c70bfa0cf208dc54509f6002a063c6bd0d1a23f40638a4b1532033e1c7856724ea343405f8545041e0e549c140c7815a1afc2fe88fd018e25045b78ac704ae08fc5bd8d7b0ffe424c4aa91b0818f02b412b86bf0bfa01ac719885b23ea1e143ec8783100a35ec0678d4f000623f48d886f9072a02fc1308ae9018e0552067c6bd0cfe23f45788bdd019e44a4469898e819f0e5498840c7919215d2001c0ad11fa000c13080c71496095c7cc40c78d7e0fc4056806b0bfa23f406380ad000609841298f98818f29b41a182591255000e1c788fd0d7e1a240618191181a031c97688d3215e121c08d8575131e26640c78d4705ee000c1df80cf14d9031e60686bf0c321afc1c781910e720632001c0031f360a346cd40ad818e23f40568b2f0ab24bb455b863f131a27d42a783891025))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1426a4055809a3074344836b04c231e44be80611a7a0e6c658404f821608a2022c6890b3900961308cd91976321464b8c0319ca03e424d83bb00c20a3401e830b05820e84661400f988209bc615400782f60604473874c8003001c00084bb0002013c0078a090a9e01140038613036e2e2431d9338801f013c00781c50ab64cc4003400f809e2c445a48001000e003c31d81b71711003e2a6805506861a6c00790f70131003e01287e902662e142608e3b0dc6119c3ff80c1001e16e2099c38d28ce001a04cc69b0a9a015401288030c520304a1091f4804b16442ca8b89013204cc0128b850c82119c908405590da2b32027c04f000e00048808613008a145c0059338809f0004003804f036e18ec5af404f80020154003863b036e2ebc109804f0e6a286a02acb47000d00060008b5d00aa2e1c592814f042101d640f86c310b601d20a7c34307360004003868904ae212c3c08adf042e42bc50c41198c7e30a202ac00116ba01540008bad164a001c08c8a19217604dc56f822f11a62eea08cc98d000d015605580068003001c02a811905861a5c0ca83ab071e00042cc864302a6234c591863b029e1ac442492c52296148c10886e303ee0ce42a5823682a7000402a82db0421000608c8001032a08440a98a1b000e000c0dd880d03a20e5405f86b716be345ca1341d1800206540a98a1b023206ec42d81e48377084c1698f5b175d06560dd81950002084a0ddc1bb0422180c406805517f61c5c16641bb832a000402a8c1b103d065610880010b7a06541a181bb0f16203486b93d9077106ee0ca877f28e10656000805505b62d7a0a9c0070d1242bc08c406b8b7a01aa027d11f000d000608c80011c1e08fa000c0070422180c0278153049a0464161868926460e2c15c90af001215645048d47162205540e28d1104ca0c0c169813700ae0c8c3ab82a50001013e10881190b7a0244003800325da0e3c19c81d9009e0a241474153842204640ca8153008a159c1cd827307560b641a081fe832b0e2c08c41538d2e046402a80070d122c0c49790af0f6644344fd8b5716b604dc10b82d30ac61e743fa885b0b1606ec1da86cf032a0aea08cc055042211bc557805502a6084423788df0c060a6455f80e984ae1a5c4c9827306860e6c0e8870f202603a415886490c8e046411e41d187360d0c34b8593272e438c42d885d10c6096c12885ad0efe20ac3c6880f0f4a172c9ee8115265e0ec41ed850503ce0b2a0dcc6c30f0e207c42d878b0d2e164c0e8927327ba0e6c9978db7240e0fbc08a86490c8e140c11e41538422054c557805508dd054e0a98007042202ac003800300aa098412b860304fa2b6418781b90d6e398409b898d13b906e600383691f39054e02a8acd08de084202ac0550a8a001c344932324ea0e3417340558412151400385930422180c02a8f3324ea2c441c683eb02a606e44f640558422001c6a688090ee21e942a28f3324ea0e345a4805513f5082610885450d82001c135875b1e662c4204ad19d0559001e1d28006811b154404a40878572021a003cb29011a0e2c00387b31761001e0048bbf0ac60844046820906722d841a1869b0982264c054812b1782165431d887104be0e540038a1c84132d840048bbf171608442b1829c811b2d84571808d17160e6c594834310960822046cae3011a2f042ca8b2904b22d841a1869b00122efc7ad802717622874260813724c90236594825916c20d0c1088fef0f0620143b7808c85f70d344674013830a004a17bc5611e7224dc0d7887485eb2f8444d905480b32bdc02c40ed81da294a174c8e70bc10b9618d91eb12e901d69398db7094e0e6c1a187a50f0e1bbc1d783b11efa43a407d81eb00e909065b783a501520b945cc839b166e0ba417a82411b6e2f744c7863b0aaa026c8568a2a85eb0b945cc82e910b6218c3bf87a517860bb4515424185ca2e641cd824128022f5a174ca99166e2bc412c82e517320c941728b9920262dba172c2ab16de0e2459b86891bfe448ca318bc514562f5c09b822e85570e940544135871a04d204fc259013d071653a82ab038a2e44172860314e90b9658981c51722164c0058b4b05c62e4c52f863f159e3df43c1877d10221e2453a869f221634046ea42e39af6200c31d81c68557095c58941c5838a2e4c0db83a51729071630e8b130c7616540e282e3055507160e28a7485570aac5ca42e384ae29d20e2cb130c2607145c08b8d2636095c3068c0a85b7180c44e42d5a21e19bc89540ed98ae2c02065c1e905fe03b43a380ca859b095c58140e9853a1c3c2818992801b003407442cb801a49f20afc00d02bd04ee006813a858f003427a42c5801a14ca160c00d16710aee00682f484bb00342644017801a005a127c00d0bdd01d60068074847b00341de4223801a391a10dc00d2889081600686e483df00349d1415b801a056a0dec00d0db9052600686d88287003438a40cb801a032a090c00d2335044e006915e819b00348c540c5819a22a2060c257042102de0738d828083196402040a58c76190c05240ab8a2e000a04fc63f04fd020631f825927c23df2027c8e7015500de1ab86c10f0620140444013802605ec8244013802602040838f5d021240144738e2b1d1e00dc4178e650e0a1d1c0769023009e3ba40c581e7016e0eac728404f82e2) (ReplayFast.packedGroup 6 0x192a02ec03d14022ddc562821707620ed41ca832307160ae4988847900d90096012863f00ba2804562806b04ae29aa035c00506ae04dc991855916c9017601e9471139e44dc1f94025804a2804a3889ce804b011c01e8025026e153c36188310f4a200c0264055837201d2026c09b05da1c7428b8a6b220202245ba4025807a4f7452d82170b3e1b0c0c9873f1e6e026c88782cf072a009201ec03d162e39540268ba10c761b0c3c38a7928e22d3a026c047007a2c5c0db8b9f169e013428b8a7928e2264c3c184bd100a0c541f88774809b00f40e2803d169e00f45068b17026e0132023c03d00aa011c5d14055808e28d45bc841d17b5013682a8b9680970014a3f403d809600f47ad8047146a2de42108bcf0686015457d804d0686000412f82d30c7620345f2810f261e2a8c68b80a880ab04dc31f8259257101361fb819a809700f40238b40807b4e2400080ab06d200f459a8b2d00164e843538b3c807b02ac00583692712000401e8b6527422f2c300827d15ce0e3c0358a8e807b02ac0058369271200041fb803d041a066c12b834314d500f651484a1274228c2012c341289e2b12011c5a3005e0afc1a682fb0046169200bc5a3005e00740d140158f321fc40a1821b00ce0d7a008c0fb001f07ac08940058096003c00b800502de0614012801508a61164667803d189633646648ce102220042012c00f002e05e40bf804d000b003c00286c700aa259401240559d36003a012c00f002e061464280250d1214c2012c017001e05fc012404d801e020c00b816f030a0014363868919ce3d1415a4025804a157ca45403d801e06140bc8c3a804b005c00781851e99005e00280170cc6073400740178d121a2c28d8cba801f1b1433b800f004a001432f84b300b9003e02680050cbe005c00786750ce600f44ac802500aa11ec0384055804a001432f84b30abe1b1c34492450f260f2c1b58132809b15d4012404b800a197a01ec017000a198c30a8d42801f003c00b8015089e300a00ac0050cc5003e00b80050cc6112c22786151df6197c2178045096a24440a8800f002a01ec37e87cf002e10bc66c888519ad009601e80050cc6005c0258efb004a3124625844f08aa311c0648c44804b00940b9816d04d1009666c80251975012e01e8bed043a300a00bc0050cbe198c344868b13b6005c00086890d16146c09f403f8bb2186a01ec0050cbe190433185fd0d1200fc126931904c2351c0a8831f0586011401e804b074a0134326861b085e01543448b3b0d162f2412680051a2228bc09b820d17d630bc61683f9096d0156002865f0c9a19d433986790d8e1a2433b933b034230dc09382e51f09013634480050d8a19e4363867717c20f3c40a8467054e061c38c853b05e602cc0d5404b800a012a01ec0050cc6197c01f8151008a0984161831f007a012e66d8c05195e334464c82fd0872125c148839e807b01940fa8507007901162589280807b00146668ca717fe324c01e849905fa0a44089403f800a197c32086630d8e1a2401f8045002a176c14484b505de012c29882750a0e329c14b8bfe8097321c2838c7e808b0e943448045000a198c30d865f0d8a1b1c0258ce1190e1154298848905ca0bba025c6890ade00245514045800a197c33185fd0c9a185400086890d16288454a8aa9001617ea01fc0050cbe198c344868b007e193430a85db0002005454e8a8d15360fdc3478128807f1a2400286630bfa1a2c01f8a9d14b22a340ce89cd18d651d4523403f800a198c344861b00ca197c3638015051212d4177803f08aa018c5f88c83190e31dc63a8c7f18fa3bec0fa84990ef64664322403f800a32b201ec0051df603fc5fb402582d63c8200ac015004a2fc41488c72804b0a5c4904015800a2fdc63b828d191d003e01e8bfd00962fc2002c005008a00940028015218e1b14007858c802b0014344868b002a001400086890d1610e428d8cd8807b00fc01e8c7c808b042404c4025800a1a2434580178a36300a00ac51b199d003e6758488800b3d1400a8005008a18541434005802a01540538025089e01341308659085e003c5fc8021196a330463c828d0009003e00a801700aa029c012804d085e0eec0b9810d04c21a24298800f18e631ec1ae8c40804b013432c8024814f005422d8cbb002a0134130845b08a6005c2fe8689014e3214298831718dd029e02a83bb002e00540b7845b02f2312c6378cd9192e330c6678c3b06ba03f4184849702bd011619a8054802f01541e28015039a2fe41df83c50cf2005c63c80ad04c1005e1df83c5002a10bc36286c70d121a2c65d8bbd089e33c40b68cb3196a32e40c88c4307a2125c07c8111002e4b4c06f8020801f1a24130853101822fc4631817d02e6003a00ac3a5002a19d43398689014e011402682610a6231fc4d385f7029d01161d28044829f1a240548dbd0b4d029e1d28152808b01340224015802a053c3628c27122249bc2444015885e1b14363867702a6005465f8ce303061144224817d02e631c46038ccb014e313c01f81e71a0a0eac8d581af133e31842578c2300b9054e344804d279a054c0ca804d0d121a2c0cc8b3b179242ec57a41998d16002c344804d279a4ce20cac68b00161a2499c8a2e82a70134013414f81ca035445241338cf21b1c67a8cbc81831a2413081988133)) (q (ReplayFast.packedGroup 6 0xe0c26d80d1014624e40f88b0c860b069401241bd801201f411780ab015213047f081bd06ad0ac61a1869b0561094e6878eaf04d23a7a0dec21104a606f2181c97d00c2041460942fba04e365c17bc2b720610afe33382be85eb08dc5164097812e08a2179c38d27b6156c0d2819904520bec39881f1164d0bbe177903a8523039406a80db0afd05562c9815504f905260a486fe811f023c14842efa082149478a42e983b20642173c19903b213f216dc19d04c629b2168c1fd037d06ae0b481f7035607420d1c79d03450b3e21784188003111400042cd88220002165c43100010b0621b8000856f10d400042b588720002154c43f000109d6221800084d310ec00042638c1a000211fc43d000108f62198000847711040004237882a0002012c53d004908a62a080248443150c01241fd88f600920f8c47d004906960d2802483c7155c01241d98aa60092052c603014907361458e74833f00240cf41c380ca0b2a09dc54d027506c62a488e0832f15640cb41878a9a16a20c1c54705ed05a60b48641030600d450a4169834205a40999025030e021c00492c48343068401f863f03ed06ae0c38217280e1fe43d181a3a3a607320d0c26f030e06841f982688343074431f80af03ed061e2b382a0830704cc0b4c03f04de18ec057800903a2207c3fa818682ab1b044c4400980120aa206ecd9306ad033e1478217043502c61208a4704fa2962056c13b14cd02867aa86b71ed9026e22e881d0001015e0678000809f02b40f14035a5b202bc027805707164f9c0048d4702a2055406e80350162175202bc04f0266165431d838b007e0024012800b00ae0e5417783230136130405083412166428434d823681430ccc1c58880809f00fc048838b27ce015c23c804f007e0284342867f0d060d3c08f8633095a394405d83211d0902861c5800910f607c41c24057857204cc31d804f06f6306400482a9054e015c2fe8b430cb5015e01f805706460e540d990b3053209ba04dc1c5013606ba02bc2b902660dec153804f0c76165460c800905523f648ef404f83fa015c01f80af009d016632f84b10281015e0fe803f07164f8c02b8bef04523314081816905e61f0412682a70266165431d804b14be46dc8ef40578716016418c81b11232028402b405987164f8c01f80e70441015e0e192c0807f015c05e833900b2060c01f4059981a015c1c7833900b2007c21184870111060e60680570a3502f61c780bd05d100fe32f8663007e050202bc18302660ae40c18133071e02ac707833905e60bbc02b84851a8e098a0c1c00903460ce432f84b103060e5433185fd1a0e19040d082ab10be1a5c15a86d683070e3c41680bf0156060c0bf845f090e101421141a38672197c0d0861d246e06841c783390cbe187499a81d905e6015c0a888e283431854a14413383424b6409941a1804e09d40d5823f0342085c159898b047504ce099823d035608fc0d1839b0d36305211ec23d056620dc11e8275035608fc10b82b717d208ea15bc2b70425070610b81c0857f216c369407d874a01f2047c3a5011d06ce1d281b2833f0e940cf42bb874a17fa15bc3a511350ad61d2933a85670e949e642ad874a1c22154c3a521f90a961d28bc885470e945b942a1874a2cea148c3a513a90a3e1d289e684eb0e9451d426f874a2c72134c3a5161d097e1d28b32847f0e945d4423d874a2f5211dc3a517c108de1d28b54845f0e945b5421d874a2bb210dc3a515ad08461d28aca841b0e945094209874a2bd20ffc3a5153907de1d28aba83cb0e9452741d1874a27e20e6c3a514c106f61d28a7083770e9451741b9874a2a520d7c3a5144d06ae03583a51eb62f5410982f503470e945bf41a1874a2a5a0cec601000106662688024819703ec06540bd91ce42d405e4195923a0092011c38b0572008c18141918a7600920c3d4070ac604ca0b4c1fd1416240a0a9c4c70df22bfc42d81930fce34544f0414f91d200920a3c79d0f361f9c84993092131050e26e800a82830f9422f8000825306f43d740cd969a2c5453b813912a651c43c1877d0f0e20143ac88110f1204a41208d4d019904a609481b71cba2e6a066c69b04ae180c13983b922160a8c15083010c8e0e8407b80cc827f011400541398a8e04ce004802482530e945ce410d87e2242a002c005047503fe002922281fb00143ca40f9800a15c206fc005129903260028138818300141ee40bb800a0b42056c005219102ae00286ca808b001420185590a2a43e405d814109f6051c33e86810d0a02b43e182a910d61224022862f056e1ba48838aeb0fc90116056886b0176051c28a84d30ab2100c27d81410c1243e434980ab0dd20f8c0228464815b02ac20190f90a2a156415940ab8a2a100c2ac84fb0d0a134c05d860902d102a62aa8024814f0bb44e0409981f6044a044c0052861020e00290a880ff0e6c03f93370ed501ee1cc800080e301b42c0936e80db0d0c1cd878080d700148914025800a448c012405d84e60dda026c3f7000100f60029322804b0094584803d13e6107459a4047826e2fa2012c047007a00943c1877d0f0e1dfc40290930f3a01743618a5b001636dc26e804d11d50176012877f0f3a1df43c49093007a18ec31f805d06860e6c34d8db724e64cbc87483b1075e23ec25381f5061603ec00a811301d2) (q (ReplayFast.packedGroup 6 0x444732828308521bfc010903107a207ba093c009207e145c6cb81fb053e008414180330c4a065a08dc5672081032615a8fa8818700240ec819909f60ffc138813d1222043a05fcf71001102f628b8008804f0bcc01340b98ab245441f440b180122d1c001854f0ab202c45298b1908de00f455640b1808a02c42b386990a9e156410b8cc727061fd43fb87f3073a1f9c3f090930df202e43218a5d010600f48c340b98c82156410980ab017206640fe822906ea18d205cc699211a049c05c81228163000c2a78559019a296410b8083007a2aca01dc003019a0bb45834007800e000c0e282170016107466389770fe61ff41ca90930f4a1be43208a670006071410b91d3076a2b041918a150cba17f401d40839d764cf201dcb69113a2c12003cb630006071410b94170f3a1dfc59594711519000e00483690012000c04180071eb62a3401d81b304821a7c1a1800b271202c402685931a1a02fc9fd80c9098202a2041c00900063d6c00593890366001c0418a91037a29140ce827c810700247ad800b27120744004803b0d42000c9c481b30106001c3e887db0fba1e1ca4689d10ace01de11b8fd68077002401d8003271206cc04180071eb6299c53689c50236159c11b899b231900ee534800380124e240d98083000e3d6c1d5826304ae07c4061800304c2351c75e838f017a0ce46888e871b2217147fe803b00ee0082001c009000e095c9c4826303e2030c0d98f5b00063e4c8a887390c4a3e547cb82b51abe0604463805311ce391445d40c380124e2400183f1009a030c0fb818102f6239c0b88f2b1cc238543998eca83ef357c1548f96818700249c4826102a202f4061807a83e350a41308f9c83cb013412341d1809a439a0e0c63f148902c6058819d048106fe2af856303c60c120ddc6970d320902044c6990111001e04180068113159c17a4007811200241b481bb037e0134054860b000e158c8154007801206fc00181bb009a02a41ad87d1220a1f5c402860b06d24e847ad8ebd0902121c8a885e115aa15848eb819301763e6c0038740837f00247ad8b2b13de153c1b493a1165e06f4558846f14ad06f668680bf041e0e544bb41bba71200220dccd09056a3a220d9d3a1001106be11d823d1b7106860d08275047e0b046d541a1834236d41658dbe835741e415b8dc8834741a42928f1c83430aa415a9066832f10a403d41838b563fd2099c287050a038c0178160814709cc05140f98ace090206bc6130011033e8808008812f18640044019803a006400d81968127002435c86a300ad00d604980968013035c07c8035037e0024066821b0c7e04ca004c1bf00d6033c0dd8009051d033e0df80350ac6035c0678cc728be048a004c06b030600d42b1800901ae18fc41890f71d761f7c12c922b06a1033e104863f0ea100d6067803525b201ac2ac82b303fa327409d40cf80d600d496c8183033200242ac80cf1316248c10440cf806a15640358009033203e496c81831246033a0c1c06b034104ce95887e10245035e035818301f206fc00481a30566035c10d820921661a641918fd92295035e0df818303460acc099859501f200d402280090366098c06b41a3806a011400481ab034606bc15582371a9a07fa0d7c63f1356119c0fe85631d760afc85241a3806a011410481a3046e1a643f982ab212626ac369856303f906ae40387f91006002464581a381f2086c1048cc7051d060e0c180f9037e00240d0809f04360e6c10841a181f206ac1374183837e00d402282c1006a0114131800903ca07fc31f93c0827707f40874127846e24a2087c19905d103e67ad8034811f095492b407d81c6449201fc04d0cd500d60358035007e043c07c82bb00fa023c093825f03a2022415081830151049e005810f00dd03e6005810f01f204ec01a8389024d04ee005810f126e097a093c035007e002c08792b7037903e607c82a0806b01ac01a81c5021e0024156884f0fb2353c066403580d6043c01a81a1034604ec004810f103e216c093413b8576033c5f48208824f002409381bb237604ea0d1c1d103ee0c9c10b81a2834300d4004821d035e043c40f879d042e474c0dc419f83c6089a087c10f0c7e06fc10e804d00d6082425f819e821f18fc0df821d041212fc31d81330422043c0f282ab132606820dfc03f006905a610585e8824f04dc0e040f9a56e0a8a05dc2ef13ca0ad481a8f130a4a40ba051c56f048100d696c80a30266165431d803500d600240b48831017612f43428629289e064c07c81bf035d03e631d86c30e7e03e41528e43019902ee05180bb25b201ac00481330c7605a4093820d035e01540dfc13b037504ae1318298824f01ac00481330c76213c3fc86c30e7e05a40958055280e085c2af8127045d04ae00481c5055a0b52093c1bf065a064c11040f98c76159c3a885df038902ee07c8193014604cc31d806b001205a496c80bb0d86158c3c38f6b189903e696c806b0012028c099863b006a05a41c5838106821b0c3c383530177002403e80550559028e01a8d7100d60e2c15c931107061a1433f834f01f2024405181f9040211e405d921c814728543278d71024e27dc05187c081f304ac15580350d2e4c441a78a150c8205a426d8d71012204bc33f83410d0a093407c835503e21df42b192fa81470ae440c834f0716) (ReplayFast.packedGroup 6 0x6aa01ccdaf20de09a4830401b80860834066817902fa024c0de801b1b8a0164835803909e6037c7d68297051a405407e8fe280b30334021817d07e2016400d40399d7a3eb414b828d202a3f8c312828080370334021817d041a029c01c801b0ebe163a01cc0cd008605f40d6817502f237147b980f501b602ac0e9803881b7010c0be81751ee603d40d681d5007338d401c928c814f083402180cd02f205f406d80cd028a010c0be8559041a05e404985fd02a20fc49d880a721ee0d5c9ee803d00c1029e2ac879f007a28fc053811c82a30514024401b841a010c0668179028205940ba80cf0172350c00d804d0eda36bc7b28eed1fa6068c07a875f1c22109c073905080b308340668059008605e406dc141019e02e202cc20d008603340bc8141019e10ac02180cf1a8605e404985fd0282036c25784b101ce01640ff805b02a2368c6e586cd1b8d068e1c680ab03c6072430581a282a3389c105405b8716016c0a88d471a2208640e480aa841b083408bc1c5012e045a106c0cd02f2010a105c0431f5e04b47d641a3834641b2050c1b103e1000e00183028013028400441df83be0022048c00301210416001810481db000c07641b7836e0022104c0031a7904c6001813081cf000c073420780062fba101c86700110806001897c83ff000c9af41fb800639420fcd111001107de307800883e3448400441ef91e200220f6d11b0011077687f800883b71afc00441d1800624020e2c5190011070635c8008837f1ad400441bd8d6600220d8c6a3001106a62898008834f000c53141a58006283a0cbc0031749064e00188b6831b000c4ae4185800607120c1c00313d5060600189c682f7000c58c416b8006294a0b4c00314f905660018a10829b185c004414980062d420a3c003160104f6001833e826b000c53d412d8d6e0022093c6bd001104960018aac823b000c520411b80062b4a08bc46508c60f7c0048d21108d03c62d68182819b002405a85191d5502d600480b503523aba05ac043019a17f405a83df1cd2196a05ac5fd008602d412940cd9d2e08ec68780b5830a3aaa00dc0030036071400580b5278201545b140b58006002c0e280870736148437682170c7e2b940578a1e810f025431f863b1582021c5b4409d800e272a04ac00713f9006e001800900360274005936d012a2c040668567094a12fc2c386410fea1fdc3e987e109ce3f5c286840b06b220842c885c7163233e430b804c812b4db400d809d00160e6c5838567097e161c3fa87f70fa61f842738fd70816013400483f10a32183a012c135034d006e005801b0012010c290905b0d6e146482e826314b1006e078800b072a009404a8521231e000c72880e7040e2ae4021816b040e05844f88125003620f486e80b4812b000c02180251ca205ac348831d01ce081c55c8d3d029a0e54078838d02de025408d838503b61a141a081e3037e17a430281168237064c0d28563277e17a408bc18d14a102560018043004a081c0b781730d220c7469e86eb14ad009600580f1004a045c04a8193072a002c0d2939516550256001820306f6064c1ca852101ce0ea40d282f9063a158c0b493bf028e3ab477c8fe51ff62c045288159252208c404a8720822f0e5400580630a42000c4f880cd0076105c4a34025872a002c0128521000639449008395023e27c410b83b11e0a3b0c3d181170ff2374a012c003035a0e54078800b01ce00942b181691df23c9c2908e7e804b000c1c681e310a2256c3428024816f000c05b411783da045a078c00301e2010c0738e5102ea05e40be8165072a04bc005852102363bdc6e28f7303ce045c792836f06f204741bd8203034a28dc6888c351ff234f418e8fad1c6a0b2480a812d1fc5045e2b481170825047e00180cc823706c4582809d0d3610b2078c003025e010c0be817902ca05d4078809d01fe371477b81b102362c041ae8fe3124a3fe4093811f070e206408e8313155a30d47d682c91c69047e342867f023e03f47d682972029049e1c681a50705046e0018f7307360eb410b901513d20e340d281e30706077415e82df23c503fe00186ad14a503c6021817d20b502ce0358062816318fc335409d800607141cd8b0480c7001c4f740498162270a021c009123e010a012c025045212ac6c14043800601240219031095e12c4073901c80870024021804901aa149c81f851708163af417d40498012018c0108067008640fc28b8ebd02a209848138425058640c403d83d102e205ec473818100a23b8c7458e291eae099408880491cca08ac0a440638012010c9d08d4080873e5c021809d1b2e018c0598a5904b2291a059c009000640fc28b800b0236157c2c391970fea07043e990e72742252c17b406380063e5c021809d1b2e0a7c031829700424004188833f18be046a04ec009000640fc28b88e703023d5c082884d00a61ce43128b1b27ed010e7cb903f0586010c80080b31c5203c417880ff1b2e05ec0c08e8b1eae027438389250ef2008417e924881ff0a5c0fd40b38586239c0048d9710b21bec3bc829705364e841b3832b1fe60bf414480208087010c71488e7001202cc17593a124ea03fc054848500f6182c215842905de03940188938808700241618f97207e010c9d0833b0666049c0b8817b0302231c0428ee31d163d5c813801d003e)))) (q (q (ReplayFast.packedGroup 6 0x6140ca8123023d0036008800f0b92170c2c983430d2e16f403c86cd06ba003441587df0a22047a006c0a7097a047c05a84c703b200ac77a8077001a0b9a03cc01106861a5c042878b10b60d8c08f80790a061b4a03cc011010a216c34b8343023e164c10a86290efa4f741a8812f00f216c44184079a25215bc9fd80790309021600886970686164c415877f27ba04bc053811f098e01e605e82e68023003c13980670132164c1a186470c921a5c1cd800180224cbc03c80850f3a20ac2818000801f02641a186470c9202fc1cd90e900f60ac43c5878d0c061dfc3cf8f7d001e0eba05fc3430d2e02ec05f8185023e030e026819d0b2612fc2ae86c10b6502fe05d819d0b260d0c34b85bd023e08dc2e7880d105612f426381d9005602f483e40bb8c8207b205ac11f098e12fc0c281a905ce030c03b907d0a0a3bf2053c185014712fc08f409986863e2431f82590f061df487b88050f12085411689a5097a0fc42e1819d21d220c42a284df030a06a427d4005942a4c541c582b90112039c34086830cf621e400240898c0e285498a82b904121a0c38c4085876202141d7407984660214a3e40018686047c1cd86470c921a5c03c80010c06170c1b088c30021000608f8697073601e42c983430c86191c324807b00ce09cc13b8011265e0004809947d075e096c2af81f50f3a1dfc4158353022a070c54d84c3099a04ec54640018c8e047c34b839b00f2192403d806704e600449978085046607d408980f706860ec43ce877f06a6164c415811500da093c3cf87b904b6172413b864103860f540f68000810b079c04c40118dde1e34431879f0da60ec400883ae80f7164c1a1839b0d2e0ac41b082d903d61e2c3c7878d0efe20443cf94710b9e0ebc034809880f3164c1a18f8901021df42e18c5c801b05cc006407782ca0032032c16f001901760bc800c80af05fc0064053837e0032021c1bd001900ee0be800c807304b4006403182ea0032017c0df1ee5003e2c9802f0ad609641a1869b001e019c03488fb0f1e20442e785ad0061003e07d800f005f164c1cd83430d364dbc6db82d90c0a21c4119825104b2096c01740218b260e6c1a1869b04b60964128824d0e820084a3e8db705b218144388233005f216c13c81e701f61dfc9ee825d137500862c9839b005e0ebc1d880210c7600c62c08054805f0d0c34d879d0f3e20ac3c6932f0a062732010c9d30646181a00ec00d017a156422c8cf2802700340a0812d034200e2006c00d038a06cc00e800d026605c40b68167017a00bc01d80210062053c00940318372010a010c03b0366007400681330042463c0b6816702e202f4017860b0062075c0098e8d0146019201dc05300760074006816d02ce053a029c1b3003a003405e800b02e2027402b803300a604dc52c80ff136500ee006860b003a463c0b6816702e206cc01781d7006301ec24180ba805f10a4215803101ca058200ec06b001a02f400581b3005e007402b8065007606140318007111a288c074826a807700ec82a811f00ba090201dc1bb009a13b43e887db21261f743d28077007627c203bd1bb0ace01dc0bd406580ae002c04a82db03ca2c1c4f48147042e2fa2023c217008d015e005809d009a2a24276863b0fb61e943c38057111e3fd49ee8341049a01840d3889f14dd015e52c80ff11d9007601781b3001604bc00e8013013a00cc029813714b210740b54053939a27443508237009a127a019cf4314a1004e010800d00a600cc04a82db009a004c8168ebd135d014e00585fd00660254026805100a602245834053809a04dc12189ff0fbe08dc34c84b880a32c2c09b8a02806709cc1208567006605ec20e89f480670a7402b401d850e0a140698207003a3f52017c1c50019007e293805100120992006c0cf017e076c00f90030cbe276c11c80432066125c0178069059640a42bc805315e600240fd82651eb2407c3b0800c803f076c05f8043005e042446380852052007c16584f0805f00cc0178079206500ce81482a91b3100be15a8d988057431c94c8190804b416c6d282b520ad002601980d301aa03ac053801b021204040678663084e07ec143802502f205bc01583a701b602d403280088057006c00e80cf021200940bc81fb0066040405380d1005e00ac17381e11272502432f82e515a10096067801b0212034c1438101024e19fc33d80250ab2502432f82e5019a092a012c0a7005e03440b0818b005e00740a581fb006600ac00e802480cb01947208dfd1de203f476e406580ca032c7dc8e731c4203d47ed40cb86ba032c71880e11d41032e1ae830903d20b2c24b8103058a088c0af8ebd22ca08dc73381cd1d0100260048f511cb23b147a0849705fe07cc088835d040902d60538f730036040471a80b5003a029c0da810720ee1d9416680690195041e0bb8ef6820741ac74c906320163d9c71680fd80d203d624b81b50195036e82b905b0596414a02bc185026e069200dc0cf00ae034406780d50afa00bc0b08033084e029c0c4812f0036036c2c180df8bfa077c15a8008814f00cc06a8425020e0504053862481b7420c6e682b520f5029e067802f02061ecca0480d301aa042c32f86570c5e07f4053928b0ab20a1ca2c80cd807a0982053c0d101a605d40e78127127219fc3e24059800e288a01cc039035e) (q (ReplayFast.packedGroup 6 0x134059400d802e2964001801714ae0074005800c803b005c0508a5d0002000c00b8a590d32025c00e8a5680370004139839b003500762b386f9030e21741f887e1038a3f5c205809a803749cc265885d0cda0a5200bc003002e0014009801b04c6007400f927310b6217443188010fa6203c3d283b9165e0134777821300062cbc009835b05da067c4fa401f800a000c582804d00062c140c38b06802f000c002801d002d006e00e801f000a000c00bc0130016006c00b8119156d006e001800b002611bc5598aab003646ea00fc00303e21a3433d867f012e002c011801f0425008e00280130c76008c10b80250736452a012c0af13d1008e31d8013240e262c80d401d836207c4131801d036e008c001800b042618ec01f8ab08047000c011824d019e00ec0058263036e084c31d8013103e14a43ce804d16da018a011c0030016098c0db83c2803b000c0db821304aa028413182e28027000c0098125003a18fc011814d00164ce408f402382d60074009812502f635343ff9093023e02ec37c401d800605ac0098125030a18fc026801d036e084c2ca806b03061544047401d82f6000c2c9816b04c606140268013024a18fc10085bb0ffe202c00080248027004c0db817b0002008c0b581b702f6180c2c9801d0fae2044012cdd5028d008e0018185009a07140ee80970cfe19ec00fc8f50261004e001821302d6004c1318185009a3bbc40387d9003b000c0c280af03061544873811e8027084c009816b03a207140a380cf000a025c0bd8dbd01da180c0528fed1f760fc41f6804113ed004e00e817b000606c406b81f100250076191816b0002180c0a383b9101a01ac1c58023285e084a00dc869077100660578180802f2c2c1cd817a802b0e6c9ee83770efa1dfc84987890f3a49cc6db932f075e0ec400084a7060207d407d82c7002a0b5c325400984c60792001c009000602f402e928a8007011400180bd01250026001867d017a0702001c0390ab2000c00e805d001203142804003808607c401c8559008617f4067803d0172098487680170062000c0cc8019016e317c03e802f004a04f40828203075a006c0608224803704bc0a8811d02aa04d200cc2d1021d000e13080390005005e87680390ab200f413082e70007182c00185631f61002605e855900ba063c28080091151004612b801121c5004e005811f030a003602681ca800b001406b9332800b003400086410026005c52e8135000a2a9431d804b00a900164658004802f004c3208001001a005c31d8019031a00140cb4019801a19040008013002e18ec008891b000a084a00bc69b0002190400b839b00222454025884907de1bc490390930f120c8c18080fb094e07ac32e8121002a17f4391864b23762fec14590e906be0d2c0ab4017800205eca38878700961b0a009c001001a003c009817b023618fc037854f0a8e002c01381a480270004320839b00222adc31f802d04aa1dac3ce879b054e20048498013042601fc13d867b0b6a07c413140138a6a07b41314011873600041a1947104ae0a743be806d2026129c3c481eb060203ec8748015052617c4325400f94ba04d4525863f04b201c402a400d8002190400680d70cb500365858a6d03da0b6c0a4894100d6280c10b854f01062274563800516f5000699980970c86000499980390bfa00345378213001e2da4026801b1215003e1098559001e066417384fb025e0432007c21304ae00f4308854700bd003699985bd0002003400780430c82022c00f85590156005c0088261009e0b847374011807215640558073044a004c008802900c20b7431986930d02006200bc0391166005c200401f80024ccc006800f007201cc0098ebd01220184008c0c91f59003e2de9333007202ec05c8643000217f40078a6f0b26007c5b4400da666025c2de864300024ccc00680390bfa02e4008800f14de164c00fc213009a036400dc13700d62812008c5fd14ce021c582859304ae031a006c011001a093400086430c82006c5374011801a190c0088234803702240304011801a093400080610c820222006d333001a025c999801104c2004c96c8ebc802300e400f400da666010c00086430c8e19240f88039001a017402b806511ce004411b8f351da2386c077815a8023398c7988ecd1c2e044407781e7040900362de800d1ac20a241428287046e091400d80e302c62dc2007c42b02ba0a42003c007144900366ad85c91ac1000632081ed001a000432182130c8207440b5800f000a0492007c713046e047a006c0bb0002003499985fd0eb6296431f85671b6e216c4008e9107e2013452b81ef00910036320865b0002190c320800d042622bc0028a3c801b164c13985fd0002190c34b8641001a025c11b85cf1022217c8dd400d921e084c0028ab28003191c32486970686164c04c800d0bfa003c1cd807b00ce09cc000400f801e264c04c86430c8205a408e81930009003e00680390686190c32084bd014606142ac811f09fa13ec263812f07e200d4a1585fd0b261dd42db8201000a05a2006c00f0b861724008800d0d82151403c80a7097a16f408f802b07e23a44404878727ba04bc05e84fc8057131c25e8e4d09fe13ec3be80770352424c0158ef506ba140c89440798d82164c1a18697042a20ac2d9877d0fbe0fc49ee812f09ca) (ReplayFast.packedGroup 4 0xc0c2804d0002003409a81a504c60922000c0030002004c035809c8027000c00081850c06006c03580948003003400b8137002a004c035800100321b0431f863b13b2281401e80a902a627fa00cc00304ae180c005827e802f003400a80190c06095c7198593121600241ab83f507f21df43c287d90d2e00744ce8016803b0d1c26286e28033095c01b401790b6203400086cf0b961734251806904da04a416740158006003400086970026164c2de88b3002a0b6c0268143013e14a451f8a6f015e271401982d3101a1734157809105723af402d8e78802b000400a814314d2000c05685ab030d005653481a7027e027c51f8047015e2712009c00d0002004c301825713260ee400e84e301b9004e0008017038a164c0068019002612fc08f90e3002a16b427080548027000434f83431056004c42d86f9023d00662c9801907e20084040801e8043000434f83431052102c0fb40198b2603cc00f821f0026006408e401f812e000425f801f0169005e006819d009a03cc00b8001003a047c00fca4721c60054057813700410076121880d0771005e34f800d0686030a009c0010c5219c2006c00d0bfa005c0098a5101ae001452e801d24e6164c42d88011d223bbc2db86c1042609340488003002e295c00685fd016228f200ec003003a))) (q (ReplayFast.packedGroup 3 0x162005c00317a100260018ae8800f004c00380030016000402c800d002a00240088050802b000c0008059001a274439a8a6c800f000c0db800d00160054003863b0256027200ac0030026002c0db800d009a005400b801913a604dc078808c8033000c026800b001a18ec0468b532769005e001800b0a5200344e9819b068629ba00ac003009a002c1318249113a00445024013800600340c2801504ae004c0db806b01420134131826702b218ec6dd8803038d004e006801504ae01ac0018001030a00340d28551026e004c1ab81ed0efa1904674811e802b00040358135001a000c0db818502d2060431d8f4e8027) (q (ReplayFast.packedGroup 2 0xc09c8011000a07e40d880530d1a015c02e80f9258a3e2c31f801b1405000e006800700020064001863f001202840054009836e005c0578008803318ec001c0190272207c00080750006001c04b931a803b045c003401b815e2b1a003c06b000d003e53680af001d000e0018b628033000c0c240178006) (ReplayFast.packedGroup 0 0x10026001c04b800303f206c400780148007001c00e800d012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35970 : (runProg 6 (evenMask 217) (s35970,get4 s35970 0) p35970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h50 h63 h64 h76 h84 h90 h91 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u114 := (R u50 Z2560 50)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R (R Z7692 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4958 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1743 102),(R Z6010 u104 104),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u50 Z2669 50),Z6923,(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4058 u90 90),(R Z7837 u44 44),(R u76 Z178 76)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5128 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z1955 102),Z6378,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2961 121),(R Z7124 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4264 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z5314 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2188,Z6728,Z2188,Z2188⟩,⟨Z3373,Z7298,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z590 76),Z4558,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5588,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u48 Z2458 48),(R Z6824 u104 104),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3566,Z7499,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7738 u28 28),(R u65 Z24 65)⟩,⟨(R u76 Z795 76),Z5013,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,(R Z6082 u104 104),Z1797,Z1797⟩,⟨Z2731,(R Z6967 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u38 38),Z4114,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z992 u28 28),(R Z5168 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),Z6470,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z7154 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4299 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2304,Z6755,Z2304,Z2304⟩,⟨Z3424,(R Z7378 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z629,(R Z4614 u107 107),Z629,Z629⟩,⟨(R u63 Z1572 63),Z5628,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2550 121),Z6850,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3617,Z7539,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R (R Z7760 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5060 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6178,Z1834,Z1834⟩,⟨Z2825,(R Z7049 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R Z4150 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1072,(R Z5212 u91 91),Z1072,Z1072⟩,⟨(R u57 Z2089 57),(R Z6566 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),Z7195,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4352 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,(R Z5395 u90 90),Z1235,Z1235⟩,⟨(R Z2346 u125 125),Z6779,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,(R Z7419 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R Z678 u30 30),(R Z4904 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1643,Z5703,Z1643,Z1643⟩,⟨Z2619,(R Z6869 u104 104),Z2619,Z2619⟩,⟨Z3665,(R Z7590 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7798 u104 104),Z88⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5086 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1867 u104 104),Z6286,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7085 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4206,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5254,Z1107,Z1107⟩,⟨Z2143,(R Z6690 u44 44),Z2143,Z2143⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4462,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1363 u28 28),(R Z5452 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2402 48),Z6799,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3521,(R Z7457 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z704,Z4929,Z704,Z704⟩,⟨(R u65 Z1692 65),(R Z5812 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6889,Z2649,Z2649⟩,⟨Z3719,(R Z7618 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R Z7707 u104 104),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4979,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u114 114),Z6030,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u50 Z2680 50),(R Z6928 u44 44),(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,(R Z7849 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),(R Z5134 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6394,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4275 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,(R Z6738 u28 28),Z2209,Z2209⟩,⟨Z3380,Z7313,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z594 76),Z4574,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5594,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z6834 u104 104),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,⟨Z3572,Z7515,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R (R Z7744 u28 28) u44 44),(R u65 Z28 65)⟩,⟨(R Z808 u112 112),(R Z5021 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1815 u107 107),Z6110,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2741 u61 61),(R (R Z6996 u28 28) u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4124 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1027,(R Z5188 u84 84),Z1027,Z1027⟩,⟨(R u71 Z2016 71),Z6510,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7160,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1203,(R Z5361 u90 90),Z1203,Z1203⟩,⟨(R Z2316 u61 61),(R Z6759 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3430,(R Z7392 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z644 93),Z4635,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5648,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u50 Z2567 50),Z6854,(R u50 Z2567 50),(R u50 Z2567 50)⟩,⟨Z3632,(R Z7548 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R (R Z7764 u28 28) u44 44),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5065 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,(R Z6214 u104 104),Z1846,Z1846⟩,⟨(R u63 Z2843 63),(R Z7063 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4171 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5218 u91 91),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z6614 u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),Z7200,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z484,(R Z4363 u91 91),Z484,Z484⟩,⟨(R u57 Z1250 57),(R Z5431 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2354 62),(R Z6783 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3495,Z7427,Z3495,Z3495⟩⟩,⟨⟨Z685,(R Z4909 u84 84),Z685,Z685⟩,⟨(R Z1655 u128 128),(R Z5759 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,(R Z6876 u104 104),Z2632,Z2632⟩,⟨Z3689,(R Z7594 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3911 u90 90),(R Z7803 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1893 u38 38),Z6318,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),Z7092,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4218 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,Z5272,Z1114,Z1114⟩,⟨(R (R Z2159 u44 44) u58 58),Z6713,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3328,(R Z7255 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z577 76),(R Z4477 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R Z5469 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2408 48),Z6806,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3527,Z7465,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4937 u90 90) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6893,Z2656,Z2656⟩,⟨Z3737,(R Z7627 u44 44),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,Z7715,(R u1 Z16 1)⟩,⟨Z761,Z4987,Z761,Z761⟩,⟨Z1770,Z6046,Z1770,Z1770⟩,⟨(R Z2691 u56 56),Z6939,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5152 u84 84),Z976,Z976⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6410 u28 28),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z3020 57),Z7138,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4282 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5340 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2215,(R Z6744 u44 44),Z2215,Z2215⟩,⟨Z3386,Z7346,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z598 76),Z4583,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),Z5612,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z6840 u28 28),Z2507,Z2507⟩,⟨Z3579,(R Z7522 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R (R Z7749 u28 28) u104 104),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z5031,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z6130 u28 28),Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7018 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4131 u84 84) u91 91),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1049 u29 29),(R Z5198 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),(R Z6534 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3105,(R Z7166 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z446,(R Z4322 u91 91),Z446,Z446⟩,⟨Z1210,(R Z5378 u90 90),Z1210,Z1210⟩,⟨(R Z2321 u61 61),Z6767,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z7404,Z3446,Z3446⟩⟩,⟨⟨Z654,Z4694,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5670,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u50 Z2579 50),(R Z6859 u44 44),(R u50 Z2579 50),(R u50 Z2579 50)⟩,⟨Z3645,(R Z7561 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R Z7771 u104 104),(R u65 Z64 65)⟩,⟨(R u50 Z873 50),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨(R u120 Z2855 120),Z7073,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4183 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1095,Z5239,Z1095,Z1095⟩,⟨(R u121 Z2115 121),Z6642,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7211 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5438 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),Z6787,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3503,(R Z7440 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z692,(R Z4916 u84 84),Z692,Z692⟩,⟨(R u1 Z1663 1),Z5779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,(R Z6880 u44 44),Z2640,Z2640⟩,⟨Z3707,Z7602,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u107 107),(R Z7812 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,(R (R Z5100 u84 84) u91 91),Z924,Z924⟩,⟨(R u102 Z1898 102),Z6342,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7102 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4237,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R Z5280 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2166,Z6718,Z2166,Z2166⟩,⟨Z3341,(R Z7274 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z581 76),Z4482,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1478 93),(R (R Z5477 u91 91) u107 107),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u63 Z2415 63),Z6811,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,(R Z7474 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4943 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨Z2660,(R Z6897 u44 44),Z2660,Z2660⟩,⟨Z3756,(R Z7645 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R Z7727 u44 44),(R u65 Z20 65)⟩,⟨(R u48 Z778 48),Z4997,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1787,Z6066,Z1787,Z1787⟩,⟨(R u120 Z2709 120),(R Z6954 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,⟨Z983,(R (R Z5160 u84 84) u107 107),Z983,Z983⟩,⟨(R u7 Z1986 7),Z6438,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7148 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4295 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),(R Z5347 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2288 76),Z6749,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩,⟨⟨Z621,(R Z4592 u107 107),Z621,Z621⟩,⟨Z1559,(R Z5620 u107 107),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R (R Z7527 u28 28) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7753 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5049,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z6150 u104 104),Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z7031 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4141 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1058 93),(R Z5204 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u48 Z2048 48),(R (R Z6550 u28 28) u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3118 u128 128),Z7181,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z460,(R Z4338 u91 91),Z460,Z460⟩,⟨(R u120 Z1223 120),(R (R Z5386 u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2336,Z6773,Z2336,Z2336⟩,⟨Z3452,Z7409,Z3452,Z3452⟩⟩,⟨⟨Z667,Z4704,Z667,Z667⟩,⟨Z1635,(R Z5678 u107 107),Z1635,Z1635⟩,⟨(R (R u50 Z2585 50) u58 58),(R Z6864 u104 104),(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩,⟨Z3654,(R Z7584 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7779,(R u65 Z68 65)⟩,⟨(R u50 Z882 50),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1860,Z6262,Z1860,Z1860⟩,⟨(R u120 Z2911 120),(R Z7078 u44 44),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4195 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1102 u30 30),Z5248,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R (R Z6674 u44 44) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z7225,Z3317,Z3317⟩⟩,⟨⟨(R Z517 u12 12),Z4450,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1353,(R (R Z5445 u91 91) u107 107),Z1353,Z1353⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6791,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3512,(R (R Z7449 u28 28) u44 44),Z3512,Z3512⟩⟩,⟨⟨Z700,(R Z4922 u91 91),Z700,Z700⟩,⟨(R u1 Z1672 1),(R Z5792 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,⟨Z3713,(R Z7613 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4052 u84 84),(R Z7825 u104 104),(R Z163 u12 12)⟩,⟨Z935,(R Z5119 u84 84),Z935,Z935⟩,⟨(R u102 Z1903 102),(R Z6362 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2953 121),Z7110,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5288,Z1129,Z1129⟩,⟨Z2180,Z6723,Z2180,Z2180⟩,⟨Z3355,(R Z7284 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z586 76),Z4498,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1485 93),(R Z5486 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6815,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3550,Z7490,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R Z4950 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u50 Z1732 50),(R Z5990 u28 28),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2664,Z6901,Z2664,Z2664⟩,⟨Z3762,(R (R Z7678 u44 44) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R (R Z7693 u28 28) u44 44),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z4961 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1749 102),(R Z6014 u44 44),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u50 Z2670 50),Z6924,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4059 u90 90),(R (R Z7843 u44 44) u104 104),(R u76 Z185 76)⟩,⟨(R Z966 u84 84),(R (R Z5129 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1957 102),(R Z6382 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),Z7126,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4266 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,Z6733,Z2202,Z2202⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z591 76),Z4559,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5589 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u48 Z2463 48),Z6826,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3568,(R Z7502 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R Z7739 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),Z5016,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1803,Z6090,Z1803,Z1803⟩,⟨Z2735,Z6979,Z2735,Z2735⟩⟩,⟨⟨Z285,Z4115,Z285,Z285⟩,⟨(R Z994 u28 28),(R Z5170 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1995 7),(R Z6474 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7155,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4305 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5355 u90 90),Z1182,Z1182⟩,⟨Z2306,Z6756,Z2306,Z2306⟩,⟨Z3425,Z7380,Z3425,Z3425⟩⟩,⟨⟨(R u93 Z631 93),(R Z4615 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1574 u29 29),Z5630,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2551 121),(R Z6851 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3618,(R Z7541 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R (R Z7761 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z5061 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z6194 u28 28),Z1837,Z1837⟩,⟨(R u63 Z2836 63),(R Z7058 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4153 u84 84) u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,(R (R Z5213 u91 91) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2091 57),(R Z6586 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7197 u104 104),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z473,(R Z4353 u91 91),Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z5408 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),Z6780,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3470,Z7420,Z3470,Z3470⟩⟩,⟨⟨Z680,(R (R Z4905 u84 84) u90 90),Z680,Z680⟩,⟨Z1644,(R Z5753 u107 107),Z1644,Z1644⟩,⟨Z2620,Z6871,Z2620,Z2620⟩,⟨Z3666,(R Z7591 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R Z7799 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5089 u84 84) u91 91),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1869 u104 104),Z6294,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7088,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4207,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨Z2145,(R Z6694 u44 44),Z2145,Z2145⟩,⟨Z3323,(R (R Z7252 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z573 76),Z4463,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1364 u28 28),(R (R Z5464 u91 91) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6801 u104 104),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3522,Z7461,Z3522,Z3522⟩⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨(R u65 Z1694 65),Z5830,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,⟨Z3722,(R (R Z7623 u44 44) u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R Z7708 u44 44),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),Z4981,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨(R u50 Z2681 50),Z6929,(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4074,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z5136 u84 84),Z971,Z971⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6398,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7132 u28 28) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4278 u90 90) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u44 44),Z6740,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z595 76),Z4575,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5596,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6835 u44 44),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3574,(R Z7517 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7745 u28 28),(R u65 Z29 65)⟩,⟨Z811,(R Z5024 u107 107),Z811,Z811⟩,⟨(R Z1816 u107 107),Z6114,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2743 u61 61),(R Z6999 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4126 u84 84) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1030,(R (R Z5193 u90 90) u91 91),Z1030,Z1030⟩,⟨(R u71 Z2018 71),(R Z6514 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7163 u44 44) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4318 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u56 56),(R (R Z5373 u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2318 u61 61),(R Z6760 u44 44),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,(R Z7401 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z647,Z4642,Z647,Z647⟩,⟨Z1606,(R Z5663 u107 107),Z1606,Z1606⟩,⟨(R u50 Z2572 50),Z6856,(R u50 Z2572 50),(R u50 Z2572 50)⟩,⟨Z3633,Z7549,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R Z7766 u28 28),(R u1 Z45 1)⟩,⟨Z859,(R Z5068 u84 84),Z859,Z859⟩,⟨Z1847,(R Z6218 u44 44),Z1847,Z1847⟩,⟨(R Z2848 u56 56),Z7068,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4172 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5220 u91 91),Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z6622,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7205 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4364 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1251 57),(R Z5433 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2358 62),Z6784,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3498,(R Z7434 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z686,(R Z4911 u84 84),Z686,Z686⟩,⟨(R Z1656 u128 128),Z5763,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2634,(R Z6877 u104 104),Z2634,Z2634⟩,⟨Z3690,(R Z7595 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3915 u91 91),(R (R Z7808 u44 44) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,(R (R Z5094 u84 84) u91 91),Z919,Z919⟩,⟨(R Z1894 u38 38),Z6322,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2945 57),Z7096,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨Z1116,Z5273,Z1116,Z1116⟩,⟨(R Z2161 u58 58),Z6714,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3333,Z7262,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z578 76),(R Z4478 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5471 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6807,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3528,(R Z7469 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R Z4939 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5958,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6894,Z2657,Z2657⟩,⟨Z3738,Z7630,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3794,(R Z7718 u104 104),(R u1 Z17 1)⟩,⟨(R u48 Z768 48),Z4989,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1771,Z6050,Z1771,Z1771⟩,⟨(R u120 Z2697 120),(R Z6941 u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R Z5153 u84 84),Z977,Z977⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7140 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4283 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R Z5342 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2282,Z6745,Z2282,Z2282⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨(R u126 Z1546 126),Z5613,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6841 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3609,(R Z7523 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R (R Z7750 u28 28) u44 44),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),Z5032,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z6134,Z1821,Z1821⟩,⟨(R (R Z2767 u118 118) u125 125),Z7019,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4132 u84 84) u91 91),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1051 93),(R (R Z5199 u90 90) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),(R Z6538 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3106,(R Z7167 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z450,(R Z4330 u91 91),Z450,Z450⟩,⟨(R u120 Z1212 120),(R Z5380 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2325,(R Z6769 u28 28),Z2325,Z2325⟩,⟨Z3447,(R Z7406 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z657,Z4695,Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5672 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R u50 Z2581 50) u58 58),Z6860,(R (R u50 Z2581 50) u58 58),(R (R u50 Z2581 50) u58 58)⟩,⟨Z3647,(R Z7568 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z7772 u44 44),(R u65 Z65 65)⟩,⟨Z875,(R (R Z5075 u84 84) u90 90),Z875,Z875⟩,⟨Z1854,Z6242,Z1854,Z1854⟩,⟨(R u120 Z2857 120),Z7074,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1098 u30 30),Z5242,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),Z6646,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7217 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R Z4433 u107 107),Z512,Z512⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5439 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z6788 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7444 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z4917 u84 84),Z695,Z695⟩,⟨(R u1 Z1666 1),Z5781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,Z6881,Z2642,Z2642⟩,⟨Z3708,(R Z7607 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z3959,(R Z7813 u44 44),Z141⟩,⟨Z926,(R Z5115 u84 84),Z926,Z926⟩,⟨(R u102 Z1899 102),Z6350,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2949 121),(R Z7103 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4239,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),(R Z5281 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2171,Z6719,Z2171,Z2171⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z582 76),Z4483,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1479 93),(R (R Z5479 u91 91) u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u63 Z2418 63),Z6812,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3545,(R (R Z7479 u44 44) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z4944 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u50 Z1715 50),Z5978,(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨Z2661,Z6898,Z2661,Z2661⟩,⟨Z3758,(R (R Z7647 u28 28) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7734 u28 28),(R u65 Z21 65)⟩,⟨(R Z779 u12 12),Z4998,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6955 u44 44),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z261,Z4103,Z261,Z261⟩,⟨Z986,(R (R Z5161 u84 84) u107 107),Z986,Z986⟩,⟨(R u7 Z1987 7),Z6450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7149,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4296 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5348 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6751,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3415,Z7370,Z3415,Z3415⟩⟩,⟨⟨(R Z623 u29 29),(R Z4602 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u63 Z1560 63),(R Z5621 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2522 57),(R Z6845 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3614,(R Z7528 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R (R Z7754 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5052,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,(R Z6154 u44 44),Z1828,Z1828⟩,⟨(R u62 (R u50 Z2777 50) 62),(R Z7043 u28 28),(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1060 93),(R Z5206 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6554 u28 28) u44 44),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3119 u128 128),(R Z7183 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4339 u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 Z1224 120),(R (R Z5388 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2342 u125 125),(R Z6774 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,(R Z7413 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z675 u30 30),Z4714,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1637,Z5682,Z1637,Z1637⟩,⟨(R (R u50 Z2586 50) u58 58),(R Z6865 u44 44),(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩,⟨Z3656,Z7586,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R (R Z7787 u44 44) u104 104),(R u65 Z69 65)⟩,⟨(R u50 Z884 50),(R (R Z5080 u84 84) u90 90),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1864,Z6266,Z1864,Z1864⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7079,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4202,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5249 u107 107),Z1103,Z1103⟩,⟨(R Z2131 u107 107),(R Z6678 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,(R Z7243 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),Z4451,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1355,(R Z5446 u91 91),Z1355,Z1355⟩,⟨(R u126 Z2393 126),Z6793,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,(R Z7450 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z701,Z4924,Z701,Z701⟩,⟨(R u1 Z1674 1),(R Z5794 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩,⟨Z3715,(R Z7614 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z164,Z4053,(R Z7827 u44 44),Z164⟩,⟨Z938,(R Z5122 u84 84),Z938,Z938⟩,⟨(R u102 Z1905 102),Z6366,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2955 121),Z7115,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4254 u90 90) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z6724,Z2183,Z2183⟩,⟨Z3357,(R Z7287 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z587 76),Z4506,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1487 93),(R Z5499 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6816,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3551,(R Z7491 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z736 71),(R Z4954 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u38 38),Z5994,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2665,(R Z6912 u104 104),Z2665,Z2665⟩,⟨Z3763,(R Z7679 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R Z7695 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z4962 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1751 102),Z6018,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2675,Z6925,Z2675,Z2675⟩⟩,⟨⟨(R Z190 u84 84),(R Z4062 u91 91),(R (R Z7844 u44 44) u104 104),(R Z190 u84 84)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5130 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u102 Z1959 102),(R Z6386 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2963 121),(R Z7128 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4267 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z6735,Z2204,Z2204⟩,⟨Z3376,(R Z7302 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z592 76),Z4570,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5590,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u48 Z2469 48),(R Z6829 u28 28),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3569,Z7505,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R Z7741 u28 28),(R u65 Z26 65)⟩,⟨Z798,Z5017,Z798,Z798⟩,⟨(R Z1813 u107 107),Z6094,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2738,(R Z6982 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u102 Z286 102),Z4116,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z996 u28 28),(R Z5183 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7157,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4306 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,(R Z5358 u90 90),Z1193,Z1193⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,⟨Z3427,(R (R Z7388 u44 44) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z635 93),Z4631,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),Z5643,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2556 u114 114),(R Z6852 u44 44),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3619,Z7543,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R Z7762 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z5063 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1841,Z6202,Z1841,Z1841⟩,⟨(R u63 Z2839 63),Z7059,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4154 u84 84) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z5214 u91 91),Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z6602,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3205 126),(R Z7198 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4355 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),(R Z5410 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2348,Z6781,Z2348,Z2348⟩,⟨Z3471,Z7421,Z3471,Z3471⟩⟩,⟨⟨Z682,(R (R Z4906 u84 84) u91 91),Z682,Z682⟩,⟨Z1649,(R Z5756 u107 107),Z1649,Z1649⟩,⟨Z2623,(R (R Z6874 u44 44) u104 104),Z2623,Z2623⟩,⟨Z3668,(R (R Z7592 u28 28) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,Z7800,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5090 u84 84) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1870 u104 104),Z6302,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2939 57),(R Z7090 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4214,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,(R Z5268 u107 107),Z1110,Z1110⟩,⟨Z2154,(R Z6698 u44 44),Z2154,Z2154⟩,⟨Z3324,(R (R Z7253 u28 28) u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z575 76),Z4464,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),(R Z5465 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2406 48),(R Z6802 u44 44),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3524,(R Z7463 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,⟨Z3733,(R Z7624 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R Z7713 u104 104),(R u1 Z14 1)⟩,⟨Z754,Z4983,Z754,Z754⟩,⟨Z1767,Z6038,Z1767,Z1767⟩,⟨(R u50 Z2682 50),(R Z6936 u28 28),(R u50 Z2682 50),(R u50 Z2682 50)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4081,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R (R Z5148 u84 84) u107 107),Z973,Z973⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6402,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3018,(R Z7134 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4279 u90 90) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1149 7),(R (R Z5323 u90 90) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u44 44),Z6741,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,Z7325,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z596 76),Z4581,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5608 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6837,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3575,(R Z7518 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7746 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z5025 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z6118,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2744 u61 61),(R Z7012 u44 44),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z290,(R (R Z4127 u84 84) u90 90),Z290,Z290⟩,⟨(R Z1044 u29 29),(R Z5195 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),(R Z6518 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7164 u104 104),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4319 u91 91),Z436,Z436⟩,⟨(R Z1206 u56 56),(R Z5374 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2319 u61 61),Z6761,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,Z7402,Z3443,Z3443⟩⟩,⟨⟨Z652,Z4643,Z652,Z652⟩,⟨Z1614,Z5667,Z1614,Z1614⟩,⟨(R u50 Z2573 50),Z6857,(R u50 Z2573 50),(R u50 Z2573 50)⟩,⟨Z3642,(R (R Z7557 u44 44) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R Z7768 u28 28),(R u65 Z62 65)⟩,⟨Z864,(R Z5069 u84 84),Z864,Z864⟩,⟨Z1848,Z6222,Z1848,Z1848⟩,⟨(R u120 Z2852 120),Z7069,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4176 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1089,Z5235,Z1089,Z1089⟩,⟨(R u57 Z2100 57),(R Z6634 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 Z3231 63),Z7208,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z493,Z4422,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5434 u91 91) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6785,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3500,Z7437,Z3500,Z3500⟩⟩,⟨⟨Z689,(R (R Z4912 u84 84) u107 107),Z689,Z689⟩,⟨(R Z1658 u128 128),Z5764,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2635,(R Z6878 u44 44),Z2635,Z2635⟩,⟨Z3691,(R Z7596 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R Z7809 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R (R Z5097 u84 84) u91 91),Z921,Z921⟩,⟨(R Z1895 u38 38),(R Z6330 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨(R (R Z2162 u44 44) u58 58),Z6715,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3337,(R Z7267 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z579 76),(R Z4479 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1475 93),(R (R Z5473 u91 91) u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6808 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3530,(R Z7470 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R Z4940 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,⟨Z3739,Z7632,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R (R Z7723 u44 44) u104 104),(R u1 Z18 1)⟩,⟨(R u48 Z773 48),Z4992,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1773,Z6054,Z1773,Z1773⟩,⟨(R u120 Z2698 120),(R Z6949 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4089,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R Z5155 u84 84),Z980,Z980⟩,⟨(R u7 Z1981 7),(R Z6430 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7145,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4293 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2283 76),Z6746,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3390,(R (R Z7357 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z603,(R Z4590 u107 107),Z603,Z603⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z6842 u28 28),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3610,(R Z7524 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7751 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),Z5034,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z6138,Z1822,Z1822⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7027 u44 44) u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R Z4139 u84 84),Z294,Z294⟩,⟨(R u93 Z1054 93),(R Z5200 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2024 u104 104),(R Z6542 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3107,Z7170,Z3107,Z3107⟩⟩,⟨⟨Z457,(R Z4332 u91 91),Z457,Z457⟩,⟨(R u120 Z1217 120),(R (R Z5382 u90 90) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2332,Z6770,Z2332,Z2332⟩,⟨Z3449,(R Z7407 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z663,Z4696,Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5675 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u50 Z2582 50) u58 58),Z6861,(R (R u50 Z2582 50) u58 58),(R (R u50 Z2582 50) u58 58)⟩,⟨Z3649,(R Z7578 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7777 u104 104),(R u65 Z66 65)⟩,⟨(R u50 Z877 50),(R (R Z5076 u84 84) u90 90),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1858,Z6250,Z1858,Z1858⟩,⟨(R u120 Z2858 120),Z7075,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4190 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1100 u30 30),Z5243,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6654 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7222 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4434 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5441 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6789 u44 44),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3506,(R Z7446 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z696,(R Z4919 u84 84),Z696,Z696⟩,⟨(R u1 Z1668 1),Z5784,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2643,Z6882,Z2643,Z2643⟩,⟨Z3710,(R Z7608 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z157,Z3967,Z7816,Z157⟩,⟨Z928,(R Z5117 u84 84),Z928,Z928⟩,⟨(R u102 Z1900 102),Z6354,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2951 121),Z7104,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4240,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),(R Z5283 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2173,(R Z6721 u28 28),Z2173,Z2173⟩,⟨Z3352,Z7276,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z584 76),Z4494,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1481 93),(R Z5483 u91 91),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6813 u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3546,(R Z7480 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z4947 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u50 Z1720 50),Z5982,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2662,Z6899,Z2662,Z2662⟩,⟨Z3759,(R Z7650 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R (R Z7736 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z5000,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1790,Z6074,Z1790,Z1790⟩,⟨Z2719,(R Z6961 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z268,Z4106,Z268,Z268⟩,⟨Z989,(R (R Z5163 u84 84) u107 107),Z989,Z989⟩,⟨(R u7 Z1990 7),(R Z6454 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7152,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4297 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5350 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z6752,Z2295,Z2295⟩,⟨Z3417,(R Z7372 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z625 u29 29),(R Z4603 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u63 Z1562 63),(R Z5623 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2544 121),(R Z6846 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z7529 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7757 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R Z5057 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z6158,Z1830,Z1830⟩,⟨(R u62 Z2781 62),Z7046,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4143 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1064 93),(R Z5209 u91 91),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2083,(R Z6558 u28 28),Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z7185,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4350 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 Z1228 120),(R Z5392 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2344 u125 125),(R Z6775 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,Z7416,Z3456,Z3456⟩⟩,⟨⟨(R Z676 u30 30),Z4715,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1638,Z5683,Z1638,Z1638⟩,⟨Z2613,Z6866,Z2613,Z2613⟩,⟨Z3661,(R Z7588 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R Z7789 u104 104),(R u65 Z70 65)⟩,⟨Z885,(R (R Z5083 u84 84) u90 90),Z885,Z885⟩,⟨(R Z1865 u104 104),(R Z6274 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7080,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4203,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,Z5250,Z1104,Z1104⟩,⟨Z2136,(R Z6682 u104 104),Z2136,Z2136⟩,⟨Z3319,(R Z7244 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨Z1358,(R Z5449 u91 91),Z1358,Z1358⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6795,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3517,(R Z7451 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z702,Z4925,Z702,Z702⟩,⟨(R u1 Z1675 1),(R Z5807 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4054,(R Z7828 u44 44),(R Z165 u12 12)⟩,⟨Z940,(R Z5123 u84 84),Z940,Z940⟩,⟨Z1914,Z6370,Z1914,Z1914⟩,⟨(R u121 Z2956 121),Z7121,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4262 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5305,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R Z6726 u104 104),Z2185,Z2185⟩,⟨Z3359,(R Z7288 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z588 76),(R Z4554 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1490 93),(R Z5501 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6817,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3563,(R Z7496 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R Z4956 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1739 102),Z5998,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2666,(R Z6913 u44 44),Z2666,Z2666⟩,⟨Z3764,(R Z7689 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,Z7698,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4964 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1756 102),Z6022,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2676,(R Z6927 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z194,(R Z4063 u91 91),(R (R Z7845 u44 44) u104 104),Z194⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5133 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u102 Z1968 102),Z6390,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7129 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨Z3378,(R Z7310 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z593 76),Z4571,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5593,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),Z6831,(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,⟨Z3570,(R Z7512 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7743 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z5019,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1814,Z6098,Z1814,Z1814⟩,⟨(R Z2740 u61 61),(R Z6994 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z287,(R Z4123 u84 84),Z287,Z287⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6506,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z7158 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4307 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R Z5359 u90 90),Z1196,Z1196⟩,⟨Z2313,Z6758,Z2313,Z2313⟩,⟨Z3428,(R Z7389 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u93 Z641 93),Z4632,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z5645,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u50 Z2563 50),Z6853,(R u50 Z2563 50),(R u50 Z2563 50)⟩,⟨Z3620,(R Z7547 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R (R Z7763 u28 28) u44 44),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R (R Z5064 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u44 44),Z6206,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u63 Z2842 63),Z7061,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4160 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5217 u91 91),Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z6610 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z7199,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4362 u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),(R Z5413 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6782,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3472,(R Z7424 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z4908 u84 84),Z683,Z683⟩,⟨(R Z1654 u128 128),(R Z5757 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2625,(R Z6875 u104 104),Z2625,Z2625⟩,⟨Z3670,(R (R Z7593 u28 28) u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),Z7801,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5092 u84 84) u91 91),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1871,(R Z6310 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7091 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4215,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1113,Z5269,Z1113,Z1113⟩,⟨(R (R Z2157 u44 44) u58 58),Z6702,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z576 76),Z4474,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1366 u28 28),(R Z5468 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6804,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3525,(R Z7464 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,⟨Z3735,(R Z7625 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z7714 u44 44),(R u1 Z15 1)⟩,⟨Z758,Z4986,Z758,Z758⟩,⟨Z1768,Z6042,Z1768,Z1768⟩,⟨Z2686,Z6937,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R Z5149 u84 84),Z974,Z974⟩,⟨(R (R u102 Z1975 102) u118 118),Z6406,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7135 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,(R (R Z4280 u90 90) u107 107),Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z5325 u90 90) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2214 u44 44),(R Z6743 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,Z7340,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z597 76),Z4582,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),Z5609,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z6839 u28 28),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,⟨Z3577,Z7520,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z7748 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z5027 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨Z2761,(R Z7017 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4128 u84 84) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1046,(R Z5196 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z6522,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7165 u104 104),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4321 u91 91),Z440,Z440⟩,⟨(R Z1207 u56 56),(R Z5377 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2320 u61 61),Z6764,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,Z7403,Z3445,Z3445⟩⟩,⟨⟨Z653,Z4644,Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5668,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u50 Z2576 50),(R Z6858 u104 104),(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3644,(R Z7559 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,Z7769,(R u65 Z63 65)⟩,⟨(R u50 Z868 50),(R Z5071 u84 84),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1852,Z6226,Z1852,Z1852⟩,⟨(R u120 Z2854 120),(R Z7072 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1092,Z5237,Z1092,Z1092⟩,⟨(R u57 Z2102 57),(R Z6638 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7210 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z506,Z4430,Z506,Z506⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5435 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6786,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3501,(R Z7439 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z690,(R Z4913 u84 84),Z690,Z690⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨Z2637,(R Z6879 u44 44),Z2637,Z2637⟩,⟨Z3696,(R Z7601 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R Z7810 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,(R (R Z5098 u84 84) u91 91),Z922,Z922⟩,⟨Z1897,(R Z6334 u44 44),Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z7100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4236,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),(R Z5277 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2164,Z6716,Z2164,Z2164⟩,⟨Z3339,(R Z7273 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z580 76),(R Z4480 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1476 93),(R (R Z5476 u91 91) u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u63 Z2413 63),Z6810,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,Z7471,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R Z4942 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5970,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z6896 u104 104),Z2659,Z2659⟩,⟨Z3741,Z7636,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R Z7724 u104 104),(R u65 Z19 65)⟩,⟨(R u48 Z774 48),(R Z4993 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1779,(R Z6062 u28 28),Z1779,Z1779⟩,⟨Z2700,Z6952,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4091,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R (R Z5157 u84 84) u107 107),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z6434 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7147 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4294 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5344 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2284 76),Z6748,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3412,(R Z7360 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z620 u29 29),(R Z4591 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1558,(R Z5617 u107 107),Z1558,Z1558⟩,⟨(R u57 (R u50 Z2516 50) 57),(R (R Z6843 u28 28) u104 104),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨Z3611,(R (R Z7526 u28 28) u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7752 u28 28),Z35⟩,⟨(R u1 Z828 1),Z5047,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1824,Z6146,Z1824,Z1824⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7028 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4140 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z5203 u90 90),Z1056,Z1056⟩,⟨(R u48 Z2035 48),(R Z6546 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3117,Z7179,Z3117,Z3117⟩⟩,⟨⟨Z459,(R (R Z4334 u91 91) u107 107),Z459,Z459⟩,⟨Z1222,(R (R Z5385 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2334,Z6771,Z2334,Z2334⟩,⟨Z3451,Z7408,Z3451,Z3451⟩⟩,⟨⟨Z665,Z4703,Z665,Z665⟩,⟨Z1633,(R Z5676 u107 107),Z1633,Z1633⟩,⟨(R (R u50 Z2584 50) u58 58),Z6862,(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩,⟨Z3651,(R Z7583 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7778 u44 44),(R u65 Z67 65)⟩,⟨(R u50 Z879 50),(R (R Z5078 u84 84) u90 90),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1859,(R Z6254 u28 28),Z1859,Z1859⟩,⟨(R Z2877 u127 127),(R Z7077 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1101 u30 30),Z5245,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6658 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7224,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4439,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5444 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z6790,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3509,(R (R Z7448 u28 28) u104 104),Z3509,Z3509⟩⟩,⟨⟨Z699,(R Z4921 u90 90),Z699,Z699⟩,⟨(R u1 Z1669 1),(R Z5791 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2644,Z6884,Z2644,Z2644⟩,⟨Z3712,Z7609,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4050 u84 84),(R (R Z7823 u44 44) u104 104),(R Z162 u12 12)⟩,⟨Z932,(R (R Z5118 u84 84) u107 107),Z932,Z932⟩,⟨(R u102 Z1902 102),Z6358,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2952 121),Z7105,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4246,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),Z5287,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2177,Z6722,Z2177,Z2177⟩,⟨Z3353,(R (R Z7283 u44 44) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z585 76),Z4495,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1484 93),(R Z5484 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6814 u44 44),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3547,(R Z7483 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R Z4948 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u50 Z1726 50),Z5986,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2663,Z6900,Z2663,Z2663⟩,⟨Z3760,(R Z7668 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R (R Z7737 u28 28) u44 44),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),(R Z5012 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z6078,Z1791,Z1791⟩,⟨Z2729,(R Z6966 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R Z269 u38 38),Z4107,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z991 u28 28),(R Z5167 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1992 7),Z6466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z7153 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4298 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5353 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2296,(R Z6754 u28 28),Z2296,Z2296⟩,⟨Z3422,Z7377,Z3422,Z3422⟩⟩,⟨⟨(R u93 Z628 93),(R Z4606 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u63 Z1563 63),Z5627,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2548 121),Z6849,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7532,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R (R (R Z7759 u28 28) u44 44) u104 104),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z5058 u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z6162,Z1831,Z1831⟩,⟨(R u62 (R u50 Z2790 50) 62),(R Z7048 u104 104),(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4144 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1067 93),(R Z5210 u91 91),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2086 57),(R Z6562 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3123 u128 128),(R Z7192 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4351 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1229 u84 84),(R Z5393 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),Z6776,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,(R Z7418 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z677 u30 30),Z4716,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1640,Z5685,Z1640,Z1640⟩,⟨Z2616,Z6867,Z2616,Z2616⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R Z7792 u44 44),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5084 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),(R Z6278 u44 44),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7081,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4205,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5253,Z1105,Z1105⟩,⟨Z2141,(R Z6686 u104 104),Z2141,Z2141⟩,⟨Z3321,(R Z7249 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z520 76),Z4454,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1362 u28 28),(R Z5450 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z6796 u28 28),Z2401,Z2401⟩,⟨Z3519,Z7454,Z3519,Z3519⟩⟩,⟨⟨Z703,Z4927,Z703,Z703⟩,⟨(R u65 Z1689 65),(R Z5809 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3718,Z7616,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4055,Z7830,(R Z166 u12 12)⟩,⟨Z943,(R Z5125 u84 84),Z943,Z943⟩,⟨Z1923,Z6374,Z1923,Z1923⟩,⟨(R u121 Z2957 121),(R Z7123 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4263 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5308,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z6727 u44 44),Z2187,Z2187⟩,⟨Z3372,(R Z7297 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z589 76),(R Z4555 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5504 u91 91),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6822,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3564,(R Z7497 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4957 u91 91) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,Z6002,Z1740,Z1740⟩,⟨(R u50 Z2668 50),(R Z6922 u28 28),(R u50 Z2668 50),(R u50 Z2668 50)⟩,⟨Z3775,(R Z7690 u28 28),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35970 ok35970)
