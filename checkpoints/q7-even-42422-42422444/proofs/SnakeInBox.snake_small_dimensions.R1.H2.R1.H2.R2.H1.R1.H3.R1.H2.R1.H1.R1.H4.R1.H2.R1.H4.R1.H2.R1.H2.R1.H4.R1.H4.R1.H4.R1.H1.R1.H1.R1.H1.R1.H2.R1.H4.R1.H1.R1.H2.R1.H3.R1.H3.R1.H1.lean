import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 8191246162823429537812) (lf 90117)) (node (lf 53330676293657) (lf 123154362990688) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1008918473160097844) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 1103475377260806166) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 747687705076613156) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 900803496411463704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646729) (lf 8412724203990356328502) (lf 1646729) (lf 1646729)) (node (lf 17114718383) (lf 134701583761450) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187981) (lf 139646432772107) (lf 891820490707484740) (lf 1187981)) (node (lf 16040452263) (lf 109959216431144) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 9371954905720602493000) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 7305586267904576503816) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 105562176946240) (lf 10268893321) (lf 10268893321)) (node (lf 105565532897432) (lf 8265042159511796252716) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832853197) (lf 9371972933313251541088) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 1071931485487693832) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597573) (lf 3391835) (lf 6494019608349008805910) (lf 1597573)) (node (lf 8265006124671624741008) (lf 126451891093515) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115941660810297348) (lf 119854821228596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108202919607636519910162470) (lf 134702523695130) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1269899) (lf 3473791) (lf 7305703377987562766374) (lf 1269899)) (node (lf 10920940892388331913224) (lf 9371972893730832941080) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 981897982089117834) (lf 900825485704495168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 134703463465030) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 100064618266676) (lf 8191246189211708604484) (lf 10403111059)) (node (lf 864788446912544912) (lf 1008926169741606952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531287650685190164) (lf 981896877006602316) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249067233) (lf 7305631303900850290696) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302683) (lf 109960223457352) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608588390430) (lf 8265123224305089069100) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913153249393756454942) (lf 134703328747588) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 828744804203675660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 8191246163922941165590) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026904284635398168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 7822284278442500816950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 1103473179177041956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 954846692946640920) (lf 8781559997477323096102) (lf 253969)) (node (lf 26941055082509) (lf 109955995041832) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 981890278997311552) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 1103492972668338246) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 9329000500) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 1144040757645852712) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161600663) (lf 9371927890719907987540) (lf 14161600663) (lf 14161600663)) (node (lf 3449251) (lf 747672311913824264) (lf 3449251) (lf 3449251))) (node (node (lf 14832377997) (lf 1008922871206674443) (lf 14832377997) (lf 14832377997)) (node (lf 140200551833775) (lf 864791188308672564) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818464) (lf 1103503963624030216) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309873) (lf 891813890684928012) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 828752502127362080) (lf 13221798021)) (node (lf 125355399856260) (lf 1026904284635496472) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 918834386655871030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000575549482) (lf 134702523793446) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1433735) (lf 105562176487464) (lf 909828291610361904) (lf 1433735)) (node (lf 4228259887) (lf 1144014369366392872) (lf 4228259887) (lf 4228259887)) (node (lf 13893214409) (lf 918844283200045128) (lf 13893214409) (lf 13893214409)) (node (lf 17114783927) (lf 7453115184498247565320) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 100064887128118) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 7084369473998944649260) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 8486511200076538052698) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 999900281473581064) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 1026926274868150324) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806339) (lf 134699570495500) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 720657311219318804) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 999880488116797460) (lf 548871)) (node (lf 87046201075363972919787536) (lf 1035953267681312868) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1144026463994478644) (lf 1613893) (lf 1613893)) (node (lf 134155788370084) (lf 134702523662358) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 110510650499205) (lf 3219847) (lf 8191147092427720228900) (lf 110510650499205)) (node (lf 26940786663461) (lf 8412670144302153367576) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060803) (lf 9371954895824997842998) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958065) (lf 134702523875376) (lf 1958065) (lf 1958065))) (node (node (lf 11879587985) (lf 819749699241558060) (lf 1071964475802632260) (lf 11879587985)) (node (lf 35737416605737) (lf 1026932871938015272) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 9371972920119112007752) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 6125012661583527231496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094446217) (lf 1144019866924613643) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819194011) (lf 7822338316140471222316) (lf 12819194011) (lf 12819194011)) (node (lf 1843421) (lf 1144037459111002208) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3539291) (lf 7305703369191469744150) (lf 1597575)) (node (lf 3422855203) (lf 8053932043) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182403) (lf 123152416636980) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1103472079396962336) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217707533) (lf 112159246352395) (lf 882806693175001126) (lf 42334217707533)) (node (lf 10994466657705893576714) (lf 1143997876692516888) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 182524098199564) (lf 918839885153534016) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023669) (lf 130854232744046) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 116557561364532) (lf 1071964470836527172) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 119854821228584) (lf 3691405347) (lf 3691405347)) (node (lf 14295802005) (lf 1026932873280389196) (lf 14295802005) (lf 14295802005)) (node (lf 17248821441) (lf 6493992579054663139336) (lf 17248821441) (lf 17248821441))) (node (node (lf 1794203) (lf 954875280248963148) (lf 1794203) (lf 1794203)) (node (lf 12953575583) (lf 8412724198492798189612) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 1103464381204840456) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7305631306099873546252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 909809595080851478) (lf 2483200005)) (node (lf 29140078370853) (lf 1143997876691861528) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359235) (lf 7822320307239519846454) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273269289) (lf 855774097408770084) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647199) (lf 1035911486239457304) (lf 855785095679164458) (lf 647199)) (node (lf 1351106279510409228) (lf 123151745187880) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1008911877701107776) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 1103512763877933126) (lf 2007269) (lf 2007269))) (node (node (lf 30238650343447) (lf 139647037456436) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 819749693805723692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843413) (lf 1008922872817385556) (lf 1843413) (lf 1843413)) (node (lf 3178761) (lf 7305676339897124077576) (lf 3178761) (lf 3178761))) (node (node (lf 120957017735308) (lf 1035944471588290644) (lf 120957017735308) (lf 120957017735308)) (node (lf 35738356162593) (lf 981884780365135924) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1103464381473275916) (lf 15101321437) (lf 15101321437)) (node (lf 3473717) (lf 882782499758440460) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3309935) (lf 747685506053357600) (lf 319495)) (node (lf 25841275035683) (lf 1143997876691959832) (lf 25841275035683) (lf 25841275035683)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1103492970520854566) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 112159514787880) (lf 7305793455477668479024) (lf 1695919)) (node (lf 7449468971) (lf 1008911876090232872) (lf 7449468971) (lf 7449468971)) (node (lf 1679561) (lf 954873079279550536) (lf 1679561) (lf 1679561)) (node (lf 1693419988264583272) (lf 6493920521460625080328) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13745439023113) (lf 1144014369970962486) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 8043600165833586163756) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 8486529214475047567450) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 7305793433487435923464) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 119854821228551) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119008) (lf 1144019866924613684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181459491) (lf 1103472078591655956) (lf 7181459491) (lf 7181459491)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 7305631311597431685142) (lf 286739)) (node (lf 123705863954585) (lf 125352379449355) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 1035944469373550644) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 1103503964563554326) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900803497552822404) (lf 3441021) (lf 7453376408669798318116) (lf 900803497552822404)) (node (lf 57727649128487) (lf 981868288764755992) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 1035927976967716918) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958547) (lf 1103489672657010736) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 1071965575314260038) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 1144026463994478632) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728659) (lf 1144024264971468872) (lf 1728659) (lf 1728659)) (node (lf 140204310257855) (lf 7453178234893030866952) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416458905) (lf 1008916276754251848) (lf 12416458905) (lf 12416458905)) (node (lf 12752076954) (lf 9371864818334892130348) (lf 12752076954) (lf 12752076954)) (node (lf 1826911) (lf 125352379498596) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3318163) (lf 882806692101259286) (lf 1335443)) (node (lf 11476967587) (lf 139646433427467) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 125352379449396) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 134702523744288) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270128132100) (lf 83572212170776) (lf 101166210678822) (lf 9887797121270128132100)) (node (lf 11745468587) (lf 900814488306286632) (lf 11745468587) (lf 11745468587)) (node (lf 14832738507) (lf 8412670166292385923136) (lf 14832738507) (lf 14832738507)) (node (lf 2023651) (lf 134702925938750) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 123154631229492) (lf 8781650087062056714310) (lf 46732801122309)) (node (lf 12282388627) (lf 123152416636968) (lf 12282388627) (lf 12282388627)) (node (lf 1827015) (lf 112158239965260) (lf 1827015) (lf 1827015)) (node (lf 3219847) (lf 6272640657369000624136) (lf 3219847) (lf 3219847))) (node (node (lf 10805797013) (lf 112157300195339) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117047) (lf 9371954890327439704108) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 1103473177297993736) (lf 17114587355) (lf 17114587355)) (node (lf 3375405) (lf 7453232280287582666764) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 6494019610548032061466) (lf 10000343173)) (node (lf 55528894341157) (lf 8264916047727113371672) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 8486403093894271664182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500509225) (lf 1103503965503078436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187975) (lf 83570936971275) (lf 7305793452179133595690) (lf 1187975)) (node (lf 97318390243469) (lf 8053489704) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 1035933474525855808) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 5460866824533992112136) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 900819985864507403) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 954857684640104492) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843353) (lf 9371972926716181774420) (lf 1843353) (lf 1843353)) (node (lf 3293449) (lf 7010555456314998652936) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 116556286296075) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 100062672109620) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843421) (lf 1103475376589717516) (lf 1843421) (lf 1843421)) (node (lf 3408183) (lf 909804097522712588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3391859) (lf 101165808025632) (lf 1368199)) (node (lf 30239724199971) (lf 819738703118647320) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512069) (lf 954863184614424630) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 1071947979034574886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 125351036780555) (lf 891809490222497840) (lf 2214731789)) (node (lf 11879702699) (lf 105561169854504) (lf 11879702699) (lf 11879702699)) (node (lf 1843401) (lf 8412697192288196706376) (lf 1843401) (lf 1843401)) (node (lf 1040507) (lf 7453151213295266594824) (lf 1040507) (lf 1040507))) (node (node (lf 1261025489527668744) (lf 981890277923356683) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076626847213796245654) (lf 819749697295401004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1035947769116541018) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8781532959386884407304) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1144034161180262490) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1008916274136809524) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 134702523645972) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 882806691967041556) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 6494001593950499291158) (lf 1106053)) (node (lf 15100813465) (lf 126450951569419) (lf 15100813465) (lf 15100813465)) (node (lf 46734412128261) (lf 1008926169741606964) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780423) (lf 1103475377529241626) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 221195) (lf 3359103) (lf 6494019617145101828134) (lf 221195)) (node (lf 57727112224777) (lf 1008889887468552216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043708269824413548682) (lf 1144014369366818870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 134701986414640) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 94567060668460) (lf 130854232637544) (lf 1812127763)) (node (lf 106114751766673) (lf 1035944469373550632) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 954875278302806092) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061708849987774) (lf 6493974564656153624584) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1270031589404983306) (lf 1035937874518523976) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356211759) (lf 8486457131592242069548) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701903) (lf 1144040757645885542) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7305793441184017317910) (lf 1089541)) (node (lf 12013854883) (lf 900803493189976088) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1144040757645852724) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 1103492970118201376) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11610988677) (lf 864774700399067160) (lf 7453376409769309945894) (lf 11610988677)) (node (lf 1417261) (lf 94566053412904) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 9371900858127027437632) (lf 13758931085) (lf 13758931085)) (node (lf 1859763) (lf 1103503967650562116) (lf 1859763) (lf 1859763))) (node (node (lf 10268876947) (lf 126453166161972) (lf 10268876947) (lf 10268876947)) (node (lf 1387172460461703188) (lf 125352379449384) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1630359) (lf 8412697198885266473044) (lf 1630359) (lf 1630359)) (node (lf 3285391) (lf 7231871349203642138632) (lf 3285391) (lf 3285391))) (node (node (lf 14832328853) (lf 981901276059746388) (lf 14832328853) (lf 14832328853)) (node (lf 12819292319) (lf 1035922480349102124) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 1103486371437723656) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 7231916387398939181068) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 891813891624452122) (lf 11074117765)) (node (lf 125905692565637) (lf 819738698689445912) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 7822338321638029361206) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801099) (lf 1103475378334548006) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 9060122664) (lf 909820590197129258) (lf 1302667)) (node (lf 96768634421388) (lf 981884780365135912) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714443) (lf 1144019866925072448) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 6493884492663606050824) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 981884783385329718) (lf 10671562903) (lf 10671562903)) (node (lf 135802505339063) (lf 1035922479140732972) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295834777) (lf 116556286476372) (lf 14295834777) (lf 14295834777)) (node (lf 3244301) (lf 855785093397463048) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1144030862041055243) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 918839882200645684) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821409) (lf 1103489670241091596) (lf 17248821409) (lf 17248821409)) (node (lf 3277119) (lf 828747003763834900) (lf 3277119) (lf 3277119)))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 891800694129475616) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 8043681219631762702360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 8486484158687564480566) (lf 13490512009) (lf 13490512009)) (node (lf 17114718439) (lf 101166479269930) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 9329000488) (lf 909831590682116158) (lf 3288604689)) (node (lf 11745452199) (lf 1008916274136809512) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 9371927884122838220872) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 5903633718300100444168) (lf 2105589) (lf 2105589))) (node (node (lf 88520954929289) (lf 1035933476472012864) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565532897432) (lf 8412580083304722071596) (lf 105565532897432) (lf 105565532897432)) (node (lf 990912328639266970) (lf 1144034160576233562) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 8781541966586139164680) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 1035951068658057312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 109959216431156) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103469879702585366) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 101165002719252) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 891794097059708948) (lf 155653)) (node (lf 53330676293649) (lf 123153356161035) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1026932871938015284) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219358924836) (lf 765694408279801878) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 8781397866791225835556) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 9371846792941266337816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8486511180285328752694) (lf 1663051) (lf 1663051)) (node (lf 1144045712428351662) (lf 1103512761998884906) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715081) (lf 139647305891880) (lf 909834889216999492) (lf 10805715081)) (node (lf 16040583343) (lf 1144024264971190312) (lf 16040583343) (lf 16040583343)) (node (lf 6107586579) (lf 8486529204579442917448) (lf 6107586579) (lf 6107586579)) (node (lf 69826975227999) (lf 7453160220494521352200) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416393367) (lf 105561169854475) (lf 12416393367) (lf 12416393367)) (node (lf 12886417560) (lf 8486403088396713525292) (lf 12886417560) (lf 12886417560)) (node (lf 1810651) (lf 1035951067651424352) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1138823) (lf 3440987) (lf 7305676347593705472022) (lf 1138823)) (node (lf 1335331) (lf 126453166309478) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 1144034160575987764) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118569510) (lf 1103489671180615706) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1400971) (lf 3506559) (lf 792724800862027814) (lf 1400971)) (node (lf 1400875) (lf 1035911485232824344) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 900825486644019264) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 134703731900490) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 105557411659787) (lf 891820485338775620) (lf 12013723795)) (node (lf 1466419) (lf 1026940568519524392) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 9371927886321861476428) (lf 14295916693) (lf 14295916693)) (node (lf 17249067201) (lf 7453205256490795139080) (lf 17249067201) (lf 17249067201))) (node (node (lf 14698143899) (lf 109959216431115) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 981879283881033772) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913288357382577569822) (lf 16442679400) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 7305586270103599759372) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 891795196571336726) (lf 1409392645)) (node (lf 1351717) (lf 1035911484024356888) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8412580088802280210486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1103475378200330276) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 981868290710913048) (lf 1071947978162110502) (lf 385041)) (node (lf 11068262641749675245580) (lf 112155286732840) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 981890279936835648) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 1103503967784779846) (lf 958565) (lf 958565))) (node (node (lf 954846693886673028) (lf 9060679732) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680279) (lf 8053932072) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716423) (lf 8412724220483030745172) (lf 16577716423) (lf 16577716423)) (node (lf 3514795) (lf 8781397851398063046664) (lf 3514795) (lf 3514795))) (node (node (lf 14832279693) (lf 1008922874092453972) (lf 14832279693) (lf 14832279693)) (node (lf 140200551833759) (lf 900819985864507444) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818464) (lf 134699302060040) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 999900281742016524) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3244399) (lf 7305649331493499338784) (lf 1105927)) (node (lf 1026915284114751620) (lf 1035911484024455192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 918834387595395126) (lf 1646665) (lf 1646665)) (node (lf 13355992209000575352874) (lf 101166210834470) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1695879) (lf 105557411561483) (lf 999900284157935664) (lf 1695879)) (node (lf 7449485359) (lf 900825483422728232) (lf 7449485359) (lf 7449485359)) (node (lf 1695949) (lf 8043735289215570313288) (lf 1695949) (lf 1695949)) (node (lf 2023655) (lf 8190984947447971807240) (lf 2023655) (lf 2023655))) (node (node (lf 6715326495144419672198) (lf 100064618807350) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 7379517379178834346028) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 1008926170412744794) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 101164197412872) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 1035933474257109044) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806307) (lf 1103512759985618956) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 6494001592850987663380) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 1071938082557460500) (lf 155659)) (node (lf 10805829785) (lf 1035953265466703883) (lf 10805829785) (lf 10805829785)) (node (lf 42336097181763) (lf 981901273039798324) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099004218327990436) (lf 1103486372377247766) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 684626317392527492) (lf 3375485) (lf 792723701350400036) (lf 684626317392527492)) (node (lf 22542605918217) (lf 954846691000483864) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1026920777712959542) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105521) (lf 101166881923120) (lf 2105521) (lf 2105521))) (node (node (lf 1319057) (lf 981879285827190828) (lf 909835988728627270) (lf 1319057)) (node (lf 35737416605713) (lf 1035940071326973992) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1035937873511891016) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 6272586614173472079880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10268876937) (lf 918844284206678088) (lf 10268876937) (lf 10268876937)) (node (lf 12013887643) (lf 8043699245025388494892) (lf 12013887643) (lf 12013887643)) (node (lf 14832804045) (lf 1144037459111116896) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 6124985642184786214924) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3162463) (lf 7453277321781414592534) (lf 1204363)) (node (lf 2886000675) (lf 9329115242) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 123153356161076) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941383) (lf 1103473178908606496) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652990688889487364) (lf 116557292929035) (lf 891813892429758502) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 94561490010152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 9371864829330008408128) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 1103489673596534846) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 119855827861556) (lf 8191264204709729747014) (lf 1220629)) (node (lf 3691405331) (lf 1144034160575987752) (lf 3691405331) (lf 3691405331)) (node (lf 9003002017000365523092) (lf 9371972922318135263308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 828752500516749320) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 981896878013235276) (lf 10671579283) (lf 10671579283)) (node (lf 17114341567) (lf 8486511174787770613804) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195679) (lf 1103466580228128776) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 720652913172807692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 8781559988681230073878) (lf 4630683653)) (node (lf 55528357437477) (lf 774702702281457688) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 8043681236124437119030) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 1103489671851704356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 83571944275992) (lf 891813892698193962) (lf 647215)) (node (lf 97318390292645) (lf 125351036878888) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 8486529200181396406336) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 134703731245130) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 864791193073483830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 864785690750517292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745097) (lf 9371954912317672259668) (lf 1745097) (lf 1745097)) (node (lf 3211529) (lf 7453250292487068925960) (lf 3211529) (lf 3211529))) (node (node (lf 120956615032972) (lf 1035944469373550603) (lf 120956615032972) (lf 120956615032972)) (node (lf 175926223028272) (lf 1008906378532012084) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 1103466580496564236) (lf 1843423) (lf 1843423)) (node (lf 3506485) (lf 7453376395475658784780) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3342703) (lf 792721502327144480) (lf 581639)) (node (lf 30239321546787) (lf 8043600154838469885976) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259970569) (lf 8412670160794827784246) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 1103503965637296166) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600842271574581133446) (lf 116557292929064) (lf 7453367408067613327408) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1026926274868150312) (lf 4228243495) (lf 4228243495)) (node (lf 13758963857) (lf 954873080219074632) (lf 13758963857) (lf 13758963857)) (node (lf 1693419988264583272) (lf 828743704423596040) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143619768329) (lf 900825487650652224) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350227) (lf 1026940568922259546) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 7453367386077380771848) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 119855828107354) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231053472) (lf 918844280247222324) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 106993846205060452603936802) (lf 1103473178103300116) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178821) (lf 747678908983590932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 720658410730946582) (lf 548883)) (node (lf 123708011454623) (lf 125353654681700) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 116555346772020) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 134700241584150) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900803498022609030) (lf 3473789) (lf 8781541981979301953572) (lf 900803498022609030)) (node (lf 57727112241161) (lf 981868289704280088) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1035927977907241014) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007735) (lf 1103490772168654896) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 94565113888775) (lf 999910180299456586) (lf 1812111379)) (node (lf 106114751783085) (lf 981901273039798312) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 1144024264971583560) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 6051252706886319079432) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393353) (lf 1026930675263766600) (lf 12416393353) (lf 12416393353)) (node (lf 11946770586) (lf 8043735273822407524396) (lf 11946770586) (lf 11946770586)) (node (lf 53332690034767) (lf 1144039658134257764) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 7010429357724455305228) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3342687) (lf 891813891356016662) (lf 1597587)) (node (lf 12013838499) (lf 139647305891960) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 1144039658134208564) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 1103486373048336416) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11611021453) (lf 83571943833624) (lf 1071957877524906022) (lf 11611021453)) (node (lf 11611234467) (lf 954857684640038952) (lf 11611234467) (lf 11611234467)) (node (lf 13758980237) (lf 8486457142587358347328) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 1071961173174108222) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 125353386082356) (lf 1071965570348154950) (lf 10182836929063844724740)) (node (lf 1466531) (lf 123153356161064) (lf 1466531) (lf 1466531)) (node (lf 2023647) (lf 1144026463994724428) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 6494001586253917896712) (lf 3227907) (lf 3227907))) (node (node (lf 10805797005) (lf 112159515033676) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117039) (lf 1026915280154820652) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070879) (lf 1103475376321282056) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 747674510937079820) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 7305703371390492999706) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 8412490000317058220056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106405347334) (lf 900819988146356278) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282128667113555558440) (lf 134701181108260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302673) (lf 83572212826136) (lf 7453376411968333201450) (lf 1302673)) (node (lf 96768634470564) (lf 139646432870440) (lf 96768634470564) (lf 96768634470564)) (node (lf 1958095) (lf 1035933475465379904) (lf 1958095) (lf 1958095)) (node (lf 8121147447) (lf 5534653800828964536328) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 918834384642424839) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 981879282806980652) (lf 101717107957911) (lf 101717107957911)) (node (lf 1646745) (lf 1035944469642133588) (lf 1646745) (lf 1646745)) (node (lf 3326217) (lf 7231916385199915925512) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 116557561659476) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 100063611633716) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304993) (lf 1103478675124649996) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 828744804740546580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3424627) (lf 1071957877122252832) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 9371765728147973521432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 9371900852629469298742) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 1103478677137915946) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473613) (lf 125353654517800) (lf 8781541988576371720240) (lf 3288473613)) (node (lf 11879702695) (lf 918844280247222312) (lf 11879702695) (lf 11879702695)) (node (lf 1646737) (lf 8486484168583169130568) (lf 1646737) (lf 1646737)) (node (lf 1007723) (lf 8191020976244990836744) (lf 1007723) (lf 1007723))) (node (node (lf 84122774184073) (lf 1008911878707740736) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 819749698234925100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867210) (lf 9371981937213971415130) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 7453376393276635529224) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1144034161448697946) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1026930672914726964) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1103489670777962516) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 891813891221798932) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 828753600967917590) (lf 1138821)) (node (lf 12953329809) (lf 126453166194790) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021381) (lf 1026940568519524404) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 765696607303057434) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3383707) (lf 828755801064947750) (lf 352267)) (node (lf 57727649128457) (lf 8486529178191163850776) (lf 57727649128457) (lf 57727649128457)) (node (lf 927853687049044106) (lf 1144014369366933558) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007715) (lf 1071953476592713776) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 94566053412875) (lf 882809987549134910) (lf 10134659219)) (node (lf 12953460909) (lf 116555346772008) (lf 12953460909) (lf 12953460909)) (node (lf 1531287650685304900) (lf 954875279242330188) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1153061708313116862) (lf 828750301493461000) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10404368998033136959498) (lf 109960223342664) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 954857686116761644) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 1144040757646000230) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 8191020978444014092300) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3490145) (lf 7453367393773962166294) (lf 872488965)) (node (lf 15235080355) (lf 918817891967893528) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 8053932084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720617126) (lf 1103503965234642976) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758472325) (lf 900803497418096664) (lf 891803992664358950) (lf 13758472325)) (node (lf 26941055131685) (lf 1144008871808172072) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 8265123235300205346880) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 107759992111172) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 7113965575) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 1144039658134208552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023575) (lf 8486484175180238897236) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163))) (node (node (lf 14832328845) (lf 981901276328181844) (lf 14832328845) (lf 14832328845)) (node (lf 17114325175) (lf 94566053920812) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161129118) (lf 1103489669972656136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178801) (lf 7305703363693911605260) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 999900282681540634) (lf 13221601413)) (node (lf 94569074278532) (lf 918817891967991832) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503794375) (lf 8043699250522946633782) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 1103478676869480486) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 9328558120) (lf 855785096081817648) (lf 1433739)) (node (lf 1433647) (lf 1026920777309929512) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8265060189303468556360) (lf 14966972615) (lf 14966972615)) (node (lf 13798732086666477748278) (lf 828739306377019400) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 12282175639) (lf 1008906381149601846) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 94565113954348) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159531028632) (lf 1144030862041235540) (lf 123159531028632) (lf 123159531028632)) (node (lf 3260685) (lf 882806691161735176) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1008926172358901850) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 954868679756480564) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 1103490769752735756) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 828750302298767380) (lf 3309887) (lf 3309887)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 6494001601647080685604) (lf 40133852274697)) (node (lf 127005875298467) (lf 8265042148516679974936) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 981884781439172662) (lf 1646789) (lf 1646789)) (node (lf 16040911055) (lf 855777395943653418) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 9060679720) (lf 999903583229689918) (lf 9731940489)) (node (lf 12819226795) (lf 1026930672914726952) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 8412724213885960978504) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 6124994647185017716744) (lf 2105565) (lf 2105565))) (node (node (lf 101715631349911) (lf 1035933476740448320) (lf 101715631349911) (lf 101715631349911)) (node (lf 12886417590) (lf 864785693569187884) (lf 12886417590) (lf 12886417590)) (node (lf 999919527894007962) (lf 8486529217773582450784) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 8191264170624869285896) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 123154362876000) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1144024264971190324) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1103472078725873686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 1071957876316946452) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 8781541973183208931348) (lf 286725)) (node (lf 10625612834976808763408) (lf 123154631426144) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 112157300195380) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1103478675795738646) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 828759099465662500) (lf 79791760605869319544422404)) (node (lf 1035927981531652230) (lf 918817894920978456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081294923) (lf 1008906379203444790) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105583) (lf 1071950178057830442) (lf 2105583) (lf 2105583))) (node (node (lf 11879456905) (lf 94561490010119) (lf 999906881764573252) (lf 11879456905)) (node (lf 1450033) (lf 954875276826345512) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1026930673317609544) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 8191029983444245594120) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349909) (lf 105562445381696) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819259563) (lf 900814491527741484) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 9371981940512506298464) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7453250300183650320406) (lf 1204359)) (node (lf 2617548835) (lf 1144040757645852683) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1026943867054456884) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 1103492969715548186) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 3539327) (lf 8781442903887011250214) (lf 1663115)) (node (lf 25841543503907) (lf 83570937643032) (lf 25841543503907) (lf 25841543503907)) (node (lf 42336231399437) (lf 9371846814931498893376) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 134705074077790) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 109960223064116) (lf 8781541999571487998020) (lf 14161207443)) (node (lf 3691421747) (lf 1035947767908483112) (lf 3691421747) (lf 3691421747)) (node (lf 14832804037) (lf 1008918474770874444) (lf 14832804037) (lf 14832804037)) (node (lf 2105569) (lf 720650714149552136) (lf 2105569) (lf 2105569))) (node (node (lf 1269907) (lf 109960491892808) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 981879284820557868) (lf 12953575607) (lf 12953575607)) (node (lf 15101321435) (lf 1103458883646619656) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 7453160222693544607756) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8781541974282720559126) (lf 2483134469)) (node (lf 29139809902627) (lf 83569997578264) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412670172896167501956) (lf 864791191127326774) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 134702523777060) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 1008889888475185176) (lf 828759099868315690) (lf 647185)) (node (lf 1351106279510458404) (lf 116553870114856) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 9371927879724791709760) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 108859503738950) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 8053489675) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 139646433312808) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966907031) (lf 8486511196778003169364) (lf 14966907031) (lf 14966907031)) (node (lf 3547567) (lf 6494019600652427411464) (lf 3547567) (lf 3547567))) (node (node (lf 87971266199692) (lf 1026937272333533268) (lf 87971266199692) (lf 87971266199692)) (node (lf 9371810785588483047582) (lf 918834384642424884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 193520556818464) (lf 1103512759717183496) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391797) (lf 101164465848332) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3260783) (lf 828753601639006240) (lf 73735)) (node (lf 125355869642884) (lf 83569997676568) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 9371864823832450269238) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355992207350703931434) (lf 1103489671985922086) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1433759) (lf 109960223064104) (lf 101166881767472) (lf 1433759)) (node (lf 3154468903) (lf 954868679756480552) (lf 3154468903) (lf 3154468903)) (node (lf 1695945) (lf 8412670170690432434248) (lf 1695945) (lf 1695945)) (node (lf 16577781943) (lf 630578721601978376) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 100063611633675) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 1008926171352268890) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 1071957875511640072) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1035947770391609434) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 105560230330420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 1103464382010146836) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 828753600833699860) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 6493947550754970746902) (lf 286731)) (node (lf 12953329823) (lf 125351439925259) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128323) (lf 1008922871206674484) (lf 46734412128323) (lf 46734412128323)) (node (lf 134155788124324) (lf 1103489670912180246) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 891813892295540772) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 954846691940007960) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1026920778652483638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181819056) (lf 1103486374122078256) (lf 17181819056) (lf 17181819056))) (node (node (lf 1450129) (lf 1008900883591462956) (lf 999907981276201030) (lf 1450129)) (node (lf 91880723694654925561987088) (lf 112157300195368) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794259) (lf 9371981927318366765128) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 828747002958528520) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393365) (lf 954873081225707592) (lf 12416393365) (lf 12416393365)) (node (lf 12752142506) (lf 8265060173910305767468) (lf 12752142506) (lf 12752142506)) (node (lf 1810645) (lf 1035953266674679908) (lf 1810645) (lf 1810645)) (node (lf 3326235) (lf 6272559594774731063308) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3244383) (lf 8781442895090918227990) (lf 1335435)) (node (lf 6644129827) (lf 139646433312779) (lf 6644129827) (lf 6644129827)) (node (lf 125907840344261) (lf 1144037459110920244) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941351) (lf 1103475377931894816) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797105876965343236) (lf 126452897726475) (lf 909828290939273254) (lf 9887797105876965343236)) (node (lf 10994736873683535806474) (lf 819749693805658152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 182524098150412) (lf 8043735284817523802176) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007251) (lf 1103490773108179006) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 119856096297012) (lf 909835983359918150) (lf 46732801122323)) (node (lf 1499315) (lf 1026943867054456872) (lf 1499315) (lf 1499315)) (node (lf 1728711) (lf 1035940072535146572) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 14698143899) (lf 1008918475777507404) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 1008900881645305900) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114603743) (lf 1103469878763061256) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 828753600296828940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 1071939182069088278) (lf 4630814725)) (node (lf 55528894308389) (lf 6715389545532692463640) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027628456416746422278) (lf 8265042165009354391606) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738601) (lf 1103490771363348516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 83572212711448) (lf 999900283755282474) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 126450682724392) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 1026926275271098432) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 134705073422430) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 900819985864507399) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512780695877238806) (lf 900814488306352172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1745049) (lf 1026937270387376212) (lf 1745049) (lf 1745049)) (node (lf 3227913) (lf 8191120055436793167880) (lf 3227913) (lf 3227913))) (node (node (lf 120957017686156) (lf 116555346771979) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926223028256) (lf 1026920777309929524) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 1103469879031496716) (lf 17248821471) (lf 17248821471)) (node (lf 3522869) (lf 891789699013197836) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3482023) (lf 909828290536620064) (lf 1122439)) (node (lf 30239724216359) (lf 8412535036313332006936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477237857281687560) (lf 8486457137089800208438) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 69826438324271) (lf 134701315325990) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187857) (lf 119856096297000) (lf 882802290967740464) (lf 1187857)) (node (lf 7449468967) (lf 1035933474257109032) (lf 7449468967) (lf 7449468967)) (node (lf 1843405) (lf 9371900862525073948744) (lf 1843405) (lf 1843405)) (node (lf 206716307161204) (lf 7231790284410349322248) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143619751945) (lf 954868679756480523) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 8412535047308448284716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 1026940569861783642) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 8191237149027105013768) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 119854821228555) (lf 10671579287) (lf 10671579287)) (node (lf 1153027619828400288) (lf 954873077803057204) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 1103475377126588436) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 792714905257377812) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7305649325995941199894) (lf 548899)) (node (lf 10805780625) (lf 1144039658134208523) (lf 10805780625) (lf 10805780625)) (node (lf 55531042054213) (lf 116556286296116) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 738675009538785306) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3506557) (lf 8191264186018032074788) (lf 1138699)) (node (lf 26940786647049) (lf 8412724187497681911832) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 9371981917422762115126) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 891809491497566256) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 94565113888779) (lf 111063023288394) (lf 3422724115)) (node (lf 11879702701) (lf 1008922871206674472) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 8265096220299510841420) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708850118878) (lf 6125039683181291503624) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6789122479188201341064) (lf 1026930672914726923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465551409306) (lf 8265096202707324796972) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825498701915) (lf 1144039658134372452) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3375457) (lf 999900282413105174) (lf 1597603)) (node (lf 15235063971) (lf 774702701744554008) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 126450951569460) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 1103489671583268896) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13758505101) (lf 83572212269080) (lf 7305793449980110340134) (lf 13758505101)) (node (lf 11745452195) (lf 981879282806915112) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 954868681233039424) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1103490773510832196) (lf 2023603) (lf 2023603))) (node (node (lf 10182981044251920580612) (lf 126452897726516) (lf 1071967769371410506) (lf 10182981044251920580612)) (node (lf 1466515) (lf 1035953265466703912) (lf 1466515) (lf 1466515)) (node (lf 1826967) (lf 1144026463994839116) (lf 1826967) (lf 1826967)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 14832378011) (lf 112159246712908) (lf 14832378011) (lf 14832378011)) (node (lf 140200686117023) (lf 1026915281094344748) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 1103478674856214536) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 828755799320117260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3359083) (lf 8781442897289941483546) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 774702705905336344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106338197510) (lf 900819989085880374) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757367775272) (lf 1103512761596231716) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433745) (lf 1143997877296545816) (lf 891806191687614506) (lf 1433745)) (node (lf 96768634470540) (lf 900819985864507432) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893198023) (lf 9371981922920320254016) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 5903588682303826657288) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 918834384642424843) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 1008900880973856812) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239497) (lf 1035944470581657684) (lf 15101239497) (lf 15101239497)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1144030862041055239) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1144014369366392884) (lf 106115691389089) (lf 106115691389089)) (node (lf 2105569) (lf 134702523580428) (lf 2105569) (lf 2105569)) (node (lf 3522871) (lf 7231799298206673846292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3162487) (lf 7305793446681575456800) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 864774698452910104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646791) (lf 8265123229802647207990) (lf 1646791) (lf 1646791)) (node (lf 13503584176538449985582) (lf 792727001160351786) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214731785) (lf 126452897726504) (lf 882809992917844030) (lf 2214731785)) (node (lf 12819243183) (lf 954873077803057192) (lf 12819243183) (lf 12819243183)) (node (lf 1843345) (lf 981894677043822664) (lf 1843345) (lf 1843345)) (node (lf 1007707) (lf 666607518621007880) (lf 1007707) (lf 1007707))) (node (node (lf 101715094462613) (lf 1008911876090232843) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 9371765739143089799212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867162) (lf 119854821359706) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 8191246156226359771144) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1035937872303685684) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103490770289606676) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 909828289731313684) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 7305658333195195957270) (lf 1204357)) (node (lf 15100813457) (lf 126451891093511) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 1035947767908483124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1103478676064174106) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 3408255) (lf 7305676356389798494246) (lf 614411)) (node (lf 10920940892388331929636) (lf 1026904285038542872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 981897982156300426) (lf 8043681241621995257920) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007699) (lf 134702926594110) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 94567329103916) (lf 7453376422963449479230) (lf 10403094675)) (node (lf 11879686289) (lf 116556286296104) (lf 11879686289) (lf 11879686289)) (node (lf 1531287650685304852) (lf 9371900864724097204300) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1148553160883421374) (lf 7010483398720960593928) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404368998033136959498) (lf 109958276907019) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956063) (lf 954857687056285740) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 139646433427562) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 666609717644263436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 882787997316579350) (lf 1409359877)) (node (lf 12013887651) (lf 954846689523728408) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 139646433312820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 134700912672800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758734477) (lf 900803497686532120) (lf 8781541983078813581350) (lf 13758734477)) (node (lf 26941055131661) (lf 100059182432296) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 8412697187890150195264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1108019663920054450) (lf 134703328591940) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10268876933) (lf 9060565044) (lf 10268876933) (lf 10268876933)) (node (lf 1387172460461588500) (lf 126450951569448) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 981901274113589332) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 7453232278088559411208) (lf 3350935) (lf 3350935))) (node (node (lf 10805747853) (lf 1008922871206674439) (lf 10805747853) (lf 10805747853)) (node (lf 17114325167) (lf 1144008871808679980) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 1103490769484300296) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 792710507210866700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3506539) (lf 101165405372442) (lf 11074183301)) (node (lf 125355869642914) (lf 981868287690702872) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503777987) (lf 8265060179407863906358) (lf 15503777987) (lf 15503777987)) (node (lf 58830516477995) (lf 792724802137096230) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 100064618266664) (lf 882806693846089776) (lf 1695883)) (node (lf 3288719403) (lf 100062672109608) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8412634141893413404744) (lf 16040714439) (lf 16040714439)) (node (lf 17114783975) (lf 7231754255613330292744) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985488019) (lf 1035927978913873974) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 94566053478444) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1144030862041350228) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 891813890416492552) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1026940570868416602) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 981890277923356724) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1103492968776024076) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7231844334202947633172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 828753601907441700) (lf 40134926082057)) (node (lf 127005875364007) (lf 8412616101106624823320) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 981884782378696758) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 1103489672254357546) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 8053391371) (lf 104465953521726) (lf 10805715085)) (node (lf 16040452267) (lf 1035937872303685672) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1008916274808094792) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 828744803935240200) (lf 2007261) (lf 2007261))) (node (node (lf 10805780631) (lf 105560230330379) (lf 10805780631) (lf 10805780631)) (node (lf 105565532897432) (lf 864785694508711980) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305051) (lf 1026943867457142880) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 909801898499457032) (lf 3408153) (lf 3408153))) (node (node (lf 53330676293663) (lf 123152416636939) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235326147) (lf 954875276826345524) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 738672810515529750) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490121) (lf 7305793440084505690132) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 909808495569223700) (lf 548869)) (node (lf 10625756950164884619280) (lf 1144037459715145824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 112158239719476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370116) (lf 792716006044074006) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 7231916400593078714404) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 9371864807339775852568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 1008906380142968886) (lf 58829174317131) (lf 58829174317131)) (node (lf 17248936113) (lf 101166881873968) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187977) (lf 94561490010123) (lf 107764488405060) (lf 1187977)) (node (lf 35737416622125) (lf 1008918473160097832) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1026930674257133640) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529118) (lf 675614717875765256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780629) (lf 1144019867529101376) (lf 10805780629) (lf 10805780629)) (node (lf 12819259547) (lf 9371846803936382615596) (lf 12819259547) (lf 12819259547)) (node (lf 15101305037) (lf 123153356243040) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 5903624713299868942348) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3490139) (lf 828759098526138390) (lf 1335431)) (node (lf 2885984291) (lf 8053932039) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1035951066443415604) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1071941381964808218) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 83571943604235) (lf 855785095410728998) (lf 1155085)) (node (lf 58826892337187) (lf 1143997876692402200) (lf 58826892337187) (lf 58826892337187)) (node (lf 182524098199620) (lf 918839884214009920) (lf 182524098199620) (lf 182524098199620)) (node (lf 111830139851395718072385586) (lf 16443179112) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 116557292929076) (lf 999906876395864132) (lf 14161240211)) (node (lf 3557187619) (lf 119853881704488) (lf 3557187619) (lf 3557187619)) (node (lf 14832803989) (lf 9371954907919625748556) (lf 14832803989) (lf 14832803989)) (node (lf 2105537) (lf 6125057697579801018376) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 1144024265575612488) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 9371927868729675431980) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 1103463281693196296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 6493974566855176880140) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8191264178321450680342) (lf 4630618117)) (node (lf 29140078338083) (lf 83570937102360) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 7527172402059630149686) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 101166076616740) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385055) (lf 1026904286984699928) (lf 7305703380186586021930) (lf 385055)) (node (lf 1351104630041640972) (lf 119852807651368) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1008911876761583680) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 134703462809670) (lf 958517) (lf 958517))) (node (node (lf 30238247673875) (lf 9329115188) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437260579116744491030) (lf 139646433427496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568218308758) (lf 1008922871877861460) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 828755799051681800) (lf 3383707) (lf 3383707))) (node (node (lf 120957017735316) (lf 1026937269984591883) (lf 120957017735316) (lf 120957017735316)) (node (lf 1581121) (lf 954863182198259764) (lf 1581121) (lf 1581121)) (node (lf 23623114784) (lf 1103463281961631756) (lf 23623114784) (lf 23623114784)) (node (lf 3424565) (lf 7305793435686459179020) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3285391) (lf 7305658338692754096160) (lf 188423)) (node (lf 1368103) (lf 83570937200664) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8043735279319965663286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1103490771497566246) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 109960491499560) (lf 1071957878195994672) (lf 1695903)) (node (lf 4228243499) (lf 981890277923356712) (lf 4228243499) (lf 4228243499)) (node (lf 1843407) (lf 8486457146985404858440) (lf 1843407) (lf 1843407)) (node (lf 2023607) (lf 6124985639985762959368) (lf 2023607) (lf 2023607))) (node (node (lf 18143619768341) (lf 100064887242806) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 7822239236948668891180) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844702937114) (lf 9371954915616207143002) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 7231979435594699227144) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 119853881704459) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119024) (lf 105561169854516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181459523) (lf 1103469879568367636) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 7305658332095684329492) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 828750302432985110) (lf 548875)) (node (lf 106113677910169) (lf 125353386246244) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042021443) (lf 1026937269984591924) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1103490770423824406) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3416479) (lf 101166076461092) (lf 900799099506311300)) (node (lf 26940786663433) (lf 8412697165899917639704) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 9371972910223507357750) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 855780694478536752) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1026915282369413164) (lf 108864000032838) (lf 1204243)) (node (lf 11215841098488869093392) (lf 112158239719464) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 109959216709704) (lf 1728707) (lf 1728707)) (node (lf 141304358887615) (lf 7305604282303086018568) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805780617) (lf 981894678989979720) (lf 10805780617) (lf 10805780617)) (node (lf 12752142490) (lf 918828890037256236) (lf 12752142490) (lf 12752142490)) (node (lf 1810637) (lf 9371981942711529554020) (lf 1810637) (lf 1810637)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3277151) (lf 855785094336987158) (lf 1597579)) (node (lf 11208532131) (lf 139647037456504) (lf 11208532131) (lf 11208532131)) (node (lf 125908377215173) (lf 125351439925300) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 1103478676466827296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 83571943735320) (lf 999900283486847014) (lf 81000834017446539126980612)) (node (lf 10994736874783047434250) (lf 864785690750451752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13758980293) (lf 8265096213702441074752) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 1103503967247908926) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 123154362794036) (lf 8781560015069509140550) (lf 46732801155093)) (node (lf 12282388643) (lf 1035951066443415592) (lf 12282388643) (lf 12282388643)) (node (lf 1728663) (lf 9371981929517390020684) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 738665112659066888) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 1026932874287022156) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 1008900882584829996) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 1103472077786349576) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 7305658327697637818380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 828753601236353050) (lf 9463472261)) (node (lf 29140078338053) (lf 8043555118842196099096) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 8412616117599299239990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 1103492970386636836) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187979) (lf 83571944390680) (lf 101166479114282) (lf 1187979)) (node (lf 95119232770189) (lf 7113965608) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 1026926276210622528) (lf 1695943) (lf 1695943)) (node (lf 8523817079) (lf 134706147213416) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856673923078) (lf 900819990092513334) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503480342) (lf 918828887084269612) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843401) (lf 1026937271326900308) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 828759097586614280) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 116557293224020) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 1035927976698888244) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 1103472078054785036) (lf 15101321377) (lf 15101321377)) (node (lf 3359031) (lf 8781541968785162420236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3359091) (lf 999900283084193824) (lf 1237127)) (node (lf 56628540153895) (lf 819738702179123224) (lf 56628540153895) (lf 56628540153895)) (node (lf 1477237857281671176) (lf 954863183674900534) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 69826438291535) (lf 1103512761730449446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 123154362794024) (lf 7453376415266868084784) (lf 1140957193)) (node (lf 7449600047) (lf 105560230330408) (lf 7449600047) (lf 7449600047)) (node (lf 1679505) (lf 8265123239698251857992) (lf 1679505) (lf 1679505)) (node (lf 206716307144808) (lf 7305577260705321746440) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1261025489527685140) (lf 954868683447631936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 8486322023603420708908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 9371972930014716657754) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 882780300735184904) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 119856096542810) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 981894675969933364) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103478675661520916) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 855785094202769428) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7453223278585886048278) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 126452897759334) (lf 12953329817) (lf 12953329817)) (node (lf 55531042086981) (lf 1144030862041055284) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1103473178505953306) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 3539325) (lf 999889284209819684) (lf 106507)) (node (lf 57727649128485) (lf 1008889886529028120) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416439491) (lf 100063612059702) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 1103503966308384816) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 94567328989228) (lf 122058139566174) (lf 5570207763)) (node (lf 12953460911) (lf 1026937269984591912) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 1153061708850118846) (lf 6272613635771236352008) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 1026930675532202056) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 126451891126374) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 7305577262904345001996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 101165136936982) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 83566373699608) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 126451891093556) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1103490771094913056) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 819738704125280280) (lf 882796793409601574) (lf 112711552868493)) (node (lf 783720904639398026) (lf 1008900880973791272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738501) (lf 954868682172563520) (lf 14832738501) (lf 14832738501)) (node (lf 1859795) (lf 1103492972534120516) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645284720644) (lf 126450682724363) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1387172460461703204) (lf 125351439925288) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2023623) (lf 8265123246295321624660) (lf 2023623) (lf 2023623)) (node (lf 3260675) (lf 7010510420318724866056) (lf 3260675) (lf 3260675))) (node (node (lf 10403094669) (lf 112159515148364) (lf 10403094669) (lf 10403094669)) (node (lf 12819292335) (lf 9371972904725949218860) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 134702523547656) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 7305676342096147333132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 882806692369694746) (lf 10000375941)) (node (lf 125905692565667) (lf 774702706844860440) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512067) (lf 9371846809433940754486) (lf 13490512067) (lf 13490512067)) (node (lf 13282196222757233557544) (lf 1071946879522947108) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1695889) (lf 94567328481320) (lf 8781541985277836836906) (lf 1695889)) (node (lf 95119165653132) (lf 954863182198259752) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 105561170198592) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 6124949611188743929864) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615985504407) (lf 954863185621057590) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 1026915279751774252) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101239449) (lf 9371981933915436531796) (lf 15101239449) (lf 15101239449)) (node (lf 3195149) (lf 792708308187611144) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1144030862645379156) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 900825483422728244) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843361) (lf 1103486371706159116) (lf 1843361) (lf 1843361)) (node (lf 3162431) (lf 675621314945531924) (lf 3162431) (lf 3162431)))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 882793494874718240) (lf 22541666164741)) (node (lf 88859811120685952419553286) (lf 7527172385566955733016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 8412697182392592056374) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 134702523826218) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 126453166161960) (lf 891817192172601406) (lf 3288473609)) (node (lf 16040468655) (lf 981894675969933352) (lf 16040468655) (lf 16040468655)) (node (lf 1008919579920498832) (lf 981894677983346760) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 25502367860) (lf 5682272789415183171592) (lf 25502367860) (lf 25502367860))) (node (node (lf 10268893333) (lf 1026926274868150283) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 8043645201829859950636) (lf 106115288719513) (lf 106115288719513)) (node (lf 999920078253801626) (lf 1144034160576118874) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 891787499989942280) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1026943867054456843) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 109958276907060) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 134700107366420) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 999900282278887444) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8781397859094644441110) (lf 1335429)) (node (lf 15101075617) (lf 126452897874022) (lf 15101075617) (lf 15101075617)) (node (lf 97926681079912863791333380) (lf 119853881704500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 792718205067329562) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3441023) (lf 828759099599880230) (lf 1155211)) (node (lf 10920940892388331929608) (lf 1026904285978066968) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 981896882577490058) (lf 8412616123096857378880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007667) (lf 134703329247300) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 1144008872681259052) (lf 7453376426261984362564) (lf 14161191059)) (node (lf 12953460881) (lf 1144030862041055272) (lf 12953460881) (lf 12953460881)) (node (lf 12544308434414017740820) (lf 981896876067078220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105599) (lf 7231844327605877866504) (lf 2105599) (lf 2105599))) (node (node (lf 10671579283) (lf 109959216431111) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672815) (lf 9371900847131911159852) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451359) (lf 16443179131) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 7453376400973216923670) (lf 2483101701)) (node (lf 15235113123) (lf 981868287690604568) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 139646433427508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1103512761327796256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 918817895927611416) (lf 909818391173873702) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 105557411659816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8486484164185122619456) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1103512763743715396) (lf 2007157) (lf 2007157))) (node (node (lf 14295441557) (lf 7113965579) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 126451891093544) (lf 1499191) (lf 1499191)) (node (lf 14967005335) (lf 981901275053113428) (lf 14967005335) (lf 14967005335)) (node (lf 3416479) (lf 8191102041038283653128) (lf 3416479) (lf 3416479))) (node (node (lf 14832378005) (lf 1008922873824018516) (lf 14832378005) (lf 14832378005)) (node (lf 17114325151) (lf 1144008871808794668) (lf 17114325151) (lf 17114325151)) (node (lf 23623114846) (lf 1103492968507588616) (lf 23623114846) (lf 23623114846)) (node (lf 3244337) (lf 855785093665898508) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 7453376403172240179226) (lf 13221666949)) (node (lf 1026915284114751620) (lf 1008889885857579032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 8486421108292781178934) (lf 15503843527) (lf 15503843527)) (node (lf 13355992209000575549514) (lf 101166210785318) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1302663) (lf 100059182333963) (lf 891813893100847152) (lf 1302663)) (node (lf 3288719399) (lf 100063611633704) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 918844282260521032) (lf 16040845519) (lf 16040845519)) (node (lf 2089207) (lf 7305541231908302716936) (lf 2089207) (lf 2089207))) (node (node (lf 12282159251) (lf 1035927979182309430) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 1144008871808237612) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 8412724223781565628506) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 909828288926007304) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 1008911876090232884) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1103503963892465676) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 7305631310497920057364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 8191102056431446442020) (lf 79790579942186610048679940)) (node (lf 819750800901554310) (lf 8486403077401597247512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490495625) (lf 9371927874227233570870) (lf 13490495625) (lf 13490495625)) (node (lf 17114718415) (lf 1103490771766001706) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 9329115176) (lf 1071961177267748926) (lf 11879456909)) (node (lf 12819226791) (lf 109958276907048) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 1008916275747618888) (lf 5704933395) (lf 5704933395)) (node (lf 17181868252) (lf 7231799291609604079624) (lf 17181868252) (lf 17181868252))) (node (node (lf 101715094462601) (lf 105562445267008) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416630936) (lf 8043681230626878980140) (lf 12416630936) (lf 12416630936)) (node (lf 14832853205) (lf 1026943868396666976) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 999873891047030792) (lf 3424537) (lf 3424537))) (node (node (lf 53328528744465) (lf 123153356161031) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 981896874993221684) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219359170596) (lf 1103473178237517846) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162443) (lf 882786897804951572) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p39853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7e32c8746a53b00ec0574765819a1d9441888690ced4a3e07b84c1251d4a6e05982d8a53303dc2638615251d4a5e06687610e9a020a3b3c76701994a5638283a2829b01940b5814ca527196c2485291867e09fa947c29b08d21cd60328734a51b1d74066426584ca09d2438c88f10e21a9a945c065051600fc03f52898e9a1efa943c16b01ea0a3c16f87a0a50b0194020846b01014a0e1e48310a5031c1433b51fb817a0b5a3d0c065244220c43d08273002200148fd522180ca1d443bc9220a42b485413b527f80ca05ac0a7527d8e0a0e823ecc8670fb149ee90c87868337005c066819b0e5d1ebe41887aea4f30974130927784620b523fcc7dd0ff1483e90780cca4eb016416792738462096a3afc75f01991cc60668731033149c607f8320a47348e4102526f86360b52932c16b24c906160c28382a4db019407780ab010249ae3a68758a4d304640a551e780e2479a154c09b05514936360924ca4cf0c241e8526580ca03d40e982050296498e90c8792a4c303fc1688320a4bf21f43f1525d80b2072a92dc2f304fd1bae37592598dee21ec447888c8f4f21b43d3525782fa151a92ac04f0399494e22d8546a4a3085c1f446ed8d8213ec37647438e86206a8f3c2f323cd493e8ce85c0a49b1b3c375524b913a20864478820a493199c31a52478cce1a3243ec87f10f949163b280cc902b223c40a473f8e7e1bda921c5dd248318fc8a94899913622648e9523f89a603aa91ec06f03e60d5c0b147ab855603340cd87aa8f53221c3d4523b8456186c13c479d90ee1e7291cc7930e9b21dc3a651ed80d20a3c8f6523780ce053291ac16b040948460339210a46707a4918c10b0bae08828e2c6c7066e471437547bd8f561ef418751ed807a01fa3abc8890ead45568f6830e8e8f1a9c37b915510dd1c2e3a3870aa45f1b043a391d2a3eb1a9c8fa8840a45b22243d55215a42a1e72912c0692449483e3ae88870ea91e6607982c1061d1cf6027805103951cee3fc80cd0e7a1d9a396c7990f421cb439d87490fee483a915c76101991cd6066875d0ec21cb439a87490fe6483e9078082a45321dc3f952278f4220c43fb5225845609d2911c3f508a9488603f80030295487e3ab87bd91121ef290ec0a5243713340755217a42e0332909d2130199486643b8774a42f1dd490ac8770ec1484e3b191850295484606687610e6a1dd40a847c18e761f02907c007089d48364438770a417019c01f80f502d647ae03f80cd23d61d22904c07106aa09fa3c4c8670f1147de8fb8798a40f07640a5520585fe0dc2901c8870f312016036808a8f0b22243c247ef910e1fba39cc0cd0e631e140cdc8890ebd00260cd87850f121cc439c875f100a0334004848ca4031cb43c78206a3ff034c19051fd819a1d8439a877502991dde3bb88670f3d47ee0a5807f23f31dc48fbc8870e911dae444876aa3eb226c437517d814a45f28f9c73b0f4147c644e8857911e215a132c7a1019a1cec3b2425d84ba007c13251ef845609ca8f6c0cd0f7647ae443875ca3d301c417f91e7845e09fa048c06d01214796367870923c7451c37451e1804200d412d516980aa45a28efc6d523bb1c243a3c8990e8e222e44586f6a2931b3c8a451db89a61a0a3eac71f0cf21c5a3a2c7450fa9476611c823b0d7946962c791a48ddb147440d86ed0e871d0c44151d782b60dc28eac6d10c8a1ba28e9c6cf2385471643d87c5911e1f123a0c87d0e821f8c1e545c38dee170c8e2888ca3a308d401b51cf8462016412f51cd8dae1c2a8e5c20107991f3e44d87cea39316fc8e3c815238b223c41b51c38de21c2a3e3c7c7079a1d043f151c19132226c3e151bf8b1a1bfa8dec33922ff1bdc8bf87c6a377117420351b98d821bb28dbc5810dfd46d6192826f069121ce43986a6902f21fc40b47818e861e028d9c813103f226c40f51b1903e226c43c51af8e821f4c1a551ad871e0e4419982b6a35721fc3e351a9863e0c5c075421d8b1e02d410e81c8a34f08fc17e82b6a34b086c05a81c8a3471aac8ad51a185f20ada8cfc5bf233b21f443f88388c0f1b24303519b8dae0e6c1a45199803a00cc21e5197846608c41c95195871e0e4c8c9c0a304620bec15b51918a8a14f4094518f80da0414045516f87fe45ba8c6c0a509aa0ffc250518b861e1e6444387ba8faf221c3eb518980e61b8c23051878fea46164338776a30703740718036a3031bdc422917f90fe224211ac233046a1af28bec4d7094145ee0c8855aa2f301b4085818f090202328bbc4df01d545d62ca85c2a2bf040c036818f22bd45ce0c3855a9057221c415517180da0414047516f814a135424c45cd8b9a172437f515d814a0fe48ae516d899e45ae039847107ee11828b4c06d020e11f4047516783d6173c8b2c4d10b75458e03684cf08ee11828b0c06d020e457e23e808ca2bb12bc2668498a2731bdc1e5888d111e1f8239fc8910e821f1c446873f10f644e28adc58f0dfd456637a848b0ac6455e37b881f22ab226c44551538d821bac2ff915190f6210e4478842a29f0b1437b87b710da224a8a6c6f5091615a28a5c62f226d45263758709228f21e48a2c89b1131450e35b86b30c7218cc180827ea2831b0432886eea27f1b0436986eca27b14242858036a2771b0489cc6ed0d320cda89bc23705f20a1a374c6c10dd1) (ReplayFast.packedGroup 6 0x4a2c8fb8272a69f1c9c1f4534d80de07cc075534b8b9e08829a4c6df0e4216b438c5347a4d602b29a2c1f502c51a1e34386fea6270414989534382fe48f400e8804a62701449895341a6660f1299fd219029d4afe03792bea67b03a427b533b8aba067299cc7230e2d4cde17387830f524cd400882aea66b076c0cc5333865a0e4a998c3a901d54cbe34586fea65b0bd40fb920ea2ef07dc8bb532b87e2113296bc1f300de4b5a1b4c207015a1d5c3c8436386d20d8c35e532985be184c3395177860645da3b6c76d0eb14c9e29c910aa64b00d41305323866e1f143f083caa643133c27b531f8e9247b298ec3d707054b9e9738748a63700d421f5317907a1d9c3a487f9262d4c661848204a62f020c003844ca4c7498c91b518b85be184c8c58274a62b1e8c3fc8450a6270624402527ba4f60672988c02704b54c3e0e086fea61b1f04188530b846a098a984c083260f47dc8f753058bb21bfa981c05310094c061ea8378a5ff1b7c38a52fd8236058a97dc1d9023248da97cc30325ef137407552f5808602aa979c47725694bc6389830307894bbe8c08600a5db47bc3bb9206a5d748640a652e9a41a481a155c0ab000a0aaa973d20d02994b9608084b9017d4b8e1fb8440a5c31d6496fd219246d1ef616e82270f7a0aaa962c6f70fce0f32960c3fd07f61af294ec07f23f2481a387c3030e1e0f1294cc7210dbe16b438a529380fe1d249069236a5231f3c3e1528f90ea4a3641d85bea50f042c27b5283894e4a064088874a4db1d5c055523b8f3e46140a8522f82d6481a913c6e706e90dce373836c86d70dac35a8372a447489c2275215807602aa905c11902a11d860388760a3cb132c9404009813a00220b9c09702e509960348264a39b01a490a470b8de21c2a8a4c09d251d226e16f92988e5b01ac396489783a6482a44ac2e12505224e04e9292912301ac91d488f8986488a446c6f1245d222604b926c910f1bc48a4487f83a64b1243bc073252105360e9814c90e7074c943486f812e4a72436c6f123c921ae37891cc81070194041407f80ca01fa042c065010902060328080810f019404346638de6198a332c6f30cc9198637986608cbf1bcc32f45678dea159a2b1c6f50ac518063618600833302640cc427380d209ca057c097015d02c604b80b0855b026c15642ab81360aaa0cec099033911460358450889f01ac22740ab812e02aa247c09d091d1136035844c88ab01ac22a445380d6114a13cc06904f109d6034827484ef01a413b415180ce05420a7c067029d052e033814a891b027424640ad812e02b219dc6c706750ce63638338867b1b1c19e45218d8a148228fc6c50a3d1476362851c866f1b1c19b42af81360aba248c09d09211c1e37887068ad31bd42b445658dea1592377c6c10ddd146e362851a8e131bc4384470d8de21c32301c6c30c0517f636185fc8bff1b0c2ff408b80de022a434c17b2581219e43f88728fa721fc3e9477f90fe1dfa422c87f1089217e447886e901b223c40647b3911e1eca399c8770e651db643b876c8db7221c36d45eb910e17aa41ec88725191cae443872a8fff221c42f47e9910e1ffa3f3c7e90fcd1f363f487cc8f731fa43dc483b907a20ea413c83d104d206e41e881a902320f440847fd907a1ff242dc86d10b52136436884c901f21b440747fb90da1fea423c86d108d1a9e44d86a690ab226c42a47dd8fba21aa429c7dd10a520ce3ee8832906320c4434485190622142417c867105d1e5643387948e5f222439747ed91121fb23cbc8890f2d1bde44b86f690eb225437b486f911a1bda41fc8930ded1cde44886f68db721d436d46a790de1a9a2f5c83f0bd5005e39b80168e671ccc00b472f8e5e005a395c72b002d48e607a8065247147be03491eea40f04640339206a5bb074495952db81f6013c402525b80e2496a8d3c0a3234d468605191a08933029424c40bf813e02fa304c6c90c11452e038914a84ff01c413f449b814a126a24fc0a5093d0a1e0388286850701c4141428180e20a02142c07105090ade05182b688c301cc230416380de058a046c06d0119024e03680928c1b1b24306460b8d92182a295c6cb0a55023e036808ea2e3014c8b8515f80aa457a89bc071226d4b6639086fea5af0c0c91f52d580de079c0bd8162a47348e403f52d38572096a959c09925654b463e487b790da1eda8f6c0f723d94b3e17080f907920c32958c0f9256149a60ed8069068a49a2966c5bb259714342bc52c9a4421f6e41887da90131f74404408b80a2022a3c1c8870f054b1e04b80f30582011405552c58222059c0a552c3849a454a960c07103ce0d6c0b152bf83ce03aa95ec03508854aee1178260a573054c094516180aa458295bc2fd0d054ad60368053011d1d8e2b08746819b1d8c06652b382260662948c10d099e03aa907c10d0eeb13440754173a41e02ba045c17301151dbe433876e8ec3019406680650ec221dc3ba929102954ac61e48204a55f1c145a052ad82020732955c48b15ed4aa63f78748a42b485406651ef85ca47ba953c10d25454a963f8880191122002951c0a305e203aa24ec0a509391d7603280cd0eba221c3a48083000a0992900c31d01d51dc690087708fe703343ae8761110e21dc3a487f30102001c22644a1814a1282950c07105e603aa3d0c3450f41)) (q (ReplayFast.packedGroup 6 0x1414a85c6e70d7954260288090aa0f1054a82c5df0bf952e634b8699297152b637083b12959540e209864b0bf954060f4943ca9ff197c8f88706a9fb10549e754fb8d42146430054f98bda181aa7bc81110915006304860700c25002256c83f101e12b2a7ac5950ac553ce05e82d4a9e3108c21880368593092c18482c8a9df3cd48548467215553b684d90ad0cb642caa75c26f216153a62f6845b0c71539e39b91ab066d47de8fb8082a9cb1b642f287468fab1b743ea54e3814a0284a70c5830aed537e016827ea9bb160ca4a54db9036146aa6cc09f0056006c05081430395416e2ca905aa9af04bca6954d58d964f22a69c3390f9a534644291b8a99f027c00d80a3005a098416b54cd8c9a454aa65c09f01460b52a64c8470f91531e1928338a987027c05094c2891304ac0e54485898a1d920cdc4850912066aa62c5df0bfd530e2c4821f03915306245865ea97f13ec28e54bd814a02842bf94b4a977122c33254b98a3a0ce4a5bc7cd10394d6604f802b003602849ac81c4a96b141c2bc54b3842e0dfaa58c09f01460b5aa57c03b00fd52b63918718a9574df416b54a9907e211c2fe54a790b619829c4c4c1271152962f686bca9470b5ca50c01b005a0982937c09f014649baa4fc0a5014214342d8857aa93b13eca4dc59522b146be8d7889ea9131f34a445499910644faa4bc5950ac9525605280a12595524e01d808124d621baa48c09f0142162410c81c8a91f219c44f548d86360fb2a45d3fd0a35522644286e8a90f0be411b8280a90b4a14a41d1f9029552061799474a8ff016c05f547d962e2c142098af4a3bf1bc433491dea8f708f411f86bca8f31af411f8392a8ef208441b85c0a8eb08bc140547380d20894395547182120f74190546f898a0fd430d8454a8db186c229546b893612842c093b6a8d30274261883ca8cf0a6c858546585d6078c915546381e603e476a54618daa1c22a2fc10928bb07a4075545b821251660f580eaa607040c9815457879a1f843f187c510fa44ea44cc89910f151568a886e8a8a7177c30049afa87a03ac05083929317514c4c58415135d514e20b841113255146360944fa4b244fa9b9d37308994e1626e8714869f4e142294347868e1a641a7544d8abe1232a25c05d028551263178286a88f076408c8198a88b0bd419054438eae02b2414c7e71051510641d8874a87f196c33a543d81460bec075543ba2ba3e62a1cc2ff04fd50de08881191f0950d6397874aa4db49b43a551fd80ce47f2a19c785033150c60ec92df0f0e0662a17c061006d50b62f986e50d7902de05b82d4a8571324308844ea8131354a04521783a6485c0a754298b7e20dc41c881510fa148428e84650d2e1ba2a13c661284b0e5ca11c2a30719508634a8706a83f0e1c9a0541d8a92153c21e541b81fe02faa0cd1ab0fc5505e1d29415865a0e32a09c58f017a0732a08c5dd0bfd503e2e0883b1145503632686e8a8171adc3034a2185f60f1249bc937144150261ff8460a80f211442c480b817a0b62222c80b095510ee21d80210889501608080bea807016c25a940187f210f29ffc3250f9a0cda9fec81b10e94fee40784aaa7f321ec9e653cf902a210c2fe86a10a354eee20b84aa944b02f49dd4937a79e21ec49b8a250d821bc442f53f78352072a9fac4330a55198e44588550cc54fce0ad93f18dce151a9f7c6e706dd4fb6192839b06954fae41f93e990b619929f3c6b70c12181c03083fb08794f96373815b06dd4f8e39286fea7c30e5c1c753df8b22497a405c85510154f7641b85bea7b717c401b53d98b2a159a9ebc81b110646e29eac099013a4e649e9c4fb1046205c28e53d18a1a497e2c1925ea79f24dc51293cd8d9e46e29e5c87b23714f2639386fea78f20dc41c881510fa14749e2c69723714f0e10085c6926f1c7c49b53c1828214aa9dfc5f10bde00da9dec51d02564eee0e681fb0b8d4ee60d493b78a1a15d2900c31524014ed635486fea73f1ab437f525f835215d250cc6810cfe4e7a505c68101d5278e8dc89cba4be0f3249bca190de6026404e809b126e272c43a888b104e215433286a10ad2160c4f149cb8132027404d86c50d1e1a444e586650afe21744f188270ad124de49b8a190de6222c42a93ab14164ece36486fea7631bdc34991b8926f1b1c49b53af85fa4eb611882b6a757027404d939ca75321f442c53a7a4b246e2388c711071d4e9641193a390fa46e29d0c4d1273f13d4075539d8bbe19929cdc7290dfd4e6627d8568a72f1b7c38e539580d21fdc91491f32456003413a5393813a131441e53918b0215e29c7c05d04c14e363ab87f0a7170a6c9c4c3f508d24e1e2279385a552020a3bac1eb02161dd29c1c067111e461c0a853818086019c07880ab10fe4dfe9068754a6fb1b24130537b808203dc14d846b01054de607984a5008e05ca9bbc58903994dd60208467089e4dce9548080a6e316bc9b7c50d0ae54db635e8235006e17bc131536b8792075491c536983be0d140a553678a1a15f42d2857285571d5c91682aa8f7b0aec3de53658902024a315c6250c561af2398c09b05ce1cc29b1c4690c2a02148fbd1f704e949a61a292690eee09ca9b0d2c108794d7e1f186fea6bb0704997535b899e11829acc1430b1a07229abc67f0e294d5627d8562a6a7465c1305351844a) (q (ReplayFast.packedGroup 6 0x402e3a1900b08c6156c0c691b6a017402c225854d27e9402e3a185270d9601cc0368f5d031a4482804c6990671401eaae887a8e871d0c22580732002400c2e58a011de3191477847438896118c07180d100e21d0c23384692b4a3ffc7f590090b9613dc25184af096e401c6fa89f90c3656a480553f5918a01f44774ef38982566a3a1c06d00e23b9c779844b0e8615445008ef50c2a3bc632589f90eff56644fa47438b963bc22e2c7430dd1112e03685bd089617147798ef100da01c47738ef300e63bbc2318029003215342998ef508ca185477684412a8e1dfa952c7f524524614915800b246d3bc623180e301a213dc251806d0ab6162c9fa85050a5612bc778806d00e23b9c0398eef1dea37d430a8a09143d17162de844b08c601cc03685c51b7a3d740c6855b242f149c890d3c907051716225921722425644ac992a50c361712ac9c66700e601c43088637143e194447a559188c601b4ac6855b0a4e559c7b8cf8108ca3dc2ab3c6cb2b514a96038806d1e81171617684c90cce448422585c508c601cc038806f00da018c783863703a6563495288ad1ede07fc1f89592a85348a422a5121889601b48905217889601b40c691219ec6118c036844b00e23cd4014801908ca18547ad8529088256643bfca1f285227222e2c06d0b8a20e443e877f02e2446c0c681871e35446e4579141119d40162f686089d8b149c37f4a098c8a192c5044ebbaace3d023fec7fd11051e869c987488c770bac3d0444b8c7656442258887a23601c403986370cce118c037958d031a156c36585271d8a119c80290b71d761a24aaf95ad21da221c83b4ec58ab61b2c03880730c6e199c0378ec52176410c344955f2b5a43c483c888781ee0a3c16f816b03a61e84467888711a9446e039846300de11ac23495af2b1a063489090390a6605acaa395a6889718ecac884630896446c23592172b5d56c611084b7279156be039958d031a3ad483a855b0a4e56b290bc46b08c601cc037958d031a40e40b59216ab574d1c03f5217919e1914464511b88c601cc763806f208606342ad85272b5a41e40b588c9119e467ca87444b8c76564423180e301a201c4037806308ce11a480295ab1d7a42dc75d9127031a13dc2ad858b2b5a41dc07a816b254a233c453861b0896485c894911b110e1c4c46a55ada7925622ad5c63b2b22118cac652a5943e2324a14813f13914016ac6903c8c77118c07180d100e218ec23384692b4a3fac8048fff09ee12bc25b84a3200e13041fa8df52b52402c176861b100e287c32c94290dde272443d8433108617f45044fe78f8a0cf26fac3f50982038c06f860f2abe16ec2ae92a508a918ee23180e301a201cc0388fe71bea400c27b846b05263ff425b863b200a56a634286feab4f233c32588c68c7701cc80180711fce199c30988f50c6f18ec3588636ab13037c0689588ab4b00a400c86cb0d9211046f955a3807647aaac8c0732b223fce7f98ff988d23fe2ad0c46300e65682ac8c46300e65644ad0c55b0a52567eacf846b08ce443aacfd10108d2441aac8c4630a9a46dc234846708c6038c06884f72b2201c485891071d4e0a3c25b932f21c9564647d942911d546de039910d0a6646daaa2c07300e242ac149910ea36f038c06884f700e63a8406f959101c6034427b807300e242ac7508581236e4cbc342910f0c765514888861311e9567686582bd21bd566e04b803b015a1d643aa874d243220f403f826d02953f7e039806f202205a47ef53f58a0a162c9fa55998dc6551aacbc6cf0e0d565638f86fea42f0d141759216ab271cec22a55918b76563e38f915aab1b0634ac5c5290ab5557e36e955eab13064411052a5a54a1232ac3c3f50919561627d851b1026207c96e8564ab0721ecac0c7c5066d55fe1a29212aafb037c0688165044255aa3b6c0ad0eda04d29c3c015000a4e1aabdc41f0fda1d2aab5c06f00da55aaabcc7490fde1132abbd38d015955d6097852091bb0d1446e5323864a4c8a9bac3f126e955cea648336aae34a24187556f92b627e413788eeaab722bcaad88b6aad73f6cab58eeb00de01b4ab6c1671df955ae0378fdb00da3c6a7edcfdb02d605b47e94fdb9fb605a4807523ba47609e2ab4c0250032050a8dbc0e301a246dc27b528da51a1c1a452c39b10d60f2c3f388a4aacf0a247ab528da51a228aab2c5830352071aab1c7c5067155864c888bb040225aaaafc07300e219e431d555d902a1482aadc26f119155662c7843caaaf456c27b555585223ca2aa9c3ab07d5554641d85c49fdb160c37f4ee99fda3ba41498fe2aa9f01c403783bb065a0dd2aa6d1c90a35552e147828b2109552600a8454aa8f01cc03885ed0c715516039806d1eba0a3c86f554380e201bc1d8836aaa8347e40a7553f85be4e52a9ec2df04c91cb63968274aa770cb41c75539844a54de176827481f7013c07d808caa6b460c23053578e3e4d5aa99c0e701ae05f4110553182260672a97c6e10e2d54b617180f3245554ae8ec827e900f123c3398831100d54a62af819ca52b078c1779294a417076490555278a1e101435e55258ae245baa91c2e504f154860ef8150aa3f16042499370aa3b03ec047551b93961bbaa8cc4d9080a126aa8bc83f10b6197aa8ac85b1049544e43d88430bf9544633c86dd0e29543e36886e8aa1b) (ReplayFast.packedGroup 6 0x17362358eb48817112c0df85cd08163c840398e3708c6038c0688fa99dbe13da790c0731f7641e2205c07300de4044088807120ce04ac7ef803d08c6018c01480191f52025c0778fd50eb202ac05682b909463c84831928b044a1d2c397876b081604d483a851708793f560398fa901de01c4833812b1fbe00f43a6807f052641e27ddc46b097241d2707c1111c1d3bbe08892e69c1f4b9c8f647a1814e07122e6c7a103a601bc03981d72082383c22581bf0b9a01bc0398071203a05b407a803d08c6038c06884f70946410c2358293207201fc25c874b1f461d5c45647a1889606fc23180e301a23bbc27b8fd50f4242d42c78fbaa42f4864088887f04d61cca7ddc4a302da03d401e807300c61bfc9978685242e11ac149807f0e921d2c3ab88ad1f763f3c7e382df095e4e4c7e5521782da00f47e690f1115a49ac8f650b582563ff637e81cc8f43038c068846309ee01cc25c84b309761e847b8ceb508d63b1a3d0c16d01ea00f403980630dfe4cbc3428f7105da3ff42358293223e1e8403f4ffd85da05b407a807300c644b48789393263d3f5607180d108c613dc2258073037e01c47ea8faf097242d423590ba9fab01bc0398071203a044407180d109ee128c01e88ad25d61d627c0c11102993dc6892846b22653bbe22581bf1dde1e4c3a6816d00e601c40378f71203a044496f4f7182da03d49458edf1edf01cc00c802726fa3932790c01926213bbe2de844b037e05b407a8206889701cc0368dbd08963b7e2e893e2889701b4039806f1e0206fc7ae844b1e42074c0888167246e1dcc23180e301a213dc251875700da01cc0378f011e4204440388f3b02560384031802728263b1476f84b909663da47b9804b07e63bb415b8f489ddb026c115872e9d8b010c456c0f10159112e039806d1b7a118c07180d108960f86ac483e12aad223e01480190b0a559a225c06d00e617642e9959083ff1adc29541bf80e601b4225888f1faa3ff4a378f81037e3bbc0c692172ad106fe7c0807100de01b426381ff1dda3ce477f8f6f037e078478f88ad1ea61a24ac98f70915b185414882df01f24e5422a800f002a54f20ffc4c71f0201c4037806d07e2119477a8f07031a06fc0f08f251e8207fc3428ec52ad107fe039807100da18dc7b8806305da186c4fc88c9115a115491481ff245555162c5953f8a0a14aaa37cfd5111e4a96039806d25494fd62328f249ffb3f54447807300da3ff4952d1b71eb93ff62c48ffca24301cc03890038dc618e27fecfd51f024f8a4c5c46313153e06036802500321b2c7c08da69fab3ff42358fd5200617542e895a4a007118c7fe846b1faa223c22580732b3e01cc8018591031a2714039806f2241448e1a28872a2031b7c46a4fff858202ba7fec073111e3f548808ffd00e242d403790391d6a3ffc8918293254a05ac0df9074a54b06344574fff80e6223c7ea91011ffa063403890b500de40e42eb907502d63ffc14988aea017191432588c929f2231a7ffc88f1faa01cc8914fdd91021bba7eacfff2016119c447806f0bae4a947ea816b1fb94a967ff900b02ca4fd27ffd00b02ca11a4233888f00de4a947ff946f02d640f2a37c9c520ee06fe0df95aca54b01ccacf500b911e01ccacf888f08ce11a4805818d1ffd402e225888f08ce11a480581e1098e229c039807100c642dcad790ed0d1218dcaae9128a243156c29185270a8e4f24373837ca01701bc81e488f911e3fe623180290032038c0688ff3a83a13da447c88f004a006480584ed111e118c7f943df87be1bfa7f9c743096e12e4ad681cc9e1b01cc03786b70d62151a447c4630e8601cc038806d2ab2223c7ae95450dfe1a1488788fb0c6e553a447c4631fe65564036844b1ff23bac0368029003210f42578f5f0972128c3a18f6307ea01b40378efd03c201c479a84c700c6185444787f1100212342af8f0d265e06c47a79463052254fa7fcc44b098e118c01480191fe610f425c84af00e201bc03184691ff2445481b90b11f8a02740f080ef254a4394ad7816522414a9603890b100de40dc0148019087a12bc88a80630d124464ab482ed28de05949524ff380da01cc2948ff31dd55566231802900321494aac55b58d7656ce35a8546ab5f03dc14782df2b5320f48fe8749000601faad3c22b04c948961729224ab4b01cc76386fea6a30a2c9a855a1867e0f12ac8cdbd0dfd226644c924caacf161c21e555d8c362322aa7c64511e944363a186fe9eff12942464887851254f23a1c02900321b2c36484408897112c3a1807300da221c2e58f611eea06347bf846522423db24e2c02500321b2c0a149a9835254ea4c5c98b1352104c4e24ef18dc2553a443c44b0e86221c2a4846700e6172c778910c910f112c3a185cb110d4fd62a49568a24314a4ab4500b8a523e060c68142910f118c2e885d50a92221c8828ef1831a55a2443c02900324ecc220444b8e86112c500900b110e27e432286d10dd221ec3e288151de2119c89095a10a9a26fc28f86a5067224ba778c44b2016221c4fc8a010c8a1d0c231807100da3d8c7a0818d0c36156c9fa8f80910f402c2258743110e118c039807100da18dc77891b7031a156c9fac5272acd46de7b184651eb53bc6500846300da56347788f62910f118c03980290032221cacf85292b321102890c18d27e9)))) (q (q (ReplayFast.packedGroup 6 0x1b47d985571c1e074c13884f7094612cc4548edd25c23b12454c46301c6034427b84b30946074c088806d009611947dd8757115a3b921b4c6ad0d52151a138c165032222a470781110b7a172c77683f1009622ac0e9806d094612cc13880c5098e0da4771427180e201b40318f111e6609c476c4f1183a60444038806d01f20da476b8f7d1dc53bb60e9807100da3ce47a98f6d05be03e426391fc9157038c014849a8aaf102c22488a91f6609a40c88165037e0444038806d00c6155c45584c107ea3bb479c8f1f1ea63d9c16f81d301f255fa776c11100e201b4031804b1e223c5478c8f1d05be077c9b4834524261dcca31872f1dda089478b92751e253c46025811100e201b403181d31e223d447999369068a0bac3b992130e5e3bb407882251e8a3b6493a8f289e230444038806d1e223cdc1708df49e23044477e48ab80da22aa2abc40b089209a40c88165037e0444038806d00c6155c7918f3d1ed6074c1f8804b1f761e147768f4b0712511c7884efd83a63bf26fac1d31be9262e12d860a8aaf102c134844911523ecc0c88165037e118c07180d11eae155c27b85d58b1e12f22abc5d10baa155c37f806d0d9236ec25e898a9eaf1304088807100da3d5c2e58edf1b8236b46d88db51efb078477e4f578982118c07180d100da13dc25d8f7d1f7a074c7e48fa701f23d5a7e4c07100da3d5c16f8f409f7b01b47924fa7898247f27bec0e101be01c403684651f4e3ce478f8f530dfe18540e980f905220b7c1eb871f2b424732454cfbd013a01b445484b311573dac2328f7c9153118c07180d100da13dc45485571dbe22ac2088dba9f7b025c0368edd08ca3b927ddc773246d3ee610381d30222498a7d9c4490816118c07180d11f6617447dd4fb380da4cbc7d3cdc308ca36ea707c06d27ea3c7a224c2690322102c231846708d21124707844b20ed383e224840b08d209a40c8807120d21124205846908ce09a40c88e0f20ee3e0623187431f563bce25b932e9c1f11241348191081606fc7078ef301de03dc7d34ef388c63eac251819102ca3bcc7c04fab81c60344014801909ee155c21e4f8188d241aa779c4691f5647b4808874a9c1f1124205846908ce09a40c890768893102c2348467037e0594088846301c6034403180f503a611242e884f7094612dc25d84b120c6383c7de8fb91de643aa224c40b08d2119c0df816508c63ecc70790430892112c7c0868b1d7a1bfa7c0c463089643b2224c46301c6034427b84a300c6383c2348467007a04447c08fbd1f7240e422490869f7b074c07a81110d123f2489484c92b353e0623180e301a213dc2518e0f08d200f43a18f810ee61d5c456932f1f79410e07a8165005200642de85cb0aae1dc4276843c8ee3074c08887711dde449a225c74308953ece205846908ce06fc0b284630aa203d401e811101c6034403884f70946410c83184af1f6642fc3b6c8ad0eda13041fa87590eaa48643c187e91dde5614246506380e242da821c0e301a213dc03884b9216d40e607a803d0032009c7c087730eae4b4c0554449844a0a2c04b80ef25161d24906920328e648dc22480c704e93fe640a851a9dfb0b7c6fac0f923f9223e35d837484d306fc09582692ad60594036840b08c601bc4478efd1c12119c6fa9030911f06fc1348169254a01b413481bf02d236dc095956b08c63fe4abe888f26093fe62318029003240e421e85251ff140e62c78ff984d206fc03681691b6e4f226fac0e301be03442eb95b109ed09a6205806d1bea09a48db4df5837e01b403782691dfa04440388f351b6e102c231844b1db6010c7fc84a3095e12dc7af83f52072418c3b9904303c23d849978f631bea3d3c30a829111e9418e04b807100da3cd40708063004e1d5c3978eed044a3d1c79582b705720b2c05780f31e9d410e134806d037e01bc7d08efc84e3010c04b811103a622b407887590eaa4864399883d04e2052a81ccff9094606fc036826908c636dc2258edb008601bc77e81110bae3c6c7f9c1d325c222b2225c0e301a212e427b8725111e1bfa134c40b08c6038c068807308d209a407780f52b3e3f1483884b90bae13da134c0732b3e118c3a1840b08d2038c0688029003209a488a84af1fe509a62058469089606fc03890b123da4394945908f00de40dc088803d00fe118c031809d09820fd41348773207241c443f81d3242e09b4915503981c603442eb84f7206b163c997426980de40dc03890b101c20344031872f1dda09ac13490cf24260b2c0e981df064241c41ec90fc8897102c23481bf007a118c07180e101a201cc038806f00c6009c3a587572b3e42c481b844b0bae044427b84a3095e12e488a8fc507ea02bc77682b9056e433a80ec1d31f43044491b444b80da06fc095806f032a118c3a58757007a038c068901d09ee231425184b91f42112c2c8919f22353e8680788ad1f4140763a7879500de16f42e5844b201e40d4790c1d7040d112e0df8749241a0444225906f1ddf078491b444b9dde06fa205c07308963c84acf844b037e01bc0398f21206605a403890ab081600f423180e301a2443c14985d709ee128c25c8fc101de56aa808c03d28853f7e0f0814a9e43102c22584631e420f827eac58d2a7d0f8607180d10bae0f827ddc58f09ed3dc60ef863a9e43118c03987431ee1) (q (ReplayFast.packedGroup 6 0x4baaadbc6a50a3956c6204860aab5b560c37755ab9b3a35d4378957ea7a74f4cab3548da91a559aad2c87d0ddd568643d86eeab3f1364acdd5270941564e2508029287956460cb838eab0b4ff428f557fa2ae559aab4c3b906dd20a66b684fb07a220a4a7a4fe79fce21eaab3c4fb29e9557636f9356aab300dc19a95578a221af2aa7c54702aa156a8d9c4fb23664e625efcbe7157e2f5c3288bdea36746cc28d553f8d6e151a9dad3570e3e4ed25efcbdd17be2f9c5f48be30b2a19a476b55378a22057c9f8552da79e21eaa94c5110251548e2ca8898aa3b018413055139b0e16546ba5511877e52da961c64d25855436177817299a3335c6688c4523162bbaa75cacf186a2f448c58c3a906b207c41a54d580420982a5bc71f276a1c62a46c5df27d34fa44125473a7921abc2779331071d51be18c82d8a8db0c94a72546581ca0882a31c2310c153fee277943c9fef216c45087089397272c89f4fef9fde3fec3828ff6a8bf46ac19c54498d821b1460a544383ca03aaa20c24306794fae37993eaa8630ddc1b553f58de2217c9d4c87b249924960df8924a7174ea4a8753838d9e454a9b9c41528a54dbe43d86e8a6d3098416c53638a4252dc19e5339837e263298fcc0f18264c4636192e6926724cc973893ca60b0bf434652f188ea18da973c6f325cd4bae28e86a506714b9e2ef93eaa5c31bc496fc6cf274d4b4e92c86eea59f4934952d13f17a949a60f68546a4c71bc43798c3c900f1314403521789824e2a8f1c29326c51cc60ed8730a36f1364a3543e18c7e0f828d0c0972a59462e32394eaa25301a4a32512783c24e0a88dc2e70745443617592689fff0a448c54045808a3ffa876c1dd2a5143ae365950ca16f1324a3650b585ea517a843c119286141e617382a8912b03e444a4893898a224a448c2e91121222601d8888a0ef160c9b750758afe3eca7abc2391ead28260f88a08a0d71c9ca46506986025122833c39b10d5418e0fb92f090ff019c43f486f81de21ba7c0c7231f01410e38f9510a073013ca8e4ff39fe640e405f503d893a126c28383f90a5540e600f8021056e03a424d50118c361cb2805c6a10ad13fe60d485750d760e4a7f9c0d501ae0adc01a849a9f931ad41c64fbd84a20b1a7ddc12b06793ece0d48ee09f5708bc13f4fa7865a0db2331c6f30cc53e061d8952e9efb190c12594109edb0bcc14247a590861e927b5c031003a09823f9c7f30002003c9b94f678dbe4ce27abc35105053d4e11782829ea31ae431c463b82d618ea7a2c0f70e593cde35d83709e530f744624f2382da00f49b54f1f85764b3a396d3870e593c7626f81f70e2616ea78cc22b2a453c5e88a91190cb6433a78ac41728a53c4e37285ed0c653c461c982cb23293bf620b841515e53be66aa84171a59383e01d8e0e9ddb1ddc0a74ee583024b6a771c22505d609ca770c5070ae93b7635e92c11db317d401b4ed78d9e478c3834ed5846e4682707c0ef24da01fa504c4d70ae216ea462c1091dbe08823b8c6e30c6511be0f983c488170bcc14043e18da21774a8986e884e30c943a342698c3654da0dfc06f00da09c4134840b08c606fc2378da907c23be2237c46308ce1dc4234806f07c2404a0dfc46f04e2102c0df812b03f6231450488c708c6119c234806f089640f2504c463126b038c06884f6918b11bc23180e301a213dc0df88c503f604ac463c58f03992316138840b00da01bc231844b1dfe1194783446f84e2102c231846f08ce3b7c3b8c06f0e863832237c06f00da09c46d48ede84e309c4134846308de0f842eb85258d96156a237c271037e1494095846301c6034423784f72a8a156a237c1bf08de05a4205846908ce14942de85cb20ee03d43b8446f8a4a09c40df840b08de059c46285d71c1d231609584631faa156a237c52504e206fc231846f0ab604ac7ea47fb8b1a14aa237c271119e09c4292900b0dde22043fd8549118211bc20a88c7114f1b2476f45a189f6146a292c4630e8609a420581bf01c60344038806d0b42229c0b488c5126a3b542928f150c2a287c50484330a9213da292c52508c61d0c2a495ac9dab01cc03886370d0a05a423189350a4a443249ac74300520064220959900e201b446289350c2a0f8478a4935939204bc49a48c580da0f8479248a784e2118c453874311533b7c2ad48a784e216842a488c5223620ce441883b0b8d1686138826908c616842de855b0a4a53541c145a1837e059c13888c508c6074c2048111081600a400c88cf0a92110446092370ef620cc45488a72372131c2d088ad90f613ec7fc48a98d9a1b44aa388c8914f09c40df8167119e152446088a703a61024088840b00e601c48dc887b110221e440a87fb228a22a446a91c30e0e199c26482ef0c6e47f446480f50c2211ba454c07300de1b7c2d6854709f2146a443c707228e46e23b6c225110d155e393838288930f7c1c14271881606fc134844904e2155c45484630e8610240c881651f56128c25b932f0ed922aea2085c68edb010c088807100da22ac78a8f3d01e21db2455c043014e01b44558f191e46518c26083f528861fc422a86151e4922ae02181111fe522a60c881650222118c038806d08963b8476a8ed7013a13047c08efd1db1155e2318271095e3eaa138c44904d206440b281bf0222102c23180e301a2) (ReplayFast.packedGroup 6 0x5a6e36394e6ad33092458b569785464e72941c4170de61b149415695849a2aeab49c01f24b55a46379964ead1f18dc2fa925aad1b092458d568b98e22d9c6358c6d0c7e177c12886d122a55a262ee92418da24902b43c3250db21a9a9edc60d0c1210dc9ed5685a9920cf258ac64d16295a0e3679624ad03193458f567f840222aab3ec6b9232959ee2ed82430c1159e635c8606a94b1b9ca52548b8d8a522ab3bcc872ca62ebab3ac2512ce7582489f5583ab0646e29cfc1a9273d572e3629636816b02d40e495cb039559c63938cd6acdf1cdc8d5887d102e59b619e83390d4a1a6428f85fb0dd159ae0fd83d0acd31b14b33c64b27e95996a5c913f179d598e61f8669186d2f5e36292e70e6e0a8c422941709d22f5cb30c64b2a0d30e6a5c8c38acbf1b64361965d8c7e1baab2dd5730c0153de25594f70c01596640784a6acaf1c54333865eacab1b3c3789624aca70944b28c325066d593e20b86c510ea1cdc9738811108a12ac15f8f149ff3160c7fc564d907e216cb24564b84864012b20c03500425902b24c5e50cd2197ab23c10d064159163338632a73f4e7c2ba53ffa7fe1bdab21c32d074a0e3ab20c40507f2262ab1fc06f0a8d543e1268b469097212442587cd103658fc19d52ff90f6215c32f866725fd52e631f950ea5d752e4975563f8d4a147ab1ec24305ad58ee2fe9151249958e63799637a89e2f52b1ac6e50a8e0d9c31b53a9a79e4ea2b19c4050bed58c61cb83caac5f0294a7886070c1a101412c8036ac5b090c19b562b899a126ab14c41707c1589e1dd86e10e31589636393a6ac470cb4a165621985e587e3268aceac3b0ffc26a849aab672b345698acf0cd251827e4cfc90e3149a6ad99268ac37065c2b3561998162f6c5e38c0d182a305c2ca839b1119585e63f913f1af158563339516ac270cb41dc838cab6707bc0f995b3072549a61c683910d6a49a2b08c1bf1321583e326960aac1b12cc99782d4ac171bcc2ef91810bfd58261929582aa2f1bcc2ef9516816f480405b80eaac0f1b8c35e53698ca2191459a4fb39f660acc9de8fb326d158167f391b8ac0304ec01b5369817a0accb00858b0d964cbc9b45603814a0fe42948037034a072ab00c0212bff138c25055fd81ce0f12afdc697238557e62e0919d0dd14f0636f86bc9f67162c7d944358b1610d49e055f78d821b0c61855f5837e269a4d0c1bf134125ae0df896a93970e6c4e555f3837e266aaf8c6c10d8e250aaf7c0e702c557b61588cbd26ae1c641c283bf2bd713bc4d755e9806600840a155e7a63e1bbaaf2c6691ad1577e10b8aa0aba704ac19c55cd864a0ceaae4c0bd0b1e504c0e4812b032e0ce4352856889d713ac0755593825e0ce265ec0292b9124ce9e8893305660ac405e858f0546120c9de95932b9a574c65e95df2bca579caf495eb09da350aaf5c6cf017a163c2418595237221ec441882110764f642e0819703f60722af4c6c705464b9aaf3c6cf017a120cae3c58f09f6571a376c12f0dd9579636384832bca4b9c6a855e5817a463424184fb0d8e4b9caf284ed1b01579698f91b9227e1b3436894b9191e363c097863315421adc9f955df8d8e120caed95df25ce353aaefc4832b9e4e7424195dd09da35faaeec4fb2bb9576e36392e71b2932f61588ffb05664ef436382a30906577caf28cbd25ce34e265ec6cf09da1b1c05e82a309064b9c65e8d5f2bae46e4121887b110a4c7c16c87c50fce1a9418283392bb60f427fdcffb09c600a425055e58d8e120c9738d6eabbf1b1c24192e71ad9574e9e8858f017a564c15993bd1266120cae995df1ab635646a6858f2bca13b46a355e58b2a57949ec94f5032e1a940e581c9025607ec19c95510f955796411887d249a578e3268b1aabbf4ef427695deabc3065c9cc55df89f6163c05e84832bbe578436795c6abc302f46c98d89263e1bbc3268b44abbf13ec2418d871b3a57762ca94f51046208440b88370b821474aedc1fb0256504aae9c58f017a564c15993bd126634f46b58d771aea1b3cae995d709da358aaecc3831c89575e8dc887b263e1f14aeac6a5066d574e1268b26ab9f02f42c780a5090621744139399032e1334250802900660084ae755d18dae0e6c38455cf839607240a1820b8216082c075548d986230fca468c2aab9b02f42c780a509b2128401484ef0d0a03ac37f81a10d5e07240f4838eab2752dc9da951107121284ac981cb039200cc01095cb842a050a499c2b3277a24caae3d1b910f62054410851d273204ac0cb81caa77b163c36486ff017a4f2439295c7084e4ef4ae4c0e30941571e2668607080a1282805c3bb20154c7e2c7931ea77b163c0528427086e128401b80d701ce06940e581c90272088298fc87b1106205441d93bc944b042c0e44933817a0a8c241931f0d8a571c51292e7126630cca3984ed184951ce27d858f2ace208c4108817106e4ef2512c48305461b14ae38933090613b461e858f1852559c9e98821025620dc5124ffb8b1e029427184ef28e60684075493389060a8c36289330b1e4ed4a5b95111ff5571e60f92e718355716371863ca0171b8438e469190362122347d00b0d1e1a4433295150ad1402e44593eb103e402aae1c4a12b8310141fc8606ab7f08fc1188608ab7b1b3caddd3a52acd56e621694f8a5d746e443d87c5102a))) (q (ReplayFast.packedGroup 6 0x5aa45eb54638be2518a67ecc350c8e2b3a5ebc4832bc25964b328cfd17ae361a67ec6cf0dda55fc6be8a972cd2154c67e56598de21b1496f8d74abc3364cad5c6c51aee30f45de8d9d0e7f1bd439f52838f9a4a0a5ebc6c52b7a56aa499cbd727a232f405294cd0b1e2c8449986ff0d5e0e4c0d084e324012f5e9e88bd70df61be49e8870309065784b2c932f1641596624196592cca59bcb48969dacaa361ab48d6592aff1bc4362957eacdf59546ba5665983e30ecade8c28acb335dc699963b8dea58be27d960f882e522aaf0cd6b1b263644ade8d7cabbf456ca6655dd84fe18e2aebd3d12999573eb488c068e071c0c9e895cb89da5332601c06108811c0e9e8870318065aa2a87c58f27914ef63798d7323471b44b124c0398061c0a7fdc6690daa1c1a5ebccbd10522f5a61cc4fb2915300e41493d1197a2f5e24f803500661014b17940090534f449de8933017a095c16b47038de61b149e8918d090620a46018c3917ae3fecb5085df234613eca8795670ac64e640cb96432a2e222c6438703064a1a9aa87c6f322ad468e39386c5174a5a44a8b8d210cce19a48d1858f1ae24f243548632a7970c9443893caa8e7105c9e74ffb8d9e1bcc36293a697af30e437986c509062f5c6188c21185652342ef84fb2ace16541518823104e505c4518bd310d61b5c1cb95dd10cd2f5e1e3918d090653345eb8ffaa84b13ec2ef86cf0de61b14ab3859510462094413886710b6228c191939d284a474a7fdc4831836309425994729f77092c8a94c398de61b142418c391f76543c6ca8bbf04a23fec39b884528a6571e27484151a25543e39386c5231a120ca66950f2b8e2ec48d1858f2d3e4f24a8b863f0d52199c3198d84ab8f13ec37986c52a2e4c4439b888b05d221f440b881f297214742b19399025a164c2cb867703321e14430550f89f61bcc362858f0e6e222c40b881f0a3a4e64095812f032e577c0e354cd899a12727ddcd791ade2e9c128960b0c9a2caa61cc727090630cc6118c3f09f63eec60491a30b1e4f243578c3910462114b30949b89d22fea61ccc23197a46342419399032e46941c9838f05463b541d4943d273a136442c95c510fa30e27ddc4171a47596440c851a980720a49e884831806348ca4d8fbb09f61bcc36296552d42177ca8b931111160a8c40f856327321c0c0cb94cca9f753ec3a34fbb89061b14b2a8ba52d4209447dd549ba9361bcc362950f2afe30aaa87c4fb0de61b1436795bd184a177c9f5888b0e8e0a8c40f83232bc1526e37986c525be3082691c4831a46526c37986c52a1e36545df95db04a20a8c39b888b2356207cb2893991936065c999550f89f61bcc362950f2a2e4c44b37873711160ba4096887d103e158c9cc84cb03ba06643c58831297219daa87c6f30d8a222cb12881f0d2a1b4c9cc93eb191e065c1519332a9371bcc3628d791ade2e9c39fc2510e7d4a0e34c83369a471bcc3628c33184630fc98895cb11160a8c196881f2bc1300e241849d093e03a401a82b71a46300c94184fb0de61b14445881f0ac64e640cb949b0bbe545c38194cdad3a1d1aa4dd6552d414a0eb2a8ba52d425a446904c03a50613ec37986c5180655fc5aa96911801300e601949b18494a0e60d8bff2d222d4a691c49d01d2127c01a82b701ce1bcc36280a50906348c445881f2732065c9a091ac9ff736545df96911a69348e6918d6f2d222e9a414d3d110520c6c266849d1a5753cc1588ffa964324cca7948298de61b149e884831a56543c9418b21105233246bf8d6509f624cca8b888b29e6207c18296650ac520a637986c527a2120c49980bd29e60b5c1828243105255fc7ddcb292c16193c2748cf69053333c6b688292ace07ec411941323563eea590d5d70d9e1bcc36293d1090624cc05e94f305ae0c1418a82432b8e177c59084fb2b9e197cb0794cd15d1583e4459139103e1c142b14b21ac1e2c82ae3c6cf2b8e357aaeec3230719575e3678933017a0b5c12195d6a507120cb2a95dd1afe4a0c69255dd8de61b14aee957f25063482aeec6c51ada5274694550f9a564f44241950f2c763084aee8c2aac771b3c9e88483126602f416b82432c7651cc61295bb159158ee60d8ac72b77177ca66550f8906543c6188c072d5a3082a87d50f184a3004b568c18aa1f1b3ca8785df2b762ffc20b963b0c9a2b1aa87c6cf2b76306a695c6f30d8a4f4424196af1a5624cca8794f319b235e4182873710be222c8d587e1103e59acae4550f926602f416b82430d8a1bcc39f4d2b8de61b14241849d097e34ac6ca8d350e6e2114a878f14ad5b13ecb564d2bad6234acb59c12f25d55ac615c86f30d8a4c4439b9517235621f417494b90cee218491682a9044e44ea695c6f31ade34ac55084fb291610442a98d08ad5f4f442418c33184630fc61684fb2d5a302405e8ad30c9a579ab56c4170a362064423880f10b63c54255939d0486029c15182d6ad5700d415b56a9ac825a9e26684a0ad4b065c1c856a3974a559c5d756a18de61b146bf957f1ad95a7e128960aacdf1bcc362966eaccb1c1489c508384de420a5ebc6f30d8a4b9ca8b8bd70e6e222c1518667108a207cb30966509d2490c5f795e1abc20e4ab32c6c50de61cdc43e9664ad3b0c8c1c952438d6a1ae43194d539736304c6a68d5318de356412886d92485) (q (ReplayFast.packedGroup 6 0x325a430d68310c15b4e128966eada31b2c8ad4ab784a2093455b56cf85e61a32215c0b70d962e0c21556cd974a594c63e442bad0610aca6656cb8bca3632b35c37f07d110ae05b86cb0b165654215966b2d0602dc3798edd17ce30ac6108c3f0b2a2184afb885f113a419cb568bd2acd702dcb3586cb2b1d59ae7d9966aad934604a294fb3816e162c3658fb2acd702dc21596830a0a59aab62cc7d19860e6c6bc566b9dba1b1c2c586f309065ab443096c50bbe217c39b888b113a207cb6496cb2d9a59ac1288b7d177e2dcc2ca9066ad9b1a9419294f519355b2e5d796c7190d5b2663e8ba52d8f0944a8356c59ada36546bf8ccf191a1654b5cc6d72d715b0e37285f50d795b0612896bf849a2ae2215d68308565332b5ec6cf17c6309c60e8a630b2a5aee10096a0a33b17048ce93cc885702dc365958f0855580e76a838c885702dc215968310c2580ab5cc39b0e15580e37984e92c065ae25f4cbe9185a59fc53456b98d8230cc5f98acb0ca24fd2b5bd6af0d6a18f45eb8ed505fe0e42b56c32d2d595ad60db852aad5f0e4c1c782fb056d5ab626684a1080a43aab01c6c10e6e21f49d386ef0d9e192c2a58bfa88575a0c05b842b1dba5332a2fc6c128bd4026360944f191d3b763658cbd8b164f225c1c58527c510aeb41842b016e127c1fc84030b1a5aba215c0b70d96563c76e80b72d0610aa571c64b15c510ae2ef858b0d8232f437986cb014a120c9888737054621f442294b92d6a10d4804840907f212d421596030bfa514c250864b0486094407480e72d5a0b5c5c156b58a1257fa55ac25115695836352966a9dbb02dc365958f1db93ece7d9960cad575aac1c84eddad0602dc76e86cf2d631bccb4256af8de64022aa8c2012aa13b762c586c1197a1bcc36580a510c21cdc43e85050a96402421a8d09096a580cb1291d500620ccc3668edd1b1d5ab601883331dba0e3437283c4aac704acab156ab85464faa375c6c10dd540263608737235614ac09590092c495aa63679604ad43493c8dc5691865a43aab42c6c1274d5a0e83a80b6acdf1cdcb35d1ab108a0ceca8b8600acd3092c5695667a5862ab2b32cb750da64b0c55d565d8256531ab2cc64b22a558d63798d832c9a362ab0cc6c125bd517eb1287370d32517a0b7c20102dd3616b2a96250da23612697c6cf0da234baaf6c2491659578eb429452abbf1a64ad655d78dc63b72ae5c24b15912e1eb2a913b0dde09443258b86aa2f1024095852aa7c3153454f53a39b1659246c14d5381f21db2695c06100ba14aa05bd3d110c202da590d3a310531654411889f27b21c0e8e9819727c102de38188291a9a02dc6098d592caa356c38f90432c4e354a05bc7031052356438188292bae02dc6ad86cf1642578c3744b21910a1f9c43d88210f8a1c0c4148c1327a2575c6958cb51a7a120c59055078d8e4ffaa31c39b22714ed6b2a8d5aa4d319a4b2491f128c12fb63638d512d3e2e7a414d3d110521c9c5f686c92bbd3f268d596509a73518c15b4bed90524ed439386f30e064f4465e918d014a120caeb8bed0d8e572c69c8d3f1aba353c6a485df27d621d4a8b82a3104e199ca7a868d09f2133493491a89a734f443938d2b197a029469c84d9094200d4a8384ef09623f24aaec6af2791541e1d382fd071a1abc8ad52ff8d6a18e269cd3d11a564ed43798703197a46340528483099a13bc25884a1279200d420286af0d523f241d3838d071e0a8c76a81970c7a1a3c69c4fc981d60adc1d4838c9a570c6c6954bedabae20a49da87032892305460b8c0f09d2599c5f64b678d8e31acb4f8b669a734bfc69c482990524f447e4955c8e831d043744829a7a220a4430c4cd2b8520a69e895cb0e0620a49e8950710c232e4b2a8cb6abd7467c9264d578de64e9a430c5df299a1b1c379918d0906218469f8d5d1a921654a8893eb2a2e21d44458d550546199c413914527b253d4833819709f231c4b1a8ce3865a0e52430cce3090621846ab4b1587364c8a430c5df0d8e1bcc9f595170e6e0a8c174887d10c2352c58a924c90c31b1c43a882710c216549ec888d2bc3065c432c397072121863638875104e217c3f087372356183c9d3869710c2158c2c9867690c321943ec88610f0a1a5c34c86d30ac615a419c929525ba0f32671c5df1a821b3c2748ce30c96454c1268b12ab935154a8252ff9a824bfc69d55078e0620a43798d512d06353a590cb212b924e2e182966a9aaf1b1c379938b25be355a9c5c6f30da25972414d3d12b9620a297fd6490c7e4e2a414c703182a4f4424188290e3e410c60892ff2a0e303a97fc5e525fe52e2414d3d12bc2533441496412bfd57863818c0d27a2302c60b8595182a1b3ca2486f30906303c38592e72c3221d41cb82a3065a209cb0d8394aa2359248f88ffaaa0f5aa405b955ca9b70c2499153b58e3e4f441d596650e3602dc9da484990925412a5bc4152a0e2126a6d8848a76b136424e4aaf84a209345574703a7a21c0caf08fc9816e133465e84a1006a596434082b70e3e456c2c78fc90d5e5444af540b78e3e4f4465e80a50b1e1bfc9da94b72a221aa41de95ed016d599638f83ab0e363f2426c86812d561282b2cc71f0e2a1aa48ad55e18e064f44aaed55d093955fe8c0950497af09fc31e4933882e105466f4703a7a2572c38193d11266) (ReplayFast.packedGroup 6 0x1b1c65687e519b233448ef8cd28fcb0f343f087e50f8a20ecb288c7d193645d46434cad9316515c8dc887b1106205441d851b195a32e48ba8cae8f871f0ca2494eb2c0a5af661f91df186d58164c591b910f621e440a91450a3e56cc608918b178d1f0eb02833d0f861f2c40f881b0a3e352469f94971ab958164c59604ac7f06dc0d9903903294db60d280a1197654d4b1f970a9e1b58442b481a9034245940d280a10b1e1b2405b84bd0176181c30686b70d721ac4786936cad3b0364b7448bb837e22eaadfc0a100465c526ccd5bf1b3158e6b83838c8483009c12082b501d53666b90970a94bb028406c80db078a5c5252dc0a1005a5aba4c5c6cf0da61b4464a45699316296c2c693bd0ad1296e2c6850720ea06a42bc84d71b3115a62b4898b087210bc21484330b1a1b249e497230a0a1534b878bdd2e3e296c52e972a97bb1b2480295990dc608d4b854a5d94b6297461d8c3f184230dc2ca969c94bb29742df883910fa4a948ea96bc94bb2f64b1c859517922974b968bdc97b330f42ca8c1e94b7301c6048a5b178a2f64b96c20113955c8e2c686c92792262c21c8429065a14142a686e72d225c3c65d96af2e1606840719722ae572fe45fd8bf717de1b046975729891620d24c5c58d277a262ab93c6f50de6307a41ac5bf106a159ab00c6d30dd5262e2c696010a0e41d40d4898aac731b04b1c56018b1a153436493c92e1e181c2c685050a56050409d85f10bde58048c1972581be5c8e2dd8f0cae3f5c7c6154b2189162c82b90c0e1056d5c7e36092e118595c7660c8c01229a30a2b8dd6ff071e07a40e357198d824b4ab8bc58d27795c561c7839101465c1ab89c0a101460e42b88c811094d5c3e06780d92e1b08849ac570bae0e00dcb84c1a52d5d5c1e1998335006d5c16050809f039515a62c693bd0ad15bde1c8838f01461ad4b7b51bd8d8e46f2af7d18d093a57bc2a357018d8e0ce4b8091ab0d261cdab81c3ab07d15c06363833929a646acb7e8736adff071c0e580fd04415bf637a86f31ae95bee37a86f318f54ec644293b0abff57fc25e56f985e20adab7bc723075646b41c896f385fa1c5ab3cc32d07761b84b018374ac970cb480583bb0dc2517e1c691a70d79505639183ab0e31502e445881f22994ef636495948ad316342b4850720ea06a42bc84d71b32262e2958533028232ecb5786b9131536662198d8587f2126a697c48b10c932ee36483330be21af22b4cd85197615a46bc86f50d8e163436493c919b21534b3f8aa88ad33664a05840908661b1c379858d0e6e21f4a2f8d2f0ad24ef4b3c96168ad31bcc363888b103e20fc407848b0956029c0e581972c4a1a5c2b44d2f8d8e1cdc43e86f70f9a34bcb25913aa8171634a054d2f9a5e58926ccc6c709121cdc43e9415085e34448ea8d992cf25a0c8dc56eb8b2a16fa6c2cd85086632ecb2a96eb0de21b1c2c686c92792222c8a296f3198659fcb7ac54d15255bce2ca88651ff6122c6968ca92cf2419c63156ebacaa3614219840919761bc4363858d0d924f246988d7519ae165425685c3014e07ec10081cd027e2a92a11c5e50cd2509ca304d859b0a595436386f10b1a1b24a7c93c91ae235d42f2866923be20fc1cb96c510b6508a6c2d65519765bac6c256a585465a926c2c5950de21b1c2c686c929f2361437f888b228a5bcc4328ffb091634b2b79c6f10d8e222c40f91450dee1f342ca858d1b2e59c436a90670e16325c1cb832d071e065cae98564a82b1634a0a56f184360faab77d4171daa5ad63738fa6aba713e435295d2ad3b122ca884d858b1a12f4303860d0d6e1ae4b5a919499771b1c65d8d890de61cdc43e8d8b1b0a44fcb3c8c88ac03163435b85f10bde58042954b07864a2c1cb3ec249066d58d60cb914cac5b58b430556118c0e59f43065441832e0a8c34754158a0a56026b0c12b288132ee378858d0d924f24b088d6319763594a0a842f19de58d46b090052cf2090ca838c74ac6b17943348645249a21b443d83970736215c63a94238cc20cb4a1154159aca1b3c36493c9197653e48dc8d6110f621e42f2866910ae451433094612ba20a8c1cb941518e95846b7596112d3a1b1cb1a848b25c23492b76c64527e958d637886c72dda595464395072c9658d2b76c6c72caa58d4b3cc5ed2d2158462c68433097a13a404f9611086659e4b76540ba8165602b76c58d0d9210cc25e80bb0c0e183435b86b1232a06949b656eb814a1cfc26b8a090b765ba607281f7235953d6364915a90cb1bcc445881f107e216c2ca93d929ea065c35086970cca1c2c1518864aba7574c29551c584864712b73c1970ad1122637886f51aed0b1e3638737107e46ac3db833b058e029c24456e5825607ec0e356e3865a0eec1c756e1865a0eec1c656df992e2d0cb6ec2492ca15b6e369962498731bd461c56d98da21b4c64856d784865b562f6860aad071b3c3698c98ab0314aca2fc12b28be1a4c34f94d2aae7454c43d86a32b01533634c95728e7f5a0c39f94cc9fcf3f9c37756ad84a2541c64248618b2a1c2a39fd683085602dc430873f183e30ec61795f70dea217c43d854b17ee192c8ea93f5186a410c61e473f816e162c36595950e7d3ece1cb87408e7f3ecc430842b016e5a0c36396ad1b3a35dc6c9873f17795ab637896551776364412895072d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x20d4b93944909fa166c455d44f179120b62c885e98dbe50522cdd727289213fc2cd944f1785166e27d841108321684245881b29322f4227fd44f178913f60548569106a5c9ca249259227e2f1a054c835085a02a2243c4fb091610662088d22815315a4054859b0bd21c0436384192dfa217c43a86f7106e204440d87cd134633dc63e8d7513d227b45d28d210822522c29088ab0b7e129c27e84ff0262075c24385a3188e20b24d1c6c70dee1f3443a882710362d8c27d86c70a3a30e409681310822103462a89a3133e2e146879159229a165c0cc8787188f1ccc123965096c713ec3638d3118c60c9461c94e5081253e469649518486182a20cc6c7188e1064a36887b227e1b1cb7d8c4b10ea104440d851b129b1a5cb124419988e13ec37a86c728da30e443a86f72db621ec20c8411081a206c41387cd12a225346298b630a3a45348ac812d0b2e06643c3913b18b7091c3994c47988e347c62d8c5f8de65b6a623c6f50d8e217cb6d8c3910f6311c20491d529f2317a657c6d317bd17a636385e91a4a32b46b28d8722ca456462bc591208517a66b197108b3715a42cd85e909532e7469f86c71a7a21d468d8d590916204425480a718e20c9437b87cd115607ecb289701057e04ac3478197038917a669e85e918ae5b6c6334c578d8e217c43d887510225b6c6378c49091647542538c6d0cdb1024a7c45e9adb631622cdcd3d195d02a62b4900b0bd212243638c5710ea1bdc4458811103620ec3e6885527ae33dc63e8d7513d227b45d28d211af21044192948b0a4212b42df84a70d4213f427f81310152130c2cd8337048e0afc39986610cda48aa9ebc6c71116451443a88272e7e3194b028d132e8e343a632c6c71a6234d463188650dae165419287630cb21c1a62bc4890d8e5b6c62b92e118fd315e363887510765b6c61c8c650822315cb1f8c5298cb5bac63245e98ad217a48054bdfa7ae16822f4c4890d8e21d4408881b104e5d146438d2519fe362c50189ff195a35946c39575064a104436b91590e8e122c2558bdf03ba17a42f38043025a5d260cc8789002d5d1624497118d8e21d440d96db18ba313463a84110b41402e24486c720165c446a092df1a7d5c4636397112e53356468d8d2f1ab95c4624486c72e225b6c6378d2f18e55c4636392e11a39402e2448caf8d8e3524a278c68906b10b465785692e4e512419688352dc65b840cb900b0b225ca4ba28c2124b25c42ba2d7272e73455cb98572997fa302c6099729181920d62b48caf065a10b441a973928925d12ba3c48b2acd5d16b93832d10ea217c413887b2e825c446105741ae8230e40cb84092e872f748ca860aae232ffc5f7841123aa522cb888c1cae83525c9cc8c09091630f2b9ccc0117e23064b02c411187120d62b48bfd182e302c6098c0d09161654b9c8834995f10b4b028caeae7b04bc5404caf8ad25bf43638caf2dc65b840cb8875104e20ecaba900b2e6b16442df573189f61592805d00b05fa5cc2abacd25195a35948a68d86995f15a4b9b96fd0d8e0cb465796432e6a065c1bb973d10ea206c413973f1a4233dc54984112ae932be2b497370d8e0cb4b9e8caf1daa5d0469cd6af003e00d415a843d1a7103f60e381cb01fa02faba0d6fd10ea209c196819707125cfc661967f1526489e0ad9226995f1b1cb7e8875104e0cb41c9838d032e0e5cb9f8d2119ee32bc20894a509f2522ab9fd497273234d42458d9cae7b1b1cb7e8875104e15a46928cad1aca361cb9dd14d2e73065cb915737adfa1b1c69f8d491ab2346c245944190ca3574b7194412dc15cd6a0b8ed52d6b0e94b5a573389f64532b98cd39056e5cbe00f80350879581636496050a7f59e429f96e0a8db205442f86f50d3a1bcca36851a9ac71bd43798d628a7f1b841dd832d0e3e589ca9791a70a7e1af269bcd3d1a2a34dc6a3848b0d1d5c4627c94a4ac0b5814204971109121b1c9d3972b8d2e522ab91cbdd232a1822a52c6c929495c462b4960508121224363842d2caa34746a08d5b10ea122cb8857218b2a5c7e36796bda33e46e2b1fc48b2b7912263798488ac0b1b1c30695b3848653ae9d887cd066e1a7c34c93a6a92f13eca4b536da9d64db2ac1c6c727e953ae322864715e951b668f841119e9515e2d893d0885b10b42c793bca6db339c3288b189a7b1bd43798d3ca6c71b4c3688c6ca2cb5bf43638c871b0632b4a368d869e1b49cc12d8d9986660e32657c6c71af235d48ef8d70918f0c943698348885b10b42c786c927911f0e22f95c4885b15a478687c3085a163c25c88c697bb1ae42f896ae918f072c8b981c88f873c340d481a122ca1f0c21683830322563425c88c693c71a6438447e586120f2a3e1d4f51e1a109c21b80a11b3206840d48197085a10242b480b713c62f749b686b50d621b34373838d0c120f14387839704860bfc25c87c30fca53ac78b8caf17f230dc3248ad0995f46e443c91452b6619443238bf48fcb1a949b1812b118e07ecac18caf0fca13ec66153638d4a0cec3e6888523724d8c657cc71196e2c74a6d8b9c995b359427d8d4897bf147c6a449e3a9ea3c3421384370142366435d838d072e1adc30486b309f206a40cb842d081215a42ad852d0a5e58fc34287710486096c11783710f871f0c09588c703f632b4a2494eb17be5af44c589e2995b) (ReplayFast.packedGroup 6 0x944b2d4d378a9a2992693c58d035252d2691c48b094d347ea2b8d1e9a3b105461c4d1983525c6a40cc48b082e16848d98819032e216cb4b83929a2f58ec6174d15903e2102644c6c32c15319637986c523023c52535c01f006229aa62dd3fb1049311e0e381c917fb015c0a14bdd860254aa5c4c06104b52e16379887496cb46e48a3870896c7039c27b4b278a1e4f0222bc50f08ae101a589c6c125c12c1e26b849c960b143c35e4a87903e1592539c2010b8529ae0a180fc944310448e485a0943b1a94b3e49ff80b6072a4f4c41129152706a7886068b371474b7285c28ad30e4c510838e885b0afc255430b86160c1c06640a9885a15a42cd80a892ab0eacb7b4951878a46b23f5c6f10de636722cdc1a90b06166c9e887eb0d7615e4b20892989ae126a3f5cd390725166e5ee86072e4610c421186bb06660cd48c1849b0af104c62c893d0815315a4098944901523084b9386c9289e2f2429f824fa5c2308a054c5690262093c60a842d180e5c9ca2480a91876122c4a1894710ea209c3f59398849f10b40988569289202a4127859a8a0320b4b98424f92a25c9c2b48955049e14042458928937b513c5e749298e3e24a441188251042205c42d88370b42102430385db0d62197c33397350e2924a69cc81972c22102461c4501ae4e513c2808bc4849f24a45fe892710ea222c41388550dbe093a2b3c5ed1379093e245871f049e065c8a685670d421644b2b4955ae4e513c2808bd08b3710b405481310ad251244a8895312aa270435c859b187127062b4842d026251244aa972710ea209cba0495597fa34bc60b4953a5c230f24a8c569181a13ec49789312e4e21d4413971d0fd7065c1274519825e52fa127d7232c220ccc19a94f0826310b4054824f0262146436396fd174a1cdc8d5850118fa59441248b288a3315a428c8d3e8cdb0c0413f4519adfa35d46bc86c70cda31f43f5832510ea206c4a8851923792546290812f106b154c54947eb864a1b1ca4594e5081253e46b8466d9116215419688351ae2529427c866d2915165e19291bc89fb5b8c0cb914d150a12a60ad967883332eec196838f072e470c34c87eb066d04c625484fb0d8e5bf443a881b18721474097812d026213f44a989550a0206642a98a5683331b1cb7e8875104e13ec20489c10e6e46ac4f494e512a2453420691590132165c0cc878729f22874623495192a234b24f4c55314e1270619183252e8658d46314955881213ec36385692dfa1cdc8d58875104e349450189ff175e55d42069159032e0774ba1819906460cdc62d878692a713f436396fd0e6e46ac5dd85012dbd1fae1248b4289fb12a436396fd10ea206c27d851d025e30e4204888b10aa451441384fd0fd65cfc0cb9743065a319424595670aa62aa23f5cd25091653e49d144fdadfa21d441d8d872dd63672254c5692e6e12a46a4424f8152093c36384fd0fd6255437989530d8e21d440d96db0a3a04bc2a98a6a92ab1b1c63d8ba3064a4ec43e68955066d1fae364853f0fd525561248b268fd71b1c24487eb12a71a5c9d347eb8d8e122439b91ab29161024b2a87eb0d321b446b989518bda58b23f5c4892c49140e11896f889fb15a43638d3d17261cdc8d596551a8214046338325066e0924589424f885a02a412784fd09f61bd436384630a06140443a87372db630e440d8827235621f4204851d025a04c43f5895109f645348dc913b2dae5b623f5c4090bf22d943f58951832e2f744a8913a8fd7254c4aa939907e6107c3f5872b048e44ea281c4fb0dea1b1c28188752db6206c41d851d025e5bac2a98a728a07140c19684fb0dea1b1c43a8c391036209c204851d025e5d0c0cb9497229a154c5534503865a13ec37a86c710ea30e440d8827081214740979743032e140a4a6c37727c9140ea4b8553150d13f627e850309f61bd436388751116209c42a894d091645340cb8bdd2dc64e9c34a86d30da2197c6418667137b116c3b8494d8d8e1bd439b91ab171a14044a6450389f61bd436387372356140464283250da6140c3a344fd89fa1bd44d1c6c72db64b84644494d960e317227ec32d0dea1b1c43a882709fa13ecb9d96551a4d20d68ef86690bca509a27ec4fd1b11140eb3d833689fb1b3c3768553152d093e37a856909fa093c28088350916140a2cdc4090c0d140e37a86df0d8e222c42a96250d2a4d8c32f85ed08b65912127c4fd049e15a437a86c70b3625342458503173e31cc192873723560cdc1248b1e929b1bd441ac6c7173631bc192873723565a3419b459b89fa15a42cd93b48bcf1644b0d459b8d8e1bd443a88270916166c0cb894d2299166e19686c707260a8cb12869527d5140e363886489fb093c2b486f50d8e2e2439b91ab09fa34742808c59064a0cdc1248b048a031b2429f44fd8dea222c8a28d190d9e16543858ffb072e345ca7c84311e1a4012127c5690dea1b1c23185f9138226f45ca8d471a2a122c43a888b0e6e20444138855235613f46a5859b18d20c943698339066e093c12385e70d42140428193eb0e560afc3f584210955179e37a915910ce45340ee85e702265d222cdd6e32dc2065c1518d3689fb15a46a3848b138626fcb248d4529f24014218842304865c2c8cb81972baa4532054c42d015215a427e8c0717f230546108487187513f6054842d0ad2)) (q (ReplayFast.packedGroup 6 0x6a48d985010d822e5c607873723562e644558c6a920b14040b780a9120a26f45ab92eb025e294c5d986f32db612a45b649bd8a0202a40b7890528ae46cc4de8c2f25d604bc54e94510952322a4ded1b30d82222c42a89bd07761b84b7196792dc2580c0cb835b05464e9c34a86970da219843db86671ad24e5c2a28636937b1b04a278bcd29d6092456d49059a9a1bcc65886c1181e241463584a92cfe2a22482c6c11a9a1bcc5cb8737235622aeb4c96508a0305bc0548d4f1b221b1437988ab12aa065c0d48d6d22ae1402455c0a91862364437986c510ea206ca2b8d6d0a322a7c2548bb51b221b14a2b8d6d09f622ac3798c8d064a53943ea8d8c9157333c379839722720ca61848b3882df22ac194945702de358c3618905175a2d545d085df09f621d442f8737103621ec8d5966d025e294425493cb16d524160b7832928ae358c48286c310be21ec49794b90faa309a482d45702de358c1dd89052d5a30a2482c3bb28ae05bc1948d6318ba1b0c42f887b2b1e1abc52d892f29722412497c6c32c812416497965f184d22ae0b78d470bbe2e541948c0d04a222ac3ea92411a8922ae5ca8c0d04a2270c4df83bb18d2477c31f965f1a890ca6a2b816f1ac61b7c6b28cad0652361c61585df0d861cdc8d596772dc65b840cb82a30f6f2e14445882710aa1594b1a8660865305bca2b8d630d860eec615917f2ced05bea2b87b702de22ac1948904920f1c8c4859610920b472436f890525d604bc3b78a4f09520caa482d1c916a62d6c27d890516925b8cb708197054658ec43d94b90faa2d62482c5df0d861b4c89f887b10e20c8c1c7838d032e0a8cb1d4329a3920eac1dd832906561dbe36194eb10be30e42fd95a086574724b6d8b68865347243618b5316b6241c4828b4b169213ec2ef86d3227e21ec441881510e220ec2d0851d06520cac207841b002e1dbc9e1813291571edc0b786c311565904a2b86df0d865c9c43a8827178a26f4b7181972e62164460ec71f0e3126f6361885f10f652e43ea89bc978b1b0cb93885f10f652e43ea8c1c91571edc0b794570d860eec27e96410d861bd461c8415082e513c3becbc509d22f0a27ec6c32c825c9c455416f8f6e515c36196fd02de2d745d287372356205c28c8a5709525a345b9416facf6515cb7e87b70dbe1b0c0b784fb0e6e21d48d58845102e209c3be94c9274a094428c965328a61054b4a84a909fa13a45405695acae13a462a53a5980e1c7cac787190d5e16449d2838e8efb30ec28c9653154a12a464b416fa8ae5bf43618c212d2a330cb2d885f095259e43be8a93028a04bc0b75695a8ae27bc4f586df12aa1c8ca20567ba8ae5bf436183bb2cf62d745b9873723565a36b5f9650acf70eeca2b96fd0f6e1b0cb2d8737235659ecb45cc3b2ca6325ab3dc3bb28ae0efc1de86c32dfa1cdc8d5884509f6177ca6496572b1e1abc52d967b2d3e52dc4a184e117f159eeb3d82512ca618044b1841509c23152b3dc9432cbe30dc3218ad09e2b105c78a86910b41597e38f867920864cb4346565b8d8630848bf96ccacaf301cb298c62ac9f1fa43aa56458e3e1c5a9d2c1972e613f764238fdc978f51cc43d4b67a74a5cc23dbd45701522d9c3db4b998dbe50542db83ab0e461c5c4aa81a101423bc4b084b679a7a1b0c5b38bc710be21eca5c87d517312f1e69e86c3178e5b84151888b10aa304433389e31826590612894ea98231c7ca974bc798222f1c63787d52d15304636187372356597cb2987d518212d9e69e83bb16ce58fc6374b67ac7e2f1c5b3864d15ad58fe361944ea2a34544377563b9042215c2b289e32c6b1644333871c8f6f515c69e8b9d1ab234fc3db8c14a88350540d087170b6e58423dbc2510d861cdc41f91ab108a1edcb28945318e21024b7094410546120c2458fbd1a36029c2ea55cb8c7e193459755bb9592572cadd562d8dea5b6a9e5c6d3279545468a894c4ac37361c6b28baf2992349268acd1528a547d68fa8f14ac231a048d49605ade203aa66dc417082a336aaeac3250e6e46acb3e8b2c98bb1bcc361883f0e6e211c8d595d518ba3c54a64825118313176600965318b95756aea8c0ca9931bcca6455cb84a2572ab01c32d2c063e9a6b3c0312e1131d663a839b1acd57565ca965318d156de2c181a9092a4d8cb8355938442311aabfc3252b25539e42f889d0dae21ac3a3839729cd55d61289566956b093455a4fc984a23f22a07d40f2385559eb4a8b5ea3e31774438470d93c647c43865421a8421982a82c25106120b12a73c323071d5326245964ea96b16541c68393072e065c38594a78d2e1592a4cc6c714e551de2ca86c510be51dc44e9420a8f304bc39b91bd102e56daa3bc59510be222c44e881f10aa1c34a4b8661072e5a92a36d4772e61509e2048600858f09441635419a0ce47068e09650a7f7071cb7f80e503d246b27fbcff713c5228645089e38bbe1982450c85910b646ac45089e306714f5e363870b0d3246f29dad4792d5d4e8e379957ea6c704f405d81ca946f092c51b52f7882a16828efd651299253128e4c6f50de62e8a5a6cb5b16a62d3427d94b716ad46ce37a86f31ad5040e08181cca30320fc2ef94a6a2cb472ca0c833889d7016cb8544e189c213aa805c07325ed3c3628f86912a09352e12894e69a83092459b4d399746) (q (ReplayFast.packedGroup 6 0x361c2ef816f1b1612a436187eb068632b442f888b107e1cdc44e8855108e158ca119453190e360c20a941719fe0a8c76a866108b6199c31b4343940a09021a0c199175e30ac1288a051402361c0b78d8b09521b0c3f58cc90682586cb05885f0dee222c41f8c652a0e22743dc8855108e321ca119453082a106c67f86550546584c1c683b709c10d060cc8baf185609446c384a9137a3194692419989521b0c0b787eb03320d045df8b5d1776177c1a186bb0d5e1ad435c832d16e60f945d284fb0ac6208cb5184ab8916543c5c743e5977624745df81a90b06497c2bc85912d3a16bc241951117720f948d6839105fa3b5431e950f2c390f9648e8919072e0e9c43580eb113a469410d880d171e072420b80a709550d0e5dd8bbf0fd60d0c5d284fb0b2a0f940cb949710462094413881710b6228c28c942314ae2ee42b18b73074a0ddc37296028ac70c9436b886687cb590c1c78b73072e0c9436b948f10d50d0e48e824183520e4c8ca96af1daa06a41c9823f006a0e3c1d4858327a214342d785790482469424d4341833212a40b78341065a1abc19186bb0d861fac1a18d4b0d861fac61d8bd30bbe1b5c1f28c2109f6165443388230ac6103e245950f180d0f9661d81a90b0615e4241950f2b9d0d0e19186c30fd6352c61f4341833212a4361816f0fd60b1c1f283411aea165442f888b113a207ca4b81972c860e3c64b839710d50d061f287eb0152177c1a0941705463b542078a510685103eb218197282e0a8c1d28c21291a525c2458825180e216c33086672cc61b94a8783750d5614e4ae243418bbe0f9436187eb0682094437b888b107e29443e6881f108e0d0c15194b518fa0c9436b94fb06750d0e12886c3107e211ca29841b081e222c42a881f0dee1f343dc85df25ce19847de82c50cd603cc05687550f061fa42468595292e170c96e833c8683177c36187eb01522f4c61086d709f6165434c8197292e22ac4118825104e0e5c433885b11460e341a0834328461c1c1518ed5186e199ca46848b180e543c3558dff1cd61514ae246998b2a0e3c1c98397054621aca46889d0916205460384e925ee2fe21f2c6c30fd630fc6bc82510dee1cdc3dc87cd102e146455482172ca2326ca0b83a506ee0a8c1f2830505890b1e0d483931daa5abc8ca858314b60b1c535821703923fcc96542c783520e4c11f838f0752160c8d28241092615e4356950e833312a4361816f0fd624140cc8bbf16ba2eec48e8b7d174a1654697885f11161cdca3b8b8f113a207c40b86670cd2163c83394970a322ee43718b73032e295c196838f07264654b5793631ace0ee476a823f016a18f422f8240833324140b784a90d861fac37b87cd03320c8c19686992d16596c361888b103e525c0cb84fb0dee1f342ef87c30e8e163c43294770dae196c1638bd28d3330fcb298c9a83331b0c0b787eb0952222c40f86f70f9a217c44e89050d32367461d8d752ca61654a4b8c97032e066234cc6c302de1fac254888b10aa207c37b87cd10be227448289bf2846294434c87c31a4234b4a3b9497296a1b9433381971daa18d411f96ae8d3312a40b78905137e294436187eb1116215442f889d284620fc423881f0dee1ee43f08699032e525c6108cc304a25a7ca298415083633dc32a82a3071a0e5c8e588348cab0944a828fbd058a195407980ad0eae213a34cc16f095224144df8d6714b61fac1c991952d5e3b5434c4a518d8634bc4e1cc6504a230823e1d65b2992595a34cc5df0d86222c42a839305461984333885f113a0e3c1cb823f003e508c2c780b513860ee412087c30b2a1c2c3668699058e2944b3147c38f8635c2528c45f0c79270e1c982a3071e1b0c37b87b90ad2596c0f484fb0b2a0724a7380a71f7a2f4a4dfc6c30fd620fc4238c3f1af20944a6494532b8e34d2482c6c30352160c07e8393120a0a8c5dd92e709064b2a07ec583035205bc35d832d066a497c2bc94950b5e16cc4a880e101aa564cadb849b004203f405f8187039124160b787eb0d861bdc3dc81a907260a8c4828c3b19ae54145a1490583520e4cb57823f003e3b54151838f05f60e5c52d86c302de1fac2548737102e160c0548905137a4f4407e85912d3a04ac38689510cce19a44df84170e161a5c28f49bf9a5a1b9c31a49bd82de296c6b381a9071e0e4cb57801f047e3b548ca8583016a26f41dc951f048126f652d8583035215a4b74842b0aed24160d48c3f04a2576c63284831a6a14349c848ab8b2a525c925886a8a03165454944a98d8605bc3f580a91a922e746ac84a9182a09442808c71282e590c1518ed5035234fcb94969f0dee097458e87b92a1e0b141488e408a03094436187eb27fd12a66ac8b9d1a9205bc6ae86c30fd632dc60a82510a0234fc2ca8b852a0e12a44138c7129320cb43738a8d296a056c76a838906e914060b787eb1aba30540d484a9973a09446ac86c310be222ca83889d10aa31c419683932d5e508c1518ed5047e35544f186e5249105be0b780a9115614046a18c251afa1bcc36094571abe13ec36f890519020eecb7196e10952065c1518a950f6e1a543764905815235f437986c12baa2ea2455c50102de02a44828955032e06a48d988ab137a2e6448249bd8d821b7ca0a8591137a1b4cb9c8c76937b2d9cb128c1a915702a40b7890512aa) (ReplayFast.packedGroup 6 0x246619585df0362246432a8ad3049619343e1491986561b2c422824f0dea06c436185050f7258da41ad643106a2b12254c5df095124162ca86cf120a2194a068abc920b1654450d13f10cb1c9c43c8883228a20ec8e985c1072e07ecb35484f96a215345254845849e1bd40d886c325be0cac2a6824f0dea06c436188450caa2fa2422c6f50d86152ca278bc30e6e192cad24835832e2d9a412c6f52c7d1f0e7ee85fe8a7f1b2c29f424f86561b2c127853f8b1a4f22195c1b10e1a0d02127c1b10d860cac373853f0d9614149da81a90caa122496f853f0a0a0cac37386cb276a06a432a81b1049e43ac2ed8ba704a2152c67c871dacb2192caef424f8a0a1b9c36593b503521b0c12786558d96195229fc32b036205bc1a080b52caa14fa386c6c325c114fe361824e816b359c0d4850d27a2160c1c796af0af216cc2d783b7003e009c01a849b016a26ba255d42d2d865c2a195c1b106565954195870103620ce4207c1a90f864f42195c1b10682103c412832b104a14142c684aa89fb59d463f44ab89d6560434d869f0de6102469c440f868206c4412833989fa2d4a0d8c0a903321b2c2c681b10aba1bd428283390f72103ca0b96430dce097476a81a128f60adc07482f10b76566c25585950a7e13ac55c824d20fe4224148909689d71b0c275453f98762d74568824b109e4252255c6f50a7e0662207c6cb0a0a1ee437a858d0d861c742ca840f0e1a065c25582510e6e21d441388350ac912ae2ca86cb17762dcc2ef86d7108a0a8c1c683972386227441084ab27b1211676e8b8f09164fa49ec470d8d860e3c9da83970d9a1c2a207c6f50d9614143dc871d0b2a30ec5e986d70e1a065c42282a3071a0e5c8e1889d1042103c9ec48459876219442e8edd104e301c24593d88e1b30ec1c78393276a0e5c15186e32cc61c3238ec5050a7f16343618c3f177e13ae12888450e6d0ce60cc85050a9a06c437a858d0d96296c361871d0dce4ed40cb81a10a7e1654433873710ea46ac41394b50aca3b54a3d83890d4a0dd415b806f01aa574c19c8221258204ac27581cc90cf165437a8be714e6299a29fc6cb10ce1b2c3618737108a094429f8bbe90cf14fc61f471d833214140d886f50b1a1b0c38e859510ce1cdc42f8845113a09445be906716e5219e5f396b917a51c760cc85050a9a06c437a858d0d961b0c43385050d961b0c39b86f70fce21141288b7d177e295c36f820123960e5ca2f871d0b22170a422c84523560cf419b812b0d46509c295486797ce30fc53386df04024b141cb945f2c89219661d85df0cca213e2458edd180d20d6350960c8363066436181b1048230845d28d7504a22ca42a58cf70c9e582a3dcc3ab0dbe517c7b341b18332163436586c303621bc43dc85050dce4ed40d48c21174a35d466196f504a2080441a812b0a561024b644835abc60cf43e487cb108e1e042a594c502e211ac67b47b983621bc43dc81a92cb51ee60cc85050a9a1c042c686cb071e0e4c2b4971b276a0e5c151969d02561b8c83a8d71184235d433488a0836306c40cc87b90a9a0e0c41a47b9815209740cc858d06f61534282971b0a56152c0d4916119ee2ca454987b900fa3caa0d8c199027e0e0c0d8883583321b2c28286e7276a580c0d483bb1af106c60cc81b10f72209683a81a90b621f0e2d985688f732ad461041b1833204fc1c180a904ba1b2c0d8838f2d5e0e4c1cb823f0a0a4f045df8cd9193630fca6d8b46836306c40d49061198608045494655acf2141429a964a86830664360816f068219543dc84890f860e944128d77187a1cdc40b85192dde0ddc5534825904a1386270956722a1209636088252d3e59a48a848258c9619345958b03103213a458847c389121f0c5de8c992d8e30f23e1c4890d82177c34c866b2d3e58045ea466b891219aa34ccba709f61a623dcc3410483296c12046998d822d7c9e58b748cd719345698ae12d8e2aea32ac19902de02a46ad8c172d022fb2254c64d1f750d060cc86c102de0d0424484a92b5620fc42396610caa1dbc40c8bfb09d2302232acba7125e308a2cdc6c110be21ec95296db125e2dd2270c64d157512a63608b9f1ab6305cb40969e86830664360816f06820d0e5de964118790d060cc816f068206a41c982a30b061b04379873725ce205c241857920ee13e42c8859a868306a41c982a3071e0e5c65c89d9173e27546ad8c170de61b04b4f931111164b1489c863f10aa080c0fe8307090a278a0ccc16f01521fac0cc8d951afe353c6c886c506821aec19186af0d720ccc1968c8d0dae217c44e834307ca35b427d8865253e51da1f2cc8d0dae36440d4858324be15e42c88ffb0e0e3634333950f2c3a5ada1a1c0a90332353c362816f0fd635fc1a0885f113a0cb46468d95199e03f483385951ad90d0605481991a9e1b146c88d7f02de36543f58341199e0d0c6b684fb1862222c39b886528ee207c32c94970ac6065cb218c8c86870664054816f0fd636546bf8341199e284c12043419a9e1b146c88b8510be222c413889d10aa508c6c683411ada1654a3b94b5292e419c3338ed5032e3234b5786e5047e18d21a0cd67141e06a42c1838f07265abc00f803527a21434b4e85af0af250f405a849a833305bc3f58199175e30ac1a08251065a541c6434341868206645d78c2b04a2)))) (q (q (ReplayFast.packedGroup 6 0x36540d884eb0d760c8c35c8333065a125407e80a91b2a06642c686cb0352497c1f285790b5e2274ab1824e89d706c407e80a90836365461886c70332090424acd6d1a5e3b74694441b815203f45078a1303621c8c36f871c836302a407e8c310d8e06643798ccf2cfe4f8207ec1b1065a03f420d8c291b0e2eb4b3a8c84883713ac24a841b0b1a177c37980fd03620cb419186bb0b862dac3698a7289d706c407e8495065a2f2c270c6d32d61125607e81b118561aec20d858d175e0c8c433441b833205bc07e81b1065a106c37989a28837066437980fd03620cb436184e0867331ecb3a8ba281fb06c419c80fd08361254255832d06461b0c9d887cd066e09448e489be8957163419683230d7606a492f857909ae093c09594d328ae5a0a24ac41b01fa163419c81b10d762eec24a87eb09d5125620d8339177606c407e858d0d761254b7e84ea892b0ce45dd825101fa16340d8832d06661aec05481a924be15e44aa85b5049e04fc0a0837d04c6391c275441b86721b0c61d8953067206c461d832d17a21b0ca2b9727289d03f60d8832d03320ce40b796830d86125407e84890e1a2e8c5de891512262e6c5b884fb0b2a4f2c8dc85e10bc621ec43c8815104245142d0851d292e474c20d812d09551c3624496c70e1a326207ec1b101fa1abc412c5832791166eadb8ff281fb06c41968199067205bcb4186c301fa12249d3449583620cb40cc833902de5a0c19186c3015224fc49d8c3d1826498c24a8c1f17b213ecb1092cf10f621e440a882110e24f3c8a2851d292e17842f1841b23a6044c255c1db2e9112560d88339182606640b7832d187a24f44a086bb015206a42c1925f0af2164424a95b72c4230145e392ce892b0cd4623883503f6493a19cc1b1065a1ad419186bb09560ce424a88a10b3620e448389510bbe1b3c2a691b910f6210c41288658b2a2192412cedd1716540c41249518bbe5992483c58d10cf177c3798866907315342ef86f30e460eac4aa94150e2e02840cb81a10b2216dc2e189072cd607ec2e088371072208443e93c50ac924663678905a5862aca450c1b1065a12ac19c8495123225444828b5316be2d242ca88a0920b254448c854d092a0ce425581b1065a275448286cf137922862a688a0949f10948dd49d58bbe24142ca8bc9227e3b7443d8bff1086540c2a58bee92a324642a6833903620cb435a8723075650542c8966b0de61b0c422491982de125419c84ab03620cb4357832312a22d4c5af8b51284a122c48c49518bbe1bcc36189050d9e12a45638ac509f621c49fc490597aa1b4c2548ad290532c1caf744958362160c35793c9067312ac37981b1065a0c8c35d84950b3616342a6833910522414275962d2caa2dd2482c905149e2e9c5bb972d16d124161289675066e31fc3e686cf29a120a62c686f30d760cb4275854d0d86317c41448258a962dfa2e1c58d10cd0ce619683390de61b0c96f963686730cb419c854d0de60cb436188251782296410093a70b861b442c89043179d166e0d8816f09560cb437986c325be1bcc2cd4495892a03f234cc699173d219e36196d2895706c425581990b1a557238ec3ab28822552255c1990a9a1bcc0d883230d761b0c255871d04a22df4b3f8a568e3b16342ef86f30d8659ba255c1b1033212542a686f30d6a1abc3618be714ce30841008867258a30fc1cb958f0e3e301c38b848b2c2912562a6970f0b1a0cb419a83330d7641d40d4857928ae16cc9fd89510282038406a80370442125405f81c8849f163429581cb096a40f20d8c9d50a7e27542c6824f03620cac2558d63120a2eb2255ca6b13aa0cac12781b10b1a1b2c52d86c30a0a1c743678a511742243453986a5064a2dac37393b5032e2a545c6854b086a2e04b7684ab17552a56379940a94e714145394a5194a2093a38ec9d50a0a29ac12781b10b1a1c745d8865516d61b4c1928a7394e6152c5c04a738c965724a8b94d28e3b275453585df049e06c412896750e3a29ca544d4cd0bfd29ce53986550a963402539c54b189929ae12781b1175e294637989d50b1a2412526c6e30d7a27662f98ed8865741d42d8832a93ab06c4127819902de5954361964117610cae365850703524ed4373840e849f06c461481b116aa093c19586cf2b750d0605a840e86570d0419586f5049e06c43618c2d0caa1386a278bca868306c40b78c2c865706c461694571831093e61581b1865606c4b2a84e10656093c37a81b1068214142c684eb177a19544dfd6db16e1138619581b12caa1382422c1fb0b851ee638191b889c30cac12786f503620d04365858d0a0a21143dc84e1120b1414275484586820cac12786f503621b0c4228737235621f42a58b86908b0d042a685050b1a0cac12786f503621b0c32a84eb2c5a20a65b08a4d2c4a080436885c318ae2dba195c24f036202a419588451051213e27d8702908b16548cf8835ac424932381c87b10f220848a287030ac920a6422832b068226fc61e432b849e15740d880a9065620a40b2884f10322d3c555864d09d22d32414c32b108a093c0d889d50d9e20d476e8b4f091620a443e940d155520d62ca86cf16a22414b218835032e50348d8973093ab21141a08b5f137f1b2c28287b89233543c5a7432b8656211412781b112321b3c2548edd16422b0a4dec8652371) (q (ReplayFast.packedGroup 6 0x1b546494819926620624a8ccd919aa329465c8cc5115a475249fd09f2a963d3a3f9c06b0fe524ee02f81429267330c2ca8cc8923331f46318c7118aa288464349138fa6227a485c0d701ce0882484c58d120f06440e64215811e085404846a78d4e427c1498f4e920b07ac0e348a18392061c0e548718b0615ca433c50f080d2126477864713f121164c088e10c8e25e241cd1c12ba120d650088ef12b6462c4fc48199952330c65b8a2119451f0e05981c88d4f0a4414d8f348c2f185c353477d873622aa387c393071a06843874721ab5a305a38ed5ad18451c3605982d48d3306840dd80eb05ee0b52335c3a72661179e371863488572c1c215441b8546106a27ec1a90af103f607e84a98d960d02216cd152299106e241866486870e0c1b8433989ce13d44d742c78bbe197a07ec0fd058e0cb420d42c781fa0d0c16384a9015210b4b418835067213b4278893317bd0b1e05487290b1213f4163434381521ca42c484fd068512a605480fd0e52162425484fd8d5e1bfa254c5df0de602a407e842d058e0d0c20d84a90d321b3c27e85e70cd6599c5a4466b89f620642ef86f30d8602a49e584ed169d179e2a791b916fe21ec421966089fb1b3c2ef890516a112a637986c325be0b1c1a184a909fa13ec40c86c30cd65a7c4248c09082a526a27ec6f30d864b7c27e8c228837359c0548729043e1624a0b83a507d60fa418b831f06ee0adc00f8143039a106c05f44a98bce1b3c2548ad72cea2b122f3cc172cea31ca1a1c0a929861ca410f83ab06860e341f586a9062e1c7401382b6868702a4394821f0b120eac99783ea81fb03f435783419dbe02a207ec42d01fa179c386834108360d0cb2a8c1f1a2e3012386cd5b2caa304a2f3c0fd085a179c1a0870d0e42206420d8b4f2caa2e42390cba72caa2d4a386c42d01fa179c37986c301521c3440c8c39082a24bc390854f17d51c8627492df17f51c3621680fd06821bcc36192df0bbe308c12887c30c9612ac67c45e78bbe03f421685e7173e24645a845e7885a1b0cb2086c325c2305a27fc2f5078903f621680fd0e1a179c27f83390dea1c844df8b5a8e431b0ca27964117a10ce619c8c1e89ff1c3419580fd14b61b0c05486f30bbe20e427d88190efa13fc9e589090e4113fe27f80a88efb1bcc361944f18721054497877c907302a441c890b0e4120e641c89590e4120e6369913f095221ec3e29653158d13fe27684fe8bcf1c3421685e7106b304c5cd967518dd179e2f3870d8e1a02a23dcd65f0fa9179e21680fd0bbe1ee469e80a909da179a3dccc0b172609443e196730c7e319c69d87b787761f522f3c6c3289e2e1439b883f18b2209c43e885b091652e49ce8c6d0546410c2f383928e4316b436f81b08e1b0eec9a4465989d602a21a1c6c30685195637886f31ab510b60548589085a1abc9f1424f882e093a2f1c5ad2085166e00d81432e0910b636180a9083613ac21696fd0b3634c46ba841727fa16822d3c3ab2691166e20d842d0152153c05484eb0b36206468e8ce08b372e944e18d20885b106c0548b9d1a3635642758d3f0916177c37986c30a9e33ac209883f27d6211c407842d28a513ae2d293d08957153c0544495877203aa20dc4ed01510f960d0969c843b296c05481a92d5e087401380eb0926169c83b432b877e06841c7424f882a3382120c3bd0d021c5a0d8c72114321c520ccc3bd2de60e3207ec0a9016b1c842c485a9273d02a607e80a9016a35fc360819925c236020ccc19901fa02a405a8d7d0de635fc61296db0caa32020ccc0fd016a02a46bf816f1b02595461240b5815203f40cc80b5036235ac2c686cb1b22153454e82411b261b3c2ca91b92792220caa88ccc8483066407e80a9185e02d40d891b31b221954b6d8c8a836302a407e81991b2230bc2558241065502d605480fd033236440b78d4d1b261b3c0d88c8b065a02d46b584fb07c902d619680b4836302a407e81991b222ecc6178d412ce5066605484eb065a066407e824f033213ac196841b0a9a06c435a86c10de61c8c1d594150b222114b35424f8d824b84127441b815213ac1968323033203f40b7824f0b361bcc20d84950b2a13ec2f1459b815203f40cc816f09d60cb412793d10b22160ca4a86cf23721aec2c181a90af20cd443c8883228a20ec8e185c1072e07ec1c891ad188e0724070859a8bc71b3c36086f3237256f443d887910ae21c48a2865d0cb250822e1c72707d513ae0d8853f02de06c40cc80fd015213ac1d286e72c060ddc36085c30d9e355a2e1cc331aa25acc55044eb836209040b7819901fa02a4127841b0b2a1b3c379849509f61ee224acc0f2db631aa20dc6f318ee5b6c60d424f8de640220d8c1b1033203f4054824e87cb16543dc424f8de61b0496f86c118662edca758249167506c6127816f015203f40cc94570a9a5c3c19686b50646163436086f30362217c37b96db237a1f843e68c4316da31dc536812b23960cdc10093fb072e58941e881970d2a1a5c20d41b18d8206c2127c16f0caa093c054816f0d96515c0cc80fd0a0a153436f93c1276a176c0cb86c10de6217c3f0887b07ca5b6c6218a6d0402472c9d394eb07a20e5c34b8b6d08371bcc15d87b687cb44fc63b424f82de19540cc86c10de603f405481b1a89e2f320ccc0a901fa30c436381990836) (ReplayFast.packedGroup 6 0x4e4225c15502510aae22583f707f210245bb8ac716b216242c186fb02ca0ae407f8a0f0486275418a82cb22e252045e8898b237221ec40a82ab15c22d8440e83250e390aae4c591b910f2451443d881513aa2e2c155936d15b216845b183c517b20e6c3828c791ff631ea155c305219e443c88a90b11ec63f145978741013601ac26082e501de0e74155875e97173344597936d0b422b9a597c6891e2d283e507844b88122b1c5ac858302ca2ddc15c80ff087a096409e805505ae0b64a438305171622b45e8898b165e46e43f1887b10f21f1440a87cf16c22b8419283d1066e07ec0ca8145069a112c5ea828d17452e2e5bb80ff087a096416b9487056201542c18409158e2d642c486fb02ca0ae49e6887b10f2220c40a914510762f445ea936d0b422b9c56c8667171611bc5ec87050b7e31d25eccfbf214e3d641498e0e95cf334465f8ae71ff52f56858908f1ec63f141458e0e97a30cb43904ac796b20dec19686c917a22b1c3068b7704ae09645ac837b065a2ec436493e702b61b9c19685890b061af45b4818d034a04a25e8c5ef160b1b9c5824bcf82724ae2563cb5906f62ddc07f86c9179e0dec1968ac6979f10f412c813d05ae521c5e44bcb981a168460c4bc9865a489c0c88bc787120712381c5950e050d7e1af86bc978b16949db4bc19fb63c6cab68eea977f15441c14bbd885214242954bbb8dc6555a5d8c0a101460e4a20cc419094e1a749404bafa1ea44143829108971f02945c74bad83ee0e3a0c2c1c9030a072a5d5c0cf01b60c825d3c3f50cb6186c4034ba586da489c1c14ba38c8a2d025d0c50d2a152e7e9668576842b015410a4b6381a62d8a4eacab313aa1a3256cd3cd26da21ec43c8815228a1684ae88c4b0ca22b625ced5f512d626840df886d17330e6c4a74b8781ca47fa573cc9d0ca22b9a5acc6c91dbe1c9c36491bf0e4e1b2437f8b870436163c3938b5901512e5eb21837e972b07b45c9c12102c52e1e39380ff01520c6c83582d507d60e941c4837f038a04e407f831b05aa0e145c3825924de163c39386c927ce2acc34680d113aa575ca7c47098d9e4f3443c9145248e1c225c8c0610c0d2e3e1fc8036971b1b049fa4b81970235725c5d0050c1218349f386b122da151c539810d0d192e1e07f8b7f01512e16005883c96ff0c6c16c444b9a1a09bc58140ff88961b249e481c101fe41ac5bb4b6198fe168463940ff88961b249e481bb2a1e07045b080ff07a63b7c3938b7f01512e066ce8d131a6a121c6bc40ff8e4e0e3c1f586b9063603fca3f860a96c3112c36493c903763b7ca87872700b2465c5b04b7f81662aca5a8cb1d16a22d0a5b0c25b01662d6618d8ab28897229c225860d16c2095c05980bd00b22d642c6844b0c0e1adc2f7852b02762dba5b0c05916c1246640c96c50736321c2ca89188f8f1f1c19b4933a38621ac4994b7d8cd226625bbc6c906812dd6363944896e7056c39093ef16d70bfc1404b6786061a0a0cfc19f038e079c0944b5996ce01645ac8b618896096c2f8860692a31b5c9f648ad915a25425acc6c91dbe2d842f88b59017202f404f8b6b034e00dcafa89252caa26825b7d18309ed2dae05e8b6116b217c405c80b3089653e404f935b0d621adc5b48a732a9d2da68c19725006d2d9e225860c834f160c0d34b618896181a0d3c515034e2d845b2c9290af12d862c188710aea126c0d3918296b3112c2f7860696af594494893ec96a7068c2ba4b5196522c042438b0e8e1f1ad4aa3970688971b2476f80a901661b24387842908663b7c02d809f16a6095c22584f72e0e44f45a84b5381661b24387842908663b7c02d86090d6e1ae42f884f716a316348c18b218276069409481c702fa5c6a4e1c1bf127e2392387c6c91dbe270c802870f059e02a2387c5ed200a1b2476f805b015202f4059825705a210f49f38b2115660fdcb11867d0e1e09fc97f4b2f90fa205c8dc96170b4235724e1c6c91dbe02a402d80bd087a0feca0186c91dbe02cc2f7860905a22acc37d84fd059e2cc412183f7006a0ae420484f70d0a29cc07480e7097e0a044e1838d12a60f124e1d039283e0e440d981b713861a9c2ad8165103a3fbc5978b510e0a432486d8f5921ee429c17480f7007a11a430d938723c52d4687d90e31ec23c8c83749c39386445a559cab30d192cc61bd832d25820d641c64b2fa1ce43fc7b28f2320e52ba69e68887110620ec2e08b2f0cd22cc2573cae90b2a2b9a5a7c6e5169b2aac35e4b2189ee03a426786371e2609fa583c03d01012b8660b85a1184524fe49f8f2b2a9641f256bc50710e12b1e37392c0958b1b9caab4aab865e2aaa561c05b25c92aee1a986bc956b14ec29786bc93ab035406b8682927f275449f4ab389a613da555c331006d29ce26884f694db06fc4724a6b86020a024e1cf63222a433c87290fd2162019407b809d09860b740f189c294b71b3c5b248878d9e221a52cc0692b5d241648296fe94a3191c4cc4a0f8bde18224eac29505123cd24e1c28f22a926fe7b189bda1ca0a3c85849a38dce144419886bc90332064664495b8c8a2b0240ec81d168e344c3248d9a903b4db440e85a11656191c6b9481d903a206c3e6888322762fec8a08ad292ab46e4803936c915b3294655841119711c8637391d68e3b1bbc38e88ad0e41254e9f9855a9267))) (q (ReplayFast.packedGroup 6 0xdc2330d4350105038647780e11401182e4f1824305460b4a070c60b13f21b44424936f037e264430589f90032009c42b80e10e3e20d4486831b140e13a433389ad13f61794330865f0546122c16989db26fa3fb2486c0e10e3e210c0df89910c1621244fc80e300e200a44868f7d13ea1b2427489ad1de255bc37f858313b6126485f848b13f520d6305884913f21b443748881109a038441a866713f6179430f8ef12add20d6305884913f21b4437488850fce25cc38f80710d1a0c145cc837b10692e66b18952e940f1c9c18d868c8eff1c9c18d924681c3182c42489f90da21ba443c914510ae06fc4c884e9135a281c4fc80e301c201cc038806f13f61a0c2f286691ff6197c8618591091655bc9f8850d13b5182e305864d0efd182e03980710c6e557c3338a0713f64934436887b072e215c371807100e618dc33386392a8e1ae44fa838d0546278a0ffc1ff0c152e2e3a68080970318bc5354b7d83b6446a5b7c16720392da6391970284831c7c12045d5817a175227ec58309f90116079804496c303c497a4b598afa2f125a8c6c72bed09c63638270969b1bcca72419b813a066a598c2ef23c9121604e84849643019c9094ae98f3e1d3c03f800504e92b9e276849a95c30c6418980ea95b301440464a0b821648fa33fc67f1415297617b945a87670ed41d980ea94a316544354a0f816651ba048c0550121275604f80a5097925560af837092332aac56248ad8d764fba454c45f0cf61dc2450c0a10146036406d93412b7d112eb83803702720694288844a90e317bc21486068867160c219481d8f0a1d2a38ec58311591c3e31686bc892b087c9bb443390e215e49b881f101d50aae372863881ff5c1c24a40b796b203fc05b82ab0b1a10cc27685d50e7e181c50486b903922284919838e8d331b9489e8b4c85572ddc155900504ae02dca7c8439085217b45ac86c91dbe1a64387912109291a662c69705027e5c3a155cb590d923b7c05b858d16ee0aac1968bb1086e1a6430686070486096435b85ef092a14acafa8925134204acb54469996ee10dc155832d17621b2476f80b716b210a421c8495004a03445b744958b1a44f45908036886f17c412b860885572ddc05b858d16b203fc15584370c1a1c74303825904ae0b542f78a5d158e0ac440e443796b22ddc15586c91dbe02dc2c680ff085210e42a6970f092a0b541588436892b0c5421b82d704ae2b8221bc2b3103a2b1a155d5f5134206fc5368a5116c1047e08f81ca816f02dca7c82ab084e163c5bb900504ae09642f680ff0d921bfc21b82d501460ac427184ef0d0a179c038827f092a2b1a21bc2ab0d9240d2155c0b716ee03fc15594f9200a096421e83f70bda4f9c12b86c92c4610dc364932e855702dc2f694f916ee401412c843d07ee4f9c12b80ff0d9200a40179623055610de16a82b104fe400a155c31d0596479c31c86370d6a19ec34c8f10830b0354a3240b7816e1b2445440b7816e2ddc07f82ab05aa0ac43648edf12aa0b6412c8231290e028c0c289a116b210dc5e8881d158e143c48c81a909fa125c10581c892332e0448c8b5121b6429c14890fc92ab0aac2c486fb13a922b6a4a81a7006d1c7612b82590e39181605081c485572ddc302825704b20aac0c289a10e3b181c35c85ef17622b82302c60d05571b24997818516ee1b24155948122e2096476f8b59087a0b2c18a82b901fe160c3648b31170205945e88919141e2d8c1e242ab96ee061415c8b5901fe1b2416b948705563b7c30486b90d624d8409e8055039606a41c48b8102ca10dc9138919141d0aae5ac858316ee03fc16b8315030a0ae43648b810c121ae43589361027a01542c48583290e05943028bd517a224641558bd88c0b521c5e4837a85570e241e2821583d207120c2c215016f03fc5bb86c91dbe163c5ac82ab0baa181c05b932f0d7217bc8be8a0905aa103c0c294870e410aae5bb80ff16b21b2476f82ab04ae09642c781650572109c81a82d501460ac4a43843717a22074563806d2bea25ac0df8b99141d10de1bd8185065a2e2a155c58f05ae182430680a30566521c35c86b10bde1c7421b93db16d201bc20783712b1a241a10ac2ab01fe08540d488a0842b2ddc07f8b5905561b24456825904ae2e7410a860505aa028c76f86070bde1c745b4481d87120f140f481c88c0b52043038bd10d72103c5be4215855622b45ce8b7704b2090c3648edf05722d6407f860527ce500427e932f05aa521c5e8898b081205948dc887b10f220548a28ba326da25542d0812b039607341c481fb042a2f64353881d15ce2b643828ae8974710f41fb8165221e44548588fc521ca2284260809d01e60e241c590fd26c214ec2999037222e07841a2933f22512e765bb825704b21b245ac80ff06f60cb43739361030a06a45be82d5290e2e2e1c4922696fb2ec43648edf1e22181c0d285ef16d122b615586c916ee3b7c0b282b916b203fc16b82d9290e0c14304860d0d7217bc204843d027a01540e581cd03520e240fd922706f6262c5ea936d237221ec43c8885102a45143f385a116fa0f444564b7d86f60f445734a0f97b243f2155cb770556283c12c82570c0e16242c186b90bde1c745d88b6896c306fc5ce8b7d2be52b86b838037034a3c42563c037034a5c52507c2ab0c191c7635c86b7034a) (q (ReplayFast.packedGroup 6 0x28c01680a10dc611543fb91f31dee0e4c35c95dc9def0cfc1b38f191e12157c79f449198ea3c140528f0307ea028477b84c70abe027c769860f1e92124424684a3094a3c3c77f4f49898e50a44014f2d8faa3cb451580a501463d1c7af86790cb63d92796c67901b600b4904863698eb3cb463a86791e9131d663a8a2a9e93028c7a480a51ee63de432d8a2a98eb02947b98a1318ea13b427889b71e1e26942098f689e5b3cb4509864311fd3c3e017801b136e110c24594bd13dd31d650980dd01b20294017801b014231d496685bb0b0252f44db844313a6105c7b44c7581423c3c0528c7529c227ba796c8f701b6006c01682811e760a341308f2c9aaf19346ab4fbba4d621ba7bec1e90d561aa48908fbf01d6117c7be8fba9f7f1aac35482ff060618d27dec6fd259a02840754fbb8d521ab492b4f7da2ee18ca7bac22f17013db636994892ca12d565648c2504962d525d4c061264a110255bcab72bda2ea27b0c6c900a60984118825d207245c416a4ae195c258127acd2a913213d3e11282df04e93d163a4807e896b12d42214f4183be3e82797c5dd295138de2db9356974f38dc71f8e2d1c562e9c71c4f258dfa1b24365801b005e027c06780dd292a1104aff84f69e471b2436592e299ab082c07581f119a93c6e5338251153d3c461be8e9e9e031abc5d84ee188ee40e276ccaa3025e30da75dc67d141539ae33e868c9b171b941ba4d8597da3db43464d7d8d9646fa2b7c4030ade1282544c251151135ce9e7936e9acf0acc1c94d65803e4c6a6b1c36104fd357e22d86329aaf09345444919923200da52ec4df14b9352e36f85b90e313516208864b27512eb60f88bac9a8316042b94d3b9a763aec7974d3b9a760a3c145908a9a77420414a90a29a730194033806b1e0134be14b82891e813476297952a861b31cc14a830c9a331654acb4d1780b2501268ad4552cc1343625980572809340605182fd1415335637e81c699a343dc30a90a699930bac13b4cc589924042661c04107e61294abd8cbf81de020a65eccad211e439414490b0995b32b414b828d213d32b6842829120f91c1e2ca9145103e529c383468f8de61a3a655c4130bf9329665290bf225a186c89a4ca5994a42e430890c0994b1854309912e979b00840474ab996722b441288ab896db09241258c3096932d245e6824916d92d26126824b16913276509891d04a2251a64dd4df01d531ce01f8c7299330a6c0434c7f807e0202574c28f15d131f6142828106ba476263acf750abe3dca186d289061931ce14a807e98e30bac41e4c6d87ea13042274c6b80760202633c4cd1b09317600e8c5c98bf1bc49eb4c5d806610fa62cc1671f21315e0839364989b014c3038260989708dc17c827e98875bfc0f381c6983701440a14c19821a11dc0474c0f8c2654e43d188530ca5302e9ca844f001f003c00a826497ff019c034834c97db0c041424a8997da1a545444bedaae61ba25f4c0f72ae2020a5efc6c72795098e030826297b34a44b284bd58be6117431c4bd18d6e15d42bc840512512f26a4791c28c17135c24c45ff8bbe211c42d860b0bfd2f1618d85c2974701845c74b9d8d8646024dec0750d4e26f25ccc06f2e2a048401b4b578dae2d5a50fc61b0c26443a500c2df1e8927ee36b91af10d527e615880a893eb0794050810b243527761f9804d002d276e0329296939300f408980f5033a207404049ad83c23e824d5c0a305f203aa4c8c4c107ea11324c6c11303a20672493c3db0dfd05460f0815091bb3b149bf887e91730ddcaa148658afe3b82409c0f701051c460d486bb071d185e35a86b303521c4492f4533902614cc36686e70dc61b7c4d08a1f0a96185a409c813004a006443288dd117225ac373854b06fa050cabe48dd902626ac432c86501c206fc4c888dd135a26342a98926935b230c2ca910091bb1b9c36680e1237222143f3881301be0344038806f00da059410091cb04420f441be8f1b20ca403c14788dc93232644432498d8dbe26324c8c6b327bd21964328813132226ae2a9896a93231b9c43286df0d9a46e443c9145037e26442a9894e9323419c4c6c553134d2196373881310ca06fc06880df0442009400c837d2ad6050c4c6854b2ac12636299906e90cb219440988b9111a0e6c37388b690cb1b7c36680e1102621924b9c5831a3124d60d4838e90cb261cb5d88d4909f01c403794309027204c427854b1341213e3738813109e06fc366854b129e0c9443289352a8a04aca6949359026152c49a49278b2a263a432c6df0a961aa465e8029003202dc21f484f8a962492409c6df0dc61b9c3668533109e287c30bc94312c60c940708a2f139e57c40398071004a00644d08553119e050c30b93d113d5185e09786f10b2a146427d8fe92002185c409484f8a661b7c36686b501c22194493894923724f444958595109d219637381bf10ca253c4ab85532d6622da432c6cd01c246e443d81bf2be21b7c37186e7064a25cc4c889ab0dea21942a9898d016e13ec8f8899290cb21ec40a886513ae146446a49ab8d9a46e443d8815037e1ac435489b9131e154c461812f0a421024303950f13ba105c4d549918d5220924b9d1b910f61f140df89c91332154cabf88c8921b1b7c039806f0a1a16c42a348ef82d2059c792484980e201bc41ac6b90d62) (ReplayFast.packedGroup 6 0x2bc43783ff01e236b43ba81e528d5235e625833f290e073c0b280a31142154499084a311b63c8c02f8da71b8e235c6f248db9bb236ec70688d790de4dfc0a748a1839e227e35486af0aa214c499084a3113e3df40c8836e913f04ac19f8165032a0d5444f8dcf1b4a378c6e48dcd1bbe375c14c84cb05de1c144808896913f010c44f88dd1b5237ec14c8e0e913f38fc6d68e3b1c66019407784cb2a191e2e231831d00a3023c049805120721bf40c781cc8dbb016c79146a785d250fa32ec605211e42c41458f628c0b1814149828d1e55181683e82991e69166e1c981ef0719158635389be84b7123412d44bb820212ec53945218b762e7c075448d8326315a190cee906423bd41478fea86433c2c1488ee684b734ec12d8bd90919098e55f8aaf15d5096e69d829705320a347994219820a064c0494175820a0154047416f888200d41314023805a006c06780db004605bc29082b9064205d447b82810922096c1bd8cac82eb148410c82b9003600b40ba45218432008c0b785210ac200bc00d897b055a22822b0c09f014658f406d80d909225c4ca658397078a0c1415689392646257a290c01b005a096c2b042ad8bc614820b7d26f1e060862011c219003600b4011926f1dee2ec2011c0230c8e23e40b7864511ce13a4474848b0bca0ab401680db0c1e0a0437a81650d82033c052809f1116215432f96490cce184c4818ca51f621c7c346847706423cf415c8e0e8a4317b433c86dd1de618ca116c4710c0d086601182190c9a236c01182190c9a533c49788d684330ab4116926f043108b624888f3003600b413080db019e09fc1bd8cbd29620c8210cd491015105be05280a1043205bc116812b004624b42cd8243067a1f2c40d8521294253e44f2864711d914864dd812b081214822cdc0230b3652c45bb422d82de04fc156416fa9ba05ba10cc583259505be156854d045a24b415680230d8208640b795b3296105be011965502de27ca2cdc9e10c9a23b2156c2ad26b1158e2c492d8855b036406782ad137a08822b0c02311ae1934323890f200a2442156c8a7004613c415686510c9623ca156c023132e1934473417584b64012011c02b02ea008c4f794bd0b06166a116c09f0c09008e0ba8ce301b2033cb8680230aba05d46718a0501ba036405093592e260f541d58a330b76416a011cce302ea1bd42ae8a0501ba036401180a5013e00bc00d80a30142251c2488bb12e2a5c3c9ac86c712ce0c8c1cb83ab07b20f5451985bb0b2a21ac4fd90e322263f0c866889f288e0af42b085630f1608b432e87af055905d62a6817513a63c3c78c89b702ea13a406e802f208611824dbca2b005e00ac00d802d136e154ca9a49b7936e3c14a4f89ee9e0b121c7824ef38d92033c38f94f90d1a11c477993209e3314c40ba4f0f82ea338c78c8f0e973f037406c80a501422e7a78cc53129c53c3e5158a051466274c36289ef0b2a13ec7879159136d3c3e4e984fb0b2a163c4ea84092a993c2e149829b1fc5338e67194c30bc63c26017801b11413c1622d89a49da709fc31a4ce382ea00bc00d802d0056153ca9a4c9b8076195c65f88530ea52f66149829b053241ea0bac175298626f693780a882eb05d467189bd0046036406e80cf01b6326c05180a10726358c5ec49bd8046036406e80cf01b6326c47f832106f626f2671c0a30142338c06d80d9014602842b59340923b48a44c84175892224740ba802d24b63b4a0bac17517b23c0e00d80a3005a02841c98ef784b61ae43044bd9813e028c4b38a2311fe251c36c826f064a5c4c1cb82d70692090c5ec491dae263bdc48e4effab3a3f0248ed4cb01b600b4143801b04b6247447f837b19792476016801b04b6036c14380dd07562d9c4b38a2b128e24745198a2311fe092433490829da7028c0508ed29df71e240ce4ef781ba036c06c8023019e028c0508c9b1da70e4c6b1c6b51ea131d67c485fb1f2905d60ba80cf00362026240808e8ad7028c05083bb19c505d60ba849181460284999448daaaa3c9a0bac49118ea05d4246856a8f1b036c06e86828ad7036c06e868301b600b414380a51e7a028c2b5417581b600b414380a5014605d42468f3d0ad715ac7a18611143505d60ba848d8c2a288a0baca2301b600b414380a11e120364015878d1df6058c24681131dce05d479a448d81b600b414380a11e12029479e97130e263cfc2af81dd09191e3606d802d050e028478481d90232029479e878d08c62644a1987f08f1b26943208a12891b029479e83f509820284784802f003606743c3878d24522024226848d08c61194251843f1e7115ae798865b1e85124605180a109221ad41c944918ad63bdc24881452a7e5c4c06d802d0c72358c5d8456b814a0284a708f2d2e263b4c06e80db01b2008c06780a501424b347de856b0dc6028c0508eff0d720e4a77fc0db005a18e46b186bc9da70294050857d0af21aec5d844918c1e31d424885351dee52f42ae80a51e060fd4260809f1da600bc00d80a10a1a11549c887f1088620047bf8efe9def3cb406e80d90b9616ea248c0a5014602842488f0b1e963d342af8f048923124479697131e0a0364052802b1dee3dec7878163146616542a88a049e1f02941ab8f5e9def5c4c63a8ef71e0b029405180a107261aec2bd89ee9def0fd4260860f01b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58ac71c84a50cb6337a3d5c0af008e1a2435586a9062a0c6c3d5860f0c6a18cc03884cf02aa11d40e782b9100e498411791e726fa0cfc0b0803900ba237404087490e9648343ab88f3029e224470648f39bc22d846fb4891a50a1d243a5920d0eae053c6f28b611b91201e0e78e531c96201c625833f02c237ec0b5814f23f24a12403ce550d921b2c16b8e4305d223cc72783f30cb634146748417100d1eae023868900ca1b2418a889100e2520414094871ca6395401a82231c861eac9ad8e4d0c2224ba3d5c6891caa0ba404d82b909d21394b1581551c9e073c32d84c50f55224605780470d120c5418d890f24c20b2c4738891125a009c00c937c91234d6c0a98ebd11da3b3c7368e811d8e0cfc1f884c91122186c91141538d92054c497cd0b15fa1934681492d8d12011c057890f05961abc272859b02a9243e36486cb1ca639547208e4b0c260a4c59a8afd163213a420b8b0a815f011c34486c90d561aa43658315015e10ec2388633121e0a04a8e8e531caa393472082ed05263312487c6c90d96007c95e475d85da0a4c3ae41558d920c7490092a3013e528a057c04706360ae425184e90972235c1658e531b9e00ec43787590e9a02ba026c31b02aa013409c8382809b0094015804d2402055408e86fd0d5e0c7418d890f03920b341c9490f8272139c110404d809a1b247b58e45007e055408d8e09004a00ac01886a90d5e0c5415c80e7121e05ac71890b5037a0dbc74e8dd504fe03bc0558e610eb20a2c1a2879d1dc5243e07381550236382408e8e2103b21b247b58e45009a01940878033003a009401580310dfa1ab418a890f03ee42d475285751c42026437e86c90d96072416680bd1cee110c24c82271d3e3a8c4ee855f1df5243e70486a90d5e0dbc74e827f1cc20a2c112910c82ab013418d815507061e2c3648f6b1c8a067e18d8383008e3a9c14c819f02d205b47048e3111d3079c918419f8d92290451c85fb08f63a7a0aac1550d5e1ab437e819e82ab0c54012802b0d521ab443b920f02aa151a3c5c3831be1013618d831d003a0844026801d048b154c047415382a6184c30a8ec882a739bc3088e66809b0c6c18e801d042205943648f6b021e00c418a8daf0e860cfc0a98da90d12011c6e18dc50f1636b40e9814b0ef247cc0268245050236c4309828d2a71091635586a91abd0136087831b063a0074108874302a636a40b2833f062a011c3c58dad03a6052c8c28dc30d12019c3648f6b1b5e00cc01586ab0d521b2c2208dbb009a17ec5f98d0719ca2bec4ca82450c8e005c4ee8d03081a36fc3198cdd10ee12cc46dc8db1b491e2e3448dc51b861b247b58daf003a0844019802500561aa437c86cb0eea370438a878b088236ec2fd8d091a0e2bec38286471b723df4681478b804a00ac272820a8e870dec6db4211900a240a057c0810106059414c95d8808f0c6c02380af0422118c35586a90d5e1a2431987431d7a3ad42348dbb0432315c81c818111420dc23a1c6ab015e1aa434486330636011c10884630d921b2c18e8743087645a427184b909da1e2c1c188a111ae028c951815708c61aa435786cb0d5a0dd4996895291af1b2436582d711ce300a450d48729020b5a3c5cea11d4e11a46db421186f623b47508e9f08d245a46db40af808e118c35586a9062a0c6c34480af06f63a7c791916d003e3b4a057c0af0046011c231831510ee23a418a80af004621dc344878b00e6011c23186ab0d520c7418d82b9114236ec4818f2322da056c03087b9042218d2450c315015e008c43b80af039e0cfc3c5804708c60c7418a831b0572058446e88a111ae053a0b9c38327dd02be3c5804708c61b24365831506360ae475e8dc311da10ec79186dd0d12019425184af003600e46f08ecf1d9621dc07784c5039e05cc1dc82ef1d61011e18d82b9008e01d4032846708d63b1c476833f121e0e0c0c1818d032202bc6fb8e3d022221fc9c091851bc20b341688e811ca623cc04d822713ba3b2a487c04711f311ac7534047808e1e2c6e140478636011c1bd878b1b6d011e23284630d561aa435780471b7a315c344848d1ec240e40c0863306e2521c16b4047867e008c18a831b0f161a2443b88f91206055c0234903870636da47ccdc50d920b341688db31b5e17ec4798dbf0cb62cdc3288d9091e712ccb0e48ed86f63a9a474c1cf0dba40e416882cd063a0c5418d82b91cfa392c6dd8ebd01360a643448ebf05d214e429888dd11423ae446b814f1f42132c19f8df3112e3c440c38e3491cf00d401094aa9143036436486ab0d521be43658e0d0a621a248b6843b1e461b7438a863509da007c030805f0ab609fc4508de491bb059446e83831c112376365816502d60e0c71885d70ab5235e8c2874f0ef220c43b987970f16118c15c88dd11ae0b3416886dd1cfa392c01f822705321a24298807f04a63afc75c80f50c822cc471a81e91d5523763b9875701de485246bc0d900e61b2435586a90d960c7415c8dd922da10ec79186890f7218d427680610ab6084646b82d6808f05940e7878b015e053c0238de108d63692057cda908d6384a023c04708121e2c23186c90d961afc18e82b90ee61d5c46d80af0822104c6a7947d0ca2368c96940af815e21bc0788dad04224c8246dc7730eae039c06c80730dfa0c5415c84a3097a) (ReplayFast.packedGroup 6 0x569a483c2911f39240e0c98f9091e712bc63348e980463e72473c4af1f29236e2b8918c914303043098291244a1e8c3ee88db0cb63e64450918c91b74ca446bc4c909963e5c2988f9a9123026c04c8f8d07123e123aec61311221d72450c1cf11ae042c7c381d103ae228246bc4d500e6184c148943d1f1a08ac9128fff24060aec3a48f892c3a12bc7ca937b25e63b42450cf9b0ae23e1244fcf830a8a3e6a448c001001a47da437c7431f21201e0c18f908e871d0c7c392d50f5b04847c281dd0f1714d47cd474383a23e142fdc183172905fe0bf8f908b67089c154c2bb0551150e05981cc84a738dc075405180a218bc18084dd04a60f0c341453d8a6e14b435e44b58a7a150c8ec42538c5e2fb2122c5b302a5084607a92348407154c1c1415595564fba0a9c58316a502be38f8d4a80a318bc18084dd00a21c7c3414051860218bc26e8d4b0d05011e18d80af008e01444818dad032202bc6db80518636080c0238e31009b063c62b4047815e0134365831b008e0cfc028874282970fc4a15405182a60c6c0fd80af0dfa0c7492a82450421011e0a580af0d561aa418a8689008e14e431988a1050a3b941ad8db6808f011c344814b00e207ec05786c90d521abc37c831d062a0c6c15c8253099e11d40aa80d9039e014438b84b50f16084460c8f230e86370c6e28daf1b7236ec1b785fb031a34243828cd51b811e2e35486f90e2e11d435782b9003e09fc140836f0706064c0c685511b86369c99080bd113d12d695a9261033e36a46d2805d2702369a028c071099e055423a80af063a0c5418d84b5003e09fc1aa805108ea00e40e780af063a0c6c4818da9032a05942a8814f00ae017c46d9320896b30643a183551b6d094e344814b00e202bc35586a90d5e1ab418e8315063618cca4088a1290e0a04142809f003e088c108825306de4cb42a34253832606346d48dbd1a7236bc6d98da70092026c088887f0ee61cbc1f883f51b7612d46df419f8d924aea0a5c0af0636052c6d882031cc1052e0a5819f04a50a360c18db684a70c6c057890302b61d0a0cfc14b063a022c0fd86fd03024b6c0e6414b829602bc18d82b9033e0e0c1298da91b4a4e040c68da684a70c6c0a5819f0407064c1c1419f815e013435486af0d960c6c15c83710e86375470493811be2054e0c58c1a829702bc35486af0636052c0a983711dc21d0a0a9c6af05a20b3404f80af0d520c5418d838306f605941ba815310ee07bc7708da91b66370c6d5828d25d9054e7708dae82971a2402382d1059a02bc18d814b090240e20a5c14b0d521aac31c8daf1b5236cc6e28dbd1b86089414681d30136132430d8153181e2bb459f826509e2080cae5414b85ca0bb474140af84a603d40cf831b06f6052c1ab8355067e0e0c0b2886f059a02bc0238c7f0e924834901878b26a2031c14591ef029e38023c5cdff10fe48bc6f581b71c2d094e0cf831b06f6052c1aa8253067e0e0c0b2886f059a02bc01f8e2d1c560a2c8f792030e92235a0a5c2530636067c1bd833f07060594057803f030606343c58e331bce37e40ef8111029646143a780471c7a0a64042478b8f5a067c18d83830306201c70580f5015e089c3c5480781ea02bc18d819f06f60e0c19f816503a6011caa08c7e8f5b0c6c0cf837b0706060c0c68253067e059443782cd015e00fc7008ded1c5a21fc07a88068f17059401f82b920f21eb43a6878a900f46143a7878b808e0202129c19f063606441c1419f90de201c43780af009a1b2c18d825317fa067c3c54253815e22440b28e3101ea02bc43782cd1cee089c01f82b900fe1d2c3cb825311d223cc4738e9e91e71b24365847b087523a647384b91d3d239e2fd8ea691af011c042489185323a9a437c047015e00fc18d82b910de05941c188f301de3a9c14c926d197d21be023831b057221bc44488f290df011c15c886f111206346ea486f808e1bf415c8907111237523d5c4d9093502be43787ab0596239c36486cb015e235c03084e9088502be36487ab294221bc0578315008e224447486891bc6132c2648ddf1ede1dd2474c0470636013405787ab11d20ae4444489190de1eac16588e70d92528405786fd0d5a0c7418a88910d1237844878ddd099a58ac25084e9125a07940f58574925b1aac3548877254218cc0a9490f8d12378c16586ab1bc2374436494a10d520c5432d890f10ee376c31986112902285c0a984e502a9243e6f186fd0d521be435681e503d207ac6e585750e2e375c6ef87050abe35da448c31b009a02bc3d588e9057203bc448949291d31b2c0b2838328961e2c0b488e91c11224643787ab0596239c36494a100ca0c5418d84a3112237446ec8689013601046f08de32c560ba46ee83f311e6059404087490fde20f4a1581cf10ee376a479c3831ba92246251886f0f560b2c473831b057258ac44884a51112059446ec3831d3d224644883831d451eae437831b0572373c02387aa91230594444486f815e201e16686af03660e4a25ac05b0d921b2c25a40af862a0c6c05780f501de38a49308dcc8f571eac44444b587f212d23d5c1652bb102be35586a9062a0c6c15c8689008e02bc3d58e291c6a38fc93082cb1b9a239c71682e9100e13a423a962b0c6638e4a4084a5174d201e02086cb100e128c276886f0ab61d640b28b8a900f)) (q (ReplayFast.packedGroup 6 0x8bc11b8f891f1a41e415c82bb28e23e3a33bc2811702183c7cb8f9d098e11a4229430d9f0e07a47c981eb1f3607947c2807d01ca08e4140827f0fe6183c19f8f9f240e1de44188b3084733e1c0f481e5047208dc1ca423b9da201f407a816b04763e7c3f9822f1f1200fc03f8749241a0c340e788968adf50dc91b423b9da205ac07a81cf11ae15bc11d8001000600fc5908f8905c60c345c58f8e847705ac03e856f01ea073c11d807f0016520a11dc07b00ca01f40e780f50ade4a748f58f8505de07bc7c9412781ca09fc069801f101101f606980e500fa3e0c11d81270cee09fc00f817f82fe201233bc07d13b908ee03e8f8301a603940b2823b1da2201400f899704fd08ee03e8f8301ca3e443ae835b1f5501f6072823b067e2f64768812700f605ac03e8f9f1f0e1d740f281eb045e51d4a1b8f9b1702183c7cb8151098e19da11dc0e504fe08e411d8dc70a7a039413f822f1f121f6c7ce82970ec1225e91b81ef286d1f6e072827f04761dc414241279f3a3b440e780e51b8e240414c8f9b1f123e447d5835b06aa0d4419f835d1f063e4c0938f8703ca3e14a1b92070ee61de43c287db21da067494a8f990aba567c7cf47f381ca0a047ce8b811f2e09fc19f860f039e034c3f988971da211a44808f9b098e265c7c18c1908a524060fa81f703d63e0c0938f86912f3e74402916100a65b5463a8a408fe7039413f81571f063e7419f82810c1e073c0a7877b230a1fe43a789031da211a4042800708a1014676881cf045e3e2401f875d00a23e4c0f481f303de3e1c7c1943701ea4a4a028c23704720e5c0288f8703ca0e52028c2371f1a0b9c1cb8ed1045e1d7404d8f89007e01940e780f523d601447cd8f9d03ea049c7c14051898e01447cb475d9f120a647ce46778ef61fe4229407b9f3a3e4446b866701ca19dc7c5807b1f060d6c13f8285047614e43b846778c260a4c17681cf0cee3e0c0f38f8701ea1d7423487dd8a723e5a33bc2ed02d63e1c0f581e91f363e4c1a282770f461f74598407b82d63e1c0f48f9303d63e6c38284cb1f22199c033867700f63e749cb87f3112e218c914845300f22c0c23a8f968cef07a47c982ef03d63e6c38284cb03ca3e1404c81cf01ca03343b387d90fba19dc3078285290e0cfc5be8f8c912f07a47c982ef03d63e6c38284cb0cee1fce0728dc70c1e18441408f571f2e08ec29e456f867e039413f823b050a199c4de8770861b3e74093ced101ea3e4c0e780e501be03646e381271f3e0c342b782991f123e441178fab29022b141ae8351067e183c3138f970d7a11a43f98f9b03e23e14a1b922f290a1dec8c28f950ff21d3c4f080810a2a001c22784c1287515be18681271f3e3b4407a8f93039e039c07280651b8e225c19f91e71f1200fc5f6827f189601fc307862d0c5e3e343a691d91f2e27cc9c484c71f3215bc7cd48979da203d40e788971f1200fc55f807e912f049c7cf8ed101ea3e4c5628f9708d21fcc0438f9b0e9207c4906922f1f090c3676880f51f26073c0728f8f05c20f2414d81f9067e4c3491041f99da23e4c1e482e101ea3eac7c4830d05720aec7c68237056d049e76880f51f26073c0728ce303f23e140f88f9b0e0a049c7c7829b0742225419f87bf1f561d346398f88824f3b4407a81f91f0a07c47cd84cb19c63e4c0e780e501be03640328dc7112e0a647c48f91045e3eac3f99481067e0d741a88f970c521af409389e11f2a4a14a428b850e91225e7cd84cb12020cfc8f38f89112e2e3e625809b1f1924067c98f9b0e0a132c33380f5039e48844188b310c1e4e5ca408901112e3e221d0c0f507920a6c96483a0958b039431794748fe703d40e78469098e1fcc17782e11f3e1d863448f8e83f3338c0e78ed1013207e47cb8611099211a439a8761053208bc7c441f983f605140cb81f91b8e12d408c8ce301ca3b443b084c51f32337c1ff81cf01ca037c0118ed11b8e3eac19f94851f2a01848b68b8f155618a45624761823202640e780e50ec1338e07380d301ca037c76880c305d20bbc1718f8d1f263e3c11b950103e607bc7c38f831f0a05ac5c58cdf9f1200fc14c929d067e09fa5c5c3b923cd099603282ed0c26099441e80051e892286039802301d650f417f82f51f1a3e2c7c7809b04562e2c07b88a12a79335616e8ca5821a3e3a497c02318fe3e4c652892f1f1931fe17082ef18fd329616e82e918ff3e3c7cf810d09a64a82633cc4b1f1930663fa9185029d303e08492be97b312347c84bcd88ee2f348b14ba788c611ac23083f71f292e2e01186150c263e5c97c8f9e84f3077c0338345171648ac908879d002209e25c5c00b001a48ea5a9ca3304112cd67c183671f252c6616e82bb061d2afe8fc927e946705940b581631f050aa616e82a88b6701b43cd879f245a46140a79237068a50dc7c980a1256a07bca1e8f8901d63e3417a85b31f1d1dde0098015246e1ddc13a47f78fea1fdc8c291f3246e285e0088274940b01b408280ea93f70754170883c93e7026c173922a82f705ec7c849e585be0b947c792a71f192786960942e93bb3e441ad8f8293a708647c849bf8c2a3e724decdc7047608e429e49bb83d223124dbc3dd1f21265e1ad8f90932b5a4c047497b810a0a4c14c8f8b12bf3eac7c4493983024582497cc4b125b0d547c8490f8136) (q (ReplayFast.packedGroup 6 0xf5c28884b594123e642608f970c5e12d41404511a86e12547c243d7800a4e821cac17f000a21cc8918f91067e3e4c83183d7072a50dc7c293a1092b032478e855d24f605321cac0051b8e4e8478e856d0dfd09a624a8a0882ff0c041818f8b22463e4a028c051034a3e12007c61b120e003a0a8c9bf001f4e54007845480a300ac0128051032e00cc00e97072a5101460a8810f006604847c2809900a21eb41348f9f05ee0c047c78f8b091a01a40bf8f970a8a3e6c8db8f9921da130c39c417f80a209a47cf83011f160e5417e8f8d0456054400e80d505ee3e3c0bf89bf04e905fe147817f1da10e5602882691f3e0c047c5806902423e1417b8f8f091a1eb4074809902a2043c019879b0f3a1e14437922a84d301441348f8f02420bd41788123072909a609281230062371c1348f8b0a223e5c31d815f050514461348f8b091a1444768870f1f2204847c28123024a0544018835b0b660a0a387c29b1f39144602880d5003a05fa134c907091a14d47cd84cb0f5a01a40908f85013205449159229248a47cc29c8f970c365524134405180560094002805101d6144433bc10b1f0d14463a18f9f0e1e04847c281d10fb63e640158025000a014407580ed0a223e2c034809902a2043c01980cd0f1219da3edc7431f3e13140158025000a014407580ed0a223e2c03481211f0a02640918151021e204c7cb919110123e6a3a1c74300560094002805101d61f6c7c98125024600cc6e38b670c563e5c4098f9909de126a409c02b004a001402880eb01da14447c581211f0a054408784c10f1601a404c880983ba03343c490ec8e8700ac012800500a203ac07687db1f2614447c5806902423e1404c812502a200cc38087131f3607744098f990986157c066882f0b4515ee4188f9c80a31d0c06b87db1f2614447c58121024a202426884cd0af601447c284cd1f3213447cd855f099e3e7c31b8f8b099e3e5c30d8b2480a3014476893431f211d0e3ed8f93112e3e441ab8742912f225c480c4d70e7d225e0908f850132054425f85111f1601a40668789021e3e64876878a90df0674260855d09423e62418c00505220a4c7c78a051da1204e250849b0b0215d2404c02500560014076923e8fb704841cb8123071d1c3e0918121099613247cd91911f2d14464cb85108c7718a431886bc8b67371c3128f9f0992183c04c8f9d08d221bc39a4511806209fa0a8c5b305b600c413f85b30a223e7c17781508c5b449c7c1451180560b6c01285b3006600740188dc72e0e144414086258c4e1c3a2d9cf8b004a0e861768f9f000a134c4f2435f83c61d0c1ab8f92861b1c047c381d3067e033c7c7800502d63e441aa8f9318fe0e847ce4277851e204a132c331024a0d7a11dc2f7247d08960be923083eb21a47c84127868a3bb4664407d8a623e5a028c2931f3900160288f8f000a3b4424089d280a33e740028ed1009a3e1c0288f8b039e0a4416f80f900fa118c23b847d1f2e3e5430a83f118164c5413b407d80a23e2c16f8f9d0522001476881cf01ce034c8b48093011e4ad47ca8c7502ca00847c482250c1a2bec2328f970302458c7c1860f0b6609d203dd185029900167ce80511f160a4c0fa80f51f0e079c0f281e91f063e147c9834500f601f48868779230a00148f9874f024e183c664407b83ea03dc7c7807b047507d631680511f160a4c0e781f51f2e18542348c0b05d63e4c312830d23f2021a0fac0511f160a4c0fa8f9b0c5a073c31d8f99013a09943128f9322521e743ed87f38a723e0a3edc2eb068a09cc00892108c4b07a40f98f8702d63e0a132c63b1f3202740288f8b052607d47cd862d039e037c06c8dc704ca3e7c3ed928500fe3e5401c83f722da1b8c29686252e0e1af23edc0511f1601a40e7874928d20b7c3b0463b87fe01447c5829303ea039c8c681ad28d518b60288f8b0526039c06281f51f36131c2618f971f320ffc316846308d63e542578ae716c518b606281f51f36131c7cb862d0e92130c7cc83ff010600e402084751f2a12bca0e8b6283eb01447c581cf03ea07dc0f58f830c763e4a13bc0cb00a23e2c30a84c704ee3e6c0fa81f71f060d147c9462da4061e0c90680cb00a23e2c316860f04ea09dc00887db1f060d147c981e9029a3e1a3edc1cf01ce07b40fa8f851f36130c7cc83ff0cef4cec250462da41a03140288f8b039e19dc7c9862d1f3607d40f58f830c7718ec7c3467783d207cc0f78f871f0650dc0a6462d89863e642b7c4752811123607c80f71f0e0134768430d839e07cc0f7856f1f0508e6171831082bb03dc6394127810a11ac2348f9522da3e5a03ec1e703ca3e0c9038f8480a3014403e8ed1132e049a03ec05101ca371c03e807b1f3e3e441ad82850c5a347203ec15d00a2079c7c380f500ca07d47cd81f31f2601f40e780e500fe1d443a687c1047209fc625822f1f1a3e2478f89f31f1e132c11dc6891f3d08e64cb805082bb014407280df01b2371c01f80411f123e54117828104fe1b941b2815d13c101465ec805082a324b47c9405180a23e7c7c18ed100f608ec18640519f0601f4072805104fe1fcc19f82391da205ac7c38f9103ca07ac0f494371f363e4c33b815084733e0c0268f87091a3162028c0d3003e0144481880480a308e47688f8302d6014233bc7730ef648b43fc86770446) (ReplayFast.packedGroup 6 0x3e0038f9700e6001446b8f9f001e3e6c2618f9908ea487433e9408801f01f4003c00f0192001a007cbd91da2049c24680871f160b7c14789bf0e5a3e72003c00f00de0be426084c71f32001c7cd42f9824e021c7c582df17b23b44147848d02a1001e2688bd91da2001490e800708c6119c2e588e709ed001e09380871f160b7c5ec8ed1051e12346628f9f1f3a0bf430a8f8d244a1e8c90187f90e9211440038276801f049c0438f8b05be2f64768828f091a3e0c7c882f90c1e003c7cf8f9d004611a439684c71f3605fc2e7830d1f2645dc1ea9588861b0a3c1a28cc90f3e480c8c287492a42000c13b400f824e021c7c582df091a003a17cc127010e3e2c16f848d05f23e7c007c4c9001d0be67c18127010e3e2c16f8bd91da20a3c0028f9d09a6185423489371402452444d8f991f3605fc2e782f91f1a4894901874926f63e5423d84af09ed0be66808029133213a4494429980ca4c5a043c299024e2f64768830d0e1e0b6c1808f9f05f23e3417f8f93069e118c074848d17b23b44002835d06be1d243dd8087112a0c440b28f87078e48c21afc09b091a2f647688065000a1ea43f487ff107a27ec33a81e303b63e1c3808f9b1f0a173c2dd82af1412157400a88931f310d7616d83011f3e0be47c682ff1f260d3c5ec8ed1099213142658f971f323e6c2388f9d1f2a4dec3a493371f0a13a4a92434f97b23b44246846301360194028865b1f3223cc7ca804101061d243a887c1112a3e447c388691f06077c41e84c91f2e13a4b0e430d85320be47c683011f3e049c2468bd91da23e7414d830d1f121ef458c865b0f7e3e643a688f326f63e52186c12705323e745ec8ed105360b6c038848d00a2371c117830d17463e549bd87510f820c3c15c8340861b08bc0938bd91da20a6c14c82f91f1a0c047cf82db01d2036c03880511f32196c186937b1f2a018401b83f71f2e11a457f429980e2001490e8f99069e0a647cb434f80e20014267834e853301c400282991f3613441a7c8e901d50a660388f9d024e2f647688005004603ac2698f9f0c220b8c8a482991f210bb615c8ed4824f3e3c0938f9c85330d7c0f08f828477312c8f382d683eb28cc7c3417b9eb2020a093cbd91da2008c093860f0e8605ec7c58511290207d47c4803f04763e5c30884691f3e020c26c8749073a3e6211dc2f30a8905ee0938023000a184c30a8f9f1f2e0bdc805412797b23b4409380711f160a4c47a812700e601c43448636824f008c5ec8ed100a200146e3812705260a647c58f891f224a848f3822f06ba0d6c25f835102f627847ca84cf1f2e4dd40b284951e523e1a093c7611f3e008c5ec800505da0d3c7c5863704764a8c0758f8d024e0bd404d92251f261e7429888d722523e6a1a7c2ed0ec23e7c0118bd91da2014400292a1097e117c7cb8469099a13444978f991f360fd41ca87f90ea60f5c8f38f89007e0d3c042817b02ca058a1ebcbd91da20fd41ca87f90ea61fd43ec809d08d2008c0028dc7067e1b942b6862d0e6a021407a817b02ca3e1c1b383d711890bb601182ed1f16144417994811f1207d41a785451f2d07d65ec8ed100a203d40bd81f51f0d1dde8ec8280869f2f647688469007e12fc1a742ed8ec23e7c0118bd91da20014176823b254603ac7c68127244a480c3a487771f2e1324396477797b23b445d38bd91da2020c020916b1f2908ee176802317b23b4400280e9097e08ec39688771f2d1cb6234872c84772f64768823b02f51d86011800503f11d0e5ec8ed105260a647c594811f1118b65ec8ed100a2371c0018041007e3e547c491e7045e278419f83650c591ce60838bcc8d4f0b8c91545b38df607322b6c1e103c62cd22a2cdc70a5a31f47c84511800a12d608692a0892b05ac4ee444f8306058c297853b15750f5e7c983c724f908ee07a8f87000a0f5c112417b82f63e0c011848d1f1e001403a812710ee3e5c23480c50182030c11d8f9b241e13440388f8b106218543bb87f7089d08ee0bd8f83004612347c7800500ea049c43b8f9708d2031406084950476114c03886151f15125623487f50ff246143a9814f1dde0cfc001897a87af12347c780f5136e3e1a0bdc0f51f0e12347c7800502ca26dc91841279da212347c782f705e60bc47cf8f8b1f1a184c14992250f461fe40938f9708d242da093ced1091a3e3c1798f8b05260bdc7cf861305e23e34912879f0fb20bd47c980f51f0e049c0bd8051000a058c2a2833f252a3e6a093c0f51f0e12347c780051f063e441ee812702ca48c2093c48d1f1e0bcc7c582f51f260a4c17b8f9f0c260304093423b800a03b4011848d1f1e08ec7cf887701d63e5c266839507ea3e621cec7ef13210e56234942a861b001403889ab1f1a1d443e087490ffe019401180eb25420c0417f8f8f1f3e3e4c246829b098a4e4c11c839d0d4d09a60eb946883f3043411d417f9f0e3b440bf81f90ec105fe474800502fe0bdc90741f982d603140648051000a01c40398f8b1f2e21cc891828f098206fc19f8f931f32021c83187130e9e0f1c1348795286e3e145a985bd092905fe7c38ed11f1e05fc25f800501d60e547c583d703f20c349d0833f1f0e3b440bf80c9097e00142dd84b50aba50dc7c2927b24fd07e6768817f02d607e225acdc709690f5e7c38ed1072a3e2c0bf8dc70e26)))) (q (q (ReplayFast.packedGroup 6 0x30f43dfc59527a2307a3dec82d0f4b068c3d280a88f5b19e47c047a5928224f43d28c3b187a068c61486cf0f351e9636f8e370f4a1eb41d58bc48f5b1b7c71b872707aa0834b088f668f4b0c6c39383e720d6086c1d945b58b6a4d5a3cfd4fd2b411e762c8878b834630a43c58c3c8f37281c333928c8f175c7c61d4789a90e0e322d6d51b17c91696269800c8347068c2a48c12834730ec2768c050a9e2fdc20885a50b5a410c61a893d12821b4436f91b910f620542d08c1f16b2068c0d845ad8e4a16b46be8c128b5b30f42768c050a9e2fdc2d68c3a8eef4f3461e47618d962e0a2d6cd45016e30ba2d2c4f117ee30ec2d285ad2e4e30f436780b7185e192c37541f58e4e07d2387c70f226e0e320b7c06102dd1d7604b806501de568a1b9c37302c51d0e0eb81d511311cee36186c519c91cd62eb92868213042411042ff86de0dc417f87768e5b419480d816b1e691c3e17f82868d4f0e9419693e48a231444a0a46758d8e51e21aec06b06b9170e8d485c28c5b11fc21d45fd8bfa07240d48f1d039a18b433a8ede8d3706fc4d0886d134d19de38984df16cd19d62a889c48cb7074c103462d860607dc2fe81c903523c7405093a08bfb160c2c48f1c8b5705b44e4432f8d720cc419789c08af71664af5456f876602bc33f45118e460fa41f38a5d0e2d136626c8511161115b602f95e90881151601880352e5e4f6c2204511a8fa13642088afa89b33bf4a3e449586ee4942246c46702f51216261944c884b017492e43d78e6e1a6c2fe43a1882e3c321ced2b716ce0e321cacb030c9a34221afc6df2c89054e2d5815286bb052c264873a869f062ca8443458d8e44e2186cd6f2bca35aa17cd643282e0e94090948706e9055e0ab832d2ad10b0e20b85fc85531e94a6242798be6117431942398a720dc210ac4cd09661272108c0a509ae51620fac31b07cd01f6038807c82ff515c05b415185864b4419b40c9872e296a043c4250ff501ee37a86c52e71003e35c86b106d90036181945c801703e4353400783de0852002c4b3280a0084b154003845e520412e8b8929f10006001833f001a3e2c000800719aa319a001c00f1f062f64768800b1f0e05ac000800701da00147c782dd05c2000c7c68f931f2e3e742348c9907121d249748f84801b001c00080d10741002e0858006800700041708f9305ba3e341718f9f05be3e2c496914a8003001c005810b00022f64003800d1f323e1c0a88f97001e3e0c768817f1f16000c3a4920d240613cca04860f142e0532006c00f1f062f6426284c3010d000e7c3817f1f16003c7c18bd91da205ac00280071f1e032400081511f2e03b403f800d00063e548b6860f00f62ba20bfc0c9000e03544af800f1f062f64768816b000a3e3c00380ed18e61d243d4817f03ea3e320bfc7510f8200147c7800701da0bb418740c980020cfc0648f8b001e3e0c0038bd91da2042c0868f8710e63e3a064c33f0192003c7c1800701da2f64768817f1f12042c0868f871f1e05acaa08c7282ff001c06a81511f2e08bc140862f11ae3e7a0a8c00f1f06001c5ec84c9098e042c043cf9f02fe3e6a005cbd91da200143878f8e800300040058f8b010e24b45ec8ed123d21d72043c00b1f1600040078f8317b23b44043816502d63e447c383552601021e0a8808683eb089c15440878002002c7c58891001e3e0c00380ed17b23b4403291eb000600fc5908f89067e021a093c1d30421002e0078f83000e2f64768800b02d619da005c001001e3e0c0038891024e002a0a8c007001e3e0c093c1d30ced002e0058f8f001e3e0c5ec8a591da1002e00580011122003c7c1800702123e1c0e980ed17b23b4403295a88017001c06b80d5019e15ea000c0011f1e001608680068003002c5ec8ed100020a5414781f51f1208bc7c54001800e03b45ec8ed100ca003c7c18f9303be0004915879d243200147c5834504720044a90400580162f647688005007e3e24043c22f000e014606a827e800b002c0078f831f26077c5ec8ed100ca001c076800100a2001409391ea801b2f64768804102a100060058f93001e3e0c00380d5013600040068f8d010e3e2411881f502a21d2490182391f563e2a11cc34504e507d600380d517b23b44147827f1f15054600380ed17b23b44028800500fe049e08581f4810f002c0078f831f262f647688295010e3e2c1a288de810f2e3c005cf93000e3294043800b067e003c7c1800717b23b440858f8707924992043c00f1f06077c00380ed17b23b44032883d0f1e003c7c181df000e2f64768810b021a3e1c7c783c9042101f611789e0801f001c08687dd1f1e003c7c5878b05be2f64768828f000e131c03e81d70ced01f600380ed02a1003e0288005100e265c0b14007801e001c7cb8073024e021c7c582df17b23b44147848d00ca0014267807d1f3a008c07582fd1f1a026c11c922b121e1d34307937b22da3e5211cc07d000e3e5c03984cf000a3e7401180eb060609e203ecf9d00fa3e6404e8f9f000e3e5c267800f024e021c7c582df17b23b44147848d00ca001430988a11f2609e42429393239a0e6c3dd823884f33e4c0ef81e3113d01f60038f970ade183c04380071f2e049c7cf807d1f26003c7c582df091a09e43f9407d800e3e5c267800f17b23b4409380871f160a3c00288a11f39) (q (ReplayFast.packedGroup 6 0x20840e38197292e559446140bf8aa6009400c814307a2073400c80d100e2009c39384e927661bfc05f8261008e096c34d484982d6059c6d34845a6fa1bfa34dc07100de1abc35483708c3f0ec41ba461d8cd23fda1e8c3d10706154c42481bf13422394492861d037e09344c98243108a01c4037806d10de182480286b90d6226641ba86470da23eca30ec849124a26840df88e512f2266432389290da221ec44087c5109a0cdc35183231de2269c4c0861d0d36187a4c0c66913351a6e0df8ef1133201c430d869b072e489a4bcc1bf0dca551c4c995f30c9a32224b5c6f50e6d2326060808090930dec1e8c97910920f444b588c087a3154c1e8484992f20f442a785530a660384039807100de233c4c085912d7a1b3c36986d111aa22dc464836b10921c4cae249818d8a01cc03788e10a8e22dc286913f118621ec37a885e92f305941e88025003225ac0a1854f2af925ae2a583d091c301cc038806f0e0a4fc21e8c8e1129604ac4d0892507a24bac99c43d1908a24944d081bf0a921534ab0896b07a2253a470c9a1108a07ec0df896b11c2253a4b5c07100de0dac4248397037e01cc03883cd0fc621f415591b90da22662470c92507a344fc44287e72ce60f44121830511c124ee294893a929701bc0368195178222ea470c07100da270a422c84512f2238400c80272b320982470c96b00e201b432e88e0908b183c422896b129601cc0388996929701bc4b58071130e0e5c1b5894b140226024c3c66712d601cc038806f142e252c1b587051466261c38993f0930f260443689869467183c4224a17930225ac0388a01a31623824b5c20312d51f0e10d87c293ff017c4ff49c587161af2324c9c50c9236343278d0a8c9319243218d06938b2c0459c8641167d270635c86b50d7618e45ee92429233521c7d346318d9232ecaac40d58d1a591c06a933c8adf17c4117860887870f0c057435f8dbe090438f835f0d1a1c541df920e82af15bc1d9835e80a3041c81c845f0c5e01442a8853109ee055c2e4868d0df61cfc25e415788be064c083808f003601b413e80eb0c62055a34ccab716a911ce0509442884f1be41f6419f952a3372048cd6d0b2a35fa028c47307ee4d6c048847300aa01441fb854d033d02462398090833f4014220405180da014c117819f0902023c02880cf01aa51d42138629138a0fdc48c442780da014c117819f0902014404780cf01aa51d44e0862704c2271434c86e5084e0cb49b0442780da014c117819f0902014404780cf01aa51d44e0862704c2271421389188d3310a434c49c180a6120404780d528ea08bc4e0805093cb1b0c3628d4e93bb2c1448c49d393a640fc261904093a7131c2609046939340bc1e490268a2b1af4289c5150a2600da4e2c05304c217b462648df8d6e237a4e0c22f1e2609824dfc05904c120764c6881d00fd26f607b829b2ae24dea4dbd13f228e5742028c051011d26aeaba8ad3049609345af4997a232287c8584995ae0e15a24bdcfaf21420af484e495f83e6079c9a78b8680ff00f407a816d00fd256e04d82dd2455250639195529207240c21b94f0927b1ad435c8634926702f4aff492f8c82177465548918d864e8a3ccc6df07ee22442304045808a487c3cc490992122fd43288acc925b176cad849298da2191c374490fa41a2dba484c64712b5240e4818606920f241c3268651193d241e5718aea92074efc12c860c91eb10dc4e0415581b62aac373920502a923a607794ae91cf131490848df8252276246bc39706dd22868a29460913f3f84477901285ff1ae417f489b8b22223244bc2eb05ce426a449c38305fd22462db93848b4b042c2d242f986620be22d5c1d10b5521ce20291b690df0a54697486983d64d2a0d3c031034d03f62fc80fc8f7b1ef43ea4831851e519a417c4c12b0d1e7623a879c84f31b8c13c4813859e473a2e4c105132912ee2e484ba844b079c112480981de31aa403c31b05a51ffe01d8cbe8fef1b8c5ea47f389020d3a3f4c6df1c6d1f96393961088331b1420c44338a1a10ca3eed1d312651f6605295b68edf1bd43b741a7803a069a3dfc13f1211103ea2b840e8f7b557cb2f47b981ee485a3d2c583273d1e7e325936888030fdc200852a8f3b133c39a478b80ba47423bbc2bd24291d9623a916f16b24c820a5c46502951c163598f368b7f078c38287648b5b105c6b941a38d824a3a0bfc1a302fe30ec49e89410f7233f20d1c1a3185230f43c58595183e160c0d18c290f3a30f43c585952772307a0bfcc3b0b7e0e5c0bf87a50b5916fe2df8c3d0dbe1c7c0bf8c3b034630a43ea8719186a164436895f88b7f068c61487010f3a1efc61d817f034630a4927924c82ff05fc6178c3b2c3e1ddc5fb85bf182605fc6178c3b0f7a105c2748c048eef16fc609817f185e30ec325879e8b7f1e945f281a31852080469b417f8eee20543d28be5034630a41008a6503f6153460987dd186a1f64441888510761f9c3f4871f0dbe1fcc5fb817f183e1684a5f841102563014a098b5b0b7e164438c83970fca2b3a3f9c1a318521e945f282010aa629923f4c1a318521e945f282010fb629923eec1a318521e945f2820114ca24f44a087b90fb7154c05b4777987624f44a0887b0fb230d43dc87768fb330ec36891b88f7b54b437747a58f4a16440d18c290f7a) (ReplayFast.packedGroup 6 0xec61d8851091cb1bc48ee48e18de21bcc6c9450f8a1e223a46fc53d0ee1236605c843e91ab02f42c781c8919f1ca410f83ea81c3163c07047c9865a07c41c7411f866e1f2442d811f140d037e38f8d7d01bd232e38f8d7c9187191c68145118dc20ddc28848c1908221544f145b78b6e03aa3dfd651298e090c09594132716202a0a4c14915e504fe0c8813f0b1a14aca0987bf00b610fa45fc1f30a8d14ce5ca8c4287cb0eacb898533041a2f141f2473b87565c4c239831f02ad11ce1d597130e465bc40abc7e902ad037e39d80df19ca33ac239887b0f6f01cc42f4473a27e52e462487b719cd006600c84728a2b006428a435f80320d7a45dc01911bd22e600c89dc8c630064318478b80321e2a45bc0191205055600c8154916700644ca48af803223d22d2c0190b49144600c8510865f00641974211803208422a2c0190a89226e00c89d8911f006452645c38032170a0abc01902ad21be00c921c909f00644f041f9803207e2006c0190019094e00c8252908b0064570483780322d3a419c019277d148600c8520905b0064aac47e580323aea3ecc0191a011dd600c9638876700641d9471d8032282a388c01913e919fe00c867e8e0b006452e470380321c72376c019158d112e00c844a841700641054433803210ca07fc01901fd19ae00c866a8673006419c469b80322aaa2d4c0190fb114ce00c87e48a3b0064b83451980325c52289c01929e112f600c95008807006495143fb803226ba1eac01924010f4600c8a1886ab00643ba425b803245da127c019265906fe00c920e836300648d440eb803203aa01bc019006d068e00c913c828f00648a140df81be054c03b8c3928ae33da06fc0df028e054e00c86df04821fa438f915b0d5e2ec419584ef01d5051e39d81b128ae01cc0a9873710fa44fca5c81470b22068c1dd96e30faa065c03d8cf28347068c5e1415399b6054a0d8ccfb17e6068e03996db2346068c2c881478e3e410cb138c5081bf154406f858929b213b40a385e303622a0453b962914fd06c606f81b117f233dc09784fb0e7601cc03b9584828f00640a341b1ad662fd431f86d10b5a13b45f540df9a0e037c0cdd6b317e5054e61c8cee82934aac57f41478b52143436f81530361047e33382c681c7522c34b968481c302f42ea81cb09065b9a06fc55114f90346326863f15f9031ea3995a080e71bcc37880731a2102fe38884fc80f31aec27e407799d6093c6834073a8ae1bd43798cf480e30acc2c780bd00e20fec20184bc80e3006456380370712047a037c0191ff2497c159851280db03bc9a8928b018e520a031c355189500a61ec89ba804f006405e880b062a0c742c794130396138c239402587e2107200cc019004a154c5364025804a006447d88d9115e152cb5988ea804b29b400cc027134201bc0708029004e01b4031816507a2009400c837f0286087c4a5406f8052009c03681650b7a156a036c53f07a1018e37380628053009c45d85510052009c1e8807300e201bc0df806d129e0ddc42788b90e0a4fcc1cb889b134d01b607081bf07a201cc037913f0a6601b405f854709f214344c785e90e06269a036c0e10da61644b5e40299176009e2a980770052153caf8802701c20dfc467854b00da2304461858f117e01e4b9088d480f313ec1e894ad0b22456446540778052153c299816500c60dfa036c583004d018e1e8807100de0cb41d283748053153c01380e101c601c4037806d00c600a4012801904b605942a581432ad606d42c785830932037c06889631286273c4da89eb025e3bac7f28fd31fea01e403b826d04d6051c0a4819a81a3059400c80250a96050cab581fb07aa034449043d582ca038c0148499003200942a581432ad607ec068956b03f6255c4ac812f278e3fd47ec855f0b81096e2a780270df60f442a5855311662304467858311861bd427d825b07d20e5c06f88b7227e2f7c43c85db0f9e231c890955a81bf0f4407180df2a8616ec470425b81c20f4407180df03f6034445b83d52a8616ea068c833227d009e2a58026817f01cc03795b4804f153c07083d1017e07ec01380d11de20eac2f489630b225a8436887d512b903461e881fb01c2038c06f80d10b2216ec0d4964312c646744b440d183f603849e883d512c625a44ac86cf0b2a5a82013c0d107a202fc10b81fb0a9e038401388cf11aa1b4c41696a0804f034405f81fb0a9e03841e880270da644fc441883b04b65a842c893d10bd227c4376894884b70f444eb83ab04b5009e1e8821703f6273c517872307561b7c48680270e3227ac5cb8591032e51b2068c3d1017e085c0fd854f01c220dc06889cf0a3a4f444f5851922e9147636b870107a2038407180df0b2216eca0781a9072e55741c740d18a9e02fc89f8883107614740fd80d101c114762a780e1017e07ec1e88217106e44fc441883b22ea21ec40a807300de4f444dc869b09f21474097892a906f1b5c46796a10b2216549e888c287ab0f44039807100de238437393f107aa223a34dc5330a8d009e1e88217119e1c8c0fd86df121a27ac01383d90d361c62013c07100da00640138845127d1a6e2c885c10a3320dc40a85191285096e1e887230dbe1c64068c5910b8102fe1e8854f01c2009400c80bf0aa6050c1bf956b119e230445b80d116d22352068d13f10f6))) (q (ReplayFast.packedGroup 6 0x1c03e802302e1035628994f8800f1c0c03e80070d92008c38f80d50a0a153443883c108721a6c87585f110661c240af83c28783001c38180d50a9a141403e871f0dc21b243068607046a1ae438483c302be0f021e1c6e10c3e224a1e0c07d000e1b2406a85050dc2183443880230f161fea06ac07d0786008c3b7870300fa1c7c2308799000e0f04b9793e72332254c3c086090d7203523c0c07d0dc2001c3648023065a213a1e0c07d00460f041e184f888c301f41e1802308c21dbe1e8929888c3001c381807d0fd20f0c1e086070bde1dbc23085f10d721adc4a980d58ab61c7c38487e90786008c5b9922706ee1c4c06a83d50d191dbe01184f887830f043408c108e07008c3de807c8c771b245d085f10e0518a62c4939a84f700d4019802104f50d0e14082f305a501f603e854f0685178e00e84390bc621c436480230c0e1adc358890c86df07dc2dd427b8046144c419860680fb001c1a1807d0c52008c19786e704f60e0c1b7815f116e02a213dc007068601f4011827b01521b9c011832f140e22dc21b8a6b0c751c261408a6b2d9d18ee0af83748c5711ec306407d8c52001c1a194f9200a008c197807d29f210c4272900509e60d941d7820d178a49cca0b46298aa60d0a13ec6e50cfa09f431a46278e4e0e5c1e987088bc7008c3068609087220ca1e7c727079d15f68358023096f281c2d281f486df0dc425b836e89f313bc27180ea896f15bc5b54343816e001a03ec5ed0dca1b2401194a5134601f44908342879f12dc9d9413189165932003c00701a213c409843b7865a189a1b5c57d0dfd04c600380d1004604c40b8c3bb0e3e1b84b1382410f920522098c0070bc60dac19682ab0c520edc12284f9279a080444188850f0220ec3f391750262191c6b489a912e60e5c09583cf053605c2098c0070c5209142f183b706d613e410082ab279a220c41d917502622c8a314c0070556178c1b5863f0c9a572c5218aed04024f34441883b22ea2c94098c9a9072e04c444646278f12489a2f1c0070aa603422d9c6471ad114ae29596bd2b9514aeb5e824489f3332c3238aea84bf00d4010825e86d7001c06884f1000e03441d29643282e008c27284f313f2068400c85c285570aac1b54245848a2cb21dbca410c8e2a6a1d6c63f0c9a572c155972116490e56282854686d72cec3238d8e855718fc3268b40848b191c6bd42138a1a0912068c79f01a21e7c4618afa800f001c37282ab065a0e9410994168557001c1d280a90046281c5e287e5075e0aaa1b2c727004606c473580ea855708345e2421389ea139c1098ed506ea058420188ce8427008c503867d01d60ebc1098bc484f70ebc1d68148833f1b2c28386bc829313940cf4007800e154c0a44279876e0ee40754149800e1394196845b00460e0c0a4827d04f20ee40cf427984fa0cb401193ef02c2067e27980ea82930e0c37280230c6e0db41b8867d09e64d32064c2d3137e0b52028c4e701d5001e00385050d961b9402886670cf208e44438591019218bc2a383650c49032600380510cce19e411c854d0706296c1cb86e506d5014600380230a9a0aac003827900460144921869b0a0a163421a81410a56016c3ce81cc80a30e0c37280510b22223429a88d680a3001c13c8549033e09ec13e85050dca008c02895370a8e00dc011858d028214ac02d80611afa02a42d982d91216303a028c6cb0c5214f2003c1490b22001c3338679110e08e2003c02305560e540ad800704fa09e401180c924861a6c1a8845f00a222ea064c1490b2222341cb86e5072a056c064836f032206342c8888d072e1c0426887c92aca16ea1cac0c90ab50aae3de823882930cb40a4423984720e520a4c5e30cfa19ec33390430192008c155827b0c5e189c4a984f90d5a143445c855b0c56296c1cb820b027a0522315c90311f608e467c876f1a1108e6328823882934f3443d8815071e0e3405481970546504c0a486510c96136428d8b168557178c33e867b0cce410c06486e5004618ec1b8837507060e5c52d890311f64bac105812b0c56254c35b82aa8c57008c29683b9015218ac07580b31ff918ee0ad855a8bc70324372802304f2156c0ad800704fa250c319852d08be01442f188370c760d4445dc20b027a06522f1c0230df21a3425a8543808e2e1a003c0c90bc6156c0cf818d032218dc22f815b0dca24f41ba85e70046150c075800703de22ea2a1c10d1256150a003c0eb264202ec00345438a8602a22f1c55b02b61b9449e83b706e908e63258b3a8193154411c86670bc603242c8888706c3249448140c98aa20e0c11c86670dca237c31788dd0a8e22b4064836091bb08e42a8838311be14bc1b284ed0876066c26c88dd0c49237e2a886670dca0d8452d839706d70dac1b685391ac50d862f18903125223d211cc4ed087615442f183830336136446e85cb033e1b9411c836706c2237c4a1c6b70c52151a11cc43b033613645d7892515a5067e3728637127a08e20cdc64d0ca229f40cd8ce482930524682864d15fd0526360819f0c9a0524988419f833e33c2492c92511e924ae37d868c92531524492d6b311f5248635b8541055518ae3158952921b1e2c29544598cf6116431b490397f6192c61948fb99da192c6a848f59542192c54148eb83ee03aa26fd4ad09be3e02288c13b006d) (q (ReplayFast.packedGroup 6 0x1b4c374887b0f8a12a452281ff0e8229520ffc69d095229d4522801d0da61ba443c87cf10f61f140ff817f1516233400e86d30dd2220c41d88790f9e21ec3e29651298e1984381863f048604ac1cd86c9154e158c54b806f15221bd427d8caf125a2f7a0ffc8cd003a16340bf9651298e1984381824302560e5c54e81ff177a10e437682b307f512a6384801d0da61ba443d87c50d3a05fcabf84a90b725b7458d44a98e1212a23b7cb372dba2eca384c69d02fe1c2400e86d30dd2220c41d887b0f8a1a74b28957f04861dbca5888a701924f0c6a3476f803a1b4c374887b0f8a1c24abf869d0ede35343818b1a8edf007436986e910f61f1443c87cf11961dbc33087030736364a3b7cb1316891c2600e86d30dd221ec3e2869d15de1c245bd8741adba05fa384c69d12fe007436986e910f61f143848ccd019205fcabf8cb48e131a74577801d0da61ba443d87c502fe1c0e12696508613163c38142a18dde22143f388810f4e0c249338249054205b47f3470389d208e234ec01d0c9119b6360885e8cc31b4cb2887410512231a081c09301f65424081450b828204ec41940c98b1a35f411c80c9116e10dc43882590a1604ec19a81288c931bccb8c424b955e098c1258b4a8b732954abf8b9a8b6f16e42db4645aa12119c7b1463f9a9a55fc54e45f5848610241d645e38bca14aa0d5c02b0355034606886488a8b03bc3bb402d805a1512156c2ad0f7917660858868834f00cc0d345c781be3422284c6c113c9021e284808687af1b0c1eb45c180ca47aa2d9c6f1179115f603286608833104420c448d808212322b3c6f31739151600f85448a9f03e44fd452b8d8e5a1a20dd71317310feeb898774878700746458a8916e10eb68fd841b0ba90c3668a8697296d0b46960805f08850aaea4a83c2848b0efc1de83fa81c31024070406f8b0655949fb81fb017217042c8806e845b146c3368566828f0b44a0d413f8cd606aa064c42f0c19007609f854b003a13a409f407d80ba071200ec54f027e001c01184f309ca032409f854f00fa051c00e813f0a9e008c45b84e509e608b4381869c845b04fc27284f30a9e008c5b381aa803b008c2a7813f09ca01f445b801d0c560cd428c401d8a9e01f4003813f004622dc27284f30d1a24ac38f822d006600740d581a5066a22cc1c981e9059e0722116c62b027d051e21b86c9000e17b411689c1028e581a03ec13f09ca13cc2a78007004601f4064c57d06fe085c3358bc480fb04fc27284f10a9e008c2ec807d07aa02bc122800713160aac295859504260eb42d985f480fb04fc2ec84e509e6153c03e80c9015e1a72064c13f09ca153c95b8b671b32032203ec13f09e21764122800709ca153c346892b0e3e262c15591b90a56165444185911076171c0fd863f048601f41308035093641dc1d6830d0bc518fe003837b00460b6416980b9189632b403785f5875a2c8a2ecc007027e17d4371845b0bb117d62a7813f0bea04fc27984e5004619f4075854f000e18ce22d85530c8917d6003845b0be9178e003898b237221e48a285e30c6605fc38489b717c218fc5f1463390f24514b0485e3800e18cc2f18d1918f218fc63b47099846305c6048f15186506b60d687090aee1aec5d64709835a15e2381c3bf035514661ea82cb0b3506ae019801d0eea146415881ab01d51a7638f802307aa19fc34646458c8a194635789c08c8b1b8c5d6859b0566051c2a381f3172a0e3a2fac7710c6e17d462580c8815f0efc05745e3800e178a319c007191e18fc64a45e3990618fc6404245ab9609122a7c0a90a9e04fa2ecc6892d1e18ca2dfc4cb0b7d146e37194e883372d8c38e4129834a1bb40e58393038e04a405985d907b654cc25e413f833604fc2c6851a8337178c09f890903364db228dc23901a1066e09f80070a3608e42c186450c8e01cc09f819b15fe2bdc2f284fb17bd191603996db18a1189e18d84728be30ecc5b345e3827e4db409f851b0d9202dc38f93bd22b6160c3228651167a2c2c2438b248a3704fc0684239a77a02da0cdc00715aa191c628413f83361b2c76f819b0a3617c409f858d004610dc2f1887101fd04fe09f80df0472187e36780732d0917c629f819a8b0b1c34559413f83361d8409f43618b0a1b2c9cd413f86c204fc107860f0c9619442f889070c3e08e209fc0070a3615f4503867d0336189c7d585050fee04fc1bf4627940e19ec3938b7f02025b4427b451b81521d840cd40e381c6118634e851a87871434447419b83360d8601187bd016d066e0cd820f80461ef20cdc20f03360d821e0c6d30785066e10783c1279a21ec3e2819a878311841e0420f84720f043078461041e241c9e6887b110a1f143f385f10736187c3288bf32ca20a5c1e5461fa79a21e48a29067136e132c1cd88850fce1f3c43d87c5159623c4b288951118e272c1e581d31aa517c60038adb0ca2313a107c023140e15f418d87270cfa189c1f5820f0e39118636786f1000e192c3268ac115aa2bd457f93cd0bbe21e45ef914509f62bdc27593d115f216443cd9067120d0fa610f80a887870c94a6b43c184720f049e6887b0f8a03f40cdc19b07862b2c58b957f148106c639381b107cd0f0e0038ad50c962b6a1e0c551015106c61f4820f03610d0e0c3818d07d105c6a43834280fb016402e81cc800f) (ReplayFast.packedGroup 6 0x10c678b8a2a82ab10c421181550a2510be217850b0c0d2466a438b6b071905560af889902aa0a02484c90922e924360f281089213471ca5f48998dce2262483cd231ae1240e030803691f7181c3048061117123d6047865c874313ec1d048f1849a2cfa477cb470c86366a46fc6c310bd16de2c181a9072616dc96548c7849a3222456ca3b082e28f2427c84f11590d8e2978362915b28d41268a4a91435cf45fc48998662255243cc16103d622b49f8449faa4e127a21ac58d028227fc3fd40ff886a03fa431cd35082e3572427c251146d0146086805090830cb41e1424b8bf2092a403c2b31b311f163578ede8e47006c017844113a919ce07280e70d0519361d28fa68bc309ac03745ad834a0e4a1edc235006d09ae00e826b0b1e16b42f0864d07b60f64a79880b22b60e24118842526f919362f082170b5a0dfc0fa460384da1e2a2f0c26b0b5a02f42c781c906362f141c494f28b5b02a4276826a84db00d4a6a426b8bf209ac31385e884d714fc393864d06360ed41f38243072e09ac37484de84d717e4367924d10da226443d88790996210c3e287cf298a201c0bf884f064a231cae6968922a6180c5ff834b04da09ac02581110bc219cc4318733139a16b44d8464d8bf217a612e83b48b7f1b0c128914e8b6f120cb4b45a7a8222284420451f882e147a0ffc6c103fe1a5434994a88aff16dc2f444df982e031c6044433805e10ca150c57f054104c6379813087cb0bbc2df435d88ca0d72038c0a300e10ed632683b509be3e041f294ac876b193439185a7063649bc50783e7076a19fc50345a78152169c326c01d0a7e237c32688ef0dd31ba412688f122a234ca478c24d22a2031c6ad48ef83462384b8c48dfab06193246ec377074a07d2326cb13034630cc5698c090c9a031c29f8c16900f2c340638b1a8dd32c7c0638b1087cf0faca5983e6876f394c736828b1b850bfe2088460834740141db8b77100e068c30486b90d6e52c445b86c9034a2f3c35882fe876f068c05b8807076e0e0c37442ff82be0e0c17f46e98dc20eec48c96e088c31b04230887b0dd21a4cb954461902a11821dbc3bb076d0fb61bb821707d9142e35b850b0ff5201e4038b7685ff1adc17f46a786ee1a9a46bc50f006e1aec22e854683472ddc403806e825314742c681a3006e14a409448078c4e40144038a07119b134c95b48c3981a30045f884111795230639f94e08b6316c42f448bf820a0b6245dcfbb11d1227e0f880ea91271b8c416446188c2217a447c2c11f8118ee3648ba10bde18ea1b5c72506d52236b7c83d30719221e0598a24910b20cc28a4883803a1bba43fc1830a8d21c66948d6d09163642434c8c12989051e02c8146909f00746458c6f018e31822b7c56f050520ee08684f6906f163c4994645a21e19148834077882a01da414c6c325dd10b620b842c8fcb4d143f247f79aca4b042fb47e5a47a1c623e4c6c31e5d1efe6878ce1091633da2b4cb950ad21e7e0f9838e8f372eb40dc85688e13199ca7f459b871a166c1e246a18e121a8477a46b381d257f2203c6b30d62101a20ac79b1a9e104420a8d288f37104c20a8d1a8e831d0420342c7858e5b2c32f44978d6a1aec0fb88be8867084c24b84328f331bec1f181c88f131ad435d92528a8315041b8478188ba194231ec6e3113618f23bbc64f148d1dbe53c8a830b2a29ea3a0c8290066127a283c50716851c2644f816d02d63f5a381c53d0c71143e5dd850f006d1b4e1f685a507cd1a864778f06896f12dc8354497892e03aa309c6a10c26185488846a1a1561844859469d80be110225bd26f096d12c6258962a8a070b2c2814655807a00ec000420981ea0822283cb0f09162ca2270d1112166185488c44a996d60dc2207c58327650f5e1e4887f20310a8628382a107f215e21e1d42d113620da156c6e11839032614a85c080df1c24037869d190a0ab4630830900de1a74064854d18de258400e817f07864bac3a084a902565a0c35291c5004d0ab6037869d01921534637801d018e322c3818c53016e10441568c9123aa21ec40a85a128ae31ea037c3d7114e01bc270817f003a1b4c374887b0f8a03f43b743d780de02a20ffc6e910f621f442183d681c71a8428f406f89c21b4c00e840f0dd221ec44287c50fce01bc3df817e80df1c2427086d3003a1ba443d87c503fe038c0bf89b30da65b6c03786f51a3d038e064854d0da61954369801d0dd221ec40a84e1019205fcb6d80e30822154c0394655803a1bac69e94570ca91dd62c181a917a101be00e86e9110620ecb128b8d091201bc6c4440f8192154427080c90a9a32d4369801d198e1ba43ba8ca7017a4c7c27d840f19811dd636984e1003a03242a68cb50dd221ec40a85ad199a154c65082390822160c2d08cc081c352fc2d0812b01c11dc639f850d1a8117d681c8f348b53177cae485f52989103e28684fd0b52103a3a0c6df048202bc27c47098aa20322381c5530191198637986ea88971fa405786df048218fc12c82570d920f5410580eb089602cc2f78b27038a0e2c16a463fa9620f5494d80ea8b7322dc11c44a9817a579a150c50716ca21920ffd65d02fd032600e869d03fe2b746228a6f01922dc4150817e81931a740ff8a6f02fe0324b598c6e81931a740ff896101921a740ff8add1aae322a0ffc69d003a))))) (q (q (q (ReplayFast.packedGroup 6 0x4491487af20f2113415c8ac329dd15160b2832d090d0d3e23f834e8a6f24ec8544453859e4eb2069c8310ffd033e0868101020e427c7d68f35019e034c41888e886c742a411fc46b216103b679a90ab01af11a485840d38e961d5c06b90b3020e3cd40808fad0076043484f80ed01564b1c2a2907d05724ebc84d40cf820e3cd403281011f5a00ec04b810b20ca043484f80d3019e39840b2872d02da121c7f2811b0a7214d4855850b215e075c29b84530e921d343f7854f12524cac22690a7213642a41f78363047e017c01b4537820e3cd408590650e5a05940b68fe50a72046c49d94ee88a703b4418808281af041c79a81011f5a00ec08580ed01ae114c857853729de159c04085a18a6a1cb22b3c5372156132422990af021a427c17181071e6a01940808fad012e042c83280ed0e92168441e81d1209d14de229852d8a6242ba229c0d7021a427c1718667020e3cd403281011f5a00ec04b810b20ca03b426581d723421d7c41e92290e9a1d5c3c7845329de19342e0852d1fca4c645b0452d821641940eb81011f5a025c0838f35099603b4086909f05c6035c854806523421d34333922908a653bc3268567019e398402e8539203614b429b8df5046a043c01b83ff215a4de415c91e08c9b041c08585390e59114e79a88090e5a14e422990aa8c7f0ae49d645a18e961d5c3a4810d213e041c79a806502023eb404b810b20ca16842a790a70a8a182e1c4909a8b43132426290ab11b642b22b3c0971e6a01943af8757213e4b1c83e40d78216419406b847183ae074c85785352035035e06b90ab0992043484f82e3020e3cd403281011f5a00ec04b810b20ca03b406991a10e9a11c42e0807f02ca1cb42438fe502be24ea238c1071e6a0434418909e81af043484f82e3020e3cd40808fad0076025c085906501da035c0678e6108e20fdc8c485310a7214b4857901b0e5a132c0eb85c11bea24fc08782351205121e8328f350e5a05b497e8fe4889737dc37f43d1857202a219ed5b9016d0cae12b8259110907d60b488ba833302f45bf413983321bec19e80a91b2e04e46cd86f11b06288c1958d2d03ea3554362888b103e0f446c68239116e069cba38d7087a3365c1958d2d03ea355463288f1186d07d66cb832b1a5a04e46cd86f114460cec6c686c311be222c44e881f08964c441518d971a5a112c09c8d9b07a235c40d481f520ea0e4c1cb8591065a1f721e8c33d1b060f44af093d88897120c2458d271ae10cae19e80a91b2e04e46cd86f10612363427485df061203444484199867a02a46cb81391b3635f46aa81990d92011c6c6832b1a5a53cc15192470acd0cae054804718ca090c169868d13f2476a0ccc33d1b061b148ad8fed1a5a52746b84139867a288c38f8c371afa35540cc8d8d0d9253d47f68d2d1ae21bd46cb80a9090e19d46858aa3116e04e422541998c160cac19e871f1afa355461b86c71446365c05486f3107e211c2d086a90332094c06b81490c7e342c12193728b43365c38f8d7d1aaa30dc36386f30e6e205c8ad8fed1df216846b8460b8e3e35f46aa86af22b63be47f68c391ae1121636392c5068a1bdc0fd83050f9a504c6b0880a882322dc05b43d19a5a165461b86c71b2e456434b886083eb160c0fa8d9b19a602fc49a89a90352120c35d86b919260e4461b857507361b5c15185911b2e470ca0c889d0486215c304939d1b190cf6208876114461f141e88d9b09e213b419e43d186560f42208c76109e213b419e92991b350cf63788d551a1634b420886c510ea204425384831b2e4d9c48342f987560be20fac1f507560cf417cca0709a62d9a0fac33d05f207d41bf833d042e2f121f4c2b105a90cee2c6842f0471038e19d884b0f96180440d80e2867b30dc5dc82f919260cf46c68fc901521b1c275896b1ae10cf605485890e524eca17cc6e705f10c860548bc5036b06d49e442f9a82e0a8c1969643074a1c9c59f94870c9a0ddc61b848505f22f141f58bb9060a2234162823f0f6a5a448d58d551db20cf217cc3e9065a0e944a69417290e5ad41ee96430dce0be459f87271afa355476c860b28964c0c190460b83660b62242c727049209345dc8d8d178a06d49d9430b8de2518a152c5710c1508163ad84c3013a03c45b080cd040a091c152830b229d0fce1f984a5090a593c05648eb81ce3ea230dc4d111d517f60d0953a8b87096c04f85fc88a74cac22991090c3642a210dc5c3043603aa4b1c25d1ca6258655c896116da5b045ae45018a022aa24b0cb3916da2ed23c0c02f0f02143a4aec6f725061baa489c66b03521f0a435c6d70692244c4354959864a0e6c8b245a78cd2169a4abc2430769255600e9382929f096412b8036929704447ef49498caa02024a1c94312923ddc1488f3a92930a6c14790ba928743c47aa829321411946ae0962a8c4b181c2f7962a86a30c0463e862506a21942131c06b013a1304915411d839a072408e8c1a8497092c1318be104922de2291c01d03ff07fc7ea86cb0bc2050409d85231083124442041ff881207fa49ec23101521c949d696f9260922463618891191220fc204824310b60eb2499c1a91fda24b635783928c631b1441f44398a0a10a421c8630925303cc4ad492592164a1a486c1cd121a072a490c06500d63d72289cf1b14ad142e85584c7215d) (ReplayFast.packedGroup 6 0x13da102cf59010107e63ac9219031700347f280090a72062a0e9c47b03a61334257808b0e6a41920e9c4af2c39074604b800d1fca0024067811103c247f47d082db0ee600643ab8ec520c9015680d801783a600347f2811100ce03c4021809d0012033c72f8e6316de3ee43b99219230a16f43ab876b0f263b1409a81330946129428b90a900aa11f421e8a7307de42bc1028016833b00347f284b305ee3eb43ac8757012e03c490c81d1209e067429c81b883a3002497d901b0387060462b419d801a3f940ce853503732dbc80d419da15601ac0068fe50012033c857850b03ae1d7c7d082db203607b4437408b899a033c730808b1e6a12047d4408b833a42ac07a81b90e921d3c3f787950012033c0e890a92162052c859868908e2070c84f886f2562022a0e8c4cd0012033c1fc847b054a13dc85785bd1e4106e607a800d1fca00f4855800901ae02020cec1fb001a3f94004904f022607441a78f35007a03d40fc87930f221d343c28081033a06e4a7741f983f60d3c79a80f5001a3f9401e904f03a2133400480cf040e16f427b846301021d340fc434f899a0034067848109ee17440e342f7801a3f9425184b31d8a3eb20fcc00d1fca1e1c96e41c380120bdc181909f2562429a0dcc55d22b9062e4d6901a829b157ca98409388f2063c049408b83de429a006ce611dbe0032012c80901de4d1a006d0b1004a3eb40c590a9001a118c004847521560fc43f98f35101222243a482b90fde50ac859868903f2427a012c025031642a40068e61038634340de81b70572419437f932f209e07448588685213e026485980f905c626f41ae814c804b062c85480cf004a022c79a8041215a0034231800903723eb440480ef094a4d1a0dcc02502ee14d485790ad001a11d485584c12162033c0458f35031642a400481c3037a06dc832904f0aee03d42af9375147e184c3448560804b406c856800d08c600243f984751e6a42ac01489911f5a1fd48c281b70049062e23d800c81a74a14858400d81a642a400680091cc2156c8b9818b02ee419479a901b01ea01041a780810e92483497d904f037206dc9978fad213e0f64444434f801a156c0c58f3506c6034e00680cf069e034c21d84f70fd202da069c0d321563cd400484b91f5a12bc85681dd81ae00a2069c00d00be4b8c1fb83090879003600480cf001a14a4069854b264213dc53990af15ae1fcca77854d0fd21dba0c3c9912155053685584771e69034e00680cf099a152c27b40bb803a04e202bc2c11175009697d904e801b128c0068187004900a61fa84c12af22022012d0650a2e1fcc2948f35215208fc07a8041001202043a4874b241a1fb4012841d2156004c29c814d203500362a5858b0a52542479a80091cc242a499790b10ac211ac51c4009801a015c83285d701763cd40b290b1001211ac23490a9215614e480d81692b163f92004c00d00ae41942eb80091f5a02ec79a803b01de39840ee80290f3a128c2c780ad0eb21d34069932f213d00a685990b1004600247d680bb1e6a03bc032809700ae41940b28e610c6e184c57e85610052429c1f290af0bb20c5c1aa41dd80123eb405d8f35007603bc02b90650d12134c84f928701a6128c9a3400d80123eb405d8f350076015c83280cf08c611d423d90b1004613940ee8689001a427c2b090a705c22fa41ecc2b903f30af4160909b127a41f20eec4e9215242ac858846300123eb405d8f35007603bc859814b0fe21fe43ab8753015a02ac3ff84a505721814856862504be58aa05dc16518ad002602b906503f202ec00491791e6900260fc84b3215a128c02b90650366413c0de8fe5022607047308169203608940ee8535124e4d7c85790a7213e130c2af82e101ee00220fcc48700ae41940de8fe50382033c73085371e6a00f43ce90ab03f213dc26684d3265e42b485990b1213e18443dc41f980ae41940de8fe50a6e3cd40b4901b044a14d4857879d03ce027c858854503f20f641f1814721661c6c30992f1214e1974957454580ae41940de8fe50a6e3cd43ce90ab08f642a41f890b108c605a480d85350a1606cc82781dd03ce00f404c8113013e427c2b080f70afa276c9c382db0e3a184a29bc16525b5121e02b85d720c907760ee8535215d0fce08d893a847b0bf415b40838a7242aa02bc16500ae315c79a405783f601d43968539047a01d40fd872d0ace1e7c2b3807503f6168428590ab047a05b47f2872d023603d40b280cf1cc2121c373852f156a0fcc7d6809f00ae20cc5fe893b0a9642a4a77804126561fe43a980830c0623d21f9d04f0a1642ac85781d701ea00ec08d809900ca033c49d853721524cac1f992290a8a42b22b3c07503f6168428590af03ae05b47f2872d01ea05940db8fad2156046c01d8567215a24ec29b90a913221294abb4567812e07b408d8065019e24ec29b90a9265648a42a2d22b05b621ba11ec32d047914de08d893b00ea14e4a77423d847a3eb403a81fb0b4205b47f2872d023603d40b28b950a6e413c01d90af07e61cfc856423d80ea07ec2d090af03ae05b47f2872d023603d4032854503e607b482785390a1642ac04c90a700ae027c73081c30ace08f401b83ef0c9a1134914922b05c20bbc84f8687216519360678e6108c653bc25c88ea8acf42ac04c909b112e1cc44f992450026)) (q (ReplayFast.packedGroup 6 0x124004804b0a720092025c0dd01b600a428d856b0d0501260528023014623dc50d8b2f0ac100a6315800d08c608bc014860f08b608b419f892100920284051809f014a008c7e28f63219e4454887905d01de31b426087f524524614905903706ce43f40ed89f280931b2401485ed0c5608bc11689a301a900a63158f5328ea036c11781550c0e18ac11786b912310036006847f0c19009650f84e0802f334487e400d8aa6014c08388048013002423a80288013012479a8025215208fc02690af001a3f940248f350052005c83280091cc2062c8c2874f160e202407b804b1f5901362988028804b012479a8029002e419401290ad001a3f940678e61099e013480d804f1f5a03bc298879d215e128c26181e1031607443b9904f0f0a0532027c4b90225013629c8028809300a400b9065019e024a014c01720ca0124014817918ad00a68558f3501ae00347f28025215a42ac00b90650012398401489911f5a1fe43a98b0701ee012e9ae909e8093012c0068fe52036044401290ad21560fd4260806b002e419404e804f0ee620043ab882f091e0124857855f209e06cc7d68043015a03cc058872f213e0ae411182a72df2426a024d01b0096013c3b9875700920154026904e80ab005c832800d1fca02840d987051f5a427c02180f3015901360049086809342ac01290ad07ea130480d804b00aa115402787731002123c2f2882f1322118c026800d1fca0444035809d019e397c73190b30c324ad483e80490e5e08a40338763209d019e0358025215a02740068fe502220fd4024872f001a3f94024876b0eae005c8328009036604cc7d682470161013e01290ad2156406c02580551322118c1fa84c1009a00347f2811100d6027400480cf1dde4bec7a090af209e429c95a907d0092013c24788030e66089c305404f819e028412d8025009d01560068fe50222009485683f50982002406787f10fea20048c2848f1dde4bec7a090af209e429c050825b009f0e24a76404da03642ac01290ad001a3f940048f35007a03b402a8990809700347f2901b004a42b485584c10012013485484a51f5a013c79a94ef00964cac02ac7f50ff246143a988c91f41013e00b9065009e45e2026d0ab002e419402a8fad00ce0132040c5cf14e5019e01290ad0012077202ac4a3002e41940e0847b0e6a134c31b90b104720342026d15f1e69005e02681d7004a42b40068fe500120154854804b002e019c231848108ea3cd485580f501021d34131406780aa42a40268025215a00347f280671f5a129476287590eae4864069818b2155019e00b8055009a075c01290ad001a3f9403390ab0182098c0a59219018653ba033c017004a42b402684c303ae027429c818b2036461403380830199052e00b804d03ae009485680c1123a098a089cedf2641034e00b8025215a013426181d7013a01ac060875e81873b940dc408381ea17d200bc0c3001a3f9402a90a9009600948568009002e406c0418f350a7242aca7782048107005c80d8083213e034c84d82e90d1242ca069c0172036020c84f82db00aa42a401290ad001a3f94051868921660bbc85381f310ee42ac7728fad094a42c4762938d0295020e06782e105ba0b8c853909b2166028c96b4017804a42b402a90a9001a3f940268b6f01063cd400b8fad207200347f28111004a42b4261800908c611dc1a790aa810746143a780c300aa42a400480d280ab07ec0068fe5001201542318083203604445b7877324321dac3c981130186196c2de91691e6a065401e81350a2e156a089c04d0106406c0068fe5022201542318025215a130c0eb809d001247f46fa80f5213e05d479a408380aa45a479a90b108d2020a02ac113209e028402a81ed030e24e479a4187804a42b4026800d1fca00240678065007a03d404087490fde09a416d80eb099e061a02ac00d1fca002480d80551e6a00f407a8081028f243c3a440558226413c23d8025215a458402a8fad097206ec2a682390c59044e0268025215a00347f2855f0b56263479a878722c248640c081b8811722542a787ba809b013485785312156022c85484652161022e85784d10116172c06784f7009a00948568531215612e47d6811322c2060402a411381ae3cd2026c04d215d030607880f50bea3eb2026c53121560094856800d009a3f92045c53121560094856800d1fca118c026c5351322044c80d4025804a051c296402581823eb40269065001a3f940e990a90096002404584a3033a3cd4a778024828f013483281d701823eb40068fe5099a03c400480cf08ea14e40c5901b0ee63ee43ab85bd05ee13da060c4b30181044e8c38b6e8183013483280cf1cc2022c23a82a4809b00347f281d32152012c0048e61009a3eb426684b30f3a1cd48558463090201ac79a90b102260b6c0fc90b325e2184c0a584c9126e4dd4060814683f31a1498741479e6a002491487f924561d4c07b8085213e051c3024113899a01347d684b30e6a118c3ce90ab03a642a4052800d1fca002406782110e224afc857850b209e406c089834e809b013479a80ef014e00347f281d32152012c0048e61099a07e485594ef07e200944a484a30e921fbc85884510c261a147f6849c83f300347f281d32152012c3ce8531094642bc0fc80ac869f3bbc3bd87f926550a9626a916f06d6) (q (ReplayFast.packedGroup 6 0xaac2b988652c6606dca3d82d683b705c498e837482e7152c2c6823882130b340e4879903b60422046c0fb117e02320a5c15f066200c4373814b02e509be2f7886684c715acb7087bd0e3e521c370832d0776589c29a837484af001c37742518df6109211fc807015108b610683ea845337c437f4227845e26fa0d6c583035a4f442d7891280d301a463840e3849a105c071421d9d0e44e2109c3150d021a32108c32528320e6c452828910d501e60d4807882632d446948d6d1b2204c46ca420f83ae132c00542058d921c7c7f64203943a27a20fcc0fd020507ae2de80a8809f229c027419d9502067403980df2c322a0a0ceca81003a22f403980b70f7a29fc36886ea8317291c0ce818b14822c4c524871f1afa28f4456846107c2083c521419d8316290407e818b148229142ef86f311220074523418b914e06740c597171491062e380819d1162062a0ceca4703ba28ec36488b103d6292438f87bd14861b448dc887b10ae3fb451f835f0cce067452241eb9626291a0eec4e90ab503ce079962a83b707a443c41d986622f3a040c10b0101074e37188d683a321fc2ad41bb88c61912064c03f019106e62f686c9086e034c449850f065a1e020d6c21327a216bc0d48053108906665608199048606b458041999602066403780730346037c0818b03030e237c43d41999602066456083b5048606b6039801d03571b044ae419995822c04184801d01be2c0c926887b10ae210c08186cf15122ac42d48afe830f001c92641039a0e187c2e340d585962334346404f8612281c269928705f22f12000c0a90002013c0b280d506fe12da06acc2b0002035408181871849040e615800701520004498810309e622dc503866709ca06640d541038002013c0b28102833b1794a6041038e4e35f42ad40d59856001c0278165000202a449886e50f5a30b408186c9200a17b412c8257140e12dc3338ed70b22268c45c80d511ad040e615800700021eb4616924d110202a418d8c2502fe1dfc2ff404f94be30ac05480011262013c081826b184a1ef4a7c8c2d140e0074333867b10da0e5c1e78bc5033a4a1a027cac914be30ac6138647009e067600080a911ba02a4000831b0e4e13cc503866709a60f9c0cccc2b000224c41cb83b310da30b2027ca5f009e2b246158c270c8e1b44081800104d6309461580010e4e08e42c6840f0b8a230a081c0a911ba0002027c04f06123092027cc2b03320002014c815104200a2000c00117e230ac00e804f1802040c17f80188207040c6138931033a30943de818a833b30ac0818523184d013e615801d000205fc0818c2717e20c246128523061a0062000c17f000230942ef89310152040c61387bd185a30ac367801d249a2554027887b048610244218857033a0eb4600419d8586148c00c40018206309c0548437045a080c0004103820630ac3238ac88207040c6154199830e09aa0c5c42f016d061e61396890486061c0cc85f90d31061e600818b0f5a309c0c38417119600620c5c17f0bbe30ac616895712a9061e61586d1009d05e618a83e882ab0c6c2c2414d9d8e119c75e414b870612a208ec24d165104662cb8c868227093452340f3810a5a9a076c0ed116a03cc3de8a6314ce040e368866102fd03ce5348a670d9e1bc437580ed803a299a070cc4b23d20b4a06ec66b04f201ba06bc0d70986132c89740d7a256131489840d586a60dfa069cb910c11033e1d483ea81132b7c578839b168d02160448725010a02a2049c613132d02260428089012503365a48abd155a094456d40c393562cec5db8249186503060bb83f2816325847224015909e0052056c6ff014b1abc1c64093835224b41a040898b02022404280930dfe1abcb5782b50e7e2eb410e40938ae21cfa044c581012502160448581010a024e37f86ad09f9021637c80890b021c7c3928b9f017a0212044c771092615c40528581061202f446a81eb07aa202c2129278810b16040d6932f07d213e2041c1a90b06565430b86af0b6a24d4443824480f301e41c940678b5e4f4202ac0fb0239014e15883a70721013e0bf801d2b910136137800880971fa41ea40399b0a1582014c4fb01c1009605c82d4803300640128d428033352400e8d490346090c00c8c691eda3032012cd490bc200666a480070c92351a00aca5314c20924520400d8206047439e808900310006014851b0c5600343648463067e22640048025009a0054003827b0272185402a804b15a2014c7da8edb1f8247bc0279203006e1d2401c805d010a152c000812f1639015601488990c56009400a827b129e1b9c8c98fa680a700a40068015000e002419f85f908c6014c7a391ef0f46214c32b4053802a001c2fc84631935013e37382330a8208d200ac04d0052002419f800d08c63d8c02580151f8a0124867404d805218ac01288990dce1b2402c8833115e478434d8ab506e10056025800d1ec600a428d862b004a002419f85f908c608c493a81551f8a441c01d87ff0a06330c3a4874b21ca445490187ed05be09cc00a841f09461892025c04b02c2056c014800d0ac2009444c832f06e60bd40a4404b80520094373832f06e100960148009067e003405080a3012a027c05280231f8a3d8c867911520ba03bc1728025009640dc88c81d90232239a024d3070ffd009600680290a36) (ReplayFast.packedGroup 6 0x1bc00e83d1122a031c04b409b812a042400e809a81330254084801d0132026e04d93aa8133042405a83c700de03741e88915012e042400e86ef10f6208404c809d273202144f340dd81ba21ec0c240dd9042161c04c809d010a279c9f193990d96273204bc00f1399025604a80970132037451680b502120f1c037818710f62084506809d114e02144fe93d913cd025608480b5078e01bc04b809901ba28b40c3887b065a208450686c9003a025404e81a3114e27f49ec89e7035226a40d3834120ba0d6419540978212007404b809bab4a216204bc109016a0f1c03780dd023224dc37986c10282025c50a9259030d025e08480b5078e01bc372801d013a025c04d86c90bda401413e832d036a127c86c84531fa106d62f680d329f240143648109016a0f1c03786e5003a025404e809b065a4b0428a962b046243620a0c109016a0f1c03780dd023224dc19e8a15028221ec0c3414181320274410808513be4e649ec89c70ec227da08cc09d0136179433240dd821202d41e3826300dd02d60c280b5023203740a04173813a025c9dd40dd8e4e042404a8099013a025c04d80850b0606a49e48dcb0f4a1abc7128e1909ae24d47f980dd059e283a0a0c87b1042042404c809d02e614fc0da826b0282277a0dac727013a025ca0b9643074a204c281826d07d603cc6ee81b482e7215c41087270212026404e81732756279c1da93992da227320b9c727013202744ef93991afa271a08cc11916ee1c9c18d809508e60f9c05b83a70752052208cc8a70d92590c1d28320816b04240378119114e25dc39285bd0212026404e897d2756216442e8d7d10fa209c4b68187273202d208cc173037625dc08c89228377090c0d1810882e704244be801d02e625dc0c2887b10420424037809501320274054832d06760c244b681a32732096431d8970830b220c0844173a98a501c9d54119849a238a084c18502321ec442a88a7021104660b9891b030a04644c18097114e284416488fc830b0f4448d8173812a026404e809b14524c4450883090d1e27b42c181a70b7105c687c906d079243820b1c2f12c8d0546259940482834e644e3413b83ee148208cc13b023216241d483a727361abc19c413b928a046410f8bc50232233c1828095012e026c48d88fd04920544191838f071a068417880508233025404c809d023227b409d88d1028227449cc88232356058c1d8894512ca085c4a088fd2dba246c18c83130afd058e04e80990232280c4f6814113a24e6441388a3146204ec46886a712ca29441cb8217178a02a20a0c1410232280c4a286c713da1bd404c809d22ae4f6209dc11913da251409d853f13a105064658a30827704bc9ea41198b0616c404c809d015206a402987c327924edc3578e25175a135c290410994224eac51440b592e2262405a897481ff1c9c116821a810f046400040378a96003c282858d0a9a00dc04385490ff6072c05e80ff0dc604c429989050a8e05cc1fb8108826316342a58239006e163404381c7041a152c07f86e3039602cc05e854d0a0a1fec2a4800f02123174200816314e60e5207fc53f1196141404387fb006e16340e580bd054212242a5854d0812071c2a4800f070201bcb7f8185027219cc0b981091aca10041438130810f153401b8505086a04ec294853f0b1a152c11c94cf011a05042a488cb001e074c0e480b3010e29cc83a4087825601bc0b88087070203fc09c8641264206ea0e9c925028323542ea85d90e7d03fe01786e3113611743a040fb8f86014c2194087833a328c6898cff18aa25645fc4037810e06dc0a0854d0b1a232c2a5800f0a7e00dc18e831504762b6411c876100de0de409580fb0cba0b2c13082330b3503ee0c58af1168e2ccc568895915bd00de04381b705b2050409d80a102f600dc2a5858d047209b2043c53f0a0a1fec2c685490a9a003c05088cb0a96021c0b980fb0a9215342c68505017a03fc486817a81f710fc0848d2b121a0b62043c58d0a9a2e542a485050ff610241c0806f0fd6021c21480fb039a07940c2890b00420ff41fb8033006a028436581a90b7656d40e9859b0e1e4adc09c81318c261f2409840fb814e06cc07d8bc1150a4f8436184ac833f028c011843082f749dc16c41719862333c54f8c8d1afe25646ca415f91fe01344b3408d806e14746b3400f8b1a1b2c373800f0a0a08d40b98d2b04c1003e2a6854b001e14143fd858d011a0cb40b985050d96057c16c805b285a202c21f415f8d964cba084c8d90ff502360078173065a1b9c28286cb0212021c875808d0bed042600785050ff605cc19686e70d961fdc875400f828252c437385050d96042400791d90a21003e00786e7065a0dd487588350d96149c98e86fe82130cb4875800f0d9600d42f985270dfe042441a86e7065a076a084c32d21d617cc01a8170801f52c40b9832d0dce1414365815f001e017c960843f006e0236a3d91fa801f15240af94b102e60cb437385050d9616340a085390a6a067c13d90eb078635f404682d705b251ec48c844902120e24007408d811a17540de81b70aae034488781bb20ba441c7b19115222e41c4081804101ea1efc2af817b1aae2fba13dc32d0dce1b2c13d80bd093d09ee0af81730a0a1b2c16b969110820accb19419f828216340af8173065a1b9c28286cb033e)))) (q (q (ReplayFast.packedGroup 6 0x408c9d78005202a0b047d1409b85720af415d8fa3202a01a602c8150800705b40014049a68e4dea021c3ff0f5602148c6401388d60122008c4c7099612fc5d58b8700220a4c25a901f0a7242f2008d04d0a7244ca001c04300fe1d2c3ab876b1d8a004c00184c3083204dc363801080070254009846301da000c08c81d701e201fc3a78795040e16f43a587571d8a128c3b58e0f008648e41e3874905721d7416d83070282058c0a38069027e439c41d84cf223211a48884011800601fc3a5875703ae03c43a78795040e3b1470780432472222c009846301da04642de84a30ed61d24901920d0fae019425f80cb098e1664261859316de106440e8135026e004408b818502820e8c084809b04ea183c29580dd0bb620ec0b990548213019470781d7008648e403f87490e961dac3ab8ec501e21d3c3ca82070006004c2618419026e061425f846301da04642de84a31076439a04dc463107604b2009c095000604640eb80f100fe1d3c3ca82070e961d5c762875110a21e5c3b587492406383c02192390e9a04240998137002600440888117022a1b1404d86312916583c3a2884d10b6129412a811302820af418386630b82131c2cc818706960d1c36c8274830f480c13981868227075c90187d70f5201949b5914f13e616640894187830e0674b4286570c45067634a86d10cae18820c3c6530bd65c6436d874682270b9c15783a3169a197c13a8695069904260eb80f100fe1d3c3ca8207021203b400181190e961d5c762876b0fda1d243eb8e0f008648e41e3874d00ca1b1c39b883f2356203c0c2814102c6051c0c38113057e0b9c4f996510b320e8a089c6c70b7e453c1238112830f0ae4253826905b60bac09fd647025b4154816813f2149044e0898013025a1082089c095022604d20c2c0950d8e20fc4078737235603c402182c1060e061419b8269025a0c9c2538113881a1caa076c0950006075c078807f0e961d5c762876b0e92383c021923900ca044c160830704d2061404d863108321f3440784a7081a03b4099857d064e0cda076c12d0332154c0764185826a04dc08a969a8227000c0eb807f0e961dac021923902820e5c0a3811302121a244e490e508d214e486f41138086075c91c807f0e961dac00181410d12044a0a3c14700fd044e0b181d701e201fc3a587571d8a128c3a4920d008648e43a68113030e131c2618b6f033a0614806419d833a05cca8c853921dd0676815961d2051061e04a920d00ca1d7403489f307324264828894b027e40820b1c07f0e921e0c96e4113812a383c15c91a700fe1d2c3ab8ec50946075c078874900ca058c17580691ee209a4263811302e6061629c905282e704840f6844f0a723a4a089d02b022640a20b1c1d700fe1d249068e0f0572010c91c8185098e2dbc0b18173067e452c29c9018830b075c03f8749241a383c021923903f604ac3ae83990f420ae48d382ed030905ce0b98539201905ce8d38173030b0f5c72d81ed0242113a0b9d1a7046e41a41c5835b1c0a14f20b1d0a12052414c09fc35b0bf5000e08c81d701e201fc3a487d70f52010c91c83c70e9a383c15c8065027e4dac00181630d12061476a8172830b02540348f71098e381c29c8e9482c71a2437986f11cea0b9c4f983a3055e131c19f822304563a54834817280071bcc3d482b91d36058c74282bf05ce395c1578003045639c209fc6f5103a046403f8749241a383c15c813f05820af45b78185033a061c9d78e2707123aca0c3ce7b1c36061c701419d9c9238540c38dfc830b3aa472393af1cf104fe08c81d7008648e40c2813f0d123aa20c2c1d701e201fc707804324720f2c3f187d30fc21ecc37a881d02321d244159203241a0f1c0c2890f0d3e1a4c37a86f1069647bc16293510196168a0c2c69f0d260d244a58173030a381c7478e1f030f0d5c0c181f31725061615c82f32c8d05ce72e86891ce1046604a81d700fe1d2c3b587491056010c91c874d00ca132c107875d05de050437886f50b4504260eb8e0f008648e408c810882830f2c3f38345013604da09fce8b0439046615c830702323a2c743913905d60b9c0048ed52189046616d83c70572591a084c09503ae03c403f874f0f2a081c3a587571d8a1d2490680431c1e01940fd812b0b8209a426584c70b262dbc40e810882270ffc3d5410980ea044c29c910b09460422089c195206611d40ce4109814e14ec29c852f1d42444482c86892a32271477f40ab8eaa1da40558ec50dee1f340848117022a27a4b3e8136821304d4101813281ff134444f40dd8986131c82594092089031e27988b709ca04fa05ac41718b65cca04ec3af01fd025e0768aa5018e2a7c04e8a930dea02d404b85df112213a43bb819c818f031c1848a84818f027454988a715322a9437a80ed0d8e234c24588751116209c19d8a8d09f64d5428087bd04c604e42f18a70816b03f45bb8a9e813b0274a2b8aa8813b02745bb8085013a1c0446981a708210276042809701d9026e36286f681335454a5d402980524f7204bca85153e2a9404c80971519026654f8aa5150a1bcc2ef80370a2620a4209854b1501025e0898c64812b025404c809b1362061443d880d012e05cc4e640979086025c04a8099013626c4084801d0aaa267449781ff126d025e04a8099013626c408480b5078e) (q (ReplayFast.packedGroup 6 0xc5c0284073801e1c9c00583a5092a020467b8cff015214fc3138bc519d6344c0fd88a11211003e00788a70206020467b80730ec233ac27d84ed2c1e3382007c0a9010233dc67f800b19462fe436389a500e6005c06f8d130b2a21d4413800f0f7e121405e839702f217f427c400f8016020467b9355001e33aa005cbf900161c9c62a83250126006c0818081033209340428ceb2da2343c3df811e810b006c06f8d13010233dc0428cff0b2a024c005831b0e4e315419286d702061b0c27d8d0f0bbe010c2d940858036040c0cc824d0016315419280df1a261b5c0408cf700e60d846758d0f013613b4670400b98aa0c9400d80df1a26040c0408cf7133e328c1cd8199042209342ca859f0b3a2d5c3e38839162a33fc0058761243213b46758b6f0109026e2ef86c309f647d2049c01b03f1022613180b68103020432c408580923382040cbf90d8e343c00b80df020602046898ca30352160c9db859100e6217c445889d10aa419c62a832d0b6d02064d287270359016e0f0809a8073098c017403387aa1c34129402f8e7601ba00dcb77002f10dc02788a70d9200ac00d8033002e1ad435c83350c0e22dc21c855a802f005c5d686c9114e013c21b802b003606e426885bb07aa0e74042850d125619442bc81af0b71006e051801b005e036c2488080806700ac3ed4017805610dc02786c9002e124419688fb0bde17b4019894f0072052a019c4370d92005c196849111f617b42f786b7114e003c31589530c564d6a00bc437002e50e414197130371005e027806f005610dc01990050c56182430686b70d721ac42f7805b062a044c9ad854708de15a40c181390cba022400b405b85a60b649ad82b100b6151c237841a806700ac06394cb0126039401994cb04b2013c015894f034a22ca049c02b009e01bc06394cb0372034c06a837b027200cc342809308ea4d6a019c0330821034ea65802b009e166c19a8410818f096421b804f0d920c54165859b0d72181c0408423016d02062cd86b90d6a20b41fd80d9078900e635c8bb10d6e02dc45b81a503b100ae453871f0056081401c86b70d721ac42f785ed176238dc08c80810e320efc122814907aa4d6c27c819b02020b6416a894f0712151c08d81c481032ec43649595005610dc4538bad1e3a05241ea84bb05b209643764039840a013c131806f00561c7c453860706f602bc3f495c301a6048433c8f1d2e2605241ea916909f200e404080c68243067c1af40d38e3e098c027837b0fd21b7c057802b086e09fc06986070d921c64821813902be04541ea882d258204041c282d482331c7c3468717049e1c52063caf10a0e05c2027d26f018e06e402740c7a4de031a084d5d120ce132c1cd83250fce1f343a283cb079a59448cd80f903ae0422026c11918822b940918cb1024232cc1bd856f0099046613181188247048c0908cb3024a190c5724125991232d2091c24d17b504864b787bd023332e43789619196d045671b871f01d619fc34682f50e2d044e8b881750c19025612b887b000e1b0442f8b8d0dea004a045c0950115032604a80c880170254005410f812a0a62084c0950ed903c604a8df481db025489440e3812a47f206bc0950ecd032e04a883c818b0254915409b812a4842034c09522a901665e08195012d012620b824d01c61a8c35286010d22147a021c39707cd00ae38f8212802735e4611801d002635bc0d18243091206aa009cb2b1846355c6bc40118c9e231a002c04300221a2429d84c7097e130c01585390572016403480050136004c29783508027164425f84c7098600ac29c8059057201a4002809b0306004c31c868500922ad4091844f0fca19ca024c35704ca0ab4339844e8027131c2c884bf098600ac29c82b900b201a4002897b00ea250c47980c510e617ec19f80cb0092431c878801321d1032e7e68fb71f8e01042359308809312fc26384c3005654642518539057201a447980c500760af486a804921a1026e6ed8e7f057a3a4a034c2fd056e00d425080850f55016615c90df00b24ebc002888f2119016686f82b921963bfc15d8069211900ae993853921de0164015810f02460494090905f0a763b0415c86bd234e434c15e8fcb02022b0c96b911f223a4cd489687870e9a4dea02cc53921de032c06b853921de3b0415c852f0a76026c86982bd05763f2c848809f00b20f6a04dc53b0a5e060c91e85391d82469c04d844f138a05841c083eb0df6311a06bc5391d82060c15c852f0a7615242a580d721a6469c227969116c63b741c040d79d820ae415e82bb1f96424404f8ac31a2e1e2caa240cb806a14e415c852f0a76032c11e90d28197008476082b9057a0aec7e59091158609bc985409b83ce1f62008c0430a72010c04d82b90b22132c26380d7000a032c7e790d7057a0afc87984cb098e444484988f3224a44cc23580112b82097a008c4bf0962126c1ef84e90022066204dc5910996131c06b80cb097e0ae404d911101da1284042849a81db00d40198405056e039422740cb8a723b22021c4c3098e132c021904b208a026e8c680852c39010e02182b90b22274c26186892056412414d80ca8087131c021809b0d1240a204dc2b90135037600e896081af14e406b40cb81963e94561903b08ea4124235819881970ae416082bd202e4ebc812409b8136) (ReplayFast.packedGroup 6 0x139c27a80091d22002c03286fd0d921ab40358ebf1d7a008c14d808b1d560c0c07581ef0aea388c3b28eb70abe20746f9818d012e192c547406b8a7238340b585bd03ae002474880f700ca0b8c065878f01120f1c5df4057805a002a006c005001600d402386c90d521b2c356800d1c2214e40e8806b1d85003676680091d2e002c36486cb08d211ac14d8ec31d72021436e83f7087638ec6ef8c03094605ac02b4005806a011c00486f909e611d423d868d000a3a5c75c8ecd01ee4dec14d87510f820da40048e9700da3abc1708895062238ec1e38224800b002437c868d08f611d4279846306d2051403680051d223a4c74683f1098e078c22687f124521e1400680f500ea38bc0de81b31bde4acc70e400d83c6019400489f3011e39cc1ad8c4a800b019407b8005098e024c75e8eb12656078c170800c8127131c14d80931d564cac954937a8127131c07b81e305c2043a002c0f700ca3ad47638ead26f6078c170874d137a0014062406d9e024b5a01ac04700da3a9401a8e31012613cc0048e8900ca1be423a868d1d4e3a84011829b098e4b5c0458e9c812700d47188ea500da011c36486cb0016024c276843b1d3e119c29c8ea08127002c0eb80091d1203dc03286fd0d921be4365852502ee14e40ac8f2504523a842338e9f087612bc251803109f23a8c76282db28d21d5201ac06d044a0024213817d00121be437e86cb29b200d4346406d86d211d4005804711f20da423a804700121bf436486f90d9638247448e9f0dba0fdc21d8c031baa1a742518e4504520a5416081f480af015c728406b88ce13b421d8eb8808f011c6e086c90d960da42238475001601ac2768551087636ec6db807706fe001c12b87fd08d901ae23a8da90d96156c6db816508ea07840048db5010a06346d68da701f23e843bc87c123e600246da86f90d1a370c035860f0cfa18bc6d8806d05be3d3c912830f1b5e18fc6d9406b9b861b2406840479b8200246da86f90d960a3429c8dbd00d6131c049855b08c613cc272847b0d1a370c6dd802326564b5c3fc8db905c2078c06b80f91b5a08940f3871d06ca0c0400e80471b61024e36486cb09e213b4005843b003f007c6e1408f8012078c07680c505c2396a044c1d70411021e08584bc80b31afc6cf8059251e04ac04340858d96175c8bd4075801203dc0778dd280db002414982911b69011e30a8138807f018400486c90d960974136937d088612e40bd403580121be436940319d3e12e46ea402d80ea053400fc01f0b9a36f200fc46508d236ea00ac2a9053900363fc80d680130054354800d00121aac29c8638801b0054006801f00121aa4357837107a6362a00ac00d04ce0cfc00f83c7060a00541e983dd06ee0d6c0168eb11c7a384c0ea8031012e062c0a78257243222043c987a7024e0a7a018c6fd0df205ac0b38dc32626112a016c00d002a0d6c00f837707ba1b240038097008e09744b08e291bf605ac0b38daf262637a200ac00d1d4e001c02386c904ba02c2006c6c9008e09740068ea701ba3912006c047003e0c7c78083170d56002445480eb002a073c0ab86c904ba1bf437c83d307ba0dfc0b285510aa6003400e8e531c2638f475880cd01861a641a18219073e15ec2258dc3022203d4071400d80161b24023825d0d561aa43658961001a1a2431a925b0b9200b46d7846b1c95007e00f80470a860dec364825d1c8a258412580cd007213fc061839b1d39007e35486af003e0bd41798ba4803f011cb23400d8d92258a004c6c9008e0024051809f0046528401a8e531d02378401c82bf0f1a245c48f89110cd23b3a004c009020a1bf437c800d003e00c4502840305ea02b2018c0e909a221dc1b4401f83860022006c0e701ca002402386fd0d962e1c00a801f0062463c96d800c8063039c0d881f70e720da200fc009008e00545c3801f0d521abc1e9837503260dfa00ac15902c20dfc4af4009803e00c400480470d920974aec838312c2043435486af288a0db4037400980621b24023825d062e007c37e86a90d5e1b2c0048015012e25846d78e4528e20f4c714837502da05846f480c129b2392c27c814900ed005601880470d9217a436584ed03b90026364825d0d960dfc6db8e45001225840668015051609ac58b83c1159500c600f80470d92059401883c7062e0c7c780815704ba154c0688dc3076e394c01f896101863a9ca388e3d0e8648e2018c0310d9223b42a980d0806b011c3648023294232747294031808e1abc00f922705ea1c841bb92710d9209740ad833f02ca1b242a9818d01a239b46e18df71ca63784709811100d9007e023808529020bcc36486cb050a0a0400f8031006a02242a98143011e36bc6db801506b651c46d488491b59023e2a980470126001c0474093808e1b244b080972bb239146f4816d02d20f741ad8df8811f0bcc3648ea71ca60d6ca3886a10029022636486cb001603442208ebd1b864d6c2338ec6810b102c082801f011e154c8c740818132525a014c59500510146362859500a101ce42f86f7113a0422028c4fb0b6500be36186f70f9a217c44e87d10daa177413895d1298e0e6c4a892c50616045c338866f02ce03c2005c051020602240058103005e02da028c00b0bc2095c43d86c10f6d003e01b80a880172694005800f074a590c0d08073119e))) (q (ReplayFast.packedGroup 6 0x3f400740398046001c38f801f1a62515c00480a92dfa00ac6be800f2c5e3562003c039000e005c0544039914e001a00ec4eb0011001e0118039000e238400e80a9008e00fc037803d0e4e0c6c2c1800900865804647404380de00740219522807f00e4003803f04ad011e01c801d000e3604926803f90f623843364007800e00dc07e4007800e1782017c775007d001e01c8007005e2e3437480070072137a017c0fd00621782014cbc705a9003e023800f199e004c6bf81eb005e35fc618805f012e00246ca80370052353c097887127a5017e0078ccf005e008c0548727003e017a007c00f005f008402380090dea01ac04b8c310cea00ba035c54d1a9e011c00484fb0dea1c7c36f81531a522d445098d9110e24564318859110b61ef438a8667058d011e0168ccf008e1c7c007cd950046003a02fcd951afe017c10b8d2914260c6c03580090a7e1c9c5e28d4f019e0e9c0a48a21001501ae10b8a130b0655940d381a9027a03ec046402f806e353a007c00f0de202a401b802f0a124b12017cd7f04022a7c618854d0a1207ec02f800f078e00bc03588d4805f3644694870b18be1a5c0959159005d003e007839707363234196838f032e26a40048d7f00be01ec6a7406b9afe333c0cb8a130352068402f800900da0f2c0358bb5017a05e427c406d8fc21f7c41091452bf61592035c329199d0196378859510c2222c34b8a8680c31b1c445405f8b7a16449e88090805300a46a74059a20a440c2af90568007000c381405780060c8202ac00305a1011e0018fec808b000c28740418006145201fc003174100f600193c88077000c462403580061bfa017d565001100b60018824803706a40044013800618a2006c6f10d8e0032004c009005a004a004c01b001200bc0374031817a05e4196849109f206841dc838e805f00243808094805b00e400440278006543a00dc0090e762c4c00940099842006c6b6811d1aea006c6b680210012348463280371a7d008e0018ede8043000c1a0400980460c246b6801f13de35d400484e901fa0c240108837005a018402f8026805b000c05e858f005a4cbc0bd402181fa02f40bc87010b1e008434584e309f2202ca7981a104860a8c03888d5039621a40439167041619a41c7873f2bd204e435c8a4e80130c246b684e9001100b641b81290881008e001958f0025007e001915a801b00bc03940098016193c59440058006158c0544003805a00142408002800b000c81c8003000a00240c4800d1ff90026004800d810a0012004c0030dfa1b2c02a40058006120475380050a4a002c00186fd0d921be436580091d42119474f87f322be060431682291c623824251803116de4dfc7624009800a149400186fd0df213743f9818f0302041c1148e311c1213dc5b784a30ee61d5c76290391ba9001636486cb09e213b40058ea708763a7c00e841480070034002800300121bf437c868d09a213c4279801e801b1abc1c78023000600342b882148047000c006857109ae001400486c900460b6413684e90931008e2558004801b003435586a9004618e401a8dbd1b6200f46e14035806a11ec0024035800607c43578005001a1aac35480230c7200b433b803b0142002427980ff05b614d41ba80351d263a6472d803d8c2a02ea01ac00d004603dc01a8e671cca39b4734829b091900ee01e8041007637cc0db8dd8806b0a3c07b800509e2000c2a9853508c6164413b87510f820c441e3837d00de48c402c402d80121be4346402380121be4346800509e213cc00184d10dfa1abc180801f0046028c07f838e80471bf400184d1000a13c427980a5003f1c4c181813a800b0014006800b003e1b243658005005a008c5d480091b6a36bc14b8dc2805b1b2436584b90875008e36586c90876128c0028ba91b4a00246da8daf05b2011416f82dd1b623b546d9400d8a62000a002c0030a62001400586c90d9610ec0164005801600b4251800300121b2436580051d26172c25c855b1bb6059400688bb05720b040b78e4c801b00247498295007e3932002c4ed0d961b2437e8723001611a42ad8165000614d400486f909de12bc25c80750d1a3a647098ecb04b6130475882e103be032401f8e528007001401a86fd0d921b2c0428003087612e4276958d0399000e01a8005001a011c00180230d961b2400584ed08d6119c00486f900ae1a3476384d9051e0a547368f751ca5015e0048e98804700140058047006a0034001846b010a1bf435486cb0d5a07442ad818d1c7a008c9569320804700d400286cb0ab606340058047001a000c23586fd0df2112c00681d7000a1b2c2ad8165006a1ab435481d10a72002c023800308d6008c03f8749241a3e847094023806a001435686a90d96074429c800b008e0034001846b1c26128c00280350016011c006800308d62dbc3b992190eae3b146f0800909663a6400681d7008e03d4032828f052a394c3649275044e396473484c312b5000e04280090d921aa436586ad1d2238d400184a309da07442ad853902ca06347068df316de1dcc8c287570e9e3b140ae91ed1bb2392c1138e648007021471a80091d2203dc6d0800b0d521b2c35f86ad004607442ad8539264205940c68e0d020237cc6ec865516de000c90680aa8047015c01184c32c3a3ada011c0851c6a015c29c8e0d02d6) (q (ReplayFast.packedGroup 6 0x82c2b640098af20022005c58300110006001808f000a015c0088023000200dc044800b017e00240098391071a065c196877d0115004e008800b017e00240028003011e008c01b80890002003c00b80070bbe015c151801301161b5c1cd805111560c8cac840138022002c05f8009000a008c01b80890002003c00b80070bbe015ca9d8031032e020404a400b8022008c11f800f002e001c2ef800500ae120c079873f080a0ffc2c88a092a220e3c1c8953b01621ad44fc808b17ae1b5c3844005815e001436f8240800b004c011871f002a052427c800b000a00ac00e8ab30d1a040433382d505b20a8c12180b1001e001c3208868803b1c7c0df868900221c6a00ac023015200aca6740138e3e19e434683050faa0e5c3de809f001e1b1c37983ab2272026a008c0370006004400982d305ae029c18a831d060a52c45ba801500460e5c00780170de6001c00e8021001210ac05c802507724d040cb8029005e122c05a40258012166c35984ff06f61ae41c3836f092e14741fb845700ee0162010c0210b3613fc1c381f71181008613c890100f10076008801305a652c41df804a8027004400983bf077a005ca6786df0fd200ca009c023048600540088013072e003c00b80a1000e00740588021032e06a40048029005a0244035809500c219a438340218142003c1c9832300420024012866924d25184245914500c20252012d69b00ad00862ef80790b06120c0e49269014e01ac05594f6803b005c008801d035224cc8cb825104c100760088003072e008c00a8243001e005c0508027000e2dd40048021032e0e1c00e8025060a00a4016802fa272024a016c4fb085900a65ba801900ca017a010c01100260e4c01080b900f9009e19a85ac8043005c1998260803b004400b94cf11360114117801d004209e428c870c804319ec22f863c803b004400b94cf1136011411780030b360c0c2f34015802253cc345801e8023004c1c488d500220b34182800f0de60e2400983970006005c00381c9038a16342c1812b0012005400e80950742022200ec345007a024c024804c802b004400b8007063a003c05182a3072e005401080b1015a1b5400e4021802600441668389038a005c0e4858d070a0e5c151800f000e160c21580a3063a0054010805500120bec01383b904f219ec127814910ee01dc31b806300b1009e0098011059a0e240e28017039216341c28003072e0a8c00780070b0610ac051831d002a008402a800909fe0dec3cd80590c6601da010c6cd0dc60076058861d015900561df86df022900460088009005200541c480130b06009c0e440118052005c00a800b0566004c003800f0546008416c80a7003a004404a40298712004c46a4027802e0e14159838905f6028c01187750106160c0d380b3017200dc9db808d008210ec0fb852109ae136c203401d8bbe122ca5d84130889005600b800705660bec051801300420b640598015003a0ee40a4401d800603841bd8cbd003a010a010c2cf04c20174014401d805a00f4006806e802b0efc0104013800607a4009801509fe0c5418e8017299e007200ac0150776000c0fd8397002e2d4404780a1258900560f48013062a0c7424880eb0776000c01d8305072e008c00b8007014200541a2803d0c9e154c0054015802e001c001800f014200dc018834500da00f412680150b4e099c03380b108b20292009c01300060e0c0c88013802607a4001810b0442063c00b802705f605e4169802503664d4a013c1e90026042c0018021002e532c2d2814909f2186c07583c5097e0cfc01b80770876437488491051eb60b8c112917301ee40c47f8811100b50086a6583bd003b1b7c12940138e4a174c01a40038026000c18d804f0e4e007400f83ed042e0f9c0aa8ab30202283c0bd938f178d0076098855b0007281c001926f06361c9c27284f30be22f1401a822d03821f6416a4003a4de0c6c393801d140e13cc272867d01d608b410692d70b86116c37187890a8e1adc0708002803b13cc503867d24de1394075831b013900460088052801f008401b801d001e1964004401d857202143628039004e021c02380a100e205fc017807f07361b5c00e807500c20d14962870b11ca01cc3e780f903fa166433891b500d10076007801c805f003c00489a9072e0cb4013808702fe00e40508485005d003e04280230aba00fa003c007001d02c60038138815b001c47740ab800e218a03bc00700ed029600388188143001c3f5409f800e251a04dc007130902660038d1a812f001c6314095800e301a049c007195102460038d24811f001c5f3408b800e2f4a044c0071829021e0038cd6810b001c6ac407f800e325a03ac0071b0d01c60038a2680df001c5a3406d800e3362035c0071a69017e0038d5c80af001c61f4053800e2c3a023c0071b39010e0038ad0807b001c578402d800e2b7a013c007005a002401e80391b3a004c6c39513004e34c4021800b1442011a021c0070086025c0138d31007a05fc3938d7d002e3564007812f00922d0a021c007007a28ac10b805f0086014c18d80cf0291010e00380391b3a00b40098d87008600240cb85591ab222ac1cb805680bf001c1e39670808f00dc6ac4043800e325cb2183a50026015a01fc0070d8a00e46c38d9d0fd6544c947403d800e07ac6c388a7000e) (ReplayFast.packedGroup 3 0x4602a40028023002e001c00785df0002002c00d86c300220e3c35d800909065aaa000c0130032005400b8007001e000c008953b000200742458093001a025a00ec5df0d865aaa00cc197002a004c00c80910b2a00dc03d80988033005400786f10032207c03080008033122c9ec9733006e006200ac017000e1b0c009806b0022003c2ef801d09165aac0cb800f006e005454a401d802e001c00d800b00220e441c782a30d76003c00484832621005627d805e8027007c00287271e1200dc05e817900261cfc504835511a9004e002801f0e4e3c2405e81790b1e0c2427c85d501ce068427481cb11aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39853 : (runProg 6 (evenMask 217) (s39853,get4 s39853 0) p39853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7155,(R u1 Z4 1)⟩,⟨Z777,(R Z4666 u124 124),Z777,Z777⟩,⟨(R u65 Z1700 65),(R Z5366 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),Z6186,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z163,Z3862,(R Z7499 u116 116),Z163⟩,⟨(R Z966 u84 84),(R Z4847 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5488,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u120 Z2860 120),(R Z6486 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4187 u84 84),(R Z7741 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),(R (R Z5136 u84 84) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),Z5692,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,Z6757,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z581 108),(R Z4462 u124 124),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1445 u84 84) u124 124),Z5251,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u126 Z2382 126),Z5842,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,(R Z6883 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,Z7227,(R u65 Z23 65)⟩,⟨Z809,(R Z4703 u124 124),Z809,Z809⟩,⟨Z1736,(R (R Z5395 u90 90) u124 124),Z1736,Z1736⟩,⟨Z2636,(R Z6254 u28 28),Z2636,Z2636⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,Z7581,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u28 28),Z4893,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1923 u117 117),(R Z5594 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6542 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4254 u90 90),Z7800,(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R Z5165 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5730 u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3293 126),Z6786,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4506 u124 124),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1578,Z5285,Z1578,Z1578⟩,⟨(R Z2423 u43 43),Z5923,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z6907 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7275,(R u1 Z39 1)⟩,⟨Z859,(R Z4762 u84 84),Z859,Z859⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨Z2669,Z6350,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z4010,Z7622,(R u7 Z304 7)⟩,⟨Z1088,(R (R Z5076 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5628 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6630,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4300 u90 90) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1352,(R Z5186 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2230 107),Z5767,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3333,(R Z6816 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z693 78),Z4563,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1597,(R Z5314 u90 90),Z1597,Z1597⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6018,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z6994 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R Z7401 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4793 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,(R Z5460 u117 117),Z1814,Z1814⟩,⟨(R Z2741 u54 54),(R Z6410 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4138 u84 84),(R Z7691 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5101 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2057 104),(R Z5661 u124 124),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z3057 121),Z6725,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4356 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1378,Z5209,Z1378,Z1378⟩,⟨Z2313,Z5818,Z2313,Z2313⟩,⟨Z3385,(R Z6845 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,(R Z5346 u90 90),Z1651,Z1651⟩,⟨(R u57 Z2515 57),(R Z6094 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,(R Z7080 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R Z7170 u116 116),(R u1 Z11 1)⟩,⟨Z783,Z4674,Z783,Z783⟩,⟨Z1712,(R Z5372 u90 90),Z1712,Z1712⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6194 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z180,Z3868,Z7519,Z180⟩,⟨Z971,Z4862,Z971,Z971⟩,⟨Z1876,Z5493,Z1876,Z1876⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6494 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4194,(R Z7747 u28 28),(R u71 Z368 71)⟩,⟨Z1193,(R Z5142 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2117 121),Z5697,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z6766,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z586,Z4467,Z586,Z586⟩,⟨(R u93 Z1487 93),Z5258,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5849 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7241,(R u65 Z27 65)⟩,⟨(R u1 Z819 1),(R (R Z4715 u117 117) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1746,(R (R Z5399 u90 90) u117 117),Z1746,Z1746⟩,⟨Z2655,Z6294,Z2655,Z2655⟩⟩,⟨⟨Z263,Z3931,(R Z7589 u28 28),Z263⟩,⟨(R Z1044 u29 29),(R Z4903 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5606 u124 124),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z6567 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z4276 u90 90),(R Z7817 u116 116),Z436⟩,⟨(R u57 Z1250 57),(R (R Z5170 u84 84) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2177 108),(R Z5741 u124 124),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3306 126),Z6795,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4514,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2430,Z5962,Z2430,Z2430⟩,⟨Z3517,Z6939,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R Z7281 u116 116),(R u1 Z43 1)⟩,⟨Z875,(R Z4767 u84 84),Z875,Z875⟩,⟨Z1768,Z5444,Z1768,Z1768⟩,⟨Z2676,Z6367,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z315 7),Z4030,(R Z7643 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5081 u84 84) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5636 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6650,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z499,(R Z4310 u90 90),Z499,Z499⟩,⟨(R Z1363 u28 28),(R Z5193 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5772 u124 124),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3351,Z6822,Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4570,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1614,(R Z5319 u90 90),Z1614,Z1614⟩,⟨(R u104 Z2482 104),Z6034,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3568,(R Z7014 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z7421 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z918,(R Z4798 u90 90),Z918,Z918⟩,⟨Z1828,Z5466,Z1828,Z1828⟩,⟨Z2836,Z6426,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4148 u84 84),Z7705,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5120 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5668 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6737,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z548,Z4366,Z548,Z548⟩,⟨Z1386,Z5214,Z1386,Z1386⟩,⟨(R Z2320 u46 46),Z5823,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,Z6856,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),(R Z4641 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u94 94),(R Z5351 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2525 57),Z6114,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3620,Z7104,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z7195,(R u1 Z15 1)⟩,⟨Z791,(R Z4687 u124 124),Z791,Z791⟩,⟨Z1723,(R Z5377 u90 90),Z1723,Z1723⟩,⟨Z2619,Z6222,Z2619,Z2619⟩⟩,⟨⟨(R Z191 u84 84),Z3876,Z7546,(R Z191 u84 84)⟩,⟨Z977,(R Z4879 u117 117),Z977,Z977⟩,⟨Z1897,(R Z5499 u117 117),Z1897,Z1897⟩,⟨(R u57 Z2936 57),Z6502,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R Z7753 u28 28),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),(R Z5147 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5704 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3256,Z6773,Z3256,Z3256⟩⟩,⟨⟨(R u108 Z591 108),Z4486,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5267,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2401,(R (R Z5858 u117 117) u124 124),Z2401,Z2401⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7249 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4731 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R (R Z5406 u90 90) u124 124),Z1754,Z1754⟩,⟨Z2659,(R Z6310 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z272 u14 14),(R Z3980 u84 84),(R (R Z7595 u28 28) u116 116),(R Z272 u14 14)⟩,⟨(R u93 Z1051 93),(R Z5061 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 Z1952 104),Z5611,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2955 121),(R Z6594 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,(R Z4288 u90 90),Z7831,Z460⟩,⟨(R u121 Z1277 121),(R (R Z5174 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z5748 u117 117) u124 124),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z679 78),(R Z4539 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1586,Z5297,Z1586,Z1586⟩,⟨(R u107 Z2439 107),Z5978,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3527,Z6965,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7332,(R u65 Z63 65)⟩,⟨Z882,Z4777,Z882,Z882⟩,⟨(R Z1789 u43 43),Z5449,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2686,Z6390,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z319 71),(R Z4043 u124 124),Z7660,(R u71 Z319 71)⟩,⟨Z1114,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5643 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3020 57),Z6713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4323,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1369,(R Z5198 u90 90),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5778,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3357,Z6830,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z4583 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5323 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6054,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3574,(R Z7025 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R (R Z7451 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,(R Z4811 u124 124),Z928,Z928⟩,⟨(R u104 Z1845 104),(R Z5471 u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2843,Z6447,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4167 u84 84),(R Z7716 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5125 u84 84) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5681,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6742,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4439,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1391,(R Z5218 u117 117),Z1391,Z1391⟩,⟨Z2336,(R Z5830 u124 124),Z2336,Z2336⟩,⟨Z3422,Z6862,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4646,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5356 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7129 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7216,(R u65 Z19 65)⟩,⟨(R u78 Z797 78),(R Z4695 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1730,(R Z5390 u90 90),Z1730,Z1730⟩,⟨Z2630,Z6246,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z7567,(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R Z4887 u124 124),Z986,Z986⟩,⟨Z1919,(R Z5505 u117 117),Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z6526 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4246 u124 124),(R (R Z7768 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1222,(R Z5152 u84 84),Z1222,Z1222⟩,⟨Z2145,(R Z5713 u117 117),Z2145,Z2145⟩,⟨(R Z3260 u125 125),Z6782,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4494,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1558,Z5272,Z1558,Z1558⟩,⟨Z2409,(R Z5865 u117 117),Z2409,Z2409⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7265,Z35⟩,⟨(R u65 Z851 65),(R Z4756 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z5411 u90 90),Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z6326,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3998,Z7612,(R u78 Z290 78)⟩,⟨Z1076,(R (R Z5071 u84 84) u124 124),Z1076,Z1076⟩,⟨(R u104 Z1963 104),Z5616,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2962 121),Z6618,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4296 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5181 u84 84) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5762,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3324,Z6810,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z685 78),Z4558,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1591 93),(R Z5305 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2446 107),Z5994,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3534,Z6984,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R Z7355 u28 28),(R u65 Z67 65)⟩,⟨Z909,(R Z4784 u90 90),Z909,Z909⟩,⟨Z1797,Z5454,Z1797,Z1797⟩,⟨Z2731,Z6402,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4126 u84 84) u90 90),(R Z7676 u116 116),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5094 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R Z5652 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6720,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4338,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1374,(R Z5203 u90 90),Z1374,Z1374⟩,⟨(R u108 Z2283 108),(R (R Z5784 u117 117) u124 124),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3375,(R Z6839 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4587,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z5341 u90 90),Z1640,Z1640⟩,⟨(R u108 Z2499 108),Z6070,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3610,(R Z7058 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z158,Z3858,(R Z7472 u116 116),Z158⟩,⟨Z943,Z4841,Z943,Z943⟩,⟨(R u108 Z1853 108),Z5483,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2856 120),(R Z6455 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4176 u84 84) u117 117),(R Z7735 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5131 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z6749,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z577,Z4450,Z577,Z577⟩,⟨(R (R Z1441 u84 84) u90 90),Z5241,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),(R Z5837 u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,Z6868,Z3428,Z3428⟩⟩,⟨⟨Z754,Z4654,Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5361 u90 90) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6174,Z2560,Z2560⟩,⟨Z3651,(R (R Z7135 u28 28) u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7156 u116 116),(R u1 Z5 1)⟩,⟨Z778,(R Z4667 u124 124),Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z5367 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u54 54),Z6187,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z164,Z3863,Z7500,Z164⟩,⟨(R Z967 u84 84),Z4848,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R Z2877 u117 117),Z6490,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4188 u84 84),(R Z7742 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R Z5137 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2102 57),Z5693,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3228,Z6758,Z3228,Z3228⟩⟩,⟨⟨(R u108 Z582 108),(R Z4463 u124 124),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z5253,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5845 u124 124),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z7231,(R u65 Z24 65)⟩,⟨Z811,(R Z4704 u124 124),Z811,Z811⟩,⟨Z1741,(R Z5396 u90 90),Z1741,Z1741⟩,⟨Z2638,Z6262,Z2638,Z2638⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R Z7586 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4896 u124 124),Z1023,Z1023⟩,⟨Z1924,(R Z5596 u124 124),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z6546 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4263 u90 90),(R Z7801 u116 116),(R u65 Z427 65)⟩,⟨Z1235,(R Z5166 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2166 108),Z5731,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3294 126),Z6787,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4507 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1579 u29 29),(R Z5288 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2427 u43 43),(R Z5947 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,Z6910,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7276 u116 116),(R u1 Z40 1)⟩,⟨Z864,(R Z4763 u84 84),Z864,Z864⟩,⟨Z1763,Z5437,Z1763,Z1763⟩,⟨Z2670,Z6354,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),Z4018,(R Z7632 u116 116),(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R (R Z5077 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5630 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6642,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4306 u90 90) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1353,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1353,Z1353⟩,⟨(R u107 Z2232 107),Z5768,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,Z6817,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z696 78),Z4564,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1598,(R Z5315 u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6022 u116 116),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3563,(R Z6998 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3821,Z7404,Z88⟩,⟨(R Z915 u90 90),(R Z4794 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R Z5462 u124 124),Z1818,Z1818⟩,⟨(R Z2743 u54 54),(R Z6411 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4139 u84 84),(R Z7694 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5115 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5664,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6728,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z540,(R Z4362 u124 124),Z540,Z540⟩,⟨Z1379,Z5210,Z1379,Z1379⟩,⟨(R Z2316 u46 46),(R Z5819 u117 117),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R (R Z6846 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,(R Z5347 u90 90),Z1652,Z1652⟩,⟨(R u57 Z2516 57),Z6098,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,Z7096,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z7172 u116 116),(R u1 Z12 1)⟩,⟨(R u78 Z785 78),Z4675,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1713,(R Z5374 u90 90),Z1713,Z1713⟩,⟨(R Z2611 u118 118),Z6198,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z188 u84 84),Z3873,(R Z7520 u116 116),(R Z188 u84 84)⟩,⟨Z973,(R Z4864 u117 117),Z973,Z973⟩,⟨Z1879,(R Z5495 u117 117),Z1879,Z1879⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6495 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4222,(R Z7748 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1196,(R Z5143 u84 84),Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R Z5700 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),Z6767,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4470,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u93 Z1490 93),Z5260,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2391 126),(R Z5852 u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z6888,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7242,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z4716 u117 117) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5401 u90 90) u124 124),Z1749,Z1749⟩,⟨Z2656,Z6298,Z2656,Z2656⟩⟩,⟨⟨(R Z268 u14 14),Z3935,(R Z7590 u28 28),(R Z268 u14 14)⟩,⟨Z1046,(R (R Z5057 u84 84) u90 90),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),Z5607,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6570,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4282 u90 90),Z7820,Z440⟩,⟨(R u57 Z1251 57),(R Z5171 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2187,Z5742,Z2187,Z2187⟩,⟨Z3317,(R Z6796 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z637 93),Z4522,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1583 93),Z5293,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2431,Z5966,Z2431,Z2431⟩,⟨Z3519,(R Z6944 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7282,(R u1 Z44 1)⟩,⟨Z877,(R Z4768 u90 90),Z877,Z877⟩,⟨Z1771,Z5446,Z1771,Z1771⟩,⟨Z2680,Z6370,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),(R Z4034 u117 117),(R Z7645 u28 28),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5082 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4318,Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5195 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5773,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4571,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6038,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3569,Z7016,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R Z7442 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4805,Z919,Z919⟩,⟨Z1834,Z5467,Z1834,Z1834⟩,⟨Z2839,Z6438,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z333 71),(R Z4150 u84 84),Z7706,(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5121 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2069 104),(R Z5670 u124 124),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6738 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨Z1388,Z5215,Z1388,Z1388⟩,⟨Z2322,(R Z5824 u117 117),Z2322,Z2322⟩,⟨Z3413,Z6857,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R Z4642 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u94 94),(R Z5352 u90 90),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2530,Z6118,Z2530,Z2530⟩,⟨Z3632,(R Z7105 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z7200 u116 116),(R u1 Z16 1)⟩,⟨Z794,(R Z4688 u124 124),Z794,Z794⟩,⟨Z1724,(R (R Z5378 u90 90) u117 117),Z1724,Z1724⟩,⟨Z2620,(R Z6226 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R Z192 u84 84),Z3877,Z7551,(R Z192 u84 84)⟩,⟨Z980,(R Z4881 u124 124),Z980,Z980⟩,⟨Z1899,(R Z5501 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2938 57),Z6506,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4237 u117 117),(R Z7756 u28 28),(R u1 Z392 1)⟩,⟨Z1210,(R Z5149 u84 84),Z1210,Z1210⟩,⟨(R u121 Z2126 121),(R Z5707 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z6779,Z3257,Z3257⟩⟩,⟨⟨(R u108 Z592 108),Z4490,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5269,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2403,(R Z5859 u117 117),Z2403,Z2403⟩,⟨Z3471,Z6892,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7250 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4732 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z5407 u90 90),Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6314,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),(R Z3986 u90 90),(R Z7596 u28 28),(R u78 Z287 78)⟩,⟨(R u93 Z1054 93),(R Z5063 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 Z1954 104),Z5612,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2956 121),Z6599,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4290 u90 90),(R Z7832 u116 116),(R Z461 u14 14)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5176 u84 84) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5749 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z680 78),(R Z4540 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1588,(R Z5299 u117 117),Z1588,Z1588⟩,⟨(R u107 Z2440 107),Z5982,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3528,(R Z6969 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,Z7346,(R u65 Z64 65)⟩,⟨Z887,Z4778,Z887,Z887⟩,⟨(R Z1790 u43 43),(R Z5450 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2689 u56 56),(R Z6394 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4044 u124 124),Z7667,(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5087 u84 84) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5645 u124 124),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3022 57),Z6714,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,Z4325,Z522,Z522⟩,⟨Z1370,(R Z5200 u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5779 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3359,Z6831,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4584 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R (R Z5325 u90 90) u124 124),Z1637,Z1637⟩,⟨(R u108 Z2493 108),Z6058,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3575,(R Z7043 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R Z7452 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,Z4812,Z938,Z938⟩,⟨Z1848,Z5472,Z1848,Z1848⟩,⟨(R Z2848 u56 56),Z6450,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4168 u84 84),Z7717,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5127 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5682,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6745,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z574,Z4442,Z574,Z574⟩,⟨Z1392,(R Z5220 u124 124),Z1392,Z1392⟩,⟨(R Z2342 u125 125),Z5831,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,Z6863,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4648,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5357 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6138,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7130 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7217 u28 28),(R u65 Z20 65)⟩,⟨(R u78 Z798 78),(R Z4696 u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1732,(R Z5391 u90 90),Z1732,Z1732⟩,⟨Z2632,Z6247,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R Z7568 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,Z4889,Z989,Z989⟩,⟨(R Z1920 u117 117),(R Z5508 u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2942 57),Z6531,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4247 u124 124),(R Z7774 u116 116),(R u65 Z415 65)⟩,⟨(R u120 Z1223 120),(R (R Z5153 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5715 u124 124),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3261 u125 125),(R Z6783 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4498 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1560,(R Z5273 u117 117),Z1560,Z1560⟩,⟨Z2411,(R Z5868 u124 124),Z2411,Z2411⟩,⟨Z3500,Z6898,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7266,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4757 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1759,Z1759⟩,⟨(R Z2664 u116 116),Z6338,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4002,(R Z7616 u116 116),(R u78 Z291 78)⟩,⟨Z1077,(R Z5072 u84 84),Z1077,Z1077⟩,⟨(R u104 Z1965 104),Z5625,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2963 121),(R Z6621 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4297 u90 90) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1312 u28 28),(R Z5182 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5763,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,Z6811,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z687 78),Z4560,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1592 93),(R (R Z5308 u117 117) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2451,Z5998,Z2451,Z2451⟩,⟨Z3545,Z6985,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R Z7359 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4788 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5456,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,Z6406,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4128 u84 84) u90 90),(R Z7688 u28 28),(R u71 Z325 71)⟩,⟨Z1129,(R Z5096 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5656,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3043 u43 43),(R Z6721 u28 28),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u107 Z529 107),Z4342,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1375,(R (R Z5204 u90 90) u117 117),Z1375,Z1375⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z5785 u117 117),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3376,(R Z6840 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4622,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,(R Z5342 u90 90),Z1642,Z1642⟩,⟨Z2507,Z6074,Z2507,Z2507⟩,⟨Z3611,(R Z7072 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z159,Z3859,Z7490,Z159⟩,⟨Z958,Z4842,Z958,Z958⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5484 u117 117),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u120 Z2857 120),Z6459,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4182 u84 84) u124 124),(R Z7738 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5132 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5687,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z6751,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z578,Z4452,Z578,Z578⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5243 u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2347 u125 125),Z5838,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,Z6871,Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4658 u117 117),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5362 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3656,(R Z7136 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z7157,(R u1 Z6 1)⟩,⟨(R Z779 u14 14),(R Z4668 u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6190,Z2596,Z2596⟩⟩,⟨⟨Z165,Z3864,(R Z7512 u28 28),Z165⟩,⟨(R Z968 u84 84),(R Z4857 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1873,(R Z5490 u117 117),Z1873,Z1873⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6491,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4189 u90 90),(R Z7745 u28 28),(R u71 Z366 71)⟩,⟨Z1182,(R Z5138 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5694 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,Z6761,Z3231,Z3231⟩⟩,⟨⟨Z584,(R Z4464 u124 124),Z584,Z584⟩,⟨(R u93 Z1484 93),(R Z5256 u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2386 126),Z5846,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7232,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4707,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5397 u90 90),Z1743,Z1743⟩,⟨Z2651,Z6270,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,Z7587,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1024,(R (R Z4899 u117 117) u124 124),Z1024,Z1024⟩,⟨Z1931,Z5597,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6558 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4266 u90 90),Z7802,(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5167 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2173 108),(R Z5736 u124 124),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6791 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4508 u124 124),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1580 93),(R Z5290 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2428 107),Z5954,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,Z6911,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7277,(R u1 Z41 1)⟩,⟨Z866,(R (R Z4764 u84 84) u117 117),Z866,Z866⟩,⟨Z1764,(R Z5439 u117 117),Z1764,Z1764⟩,⟨Z2674,(R Z6362 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),Z4022,(R Z7633 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5078 u84 84) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5631,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6645 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4307 u90 90) u124 124),Z493,Z493⟩,⟨Z1358,(R (R Z5189 u84 84) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2233 107),Z5769,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3339,Z6818,Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4566,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1604,(R Z5316 u90 90),Z1604,Z1604⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6026,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3564,(R (R Z6999 u28 28) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R Z7413 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4795 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z5463,Z1821,Z1821⟩,⟨(R Z2744 u54 54),Z6418,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4142 u84 84),(R (R Z7695 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5117 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5666,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z3059 121),(R Z6729 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,(R Z4363 u124 124),Z546,Z546⟩,⟨Z1381,Z5211,Z1381,Z1381⟩,⟨(R Z2318 u46 46),(R Z5821 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,(R Z6847 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4632,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1653 u94 94),(R (R Z5348 u90 90) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2518 57),Z6102,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z7097 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7177,(R u1 Z13 1)⟩,⟨(R u78 Z787 78),(R Z4679 u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1717,(R Z5375 u90 90),Z1717,Z1717⟩,⟨(R (R Z2612 u116 116) u118 118),Z6202,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z189,Z3874,(R Z7524 u28 28),Z189⟩,⟨Z974,(R Z4866 u124 124),Z974,Z974⟩,⟨Z1893,(R Z5497 u124 124),Z1893,Z1893⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6498,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4226,(R Z7751 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1203,(R (R Z5144 u84 84) u117 117),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5701,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3235 u64 64),(R Z6769 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u108 Z588 108),Z4474,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5261,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5855 u124 124),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3449,Z6889,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7247,(R u65 Z29 65)⟩,⟨(R u1 Z830 1),(R Z4719 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1750,(R Z5402 u90 90),Z1750,Z1750⟩,⟨Z2657,Z6302,Z2657,Z2657⟩⟩,⟨⟨(R Z269 u14 14),Z3955,(R Z7591 u28 28),(R Z269 u14 14)⟩,⟨(R Z1048 u29 29),(R Z5058 u84 84),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5609,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6574,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,(R Z4284 u90 90),(R Z7821 u116 116),Z450⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5172 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5745 u124 124),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z641 93),Z4526,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1584,(R Z5294 u117 117),Z1584,Z1584⟩,⟨(R u107 Z2433 107),Z5970,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3521,(R Z6961 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R Z7292 u116 116),(R u1 Z45 1)⟩,⟨Z879,Z4769,Z879,Z879⟩,⟨(R Z1787 u43 43),Z5447,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2681,Z6374,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),(R Z4036 u117 117),(R Z7649 u28 28),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5083 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5639 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3018,(R Z6702 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4321,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1365 u28 28),(R Z5196 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5775 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3353,Z6826,Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4575 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5321 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2488 104),Z6042,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3570,(R Z7020 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R Z7447 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z922,Z4807,Z922,Z922⟩,⟨(R (R Z1843 u40 40) u44 44),Z5468,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2840,(R Z6442 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z334,(R Z4160 u84 84),(R Z7710 u116 116),Z334⟩,⟨(R u7 Z1148 7),(R Z5122 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5671,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6740,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z557,Z4431,Z557,Z557⟩,⟨Z1389,Z5216,Z1389,Z1389⟩,⟨Z2325,(R Z5826 u124 124),Z2325,Z2325⟩,⟨Z3415,Z6860,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R Z4643 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u94 94),(R Z5353 u90 90),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),Z6122,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7126 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7208,(R u1 Z17 1)⟩,⟨(R u78 Z795 78),Z4691,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1726,(R (R Z5380 u90 90) u124 124),Z1726,Z1726⟩,⟨Z2623,Z6239,Z2623,Z2623⟩⟩,⟨⟨Z194,Z3878,Z7554,Z194⟩,⟨Z982,Z4883,Z982,Z982⟩,⟨Z1902,Z5502,Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6507,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4239 u117 117),(R (R Z7757 u28 28) u116 116),(R u1 Z395 1)⟩,⟨(R u120 Z1212 120),(R Z5150 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z5710,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3258 u125 125),Z6780,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z593,Z4491,Z593,Z593⟩,⟨(R (R u93 Z1499 93) u125 125),Z5270,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2404,(R Z5862 u124 124),Z2404,Z2404⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z7254 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4751 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R (R Z5408 u90 90) u117 117),Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z6318,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),(R Z3988 u90 90),Z7605,(R u78 Z288 78)⟩,⟨(R u93 Z1060 93),(R Z5065 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1957,(R Z5613 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4294 u90 90),(R Z7842 u116 116),(R Z462 u14 14)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5178 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5752 u124 124),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z682 78),(R Z4546 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1589,(R Z5301 u124 124),Z1589,Z1589⟩,⟨Z2441,Z5986,Z2441,Z2441⟩,⟨Z3530,(R Z6972 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,Z7352,(R u65 Z65 65)⟩,⟨Z888,(R Z4780 u117 117),Z888,Z888⟩,⟨(R Z1791 u43 43),(R Z5452 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2691 u56 56),Z6398,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4046,(R Z7671 u116 116),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5090 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z5646,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6716,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4327,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1372,(R Z5201 u90 90),Z1372,Z1372⟩,⟨(R u108 Z2279 108),(R Z5781 u124 124),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4585,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5326 u90 90),Z1638,Z1638⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6062 u28 28),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3579,Z7045,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3850,Z7461,Z141⟩,⟨Z940,(R Z4834 u117 117),Z940,Z940⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5481,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2849 u56 56),Z6451,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4170 u84 84),(R Z7733 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5128 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5683 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z575,Z4443,Z575,Z575⟩,⟨Z1393,Z5221,Z1393,Z1393⟩,⟨(R Z2344 u125 125),(R (R Z5833 u117 117) u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,Z6866,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4650,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5358 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6142,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7131 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7220,(R u65 Z21 65)⟩,⟨(R u78 Z799 78),(R Z4701 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1734,(R Z5392 u90 90),Z1734,Z1734⟩,⟨Z2634,Z6250,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,Z7571,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R Z4890 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1921 u117 117),Z5590,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2943 57),(R Z6534 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4248 u124 124),Z7776,(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),(R (R Z5155 u84 84) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5716,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3263 u125 125),Z6784,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4499 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1563,(R Z5275 u124 124),Z1563,Z1563⟩,⟨Z2415,(R (R Z5871 u117 117) u124 124),Z2415,Z2415⟩,⟨Z3501,(R Z6899 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7270 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4758 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R (R Z5414 u90 90) u117 117),Z1760,Z1760⟩,⟨Z2665,(R Z6342 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z293 78),Z4004,Z7617,(R u78 Z293 78)⟩,⟨Z1079,(R (R Z5073 u84 84) u90 90),Z1079,Z1079⟩,⟨(R Z1975 u118 118),Z5626,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6622 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4298 u90 90) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5183 u84 84) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z5764 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,Z6812,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z689 78),Z4561,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1594 93),(R Z5309 u117 117),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3546,(R Z6990 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3808,(R (R Z7360 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4791 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z5457,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2738,Z6407,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),(R Z4130 u84 84),(R Z7689 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5657,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3055 121),Z6723,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z531,Z4350,Z531,Z531⟩,⟨Z1376,(R (R Z5206 u90 90) u124 124),Z1376,Z1376⟩,⟨Z2295,(R Z5788 u124 124),Z2295,Z2295⟩,⟨Z3382,(R Z6841 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4626,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5344 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z6078,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7074,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z3860,(R Z7491 u28 28),Z161⟩,⟨Z961,Z4843,Z961,Z961⟩,⟨(R u104 Z1857 104),(R Z5486 u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2858 120),Z6462,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4183 u84 84) u124 124),(R (R Z7739 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5133 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z5689 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),(R Z6754 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4455 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z5245 u124 124),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R u126 Z2377 126),(R Z5839 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,(R Z6872 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z768,(R Z4659 u117 117),Z768,Z768⟩,⟨(R u65 Z1695 65),(R Z5363 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u54 54),Z6179,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3658,Z7145,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R Z7161 u116 116),(R u1 Z7 1)⟩,⟨(R Z780 u14 14),Z4670,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,(R (R Z5371 u90 90) u124 124),Z1706,Z1706⟩,⟨(R (R Z2607 u116 116) u118 118),Z6191,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z166,Z3866,Z7514,Z166⟩,⟨Z969,Z4858,Z969,Z969⟩,⟨Z1874,(R Z5492 u124 124),Z1874,Z1874⟩,⟨(R u120 Z2913 120),(R Z6493 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4191 u90 90),(R (R Z7746 u28 28) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1184,(R Z5141 u84 84),Z1184,Z1184⟩,⟨(R u121 Z2115 121),(R Z5696 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3232 u64 64),(R Z6762 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4466,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u93 Z1485 93),Z5257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2388 126),(R (R Z5848 u117 117) u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6886,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7238 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z4713 u117 117) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z5398 u90 90),Z1744,Z1744⟩,⟨Z2652,Z6291,Z2652,Z2652⟩⟩,⟨⟨Z247,Z3895,(R Z7588 u28 28),Z247⟩,⟨Z1030,(R Z4900 u117 117),Z1030,Z1030⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5604 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2948 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4274 u90 90),(R Z7815 u116 116),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R Z5168 u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2175 108),Z5737,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6793,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4510,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1581 93),Z5291,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2429,Z5958,Z2429,Z2429⟩,⟨Z3512,Z6935,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7280,(R u1 Z42 1)⟩,⟨Z869,(R (R Z4766 u84 84) u124 124),Z869,Z869⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨Z2675,(R Z6363 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z314 7),Z4026,Z7636,(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5080 u84 84) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5634 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6646 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z496,(R (R Z4308 u90 90) u124 124),Z496,Z496⟩,⟨(R Z1362 u28 28),(R (R Z5192 u84 84) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2241 107),(R Z5770 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,(R Z6819 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4567,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1606,(R Z5317 u90 90),Z1606,Z1606⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6030,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3566,Z7009,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,Z7416,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z4797 u90 90) u124 124),Z917,Z917⟩,⟨Z1822,Z5465,Z1822,Z1822⟩,⟨Z2825,Z6422,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R Z4144 u84 84),(R Z7696 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5119 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5667,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6735,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z547,(R Z4364 u124 124),Z547,Z547⟩,⟨Z1384,Z5212,Z1384,Z1384⟩,⟨(R Z2319 u46 46),Z5822,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,Z6848,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R Z4635 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u94 94),(R (R Z5350 u90 90) u124 124),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2524 57),Z6110,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,Z7100,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R Z7192 u28 28),(R u1 Z14 1)⟩,⟨Z790,(R Z4686 u124 124),Z790,Z790⟩,⟨Z1720,(R Z5376 u90 90),Z1720,Z1720⟩,⟨Z2613,Z6206,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R (R Z7529 u28 28) u116 116),(R Z190 u84 84)⟩,⟨Z976,Z4877,Z976,Z976⟩,⟨Z1894,Z5498,Z1894,Z1894⟩,⟨(R u57 Z2935 57),Z6499,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z387,Z4232,(R (R Z7752 u28 28) u116 116),Z387⟩,⟨(R Z1205 u56 56),(R (R Z5146 u84 84) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5703 u117 117) u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3246,Z6772,Z3246,Z3246⟩⟩,⟨⟨(R u108 Z590 108),Z4482,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5266 u124 124),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5856,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7248 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4730 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1752,(R (R Z5404 u90 90) u117 117),Z1752,Z1752⟩,⟨Z2658,Z6306,Z2658,Z2658⟩⟩,⟨⟨Z270,(R Z3978 u84 84),(R Z7594 u28 28),Z270⟩,⟨(R Z1049 u29 29),(R Z5060 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u104 Z1951 104),Z5610,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),Z6590,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z456,(R Z4286 u90 90),Z7822,Z456⟩,⟨(R u121 Z1276 121),(R Z5173 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5746,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3319,(R Z6804 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z644 93),Z4530,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1585,(R Z5296 u124 124),Z1585,Z1585⟩,⟨(R u107 Z2438 107),Z5974,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,Z6964,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R Z7322 u28 28),(R u65 Z62 65)⟩,⟨Z881,Z4776,Z881,Z881⟩,⟨Z1788,Z5448,Z1788,Z1788⟩,⟨Z2682,Z6378,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z318 71),(R Z4042 u124 124),(R (R Z7650 u28 28) u116 116),(R u71 Z318 71)⟩,⟨Z1108,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5641 u124 124),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3019 57),(R Z6710 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4322,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1366 u28 28),(R Z5197 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5777 u124 124),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3355,(R Z6829 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4582 u124 124),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5322 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u104 Z2489 104),Z6046,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3572,Z7021,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R Z7450 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R Z4809 u117 117),Z926,Z926⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5469 u117 117),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2842,Z6446,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4162 u84 84),Z7712,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5680,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6741,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4432,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1390,Z5217,Z1390,Z1390⟩,⟨Z2332,Z5827,Z2332,Z2332⟩,⟨Z3417,(R Z6861 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R Z4644 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5355 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6126,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7128 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7209,(R u1 Z18 1)⟩,⟨(R u78 Z796 78),(R Z4694 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1729,(R Z5381 u90 90),Z1729,Z1729⟩,⟨Z2629,Z6242,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R Z7564 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R Z4885 u117 117),Z983,Z983⟩,⟨Z1908,(R (R Z5504 u117 117) u124 124),Z1908,Z1908⟩,⟨(R u57 Z2940 57),Z6522,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4240 u117 117),(R (R Z7766 u28 28) u116 116),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),(R Z5151 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R Z3259 u125 125),Z6781,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨Z2405,(R (R Z5864 u117 117) u124 124),Z2405,Z2405⟩,⟨Z3489,Z6894,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7255 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4752 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R (R Z5410 u90 90) u124 124),Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z6322,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z289,Z3990,(R Z7610 u116 116),Z289⟩,⟨(R Z1072 u117 117),(R Z5066 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1961 104),(R Z5615 u124 124),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2961 121),Z6606,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4295 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5179 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5761,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3323,Z6809,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z683 78),(R Z4548 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1590 93),Z5302,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2444 107),(R Z5990 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3531,Z6975,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R Z7354 u28 28),(R u65 Z66 65)⟩,⟨Z897,(R Z4782 u124 124),Z897,Z897⟩,⟨(R u107 Z1793 107),Z5453,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2692 u56 56),Z6399,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4124 u84 84),Z7672,(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5092 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z5648 u117 117) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z6718,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z525,Z4330,Z525,Z525⟩,⟨Z1373,(R Z5202 u90 90),Z1373,Z1373⟩,⟨(R u108 Z2281 108),Z5782,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3373,(R Z6837 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4586,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,(R Z5340 u90 90),Z1639,Z1639⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6066,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3606,(R Z7051 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z155,Z3854,(R Z7466 u116 116),Z155⟩,⟨Z942,Z4838,Z942,Z942⟩,⟨(R u104 Z1851 104),Z5482,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2850 u56 56),(R Z6454 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4172 u84 84),(R Z7734 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5130 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2078 104),(R Z5685 u124 124),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z6748,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4447,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1426,Z5239,Z1426,Z1426⟩,⟨(R Z2345 u125 125),(R Z5834 u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,(R Z6867 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4651,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5359 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z6162 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,(R Z7134 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7226,(R u65 Z22 65)⟩,⟨(R u78 Z800 78),(R Z4702 u124 124),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1735,(R (R Z5393 u90 90) u117 117),Z1735,Z1735⟩,⟨Z2635,Z6251,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R Z7578 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z995 u28 28),(R Z4892 u124 124),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1922 u117 117),Z5592,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2944 57),(R Z6538 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4252,Z7797,(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),(R Z5156 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2161 u46 46),(R Z5728 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6785,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4505 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1571,Z5276,Z1571,Z1571⟩,⟨Z2417,(R Z5915 u28 28),Z2417,Z2417⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z7272,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4760 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R (R Z5417 u90 90) u124 124),Z1761,Z1761⟩,⟨Z2668,Z6346,Z2668,Z2668⟩⟩,⟨⟨Z296,Z4006,(R Z7621 u116 116),Z296⟩,⟨Z1082,(R (R Z5075 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1977,Z5627,Z1977,Z1977⟩,⟨Z2965,Z6626,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4299 u90 90) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1341,(R (R Z5185 u84 84) u124 124),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z5766 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3331,Z6815,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z691 78),Z4562,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1595 93),(R Z5312 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6006,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3547,(R Z6992 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,Z7377,(R u65 Z70 65)⟩,⟨(R Z913 u84 84),(R Z4792 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1808 107),Z5459,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2740 u54 54),(R Z6409 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4131 u84 84),(R Z7690 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5100 u84 84) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5659 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6724,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4352,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1377,(R Z5207 u90 90),Z1377,Z1377⟩,⟨Z2310,Z5817,Z2310,Z2310⟩,⟨Z3384,(R Z6842 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R Z5345 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,Z7075,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z7498,Z162⟩,⟨(R Z964 u84 84),Z4844,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1859 108),Z5487,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2859 120),Z6466,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4184 u84 84) u124 124),(R Z7740 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),(R Z5691 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6756,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z580,(R Z4456 u117 117),Z580,Z580⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5250,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2380 126),(R Z5841 u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3434,(R Z6881 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z776,(R Z4665 u124 124),Z776,Z776⟩,⟨(R u65 Z1698 65),(R Z5365 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u54 54),Z6182,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3661,(R Z7150 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39853 ok39853)
