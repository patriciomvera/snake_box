import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s12245 : Store4 := (node (node (node (node (node (lf 286725) (lf 12765570287955625000986) (lf 125355869110316) (lf 138002668585002)) (node (lf 14765260957) (lf 7315497005) (lf 1026938369496236056) (lf 12348637196)) (node (lf 7449600047) (lf 210014640521278) (lf 7822338316140471222316) (lf 118759604600920)) (node (lf 58829174317131) (lf 3252619) (lf 137999715434504) (lf 58829174317131))) (node (node (lf 42334217707533) (lf 6376087639) (lf 14362001466) (lf 138001460576318)) (node (lf 1351717) (lf 974965) (lf 774704904928591900) (lf 855766396733440022)) (node (lf 105015777091735) (lf 3293455) (lf 100062672142390) (lf 105015777091735)) (node (lf 129757137707204) (lf 3539325) (lf 16844931084) (lf 129757137707204))) (node (node (lf 1220629) (lf 1876069) (lf 125358553464916) (lf 2818670600)) (node (lf 26940786663433) (lf 958565) (lf 9150620974244193681436) (lf 792723697592205338)) (node (lf 34638576148511) (lf 3424567) (lf 7114276922) (lf 34638576148511)) (node (lf 102762974726248130400632852) (lf 737304) (lf 7852081178) (lf 102762974726248130400632852))) (node (node (lf 50031738707987) (lf 66527500738633) (lf 94560953106456) (lf 82468338319372)) (node (lf 59926403964941) (lf 1693419988130267224) (lf 1026932871938015272) (lf 90166933143588)) (node (lf 117111747322053) (lf 3490139) (lf 9150548947436481200212) (lf 117111747322053)) (node (lf 5973385241) (lf 11543085096) (lf 137999447556128) (lf 5973385241)))) (node (node (node (lf 548899) (lf 6241869909) (lf 109963377180726) (lf 138001058758704)) (node (lf 2080595991) (lf 15906676941) (lf 774704900767809564) (lf 675621309711040532)) (node (lf 1450157) (lf 3227907) (lf 9150503889449974857772) (lf 6980091978)) (node (lf 12175256455500821782594) (lf 3449251) (lf 16845832200) (lf 12175256455500821782594))) (node (node (lf 253969) (lf 6376087583) (lf 868410) (lf 138001460822078)) (node (lf 30239321546787) (lf 679987) (lf 85767947239452) (lf 101165136691222)) (node (lf 16711622839) (lf 3195163) (lf 9150548930943806783542) (lf 16711622839)) (node (lf 7449731147) (lf 3441023) (lf 137998641610772) (lf 7449731147))) (node (node (lf 47832447000599) (lf 129757741859012) (lf 14362165334) (lf 104457765601288)) (node (lf 57727112224777) (lf 8121147447) (lf 94564040146984) (lf 12348375066)) (node (lf 12819308721) (lf 3506491) (lf 9150539933640156676168) (lf 12819308721)) (node (lf 972894631594852500) (lf 10469310492) (lf 138001460477978) (lf 972894631594852500))) (node (node (lf 10404369013426501148690) (lf 59930565173291) (lf 963864884028997656) (lf 2818785292)) (node (lf 11812577444) (lf 16711876792) (lf 7114276904) (lf 101166210433062)) (node (lf 116561924391109) (lf 3514795) (lf 9150611998930776129622) (lf 116561924391109)) (node (lf 5973286937) (lf 13690830888) (lf 1130500274633703462) (lf 5973286937)))) (node (node (node (lf 73735) (lf 761933) (lf 12214550582) (lf 138000521297968)) (node (lf 6375858207) (lf 7449960527) (lf 1026906483658653724) (lf 855765297221812244)) (node (lf 12349489316) (lf 3514795) (lf 1026915279752085548) (lf 12349489316)) (node (lf 44535388921925) (lf 3187075) (lf 16845094920) (lf 44535388921925))) (node (node (lf 1140957193) (lf 1585318752055590944) (lf 13422641224) (lf 16845176906)) (node (lf 88859811120685952419553286) (lf 2023635) (lf 918820093004709916) (lf 792721498568917018)) (node (lf 11584834534455804051498) (lf 3162407) (lf 109957203165242) (lf 11584834534455804051498)) (node (lf 14027432137) (lf 327704) (lf 137998775959574) (lf 14027432137))) (node (node (lf 1491095) (lf 1892455) (lf 136347495645191) (lf 96760244813832)) (node (lf 10994520702001000833058) (lf 16712130791) (lf 1116987273641295912) (lf 12348801050)) (node (lf 12752191648) (lf 3375445) (lf 112157300310092) (lf 12752191648)) (node (lf 1777753) (lf 109961632350236) (lf 16845094938) (lf 1777753))) (node (node (lf 15944730714125) (lf 13355938164705535475786) (lf 117653516009496) (lf 87963749056524)) (node (lf 3288719403) (lf 2056413) (lf 8412535047308448284716) (lf 12348882986)) (node (lf 1884360) (lf 3424615) (lf 1117018059967381604) (lf 1884360)) (node (lf 136903762043093) (lf 868392) (lf 1130517866820010022) (lf 136903762043093)))) (node (node (node (lf 40134926082057) (lf 14832804045) (lf 136351656640566) (lf 16845832286)) (node (lf 1319068) (lf 15973843152) (lf 6715389547731715719196) (lf 7969714097152671875092)) (node (lf 34638307581975) (lf 3244301) (lf 9150611975841031946284) (lf 34638307581975)) (node (lf 1062970472298815684) (lf 3416479) (lf 16844668940) (lf 1062970472298815684))) (node (node (lf 3288604689) (lf 7181475939) (lf 13691076684) (lf 1130534362850115672)) (node (lf 15436529831) (lf 1859795) (lf 1035913683048022044) (lf 972865486348091418)) (node (lf 4094124061) (lf 3195179) (lf 117653784674362) (lf 4094124061)) (node (lf 5704933395) (lf 13422362648) (lf 1130534358420930582) (lf 5704933395))) (node (node (lf 10330573015638421454868) (lf 1108016365720846502) (lf 136354877866086) (lf 81366679191564)) (node (lf 33538393350187) (lf 16577650871) (lf 116553870164008) (lf 7010510435711887654948)) (node (lf 55531042021443) (lf 3490133) (lf 1035940071595622476) (lf 55531042021443)) (node (lf 5973401625) (lf 10469720092) (lf 137999447048224) (lf 5973401625))) (node (node (lf 85837127663781805736230924) (lf 7315742797) (lf 963886874261880856) (lf 90162772344844)) (node (lf 3154468903) (lf 7986733119) (lf 94564040261676) (lf 104465953275966)) (node (lf 48933703852041) (lf 3457387) (lf 137998641561608) (lf 48933703852041)) (node (lf 136354006204616) (lf 112161729380396) (lf 138000520839210) (lf 136354006204616))))) (node (node (node (node (lf 548869) (lf 12765561280206010400794) (lf 11543593004) (lf 16845094954)) (node (lf 14765236372) (lf 1941733) (lf 117654858416152) (lf 12348801036)) (node (lf 1450033) (lf 210014103650366) (lf 8412634126500250615852) (lf 118759604682840)) (node (lf 58829040083011) (lf 3375481) (lf 137999849668616) (lf 58829040083011))) (node (node (lf 42334217674757) (lf 778331) (lf 737338) (lf 1130517868430622782)) (node (lf 55528357437477) (lf 974947) (lf 9150359765465805717532) (lf 738672805079711766)) (node (lf 105015642742935) (lf 3227927) (lf 918834386655871030) (lf 105015642742935)) (node (lf 5436465227) (lf 3359103) (lf 138002668584972) (lf 5436465227))) (node (node (lf 46731190542357) (lf 107598678076773038304280644) (lf 14227947604) (lf 82466190835720)) (node (lf 57727649128487) (lf 958549) (lf 94561892663336) (lf 855774093314916378)) (node (lf 4228341815) (lf 3522871) (lf 136347495645242) (lf 4228341815)) (node (lf 102762974726248130400518164) (lf 15301640216) (lf 16844668954) (lf 102762974726248130400518164))) (node (node (lf 10404224882845128286226) (lf 66527500738601) (lf 94561892663320) (lf 87963077918732)) (node (lf 26941055082509) (lf 16712122584) (lf 1117004865827602472) (lf 7010555471708161441828)) (node (lf 125907840344261) (lf 3408225) (lf 1117009263874228308) (lf 125907840344261)) (node (lf 66526426865737) (lf 12214255656) (lf 1130534359092019232) (lf 66526426865737)))) (node (node (node (lf 9518817198302440767492) (lf 6241869901) (lf 112162400469046) (lf 1130507971886301232)) (node (lf 4228112411) (lf 15906676909) (lf 85765799608348) (lf 720657306387431444)) (node (lf 3959873587) (lf 3252619) (lf 8486457131592242069548) (lf 118754235891800)) (node (lf 12175328513094859710530) (lf 3473785) (lf 138001460477960) (lf 12175328513094859710530))) (node (node (lf 385055) (lf 6376005665) (lf 16643981370) (lf 1130534361105285182)) (node (lf 56628540153895) (lf 13651122103079349665842) (lf 85769020981276) (lf 101165136936982)) (node (lf 2039993) (lf 3490077) (lf 1026920777310224438) (lf 2039993)) (node (lf 7449862223) (lf 3506559) (lf 1130491477332590612) (lf 7449862223))) (node (node (lf 84022336846697872777953286) (lf 129757741858980) (lf 136353804124246) (lf 87963749056520)) (node (lf 57727649128457) (lf 974951) (lf 1026915279751708712) (lf 104457765732378)) (node (lf 12819308705) (lf 3522875) (lf 8412670172889455689804) (lf 12819308705)) (node (lf 990909030104334484) (lf 94568469331996) (lf 16844931098) (lf 990909030104334484))) (node (node (lf 1286173) (lf 59930564976683) (lf 94564040146968) (lf 12348243980)) (node (lf 129754184655012) (lf 761917) (lf 136347495645224) (lf 101166210678822)) (node (lf 125358554284229) (lf 3391845) (lf 125351439925338) (lf 125358554284229)) (node (lf 8120901657) (lf 14227767336) (lf 138001058676774) (lf 8120901657)))) (node (node (node (lf 188423) (lf 761885) (lf 125356540198966) (lf 1130534360165761072)) (node (lf 1318945) (lf 1958118) (lf 1035913683047612444) (lf 972858889278275604)) (node (lf 12349489300) (lf 3547567) (lf 94565114265644) (lf 12349489300)) (node (lf 44535388921869) (lf 3219847) (lf 137998641561612) (lf 44535388921869))) (node (node (lf 2214731785) (lf 1585317652275527712) (lf 116561923440716) (lf 138004682096714)) (node (lf 88859811120685952352403462) (lf 2023603) (lf 9150503880653881835548) (lf 101165807435802)) (node (lf 11584834534455804051482) (lf 3227943) (lf 1035940071326974010) (lf 11584834534455804051482)) (node (lf 14027423944) (lf 11543085080) (lf 1130507970141470742) (lf 14027423944))) (node (node (lf 1753239) (lf 108203214782563847118798886) (lf 16643981402) (lf 12348375048)) (node (lf 10994736881380318609451) (lf 16712130775) (lf 100061598367784) (lf 12348882970)) (node (lf 12752126112) (lf 3391829) (lf 1117004865827717196) (lf 12752126112)) (node (lf 5973401685) (lf 112160655638556) (lf 16845176858) (lf 5973401685))) (node (node (lf 18143888187405) (lf 13355929156955920744490) (lf 6040272920) (lf 855771894291628044)) (node (lf 3288719399) (lf 1941725) (lf 819749697295401004) (lf 104458571202602)) (node (lf 1884374) (lf 3457383) (lf 138000521404464) (lf 1884374)) (node (lf 136903762043081) (lf 16643981352) (lf 137999850127398) (lf 136903762043081)))) (node (node (node (lf 79791760533807327459983364) (lf 14832803997) (lf 13422362682) (lf 16845832296)) (node (lf 2886000675) (lf 15973843120) (lf 774704901707366428) (lf 720658405899059222)) (node (lf 11437512784544503578662) (lf 3162383) (lf 1035922479409578028) (lf 11437512784544503578662)) (node (lf 120960239378628) (lf 3441021) (lf 138000520839180) (lf 120960239378628))) (node (node (lf 1812127763) (lf 7181492323) (lf 136353133035596) (lf 16845176926)) (node (lf 15436529831) (lf 1859763) (lf 85769021243420) (lf 87967238717466)) (node (lf 4094009373) (lf 3457325) (lf 1117010363385823290) (lf 4094009373)) (node (lf 6107619411) (lf 13690830872) (lf 137999446966298) (lf 6107619411))) (node (node (lf 10330573015638421438472) (lf 66527500755045) (lf 16643981418) (lf 855765297221763084)) (node (lf 26941055131661) (lf 2039929) (lf 6040272936) (lf 792723697592254500)) (node (lf 46734412161093) (lf 3359067) (lf 1117004865827848268) (lf 46734412161093)) (node (lf 66526426882073) (lf 125354795368476) (lf 138001058627616) (lf 66526426882073))) (node (node (lf 121506840682645) (lf 7315742765) (lf 1026937269984591896) (lf 91264431472652)) (node (lf 4228243499) (lf 7449862207) (lf 94565114003500) (lf 104465953439806)) (node (lf 57729796874249) (lf 3482023) (lf 137998775795720) (lf 57729796874249)) (node (lf 52232909840411) (lf 116559775957036) (lf 16845832234) (lf 52232909840411))))) (node (node (node (node (lf 286739) (lf 1810525) (lf 136350985551916) (lf 16845176874)) (node (lf 2214846491) (lf 1941709) (lf 1117010363385823256) (lf 12348882956)) (node (lf 11215841098488869093392) (lf 3187075) (lf 8486421102795223040044) (lf 130854232637534)) (node (lf 58829979623499) (lf 3408249) (lf 16844668936) (lf 58829979623499))) (node (node (lf 42334217805837) (lf 778327) (lf 15301640250) (lf 1130522266477199422)) (node (lf 15369347237) (lf 974931) (lf 819740900128636956) (lf 101165136429078)) (node (lf 9076626847213796245654) (lf 3424537) (lf 8486457137089800208438) (lf 9076626847213796245654)) (node (lf 6376005711) (lf 3383707) (lf 16845094924) (lf 6376005711))) (node (node (lf 14295474325) (lf 107598678076773038304280612) (lf 136353669906516) (lf 90162369609736)) (node (lf 57727112241161) (lf 991351) (lf 918828887084204072) (lf 91262283989018)) (node (lf 4228341791) (lf 3359035) (lf 1117018059967332410) (lf 4228341791)) (node (lf 990910679573217476) (lf 868376) (lf 138000520839194) (lf 990910679573217476))) (node (node (lf 10404368998033204142098) (lf 66527500509225) (lf 900814488306286616) (lf 90162369609740)) (node (lf 90673421238059478307651620) (lf 16712122552) (lf 1026937269984591912) (lf 91264431505446)) (node (lf 125908377215173) (lf 3440993) (lf 9150611997831264501844) (lf 125908377215173)) (node (lf 66526426865689) (lf 475176) (lf 1130494776941264932) (lf 66526426865689)))) (node (node (node (lf 872488965) (lf 6241869853) (lf 116560447045686) (lf 138000521052208)) (node (lf 6375596059) (lf 1957999) (lf 918820090991149084) (lf 747678904554307604)) (node (lf 1499315) (lf 3318163) (lf 954857686116761644) (lf 1499315)) (node (lf 12175328519692063694914) (lf 3506553) (lf 16844931080) (lf 12175328519692063694914))) (node (node (lf 647215) (lf 1585318752055656528) (lf 13422510152) (lf 138002668585034)) (node (lf 88858040197222780681601030) (lf 2056439) (lf 1116978477548388380) (lf 747685501624123418)) (node (lf 34638710399003) (lf 3522845) (lf 1026920777712959542) (lf 34638710399003)) (node (lf 1712209) (lf 10469212167) (lf 1130494775867523092) (lf 1712209))) (node (node (lf 84023517438318590189256710) (lf 1062975421309026468) (lf 15301640282) (lf 855774093314916360)) (node (lf 10920940892388331929636) (lf 974935) (lf 1035922479140667432) (lf 4966400026)) (node (lf 12819243169) (lf 3547567) (lf 954875278302806092) (lf 12819243169)) (node (lf 1761367) (lf 100066027552796) (lf 138002668584986) (lf 1761367))) (node (node (lf 18143888236565) (lf 61030076604459) (lf 94565113888792) (lf 104457765601292)) (node (lf 15839133869) (lf 1711431637323710524) (lf 819749694074175532) (lf 12348637226)) (node (lf 15503909065) (lf 3424613) (lf 1117018059967332442) (lf 15503909065)) (node (lf 66526426767385) (lf 737320) (lf 1130507971215212582) (lf 66526426767385)))) (node (node (node (lf 319495) (lf 6241820701) (lf 126456051843126) (lf 16845832266)) (node (lf 2214830105) (lf 16040730801) (lf 85769020833820) (lf 720657307058569236)) (node (lf 11946721428) (lf 3178761) (lf 1116987273641672748) (lf 11946721428)) (node (lf 59928551710789) (lf 3375485) (lf 16844537868) (lf 59928551710789))) (node (node (lf 3288473609) (lf 1859683) (lf 13690945612) (lf 138002668699728)) (node (lf 1491111) (lf 2056419) (lf 9150548916650155622428) (lf 855771894291628058)) (node (lf 11584825526706189451290) (lf 3309863) (lf 112157300195386) (lf 11584825526706189451290)) (node (lf 5839167571) (lf 12214255640) (lf 137998776221718) (lf 5839167571))) (node (node (lf 18143619768341) (lf 13208400238713586335782) (lf 15301689444) (lf 104457765732360)) (node (lf 10994736881380318601250) (lf 16712130743) (lf 1116992771199516712) (lf 738678302637850656)) (node (lf 12349472928) (lf 3424597) (lf 1026932872340865100) (lf 12349472928)) (node (lf 66526426882133) (lf 116558702215196) (lf 138004682096666) (lf 66526426882133))) (node (node (lf 85837127663781805736280084) (lf 1941613) (lf 954873077803057176) (lf 87965896540172)) (node (lf 4228259887) (lf 16779149532) (lf 9150404810258172526636) (lf 6980091946)) (node (lf 1646665) (lf 3359083) (lf 16845283422) (lf 1646665)) (node (lf 136903762026697) (lf 100067101294636) (lf 137999850209318) (lf 136903762026697)))) (node (node (node (lf 79791760605864921497911300) (lf 14832738461) (lf 13690830906) (lf 138004682702958)) (node (lf 3422904355) (lf 130857723101360) (lf 7527046286976412385308) (lf 738672804676976662)) (node (lf 11437512784544503578646) (lf 3211535) (lf 1116987273641803820) (lf 11437512784544503578646)) (node (lf 129756332400836) (lf 3473789) (lf 16845832204) (lf 129756332400836))) (node (node (lf 3422773267) (lf 15504023779) (lf 117661971955796) (lf 138004682096734)) (node (lf 26940786663461) (lf 1126035161941164210) (lf 1116978477548650524) (lf 747687700647411738)) (node (lf 1564735) (lf 3522861) (lf 125351037190202) (lf 1564735)) (node (lf 14430150867) (lf 14227767320) (lf 137999715434522) (lf 14430150867))) (node (node (lf 50031738724379) (lf 57731273498665) (lf 774704900767711256) (lf 972858889278226444)) (node (lf 24741897609229) (lf 1693419988264583272) (lf 125351036928040) (lf 855774093314965540)) (node (lf 55531042086981) (lf 3391835) (lf 963886874530332756) (lf 55531042086981)) (node (lf 5973385289) (lf 10469851164) (lf 137999447310368) (lf 5973385289))) (node (node (lf 10738704532) (lf 7315693645) (lf 1117009263874179096) (lf 12348375052)) (node (lf 4228243495) (lf 210014640652382) (lf 1116987273641410604) (lf 936856486981271620)) (node (lf 14027399365) (lf 3359091) (lf 16844537864) (lf 14027399365)) (node (lf 50033349713947) (lf 117659287601196) (lf 138001460477994) (lf 50033349713947))))) (node (node (node (node (lf 548883) (lf 761947) (lf 12214288438) (lf 138004682096682)) (node (lf 2214846487) (lf 1941677) (lf 136347495645208) (lf 104458571202572)) (node (lf 1369121227842846736) (lf 3195139) (lf 918828889097732140) (lf 130854232637544)) (node (lf 58829979607107) (lf 3424633) (lf 138000520839176) (lf 58829979607107))) (node (node (lf 9887797121270329483268) (lf 6376087639) (lf 15435874362) (lf 138001460740158)) (node (lf 15302230181) (lf 811091) (lf 9150404801462079504412) (lf 82468338483222)) (node (lf 1515703) (lf 3162395) (lf 963870382929657910) (lf 1515703)) (node (lf 6375989323) (lf 3408255) (lf 16845176844) (lf 6375989323))) (node (node (lf 14228357269) (lf 107598678076771388835266596) (lf 14362034262) (lf 2818785288)) (node (lf 26940786647049) (lf 8121147495) (lf 954857684640038952) (lf 96760244813850)) (node (lf 1564854) (lf 3391803) (lf 126450951569466) (lf 1564854)) (node (lf 990910679573217428) (lf 16643981336) (lf 16845832218) (lf 990910679573217428))) (node (node (lf 10404369013426501156891) (lf 59930565173323) (lf 954857684640038936) (lf 91262015455244)) (node (lf 90673421238057828838834188) (lf 136905708208312) (lf 116555346772008) (lf 91266444771366)) (node (lf 125908377247941) (lf 3490145) (lf 1117010363385856086) (lf 125908377247941)) (node (lf 8120901705) (lf 13422362664) (lf 137999849701414) (lf 8120901705)))) (node (node (node (lf 4630585349) (lf 761941) (lf 117659958689846) (lf 138000521216048)) (node (lf 6375596055) (lf 7449960551) (lf 85767947091996) (lf 81366679240724)) (node (lf 12416491669) (lf 3449251) (lf 9150548925446248644652) (lf 12416491669)) (node (lf 1679437) (lf 3539321) (lf 138003205521416) (lf 1679437))) (node (node (lf 9961593105864873607174) (lf 1585318752055656480) (lf 125357748158536) (lf 16845094986)) (node (lf 88859811084653856798556166) (lf 2023651) (lf 918820091930968092) (lf 87963749056538)) (node (lf 34638576050203) (lf 3244321) (lf 9150611981338590085174) (lf 34638576050203)) (node (lf 5436448841) (lf 10469212184) (lf 1130494776001740822) (lf 5436448841))) (node (node (lf 84023517546408279781031942) (lf 129757741613220) (lf 868442) (lf 91262283989000)) (node (lf 58827831877675) (lf 974903) (lf 94565113888808) (lf 114354578341914)) (node (lf 12416589985) (lf 3195211) (lf 1026932871938129996) (lf 12416589985)) (node (lf 14564384919) (lf 10469457948) (lf 7852507162) (lf 14564384919))) (node (node (lf 18143888236557) (lf 58830516477995) (lf 1116987273641295896) (lf 118753161592844)) (node (lf 15839109284) (lf 2056429) (lf 7527091331768779194412) (lf 12348801066)) (node (lf 1753288) (lf 3457381) (lf 136347495776346) (lf 1753288)) (node (lf 119311441764553) (lf 15301640232) (lf 137999849963558) (lf 119311441764553)))) (node (node (node (lf 22541666230281) (lf 6241755165) (lf 12214681654) (lf 138002669437008)) (node (lf 10625473221738958618640) (lf 15906513073) (lf 1116978477548240924) (lf 7010483405318030360596)) (node (lf 1499191) (lf 3178765) (lf 1026915280154820652) (lf 1499191)) (node (lf 44535388872717) (lf 3391869) (lf 137999446966284) (lf 44535388872717))) (node (node (lf 5435957257) (lf 6913040483) (lf 125358016593996) (lf 138002668781648)) (node (lf 1884327) (lf 2056371) (lf 1026906483659063324) (lf 87965896540186)) (node (lf 4094124077) (lf 3457321) (lf 1035944469373550650) (lf 4094124077)) (node (lf 6107603027) (lf 475160) (lf 137998776385558) (lf 6107603027))) (node (node (lf 18143619768329) (lf 16040911015) (lf 136354743648356) (lf 12348882952)) (node (lf 1417261) (lf 16577781975) (lf 112155286781992) (lf 747687700915863588)) (node (lf 1613893) (lf 3473749) (lf 9150611993433217990732) (lf 1613893)) (node (lf 8120901719) (lf 117658213859356) (lf 1130494776672829472) (lf 8120901719))) (node (node (lf 85837127663780156267462668) (lf 7315742821) (lf 1117002666804314136) (lf 972865486348091404)) (node (lf 7449485359) (lf 7986864191) (lf 918828887084318764) (lf 101166881685552)) (node (lf 57729259970569) (lf 3391851) (lf 16844423176) (lf 57729259970569)) (node (lf 136354006221012) (lf 11543199788) (lf 1130534359494672422) (lf 136354006221012)))) (node (node (node (lf 24740957921293) (lf 121510263619740) (lf 14227767354) (lf 1130511271360757822)) (node (lf 6644129827) (lf 15839396016) (lf 774704903854850076) (lf 82466190868502)) (node (lf 105015777091751) (lf 3244303) (lf 100061598400566) (lf 105015777091751)) (node (lf 129757137731789) (lf 3506557) (lf 138001460477964) (lf 129757137731789))) (node (node (lf 5570256915) (lf 15436906723) (lf 14227816532) (lf 1744928776)) (node (lf 22542605918217) (lf 991349) (lf 9150611967044938924060) (lf 90162772344858)) (node (lf 34638576148527) (lf 3178801) (lf 126450683035706) (lf 34638576148527)) (node (lf 102762974726248130400632900) (lf 14362001432) (lf 137999849668634) (lf 102762974726248130400632900))) (node (node (lf 50031738740763) (lf 66527500754985) (lf 963856087935844376) (lf 82465117093900)) (node (lf 33538124898317) (lf 1693419988264583256) (lf 7114014760) (lf 90164919877668)) (node (lf 55531042021381) (lf 3440987) (lf 8412679184486756958292) (lf 55531042021381)) (node (lf 8120901717) (lf 136349911810076) (lf 137999447474208) (lf 8120901717))) (node (node (lf 120957017759892) (lf 7315693613) (lf 117653784674328) (lf 4966400012)) (node (lf 7449468967) (lf 210014640652350) (lf 7822320301741961707564) (lf 12348883018)) (node (lf 14564270277) (lf 3391859) (lf 137999446966280) (lf 14564270277)) (node (lf 12765570287955625001034) (lf 11543461932) (lf 16844931114) (lf 12765570287955625001034))))))
set_option maxRecDepth 524288 in
private def p12245 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xba032c005063a0e4c194822b00ca175c0358098831b0024045801101fa00bc057831d018a0e4c31883290672061c3024101831a17f2001c01100060d1c00e40d3831a034a059c251028602ca07fc5f305f617da00dc31d07260ca418d8391062a022c00280110006001c00d806900ca04bc2fd814f012a176207bc63d0456178a06ac02f0e72013204ec0f701fe17a2031c01104a215e4057406180220a4c14a8251066218da02fc0f501fa17a2002c223000a00c42d2400580c2088c31e862f03520014313860304da017c2f985bd0b39017e03082230c7a16f430780c10e8a017c26f400580c2088c31e81a90022022c080802f063a0e4c1948339069e180c136812f013a03540028062810b0c2c2f54027866a18aa006c00d004d0186042822300c20a54307863b01960f92042c2230c6a00dc008860306fa00ac0458733010a189c2ef8147029a045c091860f0be602b606080ac86fb0a4c12882230c5e068c01b801100fe17cc31d80f901360cc606280ae815b0cc40564353806a00c42cd41fb85de0a7a030c05d00c20df40fd85b70a72189c0a381170b521cfa0fdc35303f60df4030805d0b6a18840a381170b5217740a5861486fb0df429c86270242186229cc12f0c050df61a981fb0c42048430a4353825e0df217bc2250a7107f62dc862b007604bc034418b85f60d4a069c2fb0c5d0276106812f04da07ec0fe818701a603540c5857505ee04ec04e45b58b6e07ec2da437d8bfe07ec301409f8b56181a04ec09f013a0a041be410586ba04142ea418d84da06322dec1490c3116be09d837c830f03ec0978007001201a40c380d48b5b0bec30745ab85f6180a2d4c0570095165e0d1862e8b27170c04d80ae8b23069c2e545838b0603fc08085ec8b0717dc07e862a8aff06a4317457b85f617f2186c26d0a8102be18680ae86ff09b42fe43318662041a0e5c04503950aae1cc837f055515e606084cd818a184222ec2590b890dde07d80f10c150d4e136862e835706ac31940b18e6e02c21a3c0c50c510cde0d38620860f002c0178377060d08062fc812f0c1506ee10381bb04420802066c32f019a0cdc1c5432f857e0d4a04bc399068d012e0088033010e025c025873b065d0d762be85d306ba16a41f880c908ba171a235c14d0b890d76020835d056e049c089446385ba0eae176838507320e5a19bc37b066d0d7620b83ab02860d72230c16d0525117608785bc875717441118540870f088c10042df857e06dc0f2820905bd0d760a385c886a70b1416e430b861617a2181c39906b90c061c48386855b0e641a9429b85f6174212cc1490b8d095e1668225060105de31081a90c55003e0bb800f003908a608581430265005608182b5055a08a419a859d002a096426641058b8609b42e54015820608a42ce8015020908a600a807f07c204162f580c10b11031e2c8857c80bf017c11485d080ff095c149403981e203cc2f3401582060054185803900fe051c08f8583018e043c2f240bb834e17ba03fc121029601fc08f8257017501fe178807f0b5e175c2df85ad00aa01b422e4039820a052c178807f00721222082c4c90986005414d805d020a122214dc73d0b7d041608180150616010423084c9051a04f41568045098e0b0c10481b7020a07041ac83690756088c181410583a2079417184d0807300e4082859300da1652082c07300de16a201cc5ab0b7601c42cb401582420a6c0a58039020a005406087430afe15ec2be846300aa043c2bc446385e211ac231805d08ba043c03f41058b0a17642d880c100ae118200ac0f3002a0a4c12881050c110a6e081829a8e8b005407b8305805e0c6c182833f020d1d0e05e80c10b010c2e090859d0e8a16bc185808f0be50c2e2ce85af00260cd43a480f7005e0c7c18583230e86052c2eb47438e86015c2c147438e86004c02682250be51d260d485ee8e8f004c0178739009d1d1601a85828e8700ec2df4345874a0d1201cc039006a15fa14dc2ef05351c5e08b80ac86fb0aac176871706f91d06301808d002a1d0401780350b091d0600a831f06160ccc0588117028d1cde39b83328b1b17bc2c68609006a041239fc5df02961862304c09b015d167639e85fb0c120cd439e87310b3a036c201826d0c291826304873d823e051a39dc38106451ce6191873787020c7a39ac5890196186a399c089011a16da266c4cf051e1332398c2ef01d90dde1c9831c866b1874093814686430e641bb412182420142186c335005e0c3419040ad813602b2319c1a70c650bfe16282fe8687058410c81c486270c4c1a1472f83e20b9a188c1f505c50b7e0e0835905be0c441c642d584260254117412985aa04a4172472d821a044a1b2c22f058606d41b2835503811cae16783008e5306f410d8045038d1c9e1a9839906c51c9615f82de86b7087414282f486ab0e241aa430f874a0d6a08ec30f06820472391c2b50e311c86116838707120d9238fc24905e60712082c10506630cc41c8833e86db0bb41b68389073516462c681fb0b211c760be81708e370b240f582de8e33087417a420b8416061413c81ff05da0d6c38bc3a507291c5615f82dd048a0e141b5c39906d51c4e176833b06f60e72101c20b030a080a388c20704010bfe16e82ff07060e8e1d283a28e1f0afc13281e705c11c3615f82c905bd) (ReplayFast.packedGroup 6 0x41a0e4c2eb03a60d920e1c1b503a602ea0e0c1b503a6095c05d8355075106fe084815483570a1c17a41a580ca00f20c6c223040e08ba0c5c1bd0391062601a806104e5061e0de81c682f7059438f417980ca0e34392417786be05d61aa80ba828b0b143924123860202ec15287248097012c01b411f840a0bd2088c109053d0416082835e820f024c0a8410586021c92080c21d010103fe11f82bc8033006437c40fd821a044207dc29705e903de1a2803681eb06c414f40f186da031a069c16305121c8c12440d1807a01fc11640c78582091a027c013009d031616181c281770b0c0e040b3857e0b72058c2bf05c102be16181be815b0b04121409f8582091204ec38906e1026e1c4834081230e241924039873200e2005c381001502361a6834a81170d3419e4085869a0cb203fc36906cd019e1b4836080cb0da41ac406386d20caa030c37b06f1017e1bd8372809b0dec1b7404b874a0dd201fc3a105d900f61cf82ec80730e5c1764037872a0bb201ac39d05d900ce1cd82ec80170c24005402f85a61cba000c0010b1d00b60008580805700042bb4029821e1bb200ec37b0675006e0f982d305c5006637481190d51005e0d8819880230e44193400f80021622004c001029e1622003c0010b0d000e00280010afa000406380030b1500162c28001800a003c00380010b7e17140008009005200ac00280390b8500260028009001f051c08f80010b8d0026004803500660014000846b0b7500260048005000216fc079845c8013001c00085c50b9616fc00481a70ba100260608001000a0044017831f0b860e041998717028d001e002800104b1001600085c9002e01fc003805f000216fc00085c5006a00142e885910011001e003800f00020a6c2ea401780020412007c29500021734007829500020bc41778595033e00f42e5400f8002172414a80010b9a01fc14a800f0526094400b80fb00020d7400882f105de16fc2e585d3033e068c0c280c5083a05142c940178002170a003c0010b91001604885d0800300041a98005000200cc00d4005800200c42cf8005000e0004018859f013e005c14a8001006a00142fc80070c15005e000800f806e00c42d14007825e136c0008005002e11ca000c019000e00040028147022e003c00e811f007e012a00ec02d0096007405d85f28033001c0028019009a06ac030812f0a820a4431e4061800e05dc026c07f000e013419b8626809b01840028019025e01342f980c109b50186003804d0176030400c812f000a136a026c001000e012e30681a70c1d0066003800f8bfe069c301400780020014003800f00320cd42ce804b009a021400884db09d20a3c067826d0b190136000800f003216740258335000e00142f380c109d20a3c3a04019801e001c00281470032047c01fc73507d90066003801901e200fc00885f50be6032c0468304807f001c00c80f1001e00e60a38117003b0044056401980fe001c007860501960a4c12885e700721d02007c005001e00740018018803b003c0028607007e17f2007c07f003a001c000801100c20ddc017831b07220c5402680650bda030404d80630e3a187c007862880cb0014001400980220024017404d80ca0074008800100c20ddc017831b07220cfc003804d0be101862fe801d000e004407a802f06360e4419f806080130c6c1c8833f0099001e0008005000e0024309859d0bd218342fc826d099a13a2004c007000200443088147052617e408b825100fe17a406280f90c1e023400440078002019c03f80010c16022c2b980050022017c2f4802f063a0e4c1948339069e18342fc8201000e183a042c0c10109019e30585ad0c2501960d6800103f501862f3804d8182041a025c583013a0cd2000c001000a0bc4026814d028e045c091807f066a012c227808104da0f642ee806f0b41012e2ec85b100ae00ec025806f0b310136000800500fe006402680030af6181a01fc2fb007d0136002803f8c0618f4097830d0c5d00f60c98434803b022c046862680030004002801d007a0cd40a48615089e09b42fd403d82920a5430b4027857e0bfa00ec001003608ac2de401b829205342ed4009816200ba000c0010012188c00282950033009c310837f089d00260008009003206ac2bf863c80330a5431a81a70c59002604580010012001400c85ab025e062c2a04019800a000c3034009852a17c430080fd01360182003c09b030e1504033806901a20624135826f05f2085c01f803d0b5d000e097842280030014008801d0036189c2f6808d0c4200042c18027005e0c6c18e831f07220e4c1c08315069e0c8c08080070012000c0ba817902de05c431281cd04a2073c05785b300320132000c29304a218a42fe817b01f2000200ec1a50b2d006e00e858301fe022c008802f063a0e4c1a78005003605e4032809f01a6022c002831d07260ca40fe8639039e014a032c17501160044017831f07020ccc18e839306520014003800902e202cc034401b863a0e4c1a780050036027c06980f7029e187200ec00505260944032801d0be617d42f3817b025e14c40b682f6803b022c002801101fa00bc18e8393069e00040bd86310312064c2d340018002031431d861b0456053c2f04001802200bc18d8391062a007400080ae80cb022c0088007031a17cc2f3806501f6)) (q (ReplayFast.packedGroup 6 0x3ec01c83850e1a0f8a07dc27b07e103ce09b82bf071a00f43868250819300841fa80c907f603cc1e582150272042c16482bf03be1c941c2803902920aac201826704d21bb2079c2c90292077c1078725070a0e34156807f023202ec0578093008208cc041821d07f2038e0cb81910d01032601083ff01c6086c06440e387fe0304064c3cb00ba0f2c1d98057813202543594021847e04ac02b8021019202f41fa812d079603cc09c821301c609d417a40f3879604e416482bf040a03ec1fd821907fe0fe402e80f3007e023411440fb879603ec0f283b281f708140bc83b3008603ea0a4c1b707fd04b61fa82c9057e030c1fd820f03be1c941c2838d055a0c0c03f81190126052c11983b3029e04b40a48038829f083c041804101da0ffa096c21d07f20ffc20181b7040602bc09681c0829309d417a821d026b03cc1fc411980fa010407dc0e907fd03ce13c840281c70afc01c83850e360eca043c28b053501c603881fd025e021a064c021017f0fdc05ec10905c10086095805700a2008420380b507ca02f403180c3070a02fc20f40c3843603060228082817f0ab41f282c900c6083c0ef838d00fe0edc21181b705be02bc020807d0106024c0a5821d046610740c881970382198408c867a817b01541f282bf079e04ec10983ab00c70b24386870f0166075c20d825f084205b4213405584f610a2011c02508710086095805700a20bdc010806300aa0f240118071008e08641f683e900ba009433440238792053c0a580bd0045015602a810f013201c41e683dd052e042c10282bf0391015602a80b50dae02fc36d80c30dc102fe35f80b50292053c0c94055816a0bb402a864f01921b9a02ac0bf00aa190c3208149029e1954325811900de0f3205ec05d07d901de15f814305fd018e01080510256015c17b80b5019e018c0a4814f040a04dc15f841707ba08040438041008e086421c8281004a00fc0428076810f04d40fe406380a204ac02b82f70132054a010c0510256015c0318020804702d434f86c50d8e1b2c32381190045018e17b809880ab02fc05e8650804703041f1402180a204ac02b82f7026e0afc11f805501c600840878071075e0f3438d810b070a025c0a181308043083402a80e3016a0bd414282830402018c07d86db05ba1b7c33c86d70daa1a8c07983cd075a0f241e98181030600840118087007602a4183420d80aa038c05a814905ea0a0c142806301f6064e12682dd079903ee05183c907620fa404a80250ce1018e05a841307b6018c03840e3819e080202ac055019e035c17a8285050610e41ee83f1014e083422a4055816a19a434f86c50d9a015435f80e30d8e052407d82f50d960a1436781190326102a02ac6af021e01c43478055075d054e0a3815280e30a7c175806f00e21a52175c29f0cb201b433842dd8cf201bc36a423f828e000a106c02501461992031c10f050a01040318149050610dc226823f08a9018e1428153027a018c06783dd07e210e4100802505ba199c05f863e80c7042c09b81310692018c14183db089a04dc106805d00ee0bac16e420184020f7217bc13706160bec10e8101010603bc0a7814b0082011400182f504ea0a2409180b507d6103422080a305ed048e1078122861704dc15f828104220c2c10d830503be0c06019830102890c2e1088281026e020c020804506130c14091c2bf03be00f4019806502450c1615f83bd081a0eac38d42fb826e0afc1dd840b0e360c0417c8033040a083c041804508650be613d843885ef0b74126812f0db2193406086e2849b1b7435181190dad03b60f080e9836e02ea02bc0510856015c07483df00ba114a074c41901d202d407782f3049a1014076814f021e01f2126c453043a10ec087807d0296116c11fc0cf030a0bdc37940e981d2101411f82f3040a086c10e84450876114c16181b705f20bec02083c703c2045405782bb02ae0574126845685f706dc05d81e1078d0be6140813703490bde35381190dc908fe0748405026e0204041814b00820f1c001804505ea111413a82c3041e078411f845285df08e4067818504e50bae07186c685bb199435f80db0d81015e16e83df083202d402b840501d209bc077c10f010503a607480ef029e0b9e179808080af0fcc17782e705d6015a173c10f0106087422d843b08a6033c0c286cc80af015c087807d0296116c06786ca85bb0b9c16e82f7021e116c06786cb02960a7a17bc2dd05ce02d402bc3f3078e0bbc33286c30d3a1afc32280db0292052c02b86b085df116c06782ed8c8e02fc36242e7883210140a182e685d71af408c869c826b04d408c86890d3601cc32f42e7878e0b840a4814f0d421ad402b8648826b1ab434680730ccd03de09a85c101ed0b8614380ec85bb050c20c40ad806a0134056429f8cd21abc039868e85370294077429782860f3214ac20504de0f2c148c1c907b909be179810901d9072609b81c88403017422741fd840207f434b80710ce5047608e83a88403080435a425986260e3a128c27b082d091e0ef8442848b077c206424385a60b9a11fc1b702eb05d4019422b834a02ba100c69100e619b20fec06d00de196a0fdc0710ced072613d80cf006e0d1409840138076004a0e0c191032e1a1a063c239018d035603f803c8027004c06a410785d608940e081c9027a) (ReplayFast.packedGroup 6 0x49c39641ed827200e20f1c2bf0272085c08040fd824e03f2039c095027201ca08ec2cf023a1caa0e2c2cd023a095a0d2c21100710676085811a80ab059402a40178432005a0cdc19d05e6066a0b3c2c102cd05a6149829882b7088c39540dd8412056a06dc1e703d60ee2052c223038900b606780e4802b0a0413d853480130a0c016821b05ea0024084873080130a0c10d82f50102001e0158009000e000c06d8014805b0a0c01680dd05ea029404081f900120004003802b03c6036e06d800481bb08741418169034a0922016c28301d607b417a81f9000200ac01681e301ba00120f6c283043a05a412740eb821203aa058c2bf0161078e0f181c283bb077c0f58474838b08942b341c3838a07740e141e383da078c0f2846483db13fc0f6846682c3075c0f58480802f0a140b0801682bb08e413b815c83d3075c0f5847e830f07bc0c3415d84c605720a5c27f04ee14720a4c149029507760f4854883a31c8439241cb83960a0413c850c8397153413d8500820b061408241c9836e0e1a0e2c1e1038711dc0ee847c8383086c14182490572072a0ddc46f03b2143a0d7c48703b2159a0d3c1a704f209ec28441a78a3a0a042ad41a5847a05c20a0c2890281068e11282d48343084c10884b0832f084410385508327084c10384ba8307081c10984bc83030afc180417985ae0af20bbc213042212ca0b3c27f0071056e0db815a82bb028c38a415b858608aa0a9c1b10531053e0d6828d0539052613b8148829b08ec14782708297052c13f827d0a0d052e28b82810aa9052613d82790a05039e38980e6825b074c2b4409f86da027a082c2c503be0414096414182c600ba09fc12d036e077c0bb412f844608942ae412d836e0082080c039070a0cba07bc239058a1c52076c2c101d903d60eb847881db09dc11c8188817709dc05d40e9841203b2071c28501e9031e13b80c681bf083c0e1400d8062003206ac1ef0389030637f870704da1bc205dc15d018d01b603681fb0d7102d613e8714815f08240db80ae80e70354119406d80e601b43374093850600ba038c07b0131019610480e880c708e413b809e80af0b1417e405585060922028c1b5015d013e044803b009d00be11e82488043081c11181fe803f0a3c1294019817a004e0108013003e10ac15f840707ee015402880b507ca018c0178385007204ec1e7805704ca098c20d8425028e034c00c841d0852061421140578de2037c342402f840e108a00fc01300420b9416982d10842109c112842905260a3c3824013802600bc01080570216007c0328453080a01c406183de80e310ec012805d0cd5019622d8453040e101413d80cf0432114c09b80f700ba03041ef401f802600bc02b8445080a116c10782c3003d00be010813d0042038c0808071005e08fc1fe843d026e024c05d8065036e111a05dc1e1077d024e13a87190045019610782c301c200f4049806500fa010405d402f843600bc04083fd0d061b44377812f01b61bec0a686f680e30404071802100e200bc09683d680e3038c010807107ae04f616982e480e302d402b80510132011c0a38070825b020c223411984f20bba080c02101c60b941698223088d03ce16882e481c7015c0108147044a050c37d408380ba1b4202bc013004210642088057079a030c04140e181aa08ba041c057079a081c1fa8251026e103416180e1081e038c0418041034a070a071c40f044210340db82c3043a102c105841681c3103412183b503e61024070821d081606cc0b481af02b61bf2070c2c3040e094409b8083008203260d280ec80af01ac02e8057005e10341da8099008e0254021868a80af081c1fa8251026e103c0dd822100ce173c01e401f8216050c0e4401381920084009801f00ae04dc15f80c307b20ebc103871b070a00e4045c27b07b9015e010801f00ae022c046c20f040e10fa045c137011603840ef808c81c30c1413d8442811b024c09b82bf01e601fc11981ad0e1a0e1401c827505020be410e819e811704dc03e810100820bec140830880af008400f83d5041e077c079806500fe015c045809302160afc0a8813d0521022e0ef820f046606b41ec81b7015e055c0cd80e307a5015e1ea820f03be03cc03f806502160afc17983d5041e0f6410f81b7015e055c0ce81ad0466024c0a8813d0529008e14082f8803f04dc15f8251079a030c122840d041e00f4032807f076a083c0118093003e01f2011c20f0466008c10e840b082206dc07180ae8047083c041801f808203b420840138042004c208805d00d6015c1da401380a20084064808b057e084c09b801304fe00e41c2871b007e02340858143026601741e040138592084c09b82bf01c200f401c807f070a1c6c39281e703ae008c0858213019e072436486a50cfa1bb40a0813f003e01bc00981a3034e08c2011c1d100d6091c2248431037a08041a180230cd5038613a828104f60be4070844301f708640b381a081c3113402e82230da1022e10980c9026e0afc01081df011603841648725070a00e413d827f08a90386128812300860ed2045c1df042601ac09b82bf01f6022c3868385007209ec10086c901c219aa045c137057e094420b803f019e022c378826504be102420a8283047a092c12480a102c6039c012840a816300e41c280b081f7084c0ef8137057e))) (q (q (ReplayFast.packedGroup 6 0x9426840998162026409a4147815614fa09ec1eb038904b60968564822707ac0eb847081e307ac0e340e7858203c206cc1e10ac902960fb81ae813f0a8c0374099858e0b240cf407b841a1012037c2c1013d01160fb80a50e0100b606c86e6800305bc022802d040207ec0378129000101be022802d00de04a4004406f840200b402281f3040601ec0d54045805a08040b7806f056e044c022813d000307e4000406f802609bc0d5402d8402003c05e801901fa00b4100806f0042029a039c16b01ce12b2016c20102de01cc084809901fa0434023810d014e0a0c01681b302d1026604c8201028d01ce100815480031ca4039800080a708f402941db827603d20eac0fd0025074e07e801883a30acc02341b58dea09b438441078ad2089c2b640fb836a041c07d41c984f213da0e3c1d708d107160eb845e805b08f4016401f8156007a0e1c01509f506fe10384ae817f0afc05f4111840e0442064c2a1019106c60d8813b026e12aa0d8c4fb027212820d7c08b0e0506b61038213096d06a600380f481db03b4245813b0985061e10d8186833706c406541638362058c0cd41a584f615620c3c045030d067e0ef852483330844109848c832b0654278827709e5065613d827f0a59011e023811282ab02640aa4191850209e428d418983fa0a62076c139026e1222029c2af0576014c076417382e6077c2af417f84fa06920bdc2bd05e2071a0bcc2c5040e088c0e84175824e07ea0b9c1db03aa11ea0b3c211041e152a091c1390286056c111805d02460e9a0a8c13b02cd047609b816680930124113811c815b0b040564147828e054203dc07b037d05ae09b81390945052e15782b103ea05ea09fc2230ad902fe16082c30ac9022e05f808a826b0afc23141338266125c12d84928267097413184c0826304c42ab82810a3104c613f827d0a1104960a5851904f615c2091c097060604cc1548710823306a43a3401f8596007a075c28701d504560f481ae81b708240e44067807a037403380db03fd0446116806d835a01b2087c2d303e20b8a080c0490286042c0e240fb858605d2063c2c3018d03d615f8100803f08ec00f40ed816e0492074c10f0249039e09d813909f9036e0c8819501a1032e143811081930a9410a8174818f08540218174817f07ac0ec81e10ac1022e045847d03a61212045c1df01e9020609d8281004a085c073407d819e042c0a18137026101ce0e181e703b901be023872c80db08740cc4061850200e2025c12b05d100b60de81788053077c0eb843c80430a2407d40078052113c0168021000e0204014821d00fa01140208173057e012c043842908860f140118403026e0322025c029005a115413183f0805300a402580d7006d012e01480bd00dd00a601080070102087403e8045008205cc0168029083e108c025841c805300840038081043a021c03e8045008205cc016802907fe0fe41fd804b830a04fa014c021000e020410e8087004601f4022804102e600b415f8137009600a41dd80c90865012e091843e8053033c09b8021000e020410e8087004605cc01682bf0096001c0c2802101020874043802300fa0b9c13982350052092a01bc20300310086003817300da008405e806f006e0f641e783db07a60f740678137030a03b201bc08b005a0afc011803500c201bc0658073089a109401b845480e700b413183ed07e204641f2406f805a100413183e0806f033c038402180da001c0b9802d057e021c011806f00e60f3c1e983dd0796033c0c28137006e062418782a7004101ce003807307f2100c1d983f7030a017404a86b680e7001c03980bf004a031c1db8429030a025433a40c7800e01740678663012a0f1205fc41d019e10e2039c071083a0eec02e80950d5d01c6012867f0cd2061402e842880df0f041ec843507fe009410580950ce101b6142802d00de067c0cd821902ae011c038816300da03a409a802d048e09dc0038173057e022c01a804d018e028408a810d003101b6037819b050a067c10c8071008e001c039806d07b101ce0cd8285033e0864023829902ae001c039806d82fe01b2045c13b027202fa039c28d005a0f5405783510746015a038c04702ae001c01682db01b607e40b5806d010e0f641e783cb07aa04dc04580dc80df001c01682db0362036c038842d04ca0984037844c80e300b40d880db050a001c16d807307720f4420d809500ba1ae40fc80fb00e101ce01681b101b606b4003817305b60afc132826100de0f6c21283c300e6017404a84550d6e09ac357406f850a03ec02381f9079201b6036806e82e708141098081040e0f6209ac3af03ca0f52074c3c303ca1102065c02d086e098c1f44071805a10bc13183e68047008c09a4007803203f405e80a7003207cc03880bd0506001c17a402d82e2114c0b8817307be0f1c21580bd080a004c0f980fd024e010402280a1088a03a41ab801d08b60fcc13d80cf005a032c329417382e20f1c03580950132088c0b986ba82a70a140a9417380ba10aa0b8c0f302e2006c0b940f3825603ca106c0cf0855082e21180cf089d080e05380fc8403049c00c402d826e00b20cec1430592097c0ce8259065d0676055819c80af088c02b40d5837a0352037c65d0d2601bc34c41fd82fa05ba070c21301c1031610a8043018907ee022872c83e7) (ReplayFast.packedGroup 6 0x24043800d01da000400b800d0332001c043802301e9004600883ee80130044046801d004a124426e84e50012077c1628725071a01fc1c282ad050a00aa004c1df058a1c941c183a3004e0604004816a804f0b1439283830746004409b80090995009601384d903be05141c6807f070a0ab400e8025006a135c01c84de804f00740128087004e04dc2638037098a133c01cc105000900de0ef8145071a01fc1c282ad006b0a24015c07b0009009e043808d004e008c0d4402781a60002012c087011a122c244807d09290076008806b003a03b409c808709b900760468011003a137426c8001010e077c0c084c30502058c26b401d803a077c0a2838506060174002401d811a00442728087098e01f42734011817a02dc00c82410002034400384fb002214340ba8017094205240f18506802300640f98041058a034400282df08d9002e1e38005002212fc00e800100e201942978565001603f2008c001003a061c05e8010803b1514083801d0a5e049c01284bf02ea037c02240258106001200ec5450216050c2b4800500920f1a008c565002212fc03280048023004406c8565041e02fc28c82850a8a0494002813f026e01b2008c13f0262155c06c8565017e14640028011026e1512008c1b7041e019a006c15d0001002e00780a680130424143814f000b05c405e8037000a108c2298007065e0e1404382bf00160024069800d0a26065c2a8813700c10036043845305060ffc067807d0c0a047a002c53d08a6002c002856a80170004005812b009607d408c400b80020094013803b0ada12f416081830016154c13e811d006a0d8c026800d008e158c05d856e801b009c0058553004a15b416084eb097a1454051802b0101002e0138183004a15b416084eb000200ec005851504fe028c01a801d0056039408180e28017009c012856d001609dc2b7400b81ae063c0138183004a15b4160845109d612f4000803b00720d8c0238563078e0b0401f808500660d5404d8091012a078406a804300ea038406280c700b601640648079011e057c0ac82a90372003418c83170e76002c008804f015201a40a1811a808f003c06585668057150c067856e804b021c000802702e212f4010851502c6154c012821f050600ac17a4027804e04340008063024e005c023402780c6027c060853d0002054c01340c180c6025e0b1800080c7036c031803b0351018e05e8022804f14ac0a180268077018c09c84db012e150c094803b01e6051c28f409780c604e4078853d0182027c07e80970a81018e078848f096e03dc25e809f04c603e407e838501420dac03184ba81ef123c094803b01e6129405584b881e3021c06081a1093d030609b813b0951025e07c838506d6001c05080630a7a021c27c407d800e04dc0604005800a034407f854f04f2001c16280b3070a025c09b807d01ea14ac0ba8166800b034400080f101a603dc067800506b503de07b851081e3000406880f104f6058c07fc0bd0a2103c600382c501660e140008163057e12dc0d681ec81a30064162800701660e141b580d081d3008400040df82e604b206ac04301bd032e0b783c680f7088c08880ae80e312fc0918544807704ac079803a8043021c0ae8021080a0f7c229843b00f601c201bc241006d02de00c80d70482080a007c0cb02fa09bc06a4003837a0b6408680fd000207bc00782b502f605b416c80b7000603a2007c10d010e000416c81bd02da03fa001c00f0242000a014c115000e0b6c014811302f205840618087027a03c413d81da822705e401480c304ee045400380f5027a04e4089411585b6081c08a411983a20b9208bc14b00010196021806481b307ac06c40f9800e0cba044c08909e9034603180a101f9030613d80f48113056c297403b81720532018c127014a006e0b2814d022e073400386850cae1bc437f86d3006203e400d84610d561c1c044803b0231006e003801b08c2034406081cf078a07ac381416582da02da0a6c0070dd5019604a8064804f001c013406583c20192075c279029902ee05d80a101d505760b281c082b7028c26a40dd84ba08dc12a407b80f6116a068c0070182116a032c18d0e4e0192036c0dd01a2055c036411182ae0442073c15701cd054607e80bd014d0476160817e81bf037c393816e81b7084c0d940b58a8e04dc28d405d80ba036a04fc007016a027c07bc19b000102d6197838307460e1404b82c10482000407b811d016a07b40a88277032a056c289411d865e0e0c1d18385012e0b1404f81ab02a6015a07bc32f07060e8c1c28097058a057405a811d093e056c24c40b5832603dc03e80b482bb12ac24d815d0915054e1468152835713e42a0815d0355068609c84f8816b084c05a40f7840e084c24f40b5840e129204fc0bd000e02d40e980a10482052407b81bb013d03de0e980a101ee068205ac007017a074c13e80a1058a02d411c81a1036203d20ddc1d301420b140dd8715027608e428341bb858a12c4246815d093906ce10881be8297052c188417983ae07ac241414f80ae053c0bc41a3812a01e204fc09f026905ae0d1816a82b7050c0ad41af810e07520d5c4d309d2132403e84da834709f413f84c4833f070c00a81c882df07640d1416b89960a042704169833a13ba0aac4b50a76048c29440f181e206ea058c49709c6)) (q (ReplayFast.packedGroup 4 0xa40c58041007e01bc042825d026600b601681a28007000c08b80390007000c101402182960082012c20f01f5002e012808d002e0002004c009001500e600480e8806f00240aa40218012008201ac009078d00c60048088805f002422c402d801202c2015c00900e500a60048130804f00240d34025801205da011c0090895007e0048444803b002424b4019801212b200ac0090969004600484a6801b116c004c01900120034000812700aa006c0294009801a021c008800d0012007416d82c5000206bc0b68029000e02cc1c282ad0362005401782f301de029200ac15703ee001438580af025d0046006801100120074162800102da00a40a0800701660e14156808d030209d40cf81cb005e055c00a80510a4d0076003832f07060e8c0028223036a015a00ac093050601dc146816d03110026004809700190026008800d000e00240d780a10172021c19783830746007400f8015051e015c0024015811a0b140038023002a148404c80ab005a0332011c007026e04d4140819d0a45007e003801f09e6067427d401f865e0e2c02f801f004605a200fc01f09d9008e1978385064200140c280ea803b0074285851b0072141200ec08d000e007404c8137016a14dc01c8532803b06440d24011800e0b6c0188000801b054400c40098022) (q (ReplayFast.packedGroup 3 0x140158021002e00a400482c1006a000c00640058186001a001c00b000e000c01e807f02de00dc002400d800e000c0064007840202f4009800f03e60104003801f01160094011400f817a000400d8012801b004400a81010031001e00380bd004d001e04b800904ee0032001c001004205b4087800f03de1ca4015810f03de1ca40058009005e08dc1608017001e00a40018039006200fc0198085013a007400380ac803b043c0f787290596003c00b8157031600d4020801d0156037200ec00b005a007201cc10f006a07bc394800b001200bc11b8017001e00a4073810f03de1ca40058009005e08dc1608017001e) (ReplayFast.packedGroup 0 0x5c400380010042054405e8001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12245 : (runProg 5 (evenMask 217) (s12245,get4 s12245 0) p12245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h69 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u111 := (R (R (R (R (R Z2451 u79 79) u103 103) u109 109) u112 112) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s12245 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2318 u61 61),(R u69 Z4232 69),(R Z6476 u85 85)⟩,⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R u62 Z2792 62),(R Z4870 u76 76),(R (R (R Z6995 u28 28) u70 70) u101 101)⟩,⟨(R u7 Z1149 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5258,(R (R Z7763 u28 28) u111 111)⟩,⟨Z1874,Z3854,(R Z5976 u68 68),Z1874⟩⟩,⟨⟨Z263,(R u48 Z2402 48),(R (R u69 Z4388 69) u93 93),(R Z6580 u101 101)⟩,⟨Z864,(R u57 Z2933 57),(R Z4933 u117 117),(R Z7179 u77 77)⟩,⟨Z1373,Z3388,(R (R Z5427 u93 93) u117 117),Z1373⟩,⟨(R (R Z1975 u70 70) u101 101),Z3879,(R (R Z6080 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩⟩,⟨⟨Z440,Z2560,(R u69 Z4568 69),(R (R (R Z6719 u68 68) u70 70) u85 85)⟩,⟨Z976,(R u62 (R u57 Z2970 57) 62),Z5049,(R Z7309 u77 77)⟩,⟨Z1565,Z3575,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1565⟩,⟨Z2159,(R (R (R u69 Z4020 69) u76 76) u109 109),(R (R Z6245 u77 77) u85 85),Z2159⟩⟩,⟨⟨Z618,Z2680,(R (R Z4751 u76 76) u84 84),(R (R Z6911 u70 70) u101 101)⟩,⟨Z1086,(R (R Z3097 u28 28) u64 64),(R Z5142 u84 84),(R (R Z7510 u85 85) u116 116)⟩,⟨Z1749,Z3739,Z5759,Z1749⟩,⟨(R u48 Z2255 48),(R (R u69 Z4124 69) u84 84),(R Z6344 u116 116),(R u48 Z2255 48)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u62 Z2354 62),(R u69 Z4324 69),(R Z6496 u28 28)⟩,⟨(R u7 Z716 7),(R u126 Z2815 126),(R Z4904 u84 84),(R Z7037 u77 77)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z3321,Z5266,(R (R (R Z7840 u101 101) u111 111) u116 116)⟩,⟨(R Z1893 u5 5),Z3861,(R (R Z5992 u28 28) u68 68),(R Z1893 u5 5)⟩⟩,⟨⟨(R u7 Z304 7),(R u63 Z2417 63),(R (R (R u69 Z4408 69) u93 93) u117 117),(R Z6596 u116 116)⟩,⟨Z919,(R u57 Z2947 57),(R (R Z4971 u93 93) u109 109),(R (R Z7251 u28 28) u101 101)⟩,⟨(R u96 Z1427 96),Z3443,Z5479,(R u96 Z1427 96)⟩,⟨(R u7 Z1993 7),Z3883,(R Z6108 u77 77),(R u7 Z1993 7)⟩⟩,⟨⟨Z503,(R (R Z2607 u116 116) u122 122),(R (R u69 Z4608 69) u117 117),(R (R Z6770 u68 68) u77 77)⟩,⟨Z986,(R u57 Z3022 57),(R (R Z5065 u84 84) u109 109),(R (R (R Z7333 u28 28) u77 77) u85 85)⟩,⟨(R u96 Z1637 96),Z3595,Z5670,(R u96 Z1637 96)⟩,⟨(R Z2186 u122 122),(R (R u69 Z4052 69) u84 84),(R Z6260 u77 77),(R Z2186 u122 122)⟩⟩,⟨⟨(R Z625 u5 5),Z2726,(R Z4775 u76 76),(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z7591 u28 28) u101 101)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3763,Z5805,(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2260 48),(R (R u69 Z4148 69) u84 84),Z6408,(R u48 Z2260 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u62 (R u48 Z2362 48) 62),(R (R u69 Z4340 69) u109 109),(R Z6528 u116 116)⟩,⟨(R u7 Z725 7),(R u63 Z2839 63),(R Z4915 u84 84),(R Z7059 u77 77)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z3337,(R Z5286 u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z1925,Z3866,(R (R Z6020 u68 68) u111 111),Z1925⟩⟩,⟨⟨(R u7 Z335 7),(R (R u48 Z2478 48) u64 64),(R (R u69 Z4500 69) u117 117),(R (R Z6668 u101 101) u116 116)⟩,⟨Z942,(R u121 Z2956 121),(R Z5008 u117 117),(R Z7296 u77 77)⟩,⟨(R Z1469 u61 61),Z3498,(R (R Z5524 u93 93) u109 109),(R Z1469 u61 61)⟩,⟨(R u120 Z2068 120),(R (R (R u69 Z3980 69) u76 76) u84 84),(R Z6188 u85 85),(R u120 Z2068 120)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z2613,(R Z4641 u109 109),(R (R Z6818 u68 68) u85 85)⟩,⟨(R Z1044 u5 5),(R u121 Z3046 121),(R Z5071 u84 84),(R (R (R Z7359 u28 28) u77 77) u111 111)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z3707,(R (R Z5728 u109 109) u117 117),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2242,(R u69 Z4076 69),(R (R Z6284 u77 77) u111 111),Z2242⟩⟩,⟨⟨Z657,(R Z2740 u61 61),(R (R Z4817 u76 76) u93 93),(R (R Z6934 u70 70) u85 85)⟩,⟨(R u7 Z1132 7),(R u126 Z3198 126),Z5216,(R (R (R Z7650 u28 28) u85 85) u116 116)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),Z3787,(R Z5858 u117 117),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103)⟩,⟨Z2271,(R (R (R u69 Z4176 69) u84 84) u117 117),Z6432,Z2271⟩⟩⟩,⟨⟨⟨Z161,(R u126 Z2391 126),(R u69 Z4364 69),(R (R Z6560 u28 28) u111 111)⟩,⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R u120 (R Z2925 u116 116) 120) u128 128),Z4922,Z7078⟩,⟨Z1358,Z3375,Z5301,Z1358⟩,⟨(R Z1971 u101 101),Z3875,(R (R Z6056 u70 70) u85 85),(R Z1971 u101 101)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z2512 57),(R (R u69 Z4540 69) u117 117),Z6700⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u121 Z2961 121),(R Z5031 u109 109),(R Z7303 u77 77)⟩,⟨(R u62 Z1510 62),Z3519,(R (R Z5551 u93 93) u109 109),(R u62 Z1510 62)⟩,⟨(R u57 Z2093 57),(R (R u69 Z4004 69) u76 76),Z6232,(R u57 Z2093 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z2661 u116 116),(R u69 Z4704 69),(R (R Z6889 u70 70) u85 85)⟩,⟨Z1078,(R u121 Z3060 121),(R (R Z5105 u84 84) u93 93),Z7492⟩,⟨Z1720,Z3713,(R Z5743 u117 117),Z1720⟩,⟨(R u48 Z2249 48),(R (R u69 Z4092 69) u109 109),(R Z6304 u85 85),(R u48 Z2249 48)⟩⟩,⟨⟨Z678,(R u62 Z2780 62),(R Z4859 u76 76),(R (R Z6947 u70 70) u85 85)⟩,⟨(R u7 Z1141 7),(R u63 Z3230 63),(R (R Z5227 u93 93) u109 109),(R (R Z7735 u28 28) u101 101)⟩,⟨Z1836,Z3806,(R Z5960 u68 68),Z1836⟩,⟨(R (R Z2294 u76 76) u112 112),(R u69 Z4212 69),(R Z6452 u85 85),(R (R Z2294 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2320 u61 61),(R (R u69 Z4240 69) u117 117),(R (R Z6484 u85 85) u111 111)⟩,⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R u126 (R u120 Z2809 120) 126),(R (R Z4872 u76 76) u117 117),(R (R (R Z6998 u28 28) u70 70) u111 111)⟩,⟨Z1182,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5262,(R (R Z7764 u28 28) u116 116)⟩,⟨Z1877,Z3858,(R Z5980 u68 68),Z1877⟩⟩,⟨⟨Z266,(R u63 (R u48 Z2404 48) 63),(R (R (R u69 Z4392 69) u93 93) u109 109),Z6584⟩,⟨Z877,(R u57 Z2939 57),Z4935,(R Z7203 u85 85)⟩,⟨Z1384,Z3425,(R Z5460 u117 117),Z1384⟩,⟨(R u7 Z1981 7),Z3880,(R Z6084 u70 70),(R u7 Z1981 7)⟩⟩,⟨⟨Z453,Z2581,(R (R u69 Z4576 69) u117 117),(R (R Z6752 u68 68) u85 85)⟩,⟨Z977,(R u62 (R u57 Z2971 57) 62),(R (R Z5059 u84 84) u93 93),(R Z7311 u77 77)⟩,⟨(R u63 Z1566 63),Z3579,(R (R Z5564 u93 93) u109 109),(R u63 Z1566 63)⟩,⟨Z2162,(R (R u69 Z4028 69) u76 76),(R (R Z6248 u77 77) u85 85),Z2162⟩⟩,⟨⟨(R Z620 u5 5),Z2681,(R (R Z4770 u76 76) u93 93),(R (R Z6917 u70 70) u77 77)⟩,⟨Z1088,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5146 u84 84),Z7513⟩,⟨Z1750,Z3759,(R Z5766 u109 109),Z1750⟩,⟨Z2256,(R (R u69 Z4132 69) u84 84),Z6348,Z2256⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u62 Z2356 62),(R u69 Z4328 69),Z6500⟩,⟨(R u7 Z719 7),(R u126 Z2816 126),(R (R Z4907 u84 84) u93 93),(R Z7053 u77 77)⟩,⟨(R u57 Z1248 57),Z3322,Z5272,(R (R Z7849 u111 111) u116 116)⟩,⟨(R Z1894 u5 5),Z3862,(R Z5996 u68 68),(R Z1894 u5 5)⟩⟩,⟨⟨(R u7 Z314 7),(R u48 Z2463 48),(R (R u69 Z4416 69) u93 93),Z6600⟩,⟨Z926,(R (R u57 Z2948 57) u61 61),(R (R Z4975 u93 93) u117 117),(R (R Z7255 u28 28) u116 116)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z3456,(R Z5482 u109 109),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u7 Z1997 7),Z3885,Z6112,(R u7 Z1997 7)⟩⟩,⟨⟨Z514,(R (R Z2608 u116 116) u122 122),(R u69 Z4616 69),(R (R Z6781 u68 68) u85 85)⟩,⟨Z989,(R u63 (R u57 Z3029 57) 63),(R Z5067 u84 84),(R (R Z7334 u77 77) u85 85)⟩,⟨(R u96 Z1638 96),Z3596,Z5711,(R u96 Z1638 96)⟩,⟨(R Z2187 u122 122),(R u69 Z4056 69),(R (R Z6272 u77 77) u101 101),(R Z2187 u122 122)⟩⟩,⟨⟨Z652,Z2729,(R (R Z4776 u76 76) u109 109),(R (R (R Z6922 u28 28) u70 70) u77 77)⟩,⟨(R (R Z1124 u85 85) u94 94),(R u62 Z3193 62),(R (R Z5170 u84 84) u109 109),(R (R Z7595 u28 28) u116 116)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3776,(R (R Z5824 u109 109) u117 117),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2261 48),(R (R u69 Z4152 69) u84 84),(R Z6412 u28 28),(R u48 Z2261 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u62 (R u48 Z2364 48) 62),(R u69 Z4348 69),Z6532⟩,⟨Z758,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4916 u84 84),(R Z7064 u77 77)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z3339,(R (R Z5288 u109 109) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z1928,Z3868,(R Z6032 u70 70),Z1928⟩⟩,⟨⟨(R u7 Z339 7),(R (R u48 Z2480 48) u64 64),(R u69 Z4516 69),(R Z6672 u101 101)⟩,⟨Z943,(R u121 Z2957 121),Z5010,(R (R Z7297 u28 28) u77 77)⟩,⟨(R Z1470 u61 61),Z3501,(R Z5537 u93 93),(R Z1470 u61 61)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R u69 Z3984 69) u76 76),Z6200,(R (R (R Z2078 u72 72) u103 103) u112 112)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),Z2635,(R (R u69 Z4644 69) u109 109),(R (R (R Z6819 u28 28) u68 68) u85 85)⟩,⟨(R Z1047 u5 5),(R u121 Z3047 121),(R (R Z5094 u84 84) u109 109),(R (R (R Z7360 u28 28) u77 77) u116 116)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3708,(R Z5730 u109 109),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u48 Z2243 48),(R u69 Z4080 69),(R (R Z6288 u77 77) u116 116),(R u48 Z2243 48)⟩⟩,⟨⟨Z663,(R Z2744 u61 61),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z6937 u70 70)⟩,⟨(R u7 Z1135 7),(R u126 Z3207 126),(R Z5218 u117 117),(R (R Z7654 u85 85) u101 101)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),Z3789,Z5910,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103)⟩,⟨Z2276,(R (R u69 Z4184 69) u84 84),(R Z6440 u111 111),Z2276⟩⟩⟩,⟨⟨⟨Z163,(R u126 Z2393 126),(R (R u69 Z4376 69) u93 93),(R (R Z6564 u28 28) u116 116)⟩,⟨(R u1 Z823 1),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4923 u93 93),(R Z7173 u77 77)⟩,⟨(R Z1363 u28 28),Z3382,(R Z5303 u117 117),(R Z1363 u28 28)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3876,(R Z6060 u70 70),(R (R Z1972 u70 70) u101 101)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z2518 57),(R u69 Z4548 69),(R (R Z6704 u111 111) u116 116)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u121 Z2962 121),(R (R Z5032 u109 109) u117 117),(R (R Z7304 u77 77) u111 111)⟩,⟨(R u62 Z1520 62),Z3531,(R Z5557 u93 93),(R u62 Z1520 62)⟩,⟨(R u57 Z2095 57),(R (R u69 Z4008 69) u76 76),(R Z6236 u77 77),(R u57 Z2095 57)⟩⟩,⟨⟨(R Z572 u28 28),Z2668,(R (R u69 Z4716 69) u117 117),(R Z6892 u70 70)⟩,⟨Z1079,Z3071,(R (R (R Z5107 u84 84) u93 93) u109 109),(R Z7501 u85 85)⟩,⟨Z1723,Z3733,(R Z5748 u117 117),Z1723⟩,⟨Z2252,(R u69 Z4100 69),(R Z6312 u28 28),Z2252⟩⟩,⟨⟨Z691,(R u62 Z2781 62),(R Z4862 u76 76),(R (R Z6965 u70 70) u101 101)⟩,⟨(R u7 Z1143 7),(R u63 Z3231 63),(R (R Z5231 u93 93) u117 117),(R (R Z7738 u28 28) u111 111)⟩,⟨Z1837,Z3830,(R Z5964 u68 68),Z1837⟩,⟨Z2310,(R u69 Z4216 69),(R (R Z6456 u28 28) u85 85),Z2310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2348,(R u69 Z4248 69),(R (R Z6488 u85 85) u116 116)⟩,⟨(R u7 Z707 7),(R u126 (R u120 Z2812 120) 126),(R Z4874 u76 76),(R (R (R Z6999 u28 28) u70 70) u116 116)⟩,⟨(R Z1205 u56 56),Z3318,Z5263,(R (R Z7767 u28 28) u111 111)⟩,⟨Z1879,Z3859,(R (R Z5984 u68 68) u85 85),Z1879⟩⟩,⟨⟨Z267,(R u63 (R u48 Z2407 48) 63),(R (R u69 Z4400 69) u93 93),Z6588⟩,⟨(R u90 Z908 90),(R u57 Z2940 57),(R Z4958 u109 109),(R (R Z7228 u28 28) u85 85)⟩,⟨Z1391,Z3434,Z5468,Z1391⟩,⟨(R u7 Z1986 7),Z3881,(R (R Z6092 u70 70) u111 111),(R u7 Z1986 7)⟩⟩,⟨⟨(R u90 Z485 90),Z2582,(R u69 Z4584 69),(R (R Z6765 u68 68) u77 77)⟩,⟨Z980,(R u63 (R u57 Z3019 57) 63),(R Z5062 u84 84),(R (R Z7320 u77 77) u85 85)⟩,⟨(R u63 Z1569 63),Z3589,(R Z5575 u93 93),(R u63 Z1569 63)⟩,⟨(R Z2183 u122 122),(R (R (R u69 Z4036 69) u76 76) u117 117),(R Z6252 u77 77),(R Z2183 u122 122)⟩⟩,⟨⟨(R Z621 u5 5),Z2686,(R Z4772 u76 76),(R (R Z6918 u70 70) u77 77)⟩,⟨Z1098,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5151 u84 84),(R (R Z7572 u85 85) u101 101)⟩,⟨Z1752,Z3760,Z5777,Z1752⟩,⟨Z2258,(R (R (R u69 Z4136 69) u84 84) u93 93),Z6352,Z2258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 Z2358 62),(R u69 Z4332 69),(R Z6512 u101 101)⟩,⟨(R u7 Z720 7),Z2825,(R Z4910 u84 84),(R Z7055 u77 77)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3326,(R Z5273 u117 117),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z1897 u5 5),Z3863,(R (R Z6008 u68 68) u101 101),(R Z1897 u5 5)⟩⟩,⟨⟨(R u7 Z316 7),(R (R u48 Z2475 48) u64 64),(R (R u69 Z4484 69) u109 109),(R Z6656 u101 101)⟩,⟨Z938,(R u121 Z2954 121),(R Z4977 u93 93),(R Z7294 u77 77)⟩,⟨Z1450,Z3458,(R Z5495 u117 117),Z1450⟩,⟨Z2030,(R u69 Z3898 69),Z6120,Z2030⟩⟩,⟨⟨Z515,(R Z2611 u122 122),(R (R u69 Z4628 69) u109 109),(R Z6797 u68 68)⟩,⟨(R Z992 u28 28),(R u63 (R u57 Z3030 57) 63),(R Z5068 u84 84),(R (R (R Z7337 u77 77) u85 85) u101 101)⟩,⟨(R u96 Z1640 96),Z3620,(R Z5713 u117 117),(R u96 Z1640 96)⟩,⟨Z2189,(R u69 Z4064 69),(R Z6276 u77 77),Z2189⟩⟩,⟨⟨Z653,Z2735,(R (R Z4780 u76 76) u117 117),(R (R Z6923 u70 70) u77 77)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5208 u93 93),(R (R (R Z7646 u28 28) u85 85) u101 101)⟩,⟨(R u99 Z1799 99),Z3778,(R Z5826 u109 109),(R u99 Z1799 99)⟩,⟨Z2262,(R (R (R u69 Z4160 69) u84 84) u109 109),Z6416,Z2262⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u62 Z2367 62),(R u69 Z4352 69),(R (R Z6548 u28 28) u101 101)⟩,⟨(R u48 Z771 48),(R u120 Z2914 120),(R (R Z4917 u84 84) u117 117),(R Z7070 u85 85)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3351,(R Z5290 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z1930,Z3873,(R (R Z6040 u70 70) u77 77),Z1930⟩⟩,⟨⟨(R u7 Z340 7),Z2507,(R (R u69 Z4524 69) u109 109),(R Z6680 u111 111)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R u121 Z2958 121),Z5027,(R Z7298 u77 77)⟩,⟨(R Z1472 u61 61),Z3505,(R (R Z5538 u93 93) u117 117),(R Z1472 u61 61)⟩,⟨(R u57 Z2086 57),(R (R u69 Z3992 69) u76 76),(R Z6212 u101 101),(R u57 Z2086 57)⟩⟩,⟨⟨Z547,(R Z2637 u35 35),(R (R u69 Z4680 69) u117 117),(R (R Z6820 u68 68) u85 85)⟩,⟨(R Z1049 u5 5),(R u121 Z3048 121),(R Z5100 u84 84),(R Z7399 u85 85)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z3710,(R Z5739 u117 117),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2245,(R u69 Z4084 69),(R Z6292 u77 77),Z2245⟩⟩,⟨⟨Z675,Z2772,(R Z4839 u76 76),(R (R Z6940 u70 70) u101 101)⟩,⟨(R u7 Z1137 7),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z5220,(R (R (R Z7685 u85 85) u111 111) u116 116)⟩,⟨Z1818,Z3801,(R Z5942 u111 111),Z1818⟩,⟨Z2282,(R u69 Z4196 69),(R Z6444 u116 116),Z2282⟩⟩⟩,⟨⟨⟨Z164,(R u126 Z2394 126),(R (R u69 Z4380 69) u93 93),(R Z6568 u28 28)⟩,⟨(R u1 Z828 1),(R (R u120 Z2928 120) u128 128),Z4926,(R Z7174 u77 77)⟩,⟨(R Z1364 u28 28),Z3384,(R Z5308 u117 117),(R Z1364 u28 28)⟩,⟨(R (R Z1973 u70 70) u101 101),Z3877,(R (R Z6064 u28 28) u70 70),(R (R Z1973 u70 70) u101 101)⟩⟩,⟨⟨(R u1 Z404 1),(R u121 Z2535 121),(R u69 Z4556 69),(R Z6708 u111 111)⟩,⟨Z971,(R (R u121 Z2964 121) u122 122),(R Z5034 u109 109),(R Z7307 u77 77)⟩,⟨Z1553,Z3534,(R (R Z5560 u93 93) u109 109),Z1553⟩,⟨(R u121 Z2112 121),(R (R u69 Z4012 69) u76 76),(R Z6240 u77 77),(R u121 Z2112 121)⟩⟩,⟨⟨Z609,Z2670,(R Z4734 u76 76),(R Z6897 u70 70)⟩,⟨Z1082,(R (R Z3093 u28 28) u64 64),(R (R Z5109 u84 84) u93 93),(R Z7503 u85 85)⟩,⟨Z1729,Z3735,(R Z5753 u109 109),Z1729⟩,⟨(R u48 Z2253 48),(R (R u69 Z4108 69) u117 117),(R Z6328 u101 101),(R u48 Z2253 48)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),(R u62 Z2789 62),(R Z4866 u76 76),(R (R (R Z6972 u28 28) u70 70) u85 85)⟩,⟨(R u7 Z1146 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5233 u93 93),(R Z7743 u28 28)⟩,⟨(R u99 Z1845 99),Z3833,(R (R Z5968 u68 68) u77 77),(R u99 Z1845 99)⟩,⟨Z2313,(R u69 Z4220 69),(R Z6460 u85 85),Z2313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 (R u48 Z2351 48) 62),(R (R u69 Z4316 69) u93 93),(R Z6492 u85 85)⟩,⟨(R u7 Z710 7),(R u126 (R u120 Z2813 120) 126),(R (R Z4881 u76 76) u109 109),(R (R Z7003 u70 70) u101 101)⟩,⟨(R (R Z1207 u32 32) u56 56),Z3319,(R Z5264 u117 117),(R (R Z7768 u28 28) u116 116)⟩,⟨Z1888,Z3860,(R Z5988 u68 68),Z1888⟩⟩,⟨⟨(R Z270 u5 5),(R u63 Z2413 63),(R (R u69 Z4404 69) u93 93),(R Z6592 u111 111)⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u57 Z2945 57),Z4964,(R (R Z7232 u85 85) u101 101)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z3441,(R Z5477 u117 117),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u7 Z1992 7),Z3882,(R (R Z6096 u70 70) u116 116),(R u7 Z1992 7)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z2585,(R (R u69 Z4592 69) u109 109),(R (R (R Z6767 u68 68) u77 77) u85 85)⟩,⟨Z982,(R u57 Z3020 57),(R Z5063 u84 84),(R (R Z7332 u77 77) u85 85)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z3591,(R (R Z5577 u93 93) u117 117),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2185 u122 122),(R (R u69 Z4044 69) u76 76),(R (R Z6256 u28 28) u77 77),(R Z2185 u122 122)⟩⟩,⟨⟨(R Z623 u5 5),Z2725,(R Z4774 u76 76),(R (R Z6919 u70 70) u77 77)⟩,⟨Z1101,(R (R Z3120 u122 122) u128 128),(R (R Z5153 u84 84) u117 117),(R (R Z7576 u85 85) u116 116)⟩,⟨Z1755,Z3762,(R Z5794 u109 109),Z1755⟩,⟨(R u48 Z2259 48),(R (R u69 Z4144 69) u84 84),(R Z6404 u85 85),(R u48 Z2259 48)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u48 Z2360 48) 62),(R u69 Z4336 69),(R Z6524 u111 111)⟩,⟨(R u7 Z723 7),(R u63 Z2836 63),(R (R Z4913 u84 84) u109 109),(R (R Z7056 u77 77) u85 85)⟩,⟨(R u90 Z1328 90),Z3333,Z5283,(R u90 Z1328 90)⟩,⟨Z1924,Z3864,(R Z6016 u68 68),Z1924⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u48 Z2477 48) u64 64),(R u69 Z4492 69),(R (R Z6664 u101 101) u111 111)⟩,⟨Z940,(R u121 Z2955 121),(R Z5004 u109 109),(R (R Z7295 u77 77) u85 85)⟩,⟨Z1461,Z3471,Z5497,Z1461⟩,⟨(R u48 Z2041 48),(R (R u69 Z3976 69) u76 76),Z6184,(R u48 Z2041 48)⟩⟩,⟨⟨Z519,(R (R Z2612 u116 116) u122 122),(R (R (R u69 Z4636 69) u109 109) u117 117),(R (R Z6806 u68 68) u85 85)⟩,⟨Z1032,(R u63 (R u57 Z3031 57) 63),(R (R Z5069 u84 84) u117 117),(R (R Z7338 u77 77) u85 85)⟩,⟨(R u96 Z1649 96),Z3663,(R Z5726 u109 109),(R u96 Z1649 96)⟩,⟨(R u99 Z2224 99),(R (R u69 Z4068 69) u93 93),(R (R Z6281 u77 77) u111 111),(R u99 Z2224 99)⟩⟩,⟨⟨Z654,Z2738,(R Z4782 u76 76),(R (R Z6928 u70 70) u77 77)⟩,⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R u126 Z3197 126),Z5211,(R (R (R Z7649 u28 28) u85 85) u111 111)⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),Z3780,(R (R Z5833 u109 109) u117 117),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103)⟩,⟨Z2270,(R (R u69 Z4168 69) u84 84),(R Z6428 u101 101),Z2270⟩⟩⟩,⟨⟨⟨Z158,(R u62 Z2368 62),(R (R u69 Z4356 69) u117 117),(R Z6552 u28 28)⟩,⟨(R Z779 u32 32),(R u120 Z2920 120),(R Z4919 u84 84),Z7073⟩,⟨Z1341,Z3372,(R Z5299 u117 117),Z1341⟩,⟨Z1937,Z3874,(R Z6044 u70 70),Z1937⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z2509 57),(R u69 Z4532 69),(R Z6684 u116 116)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R u121 Z2960 121),(R Z5030 u109 109),(R (R Z7301 u77 77) u101 101)⟩,⟨(R u62 Z1509 62),Z3512,(R Z5546 u93 93),(R u62 Z1509 62)⟩,⟨(R u57 Z2089 57),(R (R (R u69 Z3996 69) u76 76) u93 93),(R Z6224 u111 111),(R u57 Z2089 57)⟩⟩,⟨⟨Z551,(R u99 Z2658 99),(R u69 Z4688 69),(R (R (R Z6846 u28 28) u68 68) u116 116)⟩,⟨Z1076,(R u121 Z3058 121),(R (R Z5104 u84 84) u93 93),(R Z7489 u85 85)⟩,⟨Z1712,Z3712,Z5741,Z1712⟩,⟨(R u48 Z2248 48),(R u69 Z4088 69),Z6300,(R u48 Z2248 48)⟩⟩,⟨⟨Z677,(R u62 Z2777 62),(R Z4847 u76 76),(R Z6942 u70 70)⟩,⟨(R u7 Z1139 7),(R u63 Z3229 63),(R Z5224 u93 93),(R (R Z7694 u28 28) u111 111)⟩,⟨Z1834,Z3803,(R (R Z5956 u68 68) u70 70),Z1834⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R u69 Z4200 69) u93 93),Z6448,(R (R Z2291 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨Z261,(R (R Z2396 u109 109) u112 112),(R (R u69 Z4384 69) u93 93),Z6572⟩,⟨(R u1 Z830 1),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z4929 u109 109),(R (R Z7176 u77 77) u85 85)⟩,⟨Z1372,Z3385,(R (R Z5423 u93 93) u109 109),Z1372⟩,⟨(R (R Z1974 u70 70) u101 101),Z3878,(R Z6068 u70 70),(R (R Z1974 u70 70) u101 101)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R u69 Z4560 69) u109 109),(R (R (R Z6715 u68 68) u70 70) u77 77)⟩,⟨Z973,(R u62 (R u57 Z2966 57) 62),Z5045,(R (R Z7308 u77 77) u85 85)⟩,⟨Z1564,Z3545,(R (R Z5561 u93 93) u109 109),Z1564⟩,⟨Z2157,(R (R u69 Z4016 69) u76 76),(R Z6244 u77 77),Z2157⟩⟩,⟨⟨Z615,Z2675,(R Z4742 u76 76),(R (R Z6901 u70 70) u77 77)⟩,⟨Z1084,(R (R Z3094 u28 28) u64 64),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z7506 u85 85) u101 101)⟩,⟨Z1732,Z3737,Z5755,Z1732⟩,⟨(R u48 Z2254 48),(R u69 Z4116 69),(R Z6340 u111 111),(R u48 Z2254 48)⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R u62 Z2790 62),(R (R Z4868 u76 76) u109 109),(R (R (R Z6976 u70 70) u85 85) u101 101)⟩,⟨(R u7 Z1148 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5248,(R (R (R Z7757 u28 28) u101 101) u116 116)⟩,⟨(R u99 Z1846 99),Z3835,(R Z5972 u68 68),(R u99 Z1846 99)⟩,⟨(R Z2316 u61 61),(R (R u69 Z4224 69) u109 109),(R (R Z6472 u85 85) u101 101),(R Z2316 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12245 ok12245)
