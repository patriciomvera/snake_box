import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s27494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328481320) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 9150666019036560490540) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503777987) (lf 6272586616372495335436) (lf 15503777987) (lf 15503777987)) (lf 1941677)) (node (node (lf 1155085) (lf 954863185621057590) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 8265096208204882935862) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 7969885235038023893014) (lf 14027448519) (lf 14027448519)) (lf 974951)) (node (node (lf 10403111059) (lf 6641602571436743295004) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 134705744773128) (lf 12550824083) (lf 12550824083)) (node (lf 16577716423) (lf 1044949473899970598) (lf 16577716423) (lf 16577716423)) (lf 3277089)) (node (node (lf 8043618172539877081226) (lf 100062269456424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094009373) (lf 1103503967650562116) (lf 4094009373) (lf 4094009373)) (lf 53332690018337) (lf 3391835))) (node (node (node (lf 1204359) (lf 9328951336) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 837768493448773684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8781541968785162420236) (lf 1663051) (lf 1663051)) (lf 62129856716849)) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 9150539925943575281722) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 1044931880908357658) (lf 62128917192781) (lf 62128917192781)) (lf 2007261)) (node (node (lf 99516339626131) (lf 8855247889082935050268) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 1103512759985618956) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 1044949474571059248) (lf 16711885013) (lf 16711885013)) (lf 3522861)) (node (node (lf 120956816408724) (lf 1080969471201902632) (lf 120956816408724) (lf 120956816408724)) (node (lf 7084410014100092207262) (lf 1044912088490803208) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1892579) (lf 3506533))) (node (node (node (lf 4630683653) (lf 954857684640038923) (lf 4630683653) (lf 4630683653)) (node (lf 3288670245) (lf 8265096207105371308084) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104516) (lf 7010555462912068419604) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1085498367919390896)) (node (node (lf 1302663) (lf 1117004865827602443) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 9150566950839874437184) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 999903577189629984) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 1252030385236402182) (lf 9150449837458353291292) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4362526761) (lf 1103492969715548186) (lf 4362526761) (lf 4362526761)) (node (lf 121510733373595) (lf 1044949476047454278) (lf 121510733373595) (lf 121510733373595)) (lf 3391803)) (node (node (lf 12819095707) (lf 1035951066443415592) (lf 12819095707) (lf 12819095707)) (node (lf 12953567408) (lf 7674593206973476683784) (lf 12953567408) (lf 12953567408)) (lf 131407277777095) (lf 3375481))) (node (node (node (lf 1237127) (lf 981883684142137396) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 9150620987438333214772) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1044926383081701398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023603)) (node (node (lf 5436088337) (lf 136348770959460) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880016) (lf 9150621005030519259220) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12544308436063486509076) (lf 1044928583044513828) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3162391)) (node (node (lf 14496743560) (lf 837768490630152232) (lf 14496743560) (lf 14496743560)) (node (lf 105015911276699) (lf 134705745002532) (lf 105015911276699) (lf 105015911276699)) (lf 14832803997) (lf 3457353)) (node (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 6493920523659648335884) (lf 46734412128323) (lf 46734412128323)) (lf 16644907238) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 100064618266664) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 7822239241346715402292) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973270597) (lf 855760899175350284) (lf 5973270597) (lf 5973270597)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 1035927976699265078) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 1044949472826228758) (lf 14966972619) (lf 14966972619)) (lf 16712130743)) (node (node (lf 14161240211) (lf 7527046286976412385308) (lf 14161240211) (lf 14161240211)) (node (lf 4094074901) (lf 1103466580496564236) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568621060294) (lf 8781541985277836836906) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3211559)) (node (node (lf 33537319477275) (lf 918836583665713192) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356244511) (lf 1103496271471706186) (lf 35738356244511) (lf 35738356244511)) (lf 1585320401457315872) (lf 3162463))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 7527136372163099492404) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 7305586274501646270484) (lf 13893214411) (lf 13893214411)) (lf 202317723467824)) (node (node (lf 385041) (lf 981890281211904064) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1080966172667314234) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 7674728324857902694426) (lf 132505178595533) (lf 132505178595533)) (lf 210014640652382)) (node (node (lf 14295474325) (lf 7527091322972686172188) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 134705744871444) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 7969885257028256448574) (lf 2040025) (lf 2040025)) (lf 3309873)) (node (node (lf 1302559) (lf 112156897542184) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1044917586049024008) (lf 864796144030826654) (lf 864796144030826654)) (lf 1859747) (lf 3457383))) (node (node (node (lf 13221568645) (lf 94564711235595) (lf 13221568645) (lf 13221568645)) (node (lf 10920688686960707141640) (lf 9150539922645040398388) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912724082885) (lf 7674737328758622568468) (lf 114912724082885) (lf 114912724082885)) (lf 974931)) (node (node (lf 1695903) (lf 1117009263874179083) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 9150620994035402981440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 127556502716448) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 1237139) (lf 1116978477548732444) (lf 1237139) (lf 1237139)) (node (lf 8120705077) (lf 134703328296992) (lf 8120705077) (lf 8120705077)) (node (lf 999920078253867162) (lf 1044953874765119568) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309887)) (node (node (lf 14966841503) (lf 136347495727144) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1044942874816839688) (lf 5033730115) (lf 5033730115)) (lf 131407143526567) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 98962757812235) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538393350181) (lf 7822257256844736544822) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1044931880639922198) (lf 1695823) (lf 1695823)) (lf 1108019663920054450)) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1117015860944076896) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 7674728330355460833316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293463)) (node (node (lf 50031738724379) (lf 981883680853491752) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454618) (lf 134705745018918) (lf 104466155454618) (lf 104466155454618)) (lf 6510338139) (lf 3342667)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7453151215494289850380) (lf 55531042086981) (lf 55531042086981)) (lf 15906463915) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 105562176487464) (lf 548883) (lf 548883)) (node (lf 98967120789636) (lf 8486322028001467220020) (lf 98967120789636) (lf 98967120789636)) (node (lf 5973270537) (lf 1044926382410612748) (lf 5973270537) (lf 5973270537)) (lf 13503521126143398363182)) (node (node (lf 112710479126669) (lf 1035927979182309430) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1071984264730230806) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 46732801122323) (lf 6715425576528734748700) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 1103475376589717516) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568620961942) (lf 1044939578966261808) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3326247)) (node (node (lf 33537319477269) (lf 1035930175722176552) (lf 33537319477269) (lf 33537319477269)) (node (lf 96111964126363120197550110) (lf 1103512764549021776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709958095064) (lf 3440993))) (node (node (node (lf 1597603) (lf 810742494416699403) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 864790091213045812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698537163) (lf 6051225691885624573972) (lf 14698537163) (lf 14698537163)) (lf 132507192074417)) (node (node (lf 1187979) (lf 105562176782400) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 918839883811356736) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 127554354970656) (lf 132505178579089) (lf 132505178579089)) (lf 3187075)) (node (node (lf 99516339626117) (lf 8264979100320919928860) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161190) (lf 1103475377260806166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 1071984267414585406) (lf 16711950553) (lf 16711950553)) (lf 3506485)) (node (node (lf 6375612447) (lf 1008922871206674472) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 747672307484590088) (lf 4362592289) (lf 4362592289)) (lf 13134604253569890156580) (lf 3408241))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 1008905279289163828) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 1044957169273520148) (lf 112713566560397) (lf 112713566560397)) (lf 679987)) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 9150593979034708475980) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 972891874627551264) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 10134659209) (lf 819749693805658152) (lf 10134659209) (lf 10134659209)) (node (lf 1405189058732671028) (lf 16443572256) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15101305051) (lf 1044957173836922968) (lf 15101305051) (lf 15101305051)) (lf 3162439)) (node (node (lf 10625612834976808796176) (lf 6715425585324827770924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 1044953869933281288) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 3375485))) (node (node (node (lf 106507) (lf 1116991671687872523) (lf 106507) (lf 106507)) (node (lf 11068316686594672508940) (lf 7822284278442500816950) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449747535) (lf 7674701301061115166742) (lf 7449747535) (lf 7449747535)) (lf 958549)) (node (node (lf 1204243) (lf 837755296490520604) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1103464381204840456) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 1044931881713664038) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293467)) (node (node (lf 102814874558611) (lf 1080962874132037672) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124085) (lf 1103496269726875696) (lf 4094124085) (lf 4094124085)) (lf 123710025195727) (lf 3457357)) (node (node (lf 12013887651) (lf 7822284272944942678060) (lf 12013887651) (lf 12013887651)) (node (lf 116561924366530) (lf 1044916486805815308) (lf 116561924366530) (lf 116561924366530)) (lf 15235375275) (lf 774704900767711243)))) (node (node (node (node (lf 1138821) (lf 116557292929064) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 7527109350565335220276) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352457) (lf 1044931879968833548) (lf 5973352457) (lf 5973352457)) (lf 16040911055)) (node (node (lf 112711552835717) (lf 1116992772475125814) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 9150449853951027707962) (lf 7449485359) (lf 7449485359)) (node (lf 6510223439) (lf 972862187813208090) (lf 6510223439) (lf 6510223439)) (lf 136905708437720)) (node (node (lf 10182836931262867980292) (lf 7822230220953321111580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566636692) (lf 936825696159399948) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526963769429) (lf 7969885249331675054128) (lf 66526963769429) (lf 66526963769429)) (lf 3309867)) (node (node (lf 10478020867438799912972) (lf 954868679756480552) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691372719) (lf 134706148212846) (lf 106115691372719) (lf 106115691372719)) (lf 1859683) (lf 3375461))) (node (node (node (lf 4630585349) (lf 837764092583575563) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 8265060178308352278580) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 855765297221861396) (lf 44535388921925) (lf 44535388921925)) (lf 132507057660081)) (node (node (lf 1695889) (lf 1116998268757737483) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 954868680830386240) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360118928) (lf 972874282441244704) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326211)) (node (node (lf 10256632915856606773254) (lf 7527136358968959959068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 134700509429786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1044949475913236548) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227961)) (node (node (lf 4228112407) (lf 1008926169741606952) (lf 4228112407) (lf 4228112407)) (node (lf 11806208975238779502624) (lf 7674584199774221926408) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 13208400242012121219142) (lf 3506545))) (node (node (node (lf 188423) (lf 864790093561856052) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1035926877187637300) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 1071939182068498454) (lf 121510062301325) (lf 121510062301325)) (lf 2007251)) (node (node (lf 2214731785) (lf 1117015862219309152) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 9150566961834990714964) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 130857453862944) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 10067542152) (lf 1008900880973791272) (lf 10067542152) (lf 10067542152)) (node (lf 11584834534455804051498) (lf 1103490771363348516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15101305045) (lf 3293511)) (node (node (lf 10625756967207516209168) (lf 7822230229749414133804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15235342531) (lf 666609712812425228) (lf 15235342531) (lf 15235342531)) (lf 136905372803303) (lf 3473789))) (node (node (node (lf 1155211) (lf 864791188308672523) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8486367065097252634678) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8781505945485701529622) (lf 6375989319) (lf 6375989319)) (lf 2007221)) (node (node (lf 10134659219) (lf 1008892084880736284) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1103489669972656136) (lf 12550856883) (lf 12550856883)) (node (lf 16577667271) (lf 8191210143922015158310) (lf 16577667271) (lf 16577667271)) (lf 3522845)) (node (node (lf 6862900449933387776138) (lf 918834384642424872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575917) (lf 1103490773510832196) (lf 4362575917) (lf 4362575917)) (lf 14967070879) (lf 3424597)) (node (node (lf 29140078370853) (lf 9150539918246993887276) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366468) (lf 1044917586317459468) (lf 116561924366468) (lf 116561924366468)) (lf 129757540335786) (lf 981870490002604060))))) (node (node (node (node (node (lf 155653) (lf 98965106622504) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 6863008549512073887796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 7010456379322219577356) (lf 15503843527) (lf 15503843527)) (lf 16175177933)) (node (node (lf 42334217805837) (lf 954863185889493046) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 9150539923744552026166) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 8781541974282720559126) (lf 14966989007) (lf 14966989007)) (lf 974903)) (node (node (lf 12013723795) (lf 6715389547731715719196) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1103512759717183496) (lf 1482805) (lf 1482805)) (node (lf 14966907031) (lf 1044957170481479718) (lf 14966907031) (lf 14966907031)) (lf 3293473)) (node (node (lf 1286173) (lf 1080963973643681832) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 134705745264708) (lf 1564735) (lf 1564735)) (lf 53332689952801) (lf 3440987))) (node (node (node (lf 1335431) (lf 126453166161960) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8486340042399976734772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 7969930265536739541004) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 202317723713616)) (node (node (lf 7527046286980976582794) (lf 918839886428602432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 9150566947541339553850) (lf 7449468967) (lf 7449468967)) (node (lf 7584096337) (lf 7453340374375221149722) (lf 7584096337) (lf 7584096337)) (lf 1941725)) (node (node (lf 117110136283283) (lf 9150395794262824747036) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1103472078591655956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777877) (lf 1044953872617635888) (lf 1777877) (lf 1777877)) (lf 3178801)) (node (node (lf 120956816408716) (lf 1116998268757737512) (lf 120956816408716) (lf 120956816408716)) (node (lf 864796144299327662) (lf 1044916486537379848) (lf 864796144299327662) (lf 864796144299327662)) (lf 15504007363) (lf 3539301))) (node (node (node (lf 9463472261) (lf 981879282806915083) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 954862083760619572) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104460) (lf 7305703368091958116372) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1085498367650955440)) (node (node (lf 1433735) (lf 1117004867103031372) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 1008911876358930496) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745107) (lf 127556100014112) (lf 1745107) (lf 1745107)) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 9150503880653881835548) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8120705079) (lf 134705744920602) (lf 8120705079) (lf 8120705079)) (node (lf 122610245066907) (lf 8781587036667273412678) (lf 122610245066907) (lf 122610245066907)) (lf 3440955)) (node (node (lf 14966579355) (lf 1080987063388209192) (lf 14966579355) (lf 14966579355)) (node (lf 1581232) (lf 1044926382142177288) (lf 1581232) (lf 1581232)) (lf 131407277777063) (lf 3408249))) (node (node (node (lf 1368199) (lf 1008905281637974068) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 9150666023434607001652) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 7305703369191469744150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859795)) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564863632) (lf 9150666041026793046100) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1044931881579446308) (lf 117112149942421) (lf 117112149942421)) (lf 3211543)) (node (node (lf 14496727176) (lf 864790088797028392) (lf 14496727176) (lf 14496727176)) (node (lf 105015911211163) (lf 1103512761596231716) (lf 105015911211163) (lf 105015911211163)) (lf 14832738461) (lf 3195211)) (node (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 5704884293) (lf 7010429357724455305228) (lf 5704884293) (lf 5704884293)) (lf 136355549880550) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 100059182333963) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 8043600170231632674868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4765294601) (lf 127552744325132) (lf 4765294601) (lf 4765294601)) (lf 7584211047)) (node (node (lf 95117487743109) (lf 1008906381418037302) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 1080963973644058678) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 8781587010278994346006) (lf 16040714443) (lf 16040714443)) (lf 2023655)) (node (node (lf 7748434236364146507923) (lf 7822194192156302082076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 134699569905676) (lf 3557072917) (lf 3557072917)) (node (lf 999917878626533526) (lf 7674701315354766327856) (lf 999917878626533526) (lf 999917878626533526)) (lf 3227943)) (node (node (lf 15944730714125) (lf 954865381221548072) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 1103500669920936016) (lf 4362592315) (lf 4362592315)) (lf 1585320401054597152) (lf 3318163))) (node (node (node (lf 1597579) (lf 136347495235595) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 7822284277342989189172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 1044917586854330388) (lf 120410282221763) (lf 120410282221763)) (lf 132507192107241)) (node (node (lf 385055) (lf 1008911876090232839) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1116994970223149114) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353743) (lf 7969876230037792391194) (lf 132506252353743) (lf 132506252353743)) (lf 210014640652350)) (node (node (lf 12147925125) (lf 9150404801462079504412) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322663) (lf 1103466581167652886) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930389) (lf 1044949475510583358) (lf 136904298930389) (lf 136904298930389)) (lf 3375413)) (node (node (lf 2214846491) (lf 1080976068271767592) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 693629111553441800) (lf 860289795624386718) (lf 860289795624386718)) (lf 55531981545509) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1080958476085461003) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 981883681524891700) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 7969885233938512265236) (lf 121510062301387) (lf 121510062301387)) (lf 974899)) (node (node (lf 1695919) (lf 1117009265149542484) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 9150666030031676768320) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1794259) (lf 936857579513495584) (lf 1794259) (lf 1794259)) (lf 3178765)) (node (node (lf 12282224791) (lf 9150620974244193681436) (lf 12282224791) (lf 12282224791)) (node (lf 8120606761) (lf 134704133701664) (lf 8120606761) (lf 8120606761)) (node (lf 999920078253801626) (lf 8781623070961850581072) (lf 999920078253801626) (lf 999920078253801626)) (lf 3350935)) (node (node (lf 999903581552459926) (lf 1080990361923141672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5033746499) (lf 7674737322161552801800) (lf 5033746499) (lf 5033746499)) (lf 127008828350631) (lf 3506553))) (node (node (node (lf 9731907717) (lf 98965375451188) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 8264979114614571089974) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8781442895090918227990) (lf 5436465227) (lf 5436465227)) (lf 2007157)) (node (node (lf 11879456905) (lf 774704900767809564) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 9150666047623862812768) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406036) (lf 1044942876695887908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 1008905279020367912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 134705745051690) (lf 104466155389082) (lf 104466155389082)) (lf 6510338127) (lf 3375437)) (node (node (lf 11476983971) (lf 837764095402262572) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128261) (lf 7674512144379207122956) (lf 46734412128261) (lf 46734412128261)) (lf 16040878283) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 105557411561483) (lf 548899) (lf 548899)) (node (lf 810742502000967812) (lf 8855256909476329340980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973352517) (lf 1044928581433901068) (lf 5973352517) (lf 5973352517)) (lf 16175194343)) (node (node (lf 112711552868493) (lf 1116992771199516679) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 7527136375461634375738) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 738675003700281370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147481)) (node (node (lf 29139004465157) (lf 6862999529118679597084) (lf 29139004465157) (lf 29139004465157)) (node (lf 134152566751396) (lf 855760902866583564) (lf 134152566751396) (lf 134152566751396)) (node (lf 1108007568218308758) (lf 7305793455477668479024) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3408169)) (node (node (lf 10478020867438799962132) (lf 1080966172666970152) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115691405495) (lf 1103503968992739416) (lf 106115691405495) (lf 106115691405495)) (lf 123709958095056) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 810742500255236140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8486367063997741006900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 7010456383720266088468) (lf 14698504387) (lf 14698504387)) (lf 132507191877809)) (node (node (lf 1187975) (lf 105559827677195) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 8855355995265201438784) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 127554489204768) (lf 132506252353681) (lf 132506252353681)) (lf 3195139)) (node (node (lf 117110136348821) (lf 837755299309240348) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161174) (lf 1103489670912180246) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 7674737355146901635140) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 2080595991) (lf 116554944118824) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 127552475889672) (lf 35738356162593) (lf 35738356162593)) (lf 1603345245796859940) (lf 3441009))) (node (node (node (lf 13221666949) (lf 819754097288069172) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 8486511179185817124916) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 1071984264596013076) (lf 121510062301381) (lf 121510062301381)) (lf 13651122103079349665842)) (node (node (lf 2214731789) (lf 123152013983755) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1035940071327170636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 127557308121120) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 14563860629) (lf 837764092583575592) (lf 14563860629) (lf 14563860629)) (node (lf 1405189058732671016) (lf 1103473179177041956) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14832853205) (lf 1071984269159415896) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 10625756950164884652048) (lf 6862999537914772619308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 1044957168468213768) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394278) (lf 3391869))) (node (node (node (lf 221195) (lf 1116991672963498036) (lf 221195) (lf 221195)) (node (lf 11068316684945203691532) (lf 8043645207327418089526) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5302214727) (lf 7969849206241004863510) (lf 5302214727) (lf 5302214727)) (lf 958517)) (node (node (lf 1543675923) (lf 864776894657396764) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1103466580228128776) (lf 12550840499) (lf 12550840499)) (node (lf 14564352199) (lf 7231979452087373643814) (lf 14564352199) (lf 14564352199)) (lf 3326235)) (node (node (lf 120409073885339) (lf 1116991671687872552) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 1103500667773452336) (lf 4094124077) (lf 4094124077)) (lf 123710025195679) (lf 3490125)) (node (node (lf 15235113123) (lf 9150449846254446313516) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 8781316788803793485836) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857723248842) (lf 810733704162213916)))) (node (node (node (node (lf 1204357) (lf 119855827861544) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 7822257255745224917044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477229061658427460) (lf 1044942875085275148) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 16040911023)) (node (node (lf 112711552966797) (lf 864793392096739386) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8855355991966666555450) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 999883785980084250) (lf 62128917192783) (lf 62128917192783)) (lf 1121531563521933528)) (node (node (lf 10537312403) (lf 8264952078723155656732) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1103496267310956556) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1044943977012838448) (lf 8120901717) (lf 8120901717)) (lf 3440941)) (node (node (lf 86322065875085) (lf 981890277923356712) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 5460866824533992112136) (lf 106115691372703) (lf 106115691372703)) (lf 6913040483) (lf 3391845))) (node (node (node (lf 1409392645) (lf 837764098019508268) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 918833286741590068) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 127553281196052) (lf 44535388921869) (lf 44535388921869)) (lf 132506789224625)) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 8486457142587358347328) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 999895880608120864) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3416479)) (node (node (lf 1252017190627065862) (lf 7822284264148849655836) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362526773) (lf 1103475377529241626) (lf 4362526773) (lf 4362526773)) (node (lf 1558297154224209946) (lf 1044953873959813188) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277113)) (node (node (lf 6375596055) (lf 119853479051304) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 1044925282630533128) (lf 12953567408) (lf 12953567408)) (lf 13208400242012121219110) (lf 3359091))) (node (node (node (lf 319495) (lf 864790093830291508) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 1080962874132430900) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1044925283570057238) (lf 130306155323533) (lf 130306155323533)) (lf 2007219)) (node (node (lf 3288473609) (lf 131948912345099) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1008922871475208276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 6494001601647080685604) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293455)) (node (node (lf 118757323341960) (lf 94564711235624) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834534455804051482) (lf 1103496268921569316) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15101305037) (lf 3342663)) (node (node (lf 1335331) (lf 8043591158634331406380) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 6051198665889813790732) (lf 14161633475) (lf 14161633475)) (lf 136355549880550) (lf 3506557))) (node (node (node (lf 1269899) (lf 864791193341919286) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 8855301946572114755638) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 7969876227838769135638) (lf 7449731143) (lf 7449731143)) (lf 991351)) (node (node (lf 10403094675) (lf 85768618180636) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1103490769484300296) (lf 12282388643) (lf 12282388643)) (node (lf 14564253847) (lf 1044939578295173158) (lf 14564253847) (lf 14564253847)) (lf 3178785)) (node (node (lf 8043492070650799079562) (lf 954863182198259752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575901) (lf 1103492972534120516) (lf 4362575901) (lf 4362575901)) (lf 1008928926708908190) (lf 3473749)) (node (node (lf 55528357437477) (lf 1008900881242652716) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 8781325796003048243212) (lf 1630279) (lf 1630279)) (lf 130857051963562) (lf 1116978478555529244))))) (node (node (node (node (node (lf 286725) (lf 98959536488459) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 7084369478396991160372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 7969687071156861091852) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177901)) (node (node (lf 80999653353768227677749252) (lf 981884783385329718) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 9150566945342316298294) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1044946174291296278) (lf 16040730831) (lf 16040730831)) (lf 16712130791)) (node (node (lf 14161207443) (lf 6862963500321660567580) (lf 14161207443) (lf 14161207443)) (node (lf 3557187605) (lf 666609718516678668) (lf 3557187605) (lf 3557187605)) (node (lf 16577716375) (lf 7305703380186586021930) (lf 16577716375) (lf 16577716375)) (lf 3195173)) (node (node (lf 18143888236565) (lf 1116992771199516712) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 1103496271203270726) (lf 35738356244535) (lf 35738356244535)) (lf 53332287299617) (lf 3490139))) (node (node (node (lf 1597575) (lf 131948911853579) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 8855274923874838855732) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175256455500754599946) (lf 1044949472155140108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 202317723713584)) (node (node (lf 7527046286980775231620) (lf 954868683179196480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8855446063959214129210) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 7969849208440028119066) (lf 62128917192721) (lf 62128917192721)) (lf 16376496348)) (node (node (lf 10537312389) (lf 6863008536317934354460) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841255) (lf 1103475377126588436) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 1044957171152568368) (lf 16711950553) (lf 16711950553)) (lf 3244337)) (node (node (lf 990878240020267148) (lf 954875276826345512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144299327646) (lf 6051207670890045292552) (lf 864796144299327646) (lf 864796144299327646)) (lf 15504007331) (lf 3359079))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 10000343173) (lf 10000343173)) (node (lf 2751766537) (lf 8486457135990288580660) (lf 2751766537) (lf 2751766537)) (node (lf 1495237412451287052) (lf 1044931880505704468) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1085497268139327664)) (node (node (lf 1695879) (lf 1117009263874179079) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9150593972437638709312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 936856480001851424) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 10671546515) (lf 9150539909450900865052) (lf 10671546515) (lf 10671546515)) (node (lf 8120623145) (lf 134701180551200) (lf 8120623145) (lf 8120623145)) (node (lf 122610245001371) (lf 1044953874094030918) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 12819095703) (lf 1117015860944044072) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1044931879700398088) (lf 1597507) (lf 1597507)) (lf 135805324288199) (lf 3424633))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 7084387493895012302902) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7674638250666331865110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859763)) (node (node (lf 9731940489) (lf 1117024658043895920) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1117012562409193562) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7674701308757696561188) (lf 119311307415701) (lf 119311307415701)) (lf 3227927)) (node (node (lf 1269787) (lf 918833285130780712) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1103489671985922086) (lf 102816351084699) (lf 102816351084699)) (lf 8265136760400524181660) (lf 3244363)) (node (node (lf 11476967587) (lf 7084369473998944649260) (lf 11476967587) (lf 11476967587)) (node (lf 6778626117) (lf 7231790286609372577804) (lf 6778626117) (lf 6778626117)) (lf 16644964585) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 100064886702120) (lf 548875) (lf 548875)) (node (lf 98967590576290) (lf 8264961099116549947444) (lf 98967590576290) (lf 98967590576290)) (node (lf 5973352519) (lf 7231862344203410636812) (lf 5973352519) (lf 5973352519)) (lf 7584211023)) (node (node (lf 112709673787525) (lf 100062269456395) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 1116992771199893558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 8781623039076013375510) (lf 14966972615) (lf 14966972615)) (lf 16577781943)) (node (node (lf 1220629) (lf 774704904525938716) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 1103472078054785036) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568621060246) (lf 7969849220534656024624) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3260711)) (node (node (lf 33537051025429) (lf 1008908577555300392) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592311) (lf 1103503968455868496) (lf 4362592311) (lf 4362592311)) (lf 123710025212113) (lf 3342687))) (node (node (node (lf 1335443) (lf 136348770959400) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8043645206227906461748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 8781325800401094754324) (lf 13758980291) (lf 13758980291)) (lf 132507192107185)) (node (node (lf 647215) (lf 1008911876090232843) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 9150620990736868098106) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353741) (lf 1044942876024799258) (lf 132506252353741) (lf 132506252353741)) (lf 210014640521278)) (node (node (lf 14295408773) (lf 7084387479601361141788) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 134700240994326) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 1044953873557159998) (lf 15101272277) (lf 15101272277)) (lf 3424565)) (node (node (lf 2214846487) (lf 1117004865827602472) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 6125012661583527231496) (lf 1581121) (lf 1581121)) (lf 1603345245797105732) (lf 3309935))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 8486484157588052852788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8781541973183208931348) (lf 130306155323595) (lf 130306155323595)) (lf 811091)) (node (node (lf 7600842271574581133446) (lf 1117012563415990362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 8486457149184428113996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 972886377069330464) (lf 1728707) (lf 1728707)) (lf 3195149)) (node (node (lf 1302679) (lf 9150666010240467468316) (lf 1302679) (lf 1302679)) (node (lf 8120705065) (lf 134704670638112) (lf 8120705065) (lf 8120705065)) (node (lf 990912328639266970) (lf 1044957173300052048) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522881)) (node (node (lf 53328528793629) (lf 1117019159478976552) (lf 53328528793629) (lf 53328528793629)) (node (lf 13356277955) (lf 1044943974328483848) (lf 13356277955) (lf 13356277955)) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 79174032212100) (lf 1080962874132037643) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068316686594672508964) (lf 9150422830154240180278) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465223) (lf 7231979443291280621590) (lf 5436465223) (lf 5436465223)) (lf 991349)) (node (node (lf 14026940553) (lf 810733698323644444) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 1117019159478976612) (lf 3557187603) (lf 3557187603)) (node (lf 9002984002601856041108) (lf 1044946175230820388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 102815008792731) (lf 98962757812264) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 1103512761998884906) (lf 102816283967642) (lf 102816283967642)) (lf 12913153249393756454942) (lf 3391821)) (node (node (lf 12013854883) (lf 9150422824656682041388) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 7969660049559096819724) (lf 117111747289283) (lf 117111747289283)) (lf 16040878251) (lf 100064886702087)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 98967590576260) (lf 9150404814656219037748) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436383241) (lf 7010555458514021908492) (lf 5436383241) (lf 5436383241)) (lf 16175194319)) (node (node (lf 95118293049477) (lf 1116992772206690358) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 7822284280641524072506) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 855768595756744730) (lf 1712209) (lf 1712209)) (lf 1693419988264583256)) (node (node (lf 46731190509573) (lf 7084360458003596869660) (lf 46731190509573) (lf 46731190509573)) (node (lf 134152566751380) (lf 1103489670241091596) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777753) (lf 1044942877501194288) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 10478020867438799962124) (lf 1116994970222805032) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115691405487) (lf 134705745428568) (lf 106115691405487) (lf 106115691405487)) (lf 123709958062288) (lf 3490145))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 8855301945472603127860) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 7969687075554907602964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507057856721)) (node (node (lf 1302673) (lf 1035933476472012864) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 9150503900445091135552) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670284) (lf 855780690384781344) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 8855274910680699322396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 1103496267982045206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 1044943978355015748) (lf 52232909840411) (lf 52232909840411)) (lf 3178809)) (node (node (lf 4228112411) (lf 1080980466318344232) (lf 4228112411) (lf 4228112411)) (node (lf 4362575905) (lf 6125057697579801018376) (lf 4362575905) (lf 4362575905)) (lf 1892455) (lf 3457393))) (node (node (node (lf 13221798021) (lf 819754097556504628) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 8855446060660679245876) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 891795194289324054) (lf 130306155323589) (lf 130306155323589)) (lf 2023669)) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1117004865827799116) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369477) (lf 127557845057568) (lf 48933972369477) (lf 48933972369477)) (lf 3211535)) (node (node (lf 14563860617) (lf 864785690750451752) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 1103478676735262756) (lf 1531963) (lf 1531963)) (lf 14832853197) (lf 3227975)) (node (node (lf 10625756967207516225564) (lf 7084360466799689891884) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13624729795) (lf 5534689831825006821388) (lf 13624729795) (lf 13624729795)) (lf 9076843046387410583718) (lf 3416479))) (node (node (node (lf 352267) (lf 837769595577647158) (lf 352267) (lf 352267)) (node (lf 11068316686594672459788) (lf 8265006136212335362102) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6375989323) (lf 8191210135125922136086) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 1812111379) (lf 918820090991149084) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 134699301470216) (lf 12148170915) (lf 12148170915)) (node (lf 14967054535) (lf 7305766428382346068006) (lf 14967054535) (lf 14967054535)) (lf 3375389)) (node (node (lf 120409073901723) (lf 837769590141796392) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 134705745100848) (lf 4094124061) (lf 4094124061)) (lf 15101321375) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112163408068740) (lf 7305586270103599759372) (lf 112163408068740) (lf 112163408068740)) (lf 130857723248810) (lf 819740903416971292)))) (node (node (node (node (lf 1335429) (lf 123154362794024) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8043618184630142189620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224662940811272) (lf 7674737324360576057356) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 1080995317645164718)) (node (node (lf 6346382602072256233604) (lf 1116994971229945914) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 9150503897146556252218) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 1044925283838492698) (lf 6510223437) (lf 6510223437)) (lf 25502318652)) (node (node (lf 12147925139) (lf 810733701544968220) (lf 12147925139) (lf 12147925139)) (node (lf 4228309031) (lf 999876090942701580) (lf 4228309031) (lf 4228309031)) (node (lf 8120967257) (lf 8781541988576371720240) (lf 8120967257) (lf 8120967257)) (lf 3457325)) (node (node (lf 121506572230797) (lf 1008911876090232872) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911309487) (lf 6124949611188743929864) (lf 105015911309487) (lf 105015911309487)) (lf 6778806339) (lf 3424613))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 8855355988668131672116) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 1044925283435839508) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919587536)) (node (node (lf 1433739) (lf 112156897542155) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 8855392024062220468288) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898653840) (lf 127555160375328) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3482023)) (node (node (lf 1252030385236402194) (lf 864776897073512476) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3691421737) (lf 855768599447978010) (lf 3691421737) (lf 3691421737)) (node (lf 1558295504352788506) (lf 7674755370644922777670) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309881)) (node (node (lf 6375858207) (lf 1117012562409111592) (lf 6375858207) (lf 6375858207)) (node (lf 12953567408) (lf 6494001586253917896712) (lf 12953567408) (lf 12953567408)) (lf 128108608643271) (lf 3424627))) (node (node (node (lf 581639) (lf 918833285130780683) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1116991671688265780) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 7010510428015306260502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023651)) (node (node (lf 5435957257) (lf 136348502524004) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880044) (lf 9150593983432754987092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308436063486623764) (lf 7674593222366639472676) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195157)) (node (node (lf 14496743572) (lf 1116987273641295912) (lf 14496743572) (lf 14496743572)) (node (lf 11584834534455803985946) (lf 1103500666968145956) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15101304989) (lf 3408201)) (node (node (lf 2617548835) (lf 8264952087519248678956) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 6124985642184786214924) (lf 15235375299) (lf 15235375299)) (lf 136355549880550) (lf 3539325))) (node (node (node (lf 1400971) (lf 918834388602028086) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150449851752004452406) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1044942875756363798) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 12013707411) (lf 1080949679992406044) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1103496267042521096) (lf 12282388627) (lf 12282388627)) (node (lf 14967005383) (lf 7305793449980110340134) (lf 14967005383) (lf 14967005383)) (lf 3211553)) (node (node (lf 8043618172539944263818) (lf 981884780365135912) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094074925) (lf 1103496271069052996) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3490133)) (node (node (lf 55528894308389) (lf 9150593961442522431532) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 693631310576697356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1974509) (lf 1116978477548142603))))) (node (node (node (node (node (lf 548869) (lf 98965375057960) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 7527091336166825705524) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436399685) (lf 738667307118886924) (lf 5436399685) (lf 5436399685)) (lf 15906480301)) (node (node (lf 81000833945388945089052676) (lf 981884783653765174) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 9150593966940080570422) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 7969930271034297679894) (lf 13893198023) (lf 13893198023)) (lf 2040055)) (node (node (lf 12013756563) (lf 7084324429206577840156) (lf 12013756563) (lf 12013756563)) (node (lf 4094074917) (lf 1103463281961631756) (lf 4094074917) (lf 4094074917)) (node (lf 16577519767) (lf 1044931881982099498) (lf 16577519767) (lf 16577519767)) (lf 3162407)) (node (node (lf 18143888236557) (lf 864793387331960872) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 134705745281094) (lf 35738356244527) (lf 35738356244527)) (lf 1585320401457315920) (lf 3539291))) (node (node (node (lf 1204363) (lf 136347495235591) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 9150422829054728552500) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 1044957168736649228) (lf 120410416455883) (lf 120410416455883)) (lf 1657386792661942320)) (node (node (lf 253969) (lf 954868683447631936) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 9150593969139103825978) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1044939577489866778) (lf 123709085573325) (lf 123709085573325)) (lf 7449862207)) (node (node (lf 12147990677) (lf 7084369465202851627036) (lf 12147990677) (lf 12147990677)) (node (lf 100617327796375) (lf 855765300913094676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 1044942878440718398) (lf 1843417) (lf 1843417)) (lf 3260721)) (node (node (lf 120956816359564) (lf 1008918473160097832) (lf 120956816359564) (lf 120956816359564)) (node (lf 864796144299262110) (lf 7010438362724686807048) (lf 864796144299262110) (lf 864796144299262110)) (lf 1859779) (lf 3424615))) (node (node (node (lf 11074084997) (lf 94567060504620) (lf 11074084997) (lf 11074084997)) (node (lf 3288670217) (lf 8855392017465150701620) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920055308) (lf 1044939577087213588) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 974947)) (node (node (lf 1433759) (lf 1117009264881107028) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 1116998268758032448) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 972885277557686304) (lf 14295916739) (lf 14295916739)) (lf 3260681)) (node (node (lf 12282159251) (lf 9150593952646429409308) (lf 12282159251) (lf 12282159251)) (node (lf 4362510377) (lf 134701583253536) (lf 4362510377) (lf 4362510377)) (node (lf 999920078253867210) (lf 8781623065464292442182) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522875)) (node (node (lf 14966579351) (lf 131948912345128) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1044939576281907208) (lf 4765294659) (lf 4765294659)) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 1122313) (lf 98965107015732) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 7527109351664846848054) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7969786155846221561878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691)) (node (node (lf 11879456909) (lf 1117024657037197323) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 9150666044325327929434) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1044939578160955428) (lf 121510330671253) (lf 121510330671253)) (lf 3277079)) (node (node (lf 32437673631771) (lf 954862082686615592) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454634) (lf 1103496269055787046) (lf 104466155454634) (lf 104466155454634)) (lf 1826911) (lf 3293515)) (node (node (lf 12013838499) (lf 9150404810258172526636) (lf 12013838499) (lf 12013838499)) (node (lf 6778691653) (lf 7305577262904345001996) (lf 6778691653) (lf 6778691653)) (lf 16040960227) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 102263909990440) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 819754094939258932) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436399625) (lf 1044925282898968588) (lf 5436399625) (lf 5436399625)) (lf 7584210991)) (node (node (lf 95118293082253) (lf 100064887078966) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 9150620988537844842550) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 1044957169407737878) (lf 16040714439) (lf 16040714439)) (lf 2023607)) (node (node (lf 29139004465171) (lf 9150359765465805717532) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 1103473177566429196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004269683425430) (lf 8191210149419573297200) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3309863)) (node (node (lf 18143888187405) (lf 102261292744744) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 134705745363024) (lf 4228341815) (lf 4228341815)) (lf 123710025179345) (lf 3408225))) (node (node (node (lf 1597587) (lf 810742499986800684) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8265006135112823734324) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 693635708623208468) (lf 14698520779) (lf 14698520779)) (lf 132507192074449)) (node (node (lf 81605370723245044590002182) (lf 1008911878976176192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 9150666026733141884986) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 1044949473094664218) (lf 123709085556881) (lf 123709085556881)) (lf 210014103650366)) (node (node (lf 14295670933) (lf 7527109337371195686940) (lf 14295670933) (lf 14295670933)) (node (lf 855784546461073558) (lf 1103472078725873686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885013) (lf 8781623061066245931070) (lf 16711885013) (lf 16711885013)) (lf 3473717)) (node (node (lf 4228128799) (lf 981901273039798312) (lf 4228128799) (lf 4228128799)) (node (lf 4362592305) (lf 1044919785072312328) (lf 4362592305) (lf 4362592305)) (lf 1603345245797105700) (lf 3375473))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 9150566944242804670516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 1044949472692011028) (lf 114912724082829) (lf 114912724082829)) (lf 811059)) (node (node (lf 1187857) (lf 1117012562409111563) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 9150539935839179931724) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728659) (lf 1071965570347876384) (lf 1728659) (lf 1728659)) (lf 3244301)) (node (node (lf 1499287) (lf 810742494416699432) (lf 1499287) (lf 1499287)) (node (lf 1405158271735988264) (lf 134705073340448) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 999919527894007962) (lf 1071984268622544976) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 53330676293661) (lf 1117024657037197352) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 1044949471886704648) (lf 13624713411) (lf 13624713411)) (lf 135805189808295) (lf 3219847))) (node (node (node (lf 1138699) (lf 1116991672695062580) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 7527136373262611120182) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 7305766419586253045782) (lf 6376005711) (lf 6376005711)) (lf 958565)) (node (node (lf 14027202705) (lf 819740897712603164) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1117024657037197412) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1044949473765752868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 120407194837147) (lf 1035926877187244072) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575931) (lf 855780694075883568) (lf 4362575931) (lf 4362575931)) (lf 15101321435) (lf 3440973)) (node (node (lf 15235080355) (lf 7527136367765052981292) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 8191020978444014092300) (lf 117111747289221) (lf 117111747289221)) (lf 16040681643) (lf 85771235426332)))) (node (node (node (node (lf 1106053) (lf 112159246352424) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 7084387492795500675124) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973254153) (lf 7305703363693911605260) (lf 5973254153) (lf 5973254153)) (lf 16175194287)) (node (node (lf 112710479093893) (lf 1116992771199516683) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 8265006138411358617658) (lf 4228259887) (lf 4228259887)) (node (lf 5436465229) (lf 909811792090497050) (lf 5436465229) (lf 5436465229)) (lf 136905708437736)) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 1103490769752735756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 7674737344151785357360) (lf 6510288981) (lf 6510288981)) (lf 3195179)) (node (node (lf 10478020865789331144716) (lf 918839882200645672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691405471) (lf 134705745477726) (lf 106115691405471) (lf 106115691405471)) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 2483101701) (lf 819749699509993516) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 9150449850652492824628) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 738671705165398036) (lf 1679437) (lf 1679437)) (lf 132507057856689)) (node (node (lf 1433745) (lf 1116998269764829248) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8265096213702441074752) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 891809487940616224) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3318163)) (node (node (lf 1237015) (lf 9150422815860589019164) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 134705744887830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275530) (lf 8781541999571487998020) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211577)) (node (node (lf 6375596059) (lf 1117009263874179112) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 6493992579054663139336) (lf 4362477601) (lf 4362477601)) (lf 61029808136231) (lf 3482023))) (node (node (node (lf 73735) (lf 837768496066019380) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 9150593965840568942644) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 972859988789952534) (lf 114912724033677) (lf 114912724033677)) (lf 2007267)) (node (node (lf 5435957261) (lf 1117015860944044043) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 9150666036628746534988) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 127558247759904) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 14563844233) (lf 954857684640038952) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1103489671851704356) (lf 34638576050203) (lf 34638576050203)) (lf 14832853149) (lf 3260743)) (node (node (lf 10625756967207516225552) (lf 7527082324569524437036) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 5682263784414951669772) (lf 14161600707) (lf 14161600707)) (lf 9076870067985174806694) (lf 3441021))) (node (node (node (lf 614411) (lf 864791193073483830) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 864791190724673590) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1044939577221431318) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 1812127763) (lf 954848888546983964) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 1103475376321282056) (lf 12148170899) (lf 12148170899)) (node (lf 14967054487) (lf 7969849215037097885734) (lf 14967054487) (lf 14967054487)) (lf 3490077)) (node (node (lf 120409073868947) (lf 864791188308672552) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362575925) (lf 1103512763341062206) (lf 4362575925) (lf 4362575925)) (lf 14967070927) (lf 3391829)) (node (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 116561454579844) (lf 7969669056758351577100) (lf 116561454579844) (lf 116561454579844)) (lf 130857723052202) (lf 864776899690758172)))) (node (node (node (node (lf 1597573) (lf 9060515880) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8264979113515059462196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477229061658411016) (lf 7969885229540465754124) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 1974385)) (node (node (lf 7526974222789667537028) (lf 1116994970222805003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8855392020763685584954) (lf 7449468971) (lf 7449468971)) (node (lf 7583965261) (lf 1044926383350136858) (lf 7583965261) (lf 7583965261)) (lf 2007277)) (node (node (lf 14295408787) (lf 8486313007608072929308) (lf 14295408787) (lf 14295408787)) (node (lf 4228309015) (lf 134705744805900) (lf 4228309015) (lf 4228309015)) (node (lf 15101272277) (lf 7674755358550294872112) (lf 15101272277) (lf 15101272277)) (lf 3506477)) (node (node (lf 86321998758028) (lf 105559827677224) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309471) (lf 7231754255613330292744) (lf 105015911309471) (lf 105015911309471)) (lf 6778806307) (lf 3457381))) (node (node (node (lf 4630618117) (lf 918828887084204043) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 9150503893848021368884) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 1044926382947483668) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919587504)) (node (node (lf 1695883) (lf 1117004866834595916) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 9150539929242110165056) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 972881979022753824) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 1252030384766599174) (lf 8486367050803601473564) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8120623157) (lf 1103489671180615706) (lf 8120623157) (lf 8120623157)) (node (lf 122610379350171) (lf 7969930297422576746566) (lf 122610379350171) (lf 122610379350171)) (lf 3359035)) (node (node (lf 10671579287) (lf 123152013983784) (lf 10671579287) (lf 10671579287)) (node (lf 1581246) (lf 7010510420318724866056) (lf 1581246) (lf 1581246)) (lf 128108608643239) (lf 3252619))) (node (node (node (lf 1122439) (lf 954862086377865268) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 8855473082258443518004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 8191102048734865047574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023635)) (node (node (lf 3288604689) (lf 136347495727115) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 1117009263874310228) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308434414017740820) (lf 1044926384021225508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227925)) (node (node (lf 118757323341960) (lf 819754091852234792) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584825526706189451290) (lf 1103503965503078436) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14832804045) (lf 3424585)) (node (node (lf 2885984291) (lf 810742497637990444) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 6272559594774731063308) (lf 1613893) (lf 1613893)) (lf 16108036326) (lf 3359103))) (node (node (node (lf 1663115) (lf 918834388870463542) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 9150503894947532996662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 7674737329858134196246) (lf 14027448523) (lf 14027448523)) (lf 8121147447)) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1103503963624030216) (lf 12550824099) (lf 12550824099)) (node (lf 14161600663) (lf 1044942876830105638) (lf 14161600663) (lf 14161600663)) (lf 3244321)) (node (node (lf 8043618171440365453450) (lf 1008906378532012072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074909) (lf 1103500669115629636) (lf 4094074909) (lf 4094074909)) (lf 53332690018385) (lf 3359067)) (node (node (lf 55528894341157) (lf 1116987273641754668) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 6051225687487578062860) (lf 13893165251) (lf 13893165251)) (lf 1941709) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p27494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b47184d5b80c6356a75dc04301ca364238ac715049d394e72980689d73169c0194eb78bfe1a9238ec7b70e393ad614b80df07660b12734ce6903a13ace303845c8db306d402d86d89d6300c41094e79847a39e2757c57b1d5b132c2a647498f161d22364c3210d911da63a58768827303cc09c4eab80f6070c74f4ea9805e006c1fb4e2381e6388a6cac0471b293a560f1820e8e1f18ec07582a9077e0b8236cc0f71d2904f6387878b0dd204f2057c6d9015d3a9e1a28a989d4b03ac751c023003a01b2750c0ef0902033274fc0ef1d3b120c0664e3b9c76022274dc63b0bbd3a6603b81429d2f01d40a14e95864604e2749ce6903ad3a461e584249c4f389c0574e078536381a747c0ef1d153a363a987638f9e1d8a745c07d054e0332744c2d701993a1e19081429d0b149c2cb4e8380c60aa40664e8186461b2273fc323028539f601a80889cf70c6c0a146d38da602ba10ac215043939e606d86c89cef0e2c4ba4e758c760b82739c057047200dc0344e718d8a1c92719c0d9047a0a543644e1387660b2a364c0570d921e2c387821b001e001470946c980ae1b243748e329c4f389c1104e6f8c760b7a70cc0af1c32075a736c26105b51c663c587188eb71d2c3ad4e3b9c7602ba36ac6d5015d394e72981d09cd702d416d424d86ae09326fec0631bf91d063ea87409cd338ac37f4e67856a0e9a6c9c05f008a364a720c07901ce09fc7204e65855208aa731c383077d37f61548dfc9cc31f8c3c0c7d50f011f163e387c48db71b6c05747778faa1dda6dac37105d20d6a38ac7151b6a0b1272fc1c107553976177838f06b51cfe3a3874f0f0e14e235fc35b0d7e1cfa3efc7e10fbe37a272dc0f70285396624280cc9caf12442bd4e3981ca38e272ac58f0a1d1c2e3df870a9ca71bfc362c7bf0d8904ee02c813a9ca31f8439f4e4f81920eaa726c1c90a251b363e786cc858f380c1634d758ca61a746ba87ba9c97391c3564e498cda37a4723c69d1aea1f7a722cd630f3138363298e0d0f31390e6d285ae8faf1f5c34e4e41809a027271bc07500b6078471b824f0e121c5e3e787169c4f389c3854e3f80b638da71ec3e51b4d38ee36987cd0d9538e603c804301391b5e36b80ae8eab1efc3aa4e3783c2087271ac3cb07f91b960688e00828701640a146b5815e1b5c35a86e5028301640a046b180b2036c12380af0da61b5c35886b50d821b94719c069000604e2718c0471b21389671280ae9c5f06ec7054e2d80fe11fc0664e2b8f7e1b92714c0df076e3812713c7bf0dad389636d872985921ade35b87289c470164185834f02721cd4370c7cd0dc1385e02c8e169c1f016401b80d91c0301a40578e010d81050e05786d70d6a1b940a147af8f5e1892383ce0f0e0d38860d981389c3f0edc1624e1d8f9a1c1a376c7cf0dd91d463e687509c3702bc70cce010df505f603d817c9c2f03dc70ac0af0dae1ad4372813a8dcf1b9c3d5870c9c2704e40348e118dc2383e3e686c08dbb074408c86fd0f9e1b72706c7e10f7536f63408dbc9c17016409c4e098d6e1c3a10ac70f015e1adc36d420d841a007410a418180f60602703c1e10435060608081809c0b0b14701c0af0e4638063e686d29bff018c15a8dfd83c608aa6fdc063056a078c11647b58c4a1af635e87b49bf319ec3558d659aca1a526fbc0491b0537d607582de874b01ec0c043a3874a031c1d14df38d1e053c17d8332897b147425184bc9be307b40f786689b8b158c6e2452f8a5e1a626f7c6770d4937b60a783349bd719f434a4de98cf61ab26f3c6950cda1aec3e14de5824e378633c8de08d7f1afc3e8c7d10d39378e3e985869bc30bc418a47d38f1e1aee35d87d30d39377e33d86949bb7368401945218cea130c2908dda9bbb1a0c3564ddb826613aa6ecc5870eee1f543c74da38cee130c2918561025213aa396c69d1b461cb26ebc67705e604bc18a4dd58d0e374e29486998cea1a623dec7bd0ca5374625886408ef31f1c3bc477f8efe1f8437a45d98cea176434286969b9f1dd46e6c7e10efd372e3e3872c9b930f046e3c2d905a20332315c62b0d49371604881a29b87195c6bd4dc18562097a6dfc5ff0aaa10bc22e4dbd8d52188c6ddc7df0fc21eba25ec6950b0e1f143e38790896b12d405c84bc9b73079c0f2836c9b170f546c543138cf20c4a6dbc7071b6b1f343914db3881a2f326d8c0650d1610126d7c7571b5b1eac37345c5880a16f42e286689b570bcc1894da9817e03140194da78cde16cc6d2c69d0f3a368e3e387d69b43079c0f486688a171a2c2858065090e10126cfc491019936762ad84628d371a1434d47898f9a1e226cdc55b08cd366630386a49b2f120c25d4d9580be364e075806c9b23017c0364d8f823a081c0194d8d855a18726c5c07f090e10d2288c5110cbe142a2c6c58d0d4935fe03f83cf1afd36262408d8780ca0f342024d85890212ea6c1c05f01da01b26c0c4830af535fe224847f086935f632c8d7b8ac61a926bcc5371aef1a743bf8d758fc21f426b9c1eb04bd35c63e1879b8faa1e6a6b7c26d1adb1a7438e87b70fb135ae3038d698ab61a926b3c6670cbe06fc0e083329acb1f046b1c7e10fbd358626384c90065357e17783851abb0dbc1ac4d5b83d60abc1194d5986860d344c14d57858209b234ac66d0d29355624f84a315a1) (ReplayFast.packedGroup 6 0x39c05042dd85c602dc16e4fdb87260be41b34fd98ac6026c0d34fd785560eaa7e9cfd307853f562488d8c9f6715647d94fd39dc6165a7e8c59b0b5d3f3e2cd860b0b5e16ec3c687989f9b1f8c2cd879b0b5d3f2e3ca87e89f931de43f24fc7824e0c527afc5611ebd3f1609783149f8715643524fc18ab213a27dfc4cb0a913ef607d81789f770ac41d44fb9898a13a27dbc5fd0d493ed61ea84049f67165c2c883c31f633b8c1df4faf8ce23eaa7d6c6710a2e3eae7d184e087f3014c1fa43f187e2007c1fc444f889e12d27d4c4a31f4f1ae435e86289f4b03a40504fa38efa1eea7d0c6870d3116262b485889f3f154c26284ea9f3b1f0c6ef4f9b885e3c627ccc1731f2f0bcc1b64f958eee1e6c2d6864d09b53e4e26284ee9ebb01c403a8f5c9f230bcc18b4f8f85e60c527c6c14f1f171a3c2894f8985e23df27c3c68f06653e1626184ec9f0735b41394f81898613aa7bfc2f1062d3df6347814f06653dee33c86a49ef309641b64f7789ba1df43e586949eeb155421785469ee7155c7b64f718f1e161a7b7c68f029e148c2864f6d82e615227b5c5690a751e0e26087831ed31de426e4f6785620e9a7b2c7c30d293d8e26285469d130b3c7444f618cb21a927afc12909d53d7616082709bdf17fc6f74f5b822e065a7acc07700e2127c2214f5785aa0f0a7aace510de93d4e12c85f49ea31f441748e5106bd3d3e12c83669e9b09647a5c2f306cd3d26174835e9e8f01dc0388f429e8b04cc18c4f438942110a7a0c1cf03293cfe260853c9cbf0ac41b18e5e8eb3016c3ac87551c121b5c005821c9e7b01dc23b86d29e77006c1054dc58ac63714066807903453ce62aa854c9daf074476b8084982b0a641528c148f7f01643df8daf1c153cde01d805901a63ccc09c8f358dc21b2a799c18f01093cc633c82109e5f16842f947db81aa10f401f87da9e5b15740d34f2b8086027a794c5770996151a793c1bf020205e2792c60708c93c8e18f8e0a9e43021476b81d29e3f03ac78ec0491b213c6e0dc83231c153c6626585510ade151a78bc4f702c53c56106820f05ea0c52789c17902fa04242a344e580a6139275cc5a91d713c462af8dee9e1f15843524f0d8ac60282785c3d907ae19a2784c55b08b93c1e1e883f29e0b12042024f03898613a2780c0cf1b213bfe24784049dfb0bc41894e7581de39d235fc2ef0d7d3bee03081c501993be62ff85f89def0c847054ef580323642748c29b03c201d402d86d70db61c2c38c8e909de701146c84ef18e1a36b40a04eef8c721a92776c55f0d493bae1d482f906d93ba6302828c9dcf0e5c0664ee5850217e433281e9062a0842771c2ab03923a7a770c6031af51b7e0e486de9dbf187476ec5a10bf13b6e30a80cc9db3074c0438ed78d9a1bf276ac3d107ed3b4e01a81871ca5367e2488ea08dbf0ae46cf4119810a046436f86ce9da317f42fc4ecf86423882766c2e906b13b2e21f80869d93157c2754ec7890212da762c3cd07e53b0e01883f49d8336841074eb18cea1a92750c2b90c393a4610d825106360d541d044e589ca0fda73ecda1042538ee2478d869c6f18041444e358e9a1a72719c2b90751389e6d285b09c27381c708c6e71c41115e07484570141383e1e683f69b671804145471580ea098c0ef871487a30f4c1e88668850b0a143524d8f80d238447104d579c8e1aa23f0c7730f750cde3858e06865f0cbc33083368e2b0a4c38a47dd803e3ac23edc0711c75085602d82148fb3016c71345c580ca17123eac1ad1c1d142e285850c8f9f04ac6c7424d80ea09323e6c2971c251f1e03b8e908f7f11d471a4139835a04e2036c06500d91ef60328ea08f6f06b471947ad80e239f23d5c29b1c6d1ea620c8db280d3015c03445b18cde16c210dc05b043502260388088849f01d4127416b80e605aa042c0710109108e03b842287fb01741fe421f80b6087a111c05b0445087602d821c8443016c110413f80b204fa043c071010d0c3e339830e89c319c427044df8ce2137a26ec67109b9094603a8250884b01dc21244db8ce2136a3d3c3791aad16ce33785b28b5b19bc2d645af8cde16ba3cec7c70f791e5e3e387a68ebf1f1c3af476d8f8e1e723a7c7d50ed91ce63df87388dbf1efc36f46d38f9a1b4a3a6c74f0e991d1e3a787468e671d3c39947218e9e1c8237cc74f0df11e563cb87948f0b1e5c3c2477d8f2e1df23b9c7970ee51bde3cb86f68f4b1edc3d447718f6e1dc23b0c7b70ec11e7e3db879e8ca71f84329478d8fc21e923a5c74b0f191e2e3c587ac8e7b1e2c39e473b8f561cea380c7ab0e011ace3e786b28e0b1f3c382469d8fba1a723ddc7db0d391ae63ec869c8ca71eec32940158d720052359c6b30029394e06c80571ca506d61ab81b5053a0e42703c05b1c0d388607b80591c4139960318e648a4315842904ebf8d0e14ba6e0c07d1b811a6e33a869a9b0b03b46c2443580fe10d2052c0790149028603c80a0862f19e418b422b80c608aa119c063046508be031822e845b018c116423180c608c212fc07d04bd35ce03e8d7289d719dc275440580ca101204fc079013d027603c809c814701e405144f18cee13c2276c67709d913a633b84e889df19dc27743158cf20c5218cc67906311a5e33a869682f701ec0bd417980f605e20bfc07b02fd36ae33c8daa9d7b)) (q (ReplayFast.packedGroup 6 0x40fe0dc8e0aa07b15542138f28a07719e46cc486781f60e9240fd03b103e07e4433503b83fe07ec401503980c608b401480cca06f131c1fa5033829e1a3c81950358aba164a819c4cb0a8e3ed4289503187ca16b2816c5af0c9a1372813c517204b0f9c7ca44d78c9a135c2d84ed387023b4a80dc6a32033068c0d0804b01413b7e21784649dbb1dcc3d04ed38106111e35c8771088d37be2b4853699f3181c04d828a994b14b47cf4ca380fe01f476e4c9b8576189264cc76d0f65325e6d28fd0992b0064014821098eb0f9c2d94c3980f201ec0cf4c3587021aea619c667062530be2af8dee981321cc08b87fe980b07ec2d94c0387d2369a5fec49f0c452eae2cd866f1ae92cf60d58ed2964f1a1434b4b1398ea0c8467c48d1893a161a457c5310d3114962928fa090ff156c43f47ed8ab61fb243fc07f00f200ac00c85ff10fd22a63268319021a137a453c3e90b59228e3be84da9123158c231488f8c121aaa445c3e709b5221e1ba888382d240c434e47ed8c061fb243fc3f708c921ee03c807d05aa1fd242ac1171645203e2ac851f1f01203661b818717b51fe634e86f9032d1fb603f8079095a118a372c4c109b9194e03f807b0aa613142a64115870e1b9408a8653101e02ec05e83a10fda37543ff87f90ffe0dd417788550e8e0d6c0b488d11c8e203242ac3750d39203603f807b0996153c2b38ddc8ff301e403d86710ce62c4c59e88cb10e6062c0978b268fdb375444c46e5822a203c3f685290dc91fb640781150fd91fde35c86bd0c451fd6302828a8fe71ed435c47ed9f421b961c7889883271ae43cf85ac822b1b944078653022a064c3f683750d460e3c336807f00fa20dc40686b90f3e17e42d0888f11221fbe0fd8fd08dcb064c08a880f0fde1b941c7838b10f51fbe08a86a30ee91fb61c787f48eeb02fc05e807f00fa3b7c2fb47439c8e1aaa372c6a300f201f416a828a8327064c1c3c0bb017a0eac1df4193901e02ec05e83a10326194c3fa83750cda1eec60487850efa203c08a80bb017a0e840c986530fea21ec813807f00f201ec0868153025e220c3728f190ab622a443f816909823cfc1c38c028dcb40b444581cf197d064e32987f7017602f41d081150ca6203c03f807b06ea064c45484cb0a9e0e262b38e4883270dd4177807f00f201ec0b48c0319460d6c3a187790686409c0c985270ab2156c60288a7114604342608387887a137a0c9c07900f6300c4578c95031e30cc0a9812f1932229a08ac653101e02ec05e807900f6064c29381530eea1fbc1d08115070e1fdc0b4901a870f01ec3fa887b111605a40e78c94822b1fbc3ba819302aa054c291852709ee194c407807f00f201bc03d90250fe61fd43f6888310f605a40e78387071230bc5fe8c9719362eac1a6811508ea1b923f9c38f101d1fbe32987ef101e064c0a987f90eea0dd40b483bf07061fca3fcc2e505de0ba418a88548fe70d6c3a3866d0d391dd60c985150eea194c40788870ff20dd433f8de6832702ec3ba8653101e02f40c987f30ff20eac3ba8887071e302603c8c35203230e40c58c08986b01e403d901a8fe702ec0c98f810ca6203c05e807b0fe60e8460287f5110621ec0b4838b0a363292602cc050686146c4534c05986a1fda3f9c0bb03263e04329880f017a0eac60290330fe6058a819c07900f605a41c7901ba0363252818c7471cb930163fa888302d2146c60247ef8fea0d143f74c3582d2301603c807b180a30d23f9c33f0fe60c64815cd950785326603c807b0982146426e8c059932063c6024193817602f41d58192a04712ec2314193877e064c097902683271dd4454810d0cda194c40790230fea220c43d837502d213043dd86f70f0a064c29c81cf0ace164444550238fee19b41ba8343114e1304811902b1ed1408e2c88567071e3922454c887068622a23fbc3430fed21862b485388eeb01fc03d8eac8ca740c4811866d1b46203c03c807b2052067c0d1810d024e155c329888310aa222c44384c106e214647b446538cda01fc03e82ef0cfe0cfc42f886510c2130428c84dd0eea194c2cc85f8a06301e403d902f8d46068a816c8830a32222a815c8a70a3222ba814c07900f615740d15027a04e21ec1a48854a04f0d0c19f885aa04b22bc1c2888aa047408c03c807b033e049c7d0889910e60cf4416502380f201ec0a9819ea0431e743f2501f8576189a80ec6bd0d713da67b487d69f473e8c26d48759f0a0f7c6d3480f90ea37544508345101d406e619818f180540660c2818717c5405e15781eb04594056154900ca027013c05049a593660f944d25011829e130c274850d0a1e12346c341f183e207cc334500f80ea0a4c36d500d83c608b2746c47307960ff47468424a01711dc1e585b707f9402603b84750da5401e0958318a00b07041b18178a0071a0435550018bfa17ca7ffc63b090212e27fec2a704ee3fee0f2825e978b3fec5e2823f19e13fee11d824717851f7e3ef87c09ff30f9c6d34f6d89963db27fbc6bd0f913fd62fd85ff08693fce03e82b101993fc66c58fef8bfe17d27f6c0f301ee2f5a7f5c1070749385602c8e149fd301540194fe78b461a343344fe585a6181c049828a9fc70a4c0ef8263049d3f8606580b91d4608b27efc62105953ed62438fb48d6b06b435a4fdd83820d8c15883a085c7) (ReplayFast.packedGroup 6 0x4266476834512213d463398f50a12b1464270509392c20d145014f4986e23d22847c2d3051d41ce1a4833b112941661bb8e359c6a0ee2823c77d0f96377a80dcac706762a32808c343141d25364a6811715c5400e336867114913ffe305900292630dc41bf89308d6b016435a4ecb839e42aa490c92106ea289250bcecb142e0dd448a493b9ffe0dfc1bb893a9fff24641bd8a2a9fbf0cfc53b4f6d85aa0ef27aeca3514260d0c5314b9396a22e5c2c18b8e969f2e4c2bf8585169d3d461b88f509eb30dc41bf837712593cce338837f022e1fe2790ca2106ea247276fc85910de0d0c4294ed98d763e72765c37b06de244a5c9cb4d0b062e4a73cc0d31e4139be0698ed89c671a0484c4e1f852e4162364c23f0d9135ce0718fde91b7148c80848d381be387a3dfc1bb0f7d22f614a8e7891671254847486d8c0242da425d093212906de0db9046908b155476f40d781ae3b2a421c0ef1ffd21060778e6e907f00ec799424d853a09323e6c0df0f991f1e23987c68edf155c3b7483d80aa434241cc1c3218120d60e190a88a23203c2884805807642723f8c56320e51eb60e48e328f27155c7b6413980b204e2036c0eb00d917a606887ac8a870dc42f4430d8386150a137c2af1ae509a62fe830d11b609a4137807100ee01d4300880510951dc61fa84e88edf05cc2a5476b82e61524333836c8bd301cc03a8f488a771244221c2b301990c364368269108a180441e85670d4601cc03b837106fa1fc441c84430ed61dc46b18dcd0f2614ec4218173061a2104262854d0bd23f6c1b5883507063772186c76f04de10dc18688b3107e12842c385191f42213a459c6a30b2e068c074901a88871dbc300826f00ee01c4222844307d22102422c2690ce61f841348f5904dd110e03b807104de110c24a8f47107e1a8c2968596907b180441e88450ace09bc339807300ee01c44598f5d0ede1ae43e887711b9a3d1c222853b107e0f7c1f48843108214b487548b3908a19cc6b6483d908a19cc3008d6d1079211630088bc907b01c403a883d108a22ca45ec37706fa20f2436c26904de21b441f8f470ed61dc46e688bd21da180446986a31ed9234e877837d11a543be03980771ed6210a876c60111a60dc41be883891a719cc35c48bd8ce61ae43f8c37f06fa18043f8486d8d462176293859090930df4422c1ff04e51dbe3008848861b1454137867300ee01c41f484450ede1dc43b6877909c2136c26b830d0d7120fe137807700e201d4300884511a620161be81ff04e6201438f426f84de17fc45e483183fa16ba137c26f0c0217fc41f426f8ce601c403a81ff06fa3e0a134c2690bfe2172134c601106217f4436826f10d20f9403b8071093e110c3b7876d0ee619bc2d982690f7520163b983e508891c6e2cd903084df201430085ff04de20c4434885d0e3607ec3b683e50b6509be038807504dd43ae2628fc084df1804418886903f609ba874c2a90461439e016801b042143961fb907b07e9438e0f1822ea1c30c8486c50df8cca17527facff50be943763338334a1b70bcc1b450d983ba08dc10d50d7839215ea820c1e1208143560288134a1470dfc1c089e0a11f103c851508581d60b823d4d085179e1ea45e85085a11e4212869c34d1351150e08485429cd303dc0c380d31cd13cae0728f2aa1a309dc867c1e5041d43362628548a197070c7de50c98b4a00ca6b2c67b1aca1aa2863c5191bcd43161b683aaa187170477f4f2381b201a2734c1ad076239a479150c1891215142bd50bf8bfe169c21685f2921b42fc860890103fa2432860c1f903f6247285fc8eb11f607fc47650bd8aba422285dc68b0ba142e60e283a8a16f096414450b5855208b2859c04f013941462db90509e1b02cc00b8f0d013942c62b181a6a15f130426d50ad8f1e162a76cc03b1db1421e0ee9086a1571f4c2c550a98a8a05ea853c6590caa144a852c1ad01be385276bc0d31dad36be6d783fc8a2301840328511018a03047cf857a827706ec09d50a39a6a10546a050a180ca2e1a84fc55508c53cc6032801700463cc45ac509d831e034c04343f3804a005c2ac83f29db3063c76c509b86461eda84cc60b0b71425e33386610a25000e06d823d052a1b4c70a86c1000601a284acd35082e3512849c40b082234ea848c41516f1423e208840f1a9142360f082149c7f0a6c71f50118d1e40421f9c55b07e5422e5e684091791422630286a4a10f08d482b50859a8210646a250838eae1d546d686d7001204ea840c6630cba143a83fc6791af541f631b85e4a0f7157c7c0507997b206b45ea50778cf61aa283ac42f0be541ce303809b08cd385e0d98e16a0e303040108d7b02f541be0ff85b2a0db04340ac50698b3616b267ec40f082a41a467e506b8aaa3dea834c025002e0fda34bc6870d2d419e344905ea0cb019403084c30a1d04f609e8222908f155c0b981a0905f09dc16d481f903e20bc0fc81fd108d418e2ab86a4a0c30b54107505f80c601841788334a0bb018c82e8247048a336a82ec06300be2ef41208bb49ee3409c7b8505b803a08aa82cc3af04760b2a82bc295042941562ab81a6a0a70774828c2a30439413e6d48404a09b171c806504b8c3216842e845438a860e92824cdf10455411e29a816aa08b13341ee8668a08702cc05883cf00a600ca820c29b0445))) (q (q (ReplayFast.packedGroup 6 0x357455f85171589357628d91da9a1f1a045474cb9875e0ec465c4cc18716357265dccbb075e0edc6604cbb9a1e0ec465d4a95952a0e3c538524b936e0d1c5245249871a0e2c5365247958215a4562524586324522921c0fd01fe19a2792c5631e4926762ab85468e9b1d344ce8ac4a483295c4b5834d145d48fe24f8fa6a3a7018406083a7065d45267739148a37f18043525149a37e45228adca3714c60b0c4b94ee7a3a6456a1cac3951dcd48f66c68ea1077548ee3009234a45b023c169828a957b48b455e52398d16174a91bc1730a9948d62ae86a4a46702dc05a83a8a46307fc0fe895ca08f0f9c82350a9a1521a52823d047215d48be15583a8a45b0d2452347938ade1e4a915ca0103fe298a808d1f90fa1391e1c68e471ffd30161f38c04895f0f9460244a7895e129c0664fdf9fbe40428c6d18d1bbd48a634586692193168c864522782e60da2912c3ed09dd488e02a83f5244300c410746518ca214e290fc10d243d45be337916ea43f0f7c278521d93360d0c4be521b93320d0c4bd479d85ce1a0c3ce52198d1e37b28a5c4cd1fcd39862b488611cc23772892d14b14ad44668928349223144968928a2ca31b46343e1521786fa1f5a04bc097216148560b281a09ee3145c7b852138c9214e2908c4a11f4d483e09280970349483628b83e7215d326664c86289ee3128c7b850f58946409c87a520ba21616ca904c50d0a1e12342bd5207893e1102902c2b72091480e06484b6a4030d344bc4ab3893a2aca7fbcff70c5147fe1798fc6a3fb0afc31251fb899a19a28f7cd7723dd47e66e68538a3ef0f8c24e85171bb242ba7ddc36d1f760da28fac6bb0fc61aba8f9d1b71fee37aa8f8c4950ace161a8f7c4c10a7147b63248fa290c3130443051eba35a28dc1bc89e0a2b747ac1a1915aa3d7257c1a68a04a3d31a0c35551e786fa0afc7d3426d857e09b28f2c2ff06cd478e28b8a86a3c32a0c19e89b6a3bf0d2c19f897aa3bb0cfc4bf51db8a3a2ada8ecd1d914ae145c52451d98a3a146c52051d78a362a028ead1d3237f46fc19d833d1345474e1a4834b067e25da213c483084e11728e8c34906962662811c07900fe02c405f902299ab352466a85831aa1473e8e18366a39b018402f815ea293452451b51cb92c60de44a751c9854e039c16f51c786d20dac03e91c2a38b01ec03e836aa3870bfc1808032a38301ec03c81a4a37f26141a38a7ca37b0d9c2f68668a377127428e8586a37304a40d351b78c16188a8dad14b067e0d2453a453d82ca14f26e7c4c11b9d46ce1c983bea36307fc0fe89589e1f19dc78751af86fa243a8d6c37706fa27ca8d5c68d0b4a19a28a5d14b158946a602580e70139469e19f834b130146962b0812909dd35c66b886949ddb19dc3018eeca34719941b3519f8aa613148cf4fb38a5a3eca8d0c68b0cd13b663368ed8a2eb19b48ba519f89d23e7c8cec3cf07f10e7617c839d06cd466e2a984c500aa014427748a391461e828ccc1ff03fa25524eac9d512020de448a519786ee0dfc1be8906a32b0df43dd519386fa07fc6d3488b8a2e222a8c8c3e716ad463e2608fa2a31b0fa47ca518b92da0d14507518995820d1c4de5187945a46161a68968a3071a3c82251818692267a8bfc3e70a364572775c17b1dd60daa8bec6b90fae1e7c6e5830f0c9e16ba8afd15f0f4145ee00e8e64a2f30d2449551778432337a56dc51d15b527de28e89f6a2eb147476c517385f245c634683349f4719c47d1516f86fa3b628b6cdc707853d063388f409dbb1a3c19a4445888a3b742d85153a2a61f5a3b5c5570ed545ae041844493ab0e041bd89d493e30ddc1be89f0a2d30df40ff8c02a2cf0b9c187516585f20e4c1b44f8381063e0a8a6c0830f761dcc2225127809a027a88dd11b1492453455f511ba24e446a8b1c7a10f461ccc3be9161a2c20c3a8a5c33b150d26761a5899c9e83146c76c474d8692452a1dcc6f90e9a073c1bd836d06ce05941c18f410772020415d828aa2c3194426f515f8efa13828aecf951f39456e1a28962a2b30d1c4d651578696265a8aac34d12c9454e3b690309f570fa47d5515185f23f9a8a7c55702e63d842a4514d86762a0a8a5c347138945264b9834114293bae0bd8eeaa28f0be41cf8366a28b19ec3408aeca2870d1c47f51418ad2392a89fc367038205ea89ec68b0bad44ee19f834b130544e66ef85690fbd44de06483a8a0e719b43378a5c9dbf3b7c8399135916e0cfc43b513383820e9a898c37706e22a62897cacb068e273a896c34d12cd44ae1a5899aa253007c108512786920cfc5384fdf86923f7a892c33f14e5448e1bb87d0a243133401944db89c2136c18584d6a23f04347ec511d868628ca88dca2b06862822808d0111461440e8818a2ea2330d0c50551178c8e1a5288ac7850fd21aa2889c68b0a1144461f384dea21f08dc2dd510d89be442e3be87a0a213247c1bd8a32a20f0ccc882c1bf020205ea55dc3491575440e1a18a0ca2030dfc1bb8940a1ff248c1bd8a36a1fb149c28450fb8982137682384dca1f342a46ef50f78b36064a87ac7b10c4543ce2518622a1e31a0430586a8a1df03bc17050eda1da0d1c19d8982a1db268419e8a7aa1d713046f750d180660c04860c4cf0cd142de4b590ab868a28326e7cdef1b9e136a854c3e71f2a1f0a84ec05507ed) (ReplayFast.packedGroup 6 0x19d433b867923b2045c28b851b128d4d860c7828f12194d7e33c804704220794106869f1d763654145535d8c7617929adc17322c9325e184830b192d4d6612c8fdaa6af2d642078b5aa6ab1b0403453538cea19dc33c814f2235021e3668086a03719d433c901b14b94a4e32b869f25254d464a3811715b94d3e56f851715d12b6e28d8adaa69b195c34f807d00fe17e29a5c6771c1d4706281815c9813043435086750cee19e48e08c0911954d2675d81629c07038c70153478d060e3c1ba8742a68b18049a1c5a10be94d0612c825d041d4cfe2eb9339064a19a299ec2b51bfe4cee11581ed06254ce615a9048a487490c01953379e723e5686585469ecb3e547b2533584aa0db2761c01d1d85029602580a4a6670bd41895267a4ce00ca64cc245048e32642d9476f885e1dba998c49109123cba943c1c3250d49e626592789ce34c041218e70a65f130c996c68f029e143a95ec67725794cae2b49076a65314b427840e58aa215740bd404380860392993c04d1f494c9613d82dc9edf130c7b75323901e156428f932180a613a21acc38f05de0d6291bc5a1246d4c7e2b084ee9b7b182c6de4f09895a3c2298ec6131e5d4c6e35081a0a633078c1949317856a08aa678d317046e0904678531799c608ec66f52138ad2358c6e692130d514c5633886ba96172c2c59c818f16112c2e0c58185161504560a7811507854c4e5f2840917cd4bf64e4897303fe25727d8c1f903f6297208ac0610b2e16447d885910b2e120c08a92890cb61a942ff92fca60300dc98047278e021c9a988c6771f854c3e11e92b2a61b00ac1fa530b83e2097a789c1c106c63c4a984c5c304594c1e299817aa60b0f4c1fa530383e23702738ce7105894c061218068a5ff1a9422a92fd9dde03bc25c52fb816a032425c52f180364bc297cc2ef06b54bde0e18178a5eb01d40398c009c070a647018d72a5e72f845ed871517bd4bc601783f4a5df03ac1e14e93835a3a4c7054c79864231e2976c1eb055e08aa975c0eb05520b82974c20d1d2a4b9e17880510629004e0068013042918362178f388ad718342b586a8a5cb0d0c19f8a28a5c7053c0b052e1a5b6497c90c52df80aa084a96ed2630066047418a52db8b4610042ea529785e24a5c93a5021a0421ab296cc6670cc2143294ac67925294b5e0978318a5ab0e641de4d719ae216ca969c39b077538ce35e85ad1c66101c31152d18866151a967c2b107553f367e68ffe9c0b038c2378e04a59b015493e52cb951e2b2419d8a60a59317fc6bd52c7833605ea961c5c71b0d3cd60f1822a9d3b03b402f81c91d3920d603e82af019907ce12f81f30be5201608088348273201479a8138a19b154c86651d38186018c03092c323a54b162d08f52a5870be419a52c19baa22da95fc4210be533d60318061065d31e618f8cf498bb0194031806118f231742db8c6ea57b154c35252bb8e820d6262fc31f063a317a82fc68f0d0e417c4378895067a20a282fc68f20be214c1a28802a0bf1a3c1a5833f10112356347905e90c7159c3ef481d90c62072444c6650cba0cd2431c8631baa2352431c02325760d2c1a2886311120bc493a52bb86960d14431888925731a3482f52b785760ef295acf5304b2468a7a9c6011ea54a462e6925aa51b378410850ffa20243fa7e7c6811f9d35ce14c8d72917b0c8445e52378bfa4a32792c09b1e49465e2ab923693ab465c4ea48458bfe211241fc0d3107d420e2a892909f73154c7dc50738ce641ca344c689115d3b9613b8ee488c30164841445f88c21a8c22f52b38e1a1b1c034800504394ac60398e16a55f011c6ed52ad8cde1aea955c2d3059a03323efc7df1bbd4aa62b48ddca11f023c84752a780f201fc23252a580f601fc2a652a390962f42933d25f24cd4a863338f86997f197c330810a81cb03940504cb9997234341db8cbea20746d4881499d8aae267294fc6650cba0cca94ec03b035e3b5a94dc4c109bd476e0e483a6933b26742a68f29038603328ebd1d723b5132626284c90749471e0198171238d4a6617c9218a3f71a3c8fd5159a2b228fa8abd15714514a5e0f19218a25744ac516529585e23f9a949c6170be94a462b78fbea51f14744b54ca582523292946c6130be94a2e32586aca1831a2c860528980f601f41b6527d80fe49f2943c1c906d14a160b8812103494a0e1c5835a9d5f3abc2a55281854e0ab42fa5203816a480a735c0c71cd5035e01f80d6a4ff07041d24f3b805a3cea93ec3cf006549ee16a828e9d9b0dc4766527987b610d293bc6670629475e28e91d69a1f1ab46ee8d0ea00719cc8015275829e48647c382b5045949ce2468404a4e30dcc72e526f82de1522936c9b70a2e2712924c68d24be19a2920d249248149761e692629cef497473b8976a4d73c5c0ac512da3a244b45154105866a04143345269816e02d41d352678d1e4302932c5f90c2e097a931c2f505ee00ca733c1c91ccd497e17d925ea4c3018c06191d288af013c22b4d5193fa145c4fc4d2d9aa634b43538d50a4bf0bf4019525d871a0e3c4c3525b856e08b292cc19b02c5000e02d8002a4832a641c78a7c8e9b1d3492052578d1e133c17e8668a4ab25f42b4897ea4a747641a48d5ca4a3492c55f524f829e0cba926c1270631478e8ec8d5d06920cec8edd1e3150529a628c8a689abb)) (q (ReplayFast.packedGroup 6 0x9fc7718b6b16c22d445cb8075053e091423e87d4807f2c2c58f80d105aa19e49b4831b1dd22e3c2058b870902428401c86550cb60b5c1678605166e0ccc594828d192a00fc3de4b2984ee3a2c5b081c1048a363c5a14b0b9dd2195c32a865b05aa18145c78b0126d218cc9af8ebb165217441468b87202e10245854fc98636452201fc1a9166e050458f803f165219d433b867905aa098437186cd1f920f8c1f28adf23a2290a7e4c0890bd2034c57a4b299dd20b5c167860504c24d7c75d8d91008a0a3400c801f16513bd619a914896533aec32b8655171e2c7c59486330f7a3c140a685d3166e4bb418d8f3716a13ba616b84951dd210545808d91008a06445944ee99dd23aec77a8b831f2f013c9a54ef5892a4462774c605092a18f4350867717060fc477484630bde0a32774c6a10cee0fc402a84631d970f3c1fb4eaf86f63b2a62fccdf048a2f0a589cc5f162514fe1b681c106cd05f60e1853f02f93a161c5838d14d539a62bd8c370199398608381789c6b258c8cc899e9bdb3f248574d2b881e101c5e44caf995e34ac6448cd31cd23092403c349100d215e26191a0907720ec42b8373106535ee08b84de994732546514d6d80fe01f4768483b86e20df441d4ca380f201f47744c9386de38d261bc0bf017601fc03d8eae986318046514c098c0e35ea603c6610cca17423fac07900fa1fd2406c80d18612e2e6038c93031630da5b9c66121bd2dc60588ef496bf01f403d8f968a9f132c2a74b4f805e134479c92f70a8d2cbe13c82ab06da07040664b1582523f62502c25910da243614680e7013d1fce33687f2908f36ac7c78051268106460c8830b121a2d3c4868191108e0d2c19f830b022a045c08686a1172628144778b2f12fd211e0c8830b0612211c58a83c30cea19dc55f8ff9158d2d3633a8679169a452258ac19106162c545a7ca0523bd2c560c881170616045408686a10cea2c545c98b4f067a24ac5978a86969f2e4c350867511fe2714597c1a7165e2d145ae8b5b0b062d7c75d9384965f19e49b04b1583220c2c502c31b021a053c0ac80eb26be364475d8b4516b62cbc0248b0d16ae10fc09c4847832204343508347108e2c5408b8a05034e2d360a78ebb02b12c5633a86770cf2492a502c67511fd211e0c883ad06160c2433a86770cf2446c7fc901a8cff35b413a4191822a043433f8191075a2dc458a41918cea19e433f8115169a281451b8847032242b45318f5712e627841068fb11689211e33b86750cf2292452e83e7021a0c6c0a7835102b21cd407586e11b224db40248b3283230efc1c186750cf22e4c52b8677149204343508659142a06440e481c1034215244918a4f030a39820c8c6770cea19e45248a5d07ce2e4c52b82bb021a211c491819116e6298c7ab897313c23ec46d34847877e19e433a8a151fae4c6c0b283bf070619dc33a86791492211c7308a4e969b19e433a8b9314ae0434502886f1812195c34f8b8b02c605745a780eb169a28dc1df82ab1df61b7c9be4b4d96e22d325c9c6a11d092dce3358fa896e30eb435086750cf245240a7815d02b2149c75d8a57034e073c4914b15940a19dc33a8679149229741f38b492292053c78f8158940b19d433c869f078628dc5028b150a4e295c2518a6326f6191258acb73076e2d3233fc67f121b0f0c08686a10cea1a7c33c9149029e05649af8ebb26f62d840d3828f163e24345a84a0596960edc5b8467f8cfe0eb41a6834314092c2e9c08334940b043432a865b0cea19dc33c9149225a25b46f6814f055205640758ebb1b220b6c02483e704c22ccc5a48f37162919fe08a86a10cea19e49c185930cfe2c2c5179149140a2e4a585c3bf021a1a8433c90b7073607040d08ebb1616426285bc0eb077e0aac972805f0d42164c89c90b6a5cb017c32d86591f1a364400e801924ea100c06650b78d42164c33c8b93216d44e633c8383140a3f5c944839525ca4dcc89c90b6a6e725a41a28a0aa5cb1a8432c84310a8d281632a865b0cea19646f68f8d0b8e178233fd383022a04340ac814f140a0e0c33c918b0d42164c33b86790cb219fc5048a0d231a1f7c50385691eea282a33fc67f0d2a1f0c81291dea2332c049b98b8e940b19dc33c8659077e28c45158a0507ce46346ef92e50f861ddc7ba9118a70704549c1538589ee05629c1c65b0cea19e49ba83bf1efa45229c0c15517294dfe2c181b103ad42b633b86750cf2292452e8527215a295a9bec4890be5450e8a18940a3c347845245119a15e4462856c4a3204e42b29bdc6550cb619d434f8679229217842f28ded0b8619029bcc40f16b14dde21485f2a6eb0e0c4314b65882a2d929b9c40f170d47861f48a3ea3bf19d433b867923be478452451df8cee477c33b867926e328241a28966a1570d2c85552898cb64a241c3536f8a3a26c29b6c0f3027d2d565ad863b16a94dae0ee8239043d4da633a86792291045628a810d022a058a9b3ca5d12e607ec4f0536592d629440fd89dca36346c44fd81f9137d4d8613f820c822b04349b08114a6a70d2c4bd41158a2a057435086750cee19e49a9811523b2053c8eb9363867a0cfc4db53618a2a043435084d91d76069c9b185971bee2d245c184d90a2a043435086750d3e19e475d935f0bca069c9b185971bee18ec5ab9361162924360c7890ca6c7) (ReplayFast.packedGroup 6 0x1c2c007822280170024005813c96ef0ad457a8bdc96db01d40f0908720ae2f6c11e8e3117352dae14882a905562f745f181e1064638441114b6797e6032c05b847108f611f45f58be717de10042d092371fea15bc25d4b658c3e188425d8bea84732f541948be2843b10345f641df83be0a6c11c821c96c7103c5f54b5d881e2e6a5adc14117a92d666ad8b558b862fc25a9c41317d92d361518b4d1d7a43845ed4b4d8e1a36b419081408f1303b471887889697171c7f08404968f02c46c84b438b6a18743188bf0967f017c07580cc9673103c2088beb0b1e2fb214ec075053a1b5a599c41517c92cc614a829b17c23a3c5ef4b2d81da058a595c3d11fd10b2602e846b00ee0384203840d17ca2fb40248f1f17c22c8459186d30df61c8c58b84a3076e0b2c164823b048209845ee8e9517b52c8e0d6815517a92c7e03b8bf1080e2f9478f8be116422f64070846d00ba06c43698b1e96430a44149829505322f7c5ee8bf303d64c2258fcbd90b0606c42038be51e3e2f840708b1b8df62c5e1db81d6961f05545f64b0b9d4602e401884051607171c5f84af388f22bcc5f74aff881237dc5f24afda0b6364257dd17b1b212be62038be48fb301d48464001a5661c0436481d117aa060c000831d17c61f6403a807317be2f5c08090048fb31b4c10a86c1000a3c8a000c2210fb238740009354846b08d411e8bdb17362bde57a8ebd17d52bd611d840f17360a8c2db840d17da05545ec8bd5076e0c846b98db704412bce239846d17d22fac03f8e9c95e311245f248bd917a2f5254ace8117a920160d681ab17aa2f5c858880494d32c1c35247d5882213dc5f64789846e2f6a383c5030d4e2fba382c6a717c51b862db83c708f60ff2047c08f034d140627c84f30cd113f627e85011be11b2e9208205840a0e2c742838d14d1081654a851914ea0e3c54b41d3957e250408b8a36828f497c7c341458aae49ba07bc56308b900fe382803f01ee2bd208acb5d022a2c8a07bc6750cf20b547e482050e0a056416a803f0e0a08145788b0b15fa4da40a38063028a195432d82d7059e181419981d30d961f5411680f7006211a420246cb844e1b820e9c6550cb6081416a803f0e0a4da41998af116162bf40a38063028a0b5c57d846d01ee051c16a93690c0a1f5403186ca81ef06b407086770cf201e413c8b3503362bdc0c18af300ea03dc71081431c560a7c37f8b0303a61b7c2c18afe8e0b0b5433a86792292051c1028b0b00c6195432d82d7059e18141998d91003a08b437086cb8d9607249988af88d9719647c646c39de60572335c67903c608420a3c147040b19d433c82d5029e4522101c01f0809051e16a8b1e807f00fc0a286770cf20b540a38b351699051e16a86790cea452418d86cb048a00fc13c803700ce09840c1809b0e0e14540a78159021a066c3c481df04062ce45968d8f01ba051a101c245006e19d433b866b1e461b0c382820504060c1c58b8b2b03562c3a58bc6750cee19ac0d68b0f9ca60d244d68fab136d1e2659d8b31168e03646c7470785aa19e433a914900ce4b8a2f4c1ad0281125e23e86d281a346044b6403f8d9600dc33a867704c200fc31d86310bc216d424b8b1b172203443838b670b8e2e142058b7d07e210dc2f486cf0d8a1e22383c0d10e0d125e33a803f0bc218c436580dd081e2c3c24b80370f1309140344497881e106420a867704c21b0436187890d9a17a421b849d092e10ec1f88b7b16fe2de42438d8b00ca13d457c8533170206a42b64b0f8b6a2c8458b85c7161e1c1e11c8e730e0e414a365c6cb04ee19d401f8b0da46e1782365cb33161a03440388605051a015c35086750cee0b5c15d8261007e178431d863116aa2d8c20a840f08e22d5c5ac8f3107e2171c21b846316a617a424382a30d963a2c0d486d2966709fc5998b3f082a3e5c5ab4b3f966609fc9bc4b35809604d2599c27f05762d5401f4b2980a604d257cc67905ae18147448e8b00f23254146414596520b3c01686550cb6051407c82d50cf219d48a48335045a0c6c07d8af921ce00bc00d86770c0a2c2c3709357006e09141fb8b33082a2daa599cb3f1b1e2cca594caf901ba03640a3cb0b1695051657c8067028e05140ac46e1a522171c31e41478cf219d416a81470cf2439c57c82cf165200bc00d86e116b619dc1fb841516ad1b8632d865902160b540788af9059e2ca45a1802f003619dc59a83f7007e19d431885e117121b843608e7316c91b8633a85e10b6a1b845b2cb6d0b8e2d925b6c40f21211b8670e86e104723c6c9b590531c7e0c6c5bb8fdd16d92e2620a8b32966b2be41678021004e3a245948b43005e006c59a8b970d82015c33a867707ee2df45c786310bc22e442058b85090e12342e38b89171a2d9c0dd82a320112e5e57c802f003619d433b8e73007e2d9c1fb85e10b8e2df45b5c40b17092d0e06e80d916952ca601080270caa19643de8e9f0292144a57cc01b05ae364457c4b1f8caa196c33a86791de9051e0a3914895f32be457e8b0b8c7600fa57cc2d500364da40a3802f0caa196c33a86771dd20fdc2f08af9080e2bec2e383348fab405c80a828c807f00fc77486570cee18145c18b8f07e218cc22485f2807f2c2c7748b8f0c662e642058b8705aa4da48508417172a195432d84fb166e0ccc01f807904f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e2482887110eb61b822f4c00300be03bc5b886c717e60b1c5f7847d1b22007c75e8bdb15f62d2c18d870f17ce17a45ea46c7855a396206ec3ad01c22f640d88e1b01b9076e5ef81db049f0a7c127449984822f6a163c3b117ce2f6424180ed09322fb4591858f09762fc475e863b17b62f841208bd90c762f8406f862f17e60a6423d8ebd17b6187c076805d00be000c3638bdd106a2f7c03a8263058d1b1e31d8be10c5e2fcc14c8ebd17b603b436344999bee1262363cbd9076e077406f805f00064144386870b0e021c9446982cb17be2d947f9857d17c606bc0eb4499a6260ec627a91c0869f0f345f28beb09ea2d4a10fcb0317b9071e704904082772f645ea81ad1699000e0d4834f17ba000c5f580e117b204ec5f781c70392070c5ea8be317ae3fb4150832300e6050c24c83b08277000c5f58bd90b0611bc070834f17ba016c0d4813b17aa07140df8be317ae0a8403980af0e021b6209dc00317d611bc5ec80e102762f9c1a78bdd043e07045f182a106461b1c2da8fb517d201dc35a421f869e2f7437a8b9b0f160a545f08d9517b607745eb800317d62f642c1846f02762f9c0d483211d9e08dc37486eb1c121d2c10f85b51f6a2fa429a856c8f172f5c0398fed00062fac23780e1069e2f740d48e868deb000c5f580e102762f9c1a78bdd0192106420a8bed17ca2fc46c384f50b6a170427d8bef17e62f5424b82a3027a4ac45f181c117ad0ec61d88e928db30ec40eb46c7869e2f740018beb01c20a8409e40e181c22f6209dc00317d604ec5ae41d18b6a187209dc13b17aa0554001821d17d504ee0018beb17b20384236813b17c607045eb92b1069e2f7414a8be102762f8c0018beb081e2e6c1a78bdd1b2a2f6c11b83210de904ee0018beb081e2e6c05a8e3103a22f6a001c00317e1036629384ba80072f641a78bdd160e03645f0829501be000a06cc0c9016a031c31d82df097635ac97d4003869e2f743638bef092e04ec039800917ae06fc0e08bd517c6036419180028d8f1b1c0e38bd48d8f070c5eb81c917c60d3c5ee83230db2000e3738002892f11e43e68be680070d3c5ee800317363af43c5413b80062e6c75e8bdb069e2f7402d81a9015e1b6c6d68e09092e04ec5ea4497869e2f740e28be3063a436209dc00317363af45ed834f17ba016c0d480d91fda07045c08be281b30d3c5ee81a91ded000e1a78bdd092e2f8c0e281c117aa2f5c0018dad1d9d000e5f8849717c607245f781c117b203640018be70f9a2f5c039834f17ba016c0d486c71ce62f6c09d80ae8f9b11f423a8bf30f9a2fa209dc34f17ba031c14d82951711000e24b8be303822f5c0398bd901b207245f781c517aa3fb45f8834f17ba06a406384790276000c70b8dad17c20a6c3638bdf1ce621045ed449797e20d3c5ee81a9019202d41508b8f17aa06fc0e38bd717de2f6403980d9092e2f8431d83b1170a1bec0eb857d09752e161a78bdd00b606a480486d317d211f423c8bf317ce1f361ea90c2892f2e3c5ea8bd901b206fc5eb8073038e2fbc5f8834f17ba06a406480b5047a0ecc5c281d70afa12ec1a78bdd0542016c0d4861f0c5e1f345f984970e452e165c78bd517b203640df8bd700e6071c5f7834f17ba0a8402d81a90df61c0436992b308f216d45c28be6971f0d3c5ee82a103522f6406c86c897132f7c5f0884184ee2102319c63309752e1623a86109617037c5ec48d38526098c4694afd81b64c024b1cbe51b122f9a1a7c963170a2fc457e8b8917e62f541a780c716162e362e3822c97132e2405a801d1b222e1610a8bd495fb02d40638afc92c707140e38be317de2e145bc434f97ce11ec05a8f1d17ca0c6c2038beb1d7a2f6c1a7896317c52e260638b5504592e16063814b16aa08c25a1c4610d6a01d40068bdf07fa16d480b4215826e0562002c2150da600149aa470f86522d0c3878bea96873c7c5f28b430b8e2df62038be696870aa4752822c960b09145ed40dd81ba4dfa3fcc40f17cd1cee6c38b328deb2f6402f86f50b6e2fcc5f882c917d21fe40758be1052a0edc86c873b0e191fe6245807f057203340e08bd71c261cf62f78bde8deb07745ec81ad1de2087a2f4c39103a22f8c5ec81ad069e2f7477881dd20a2436410f8bf305220a542428b4317c10d3e15a80ed17b206b46fb8d91069e2f921c8c1d117c62f640d6823704822f745f08f1f056a03ac57d8d9117ca2bcc18d834f803a0f1c11685b51b5e05020e8cb7d17d607441208be103d73c7c57c41d180ba2f640d6846d01c22e045ee831f07621cec2f486e91c561d2439e86ff053a0d4c1a781d703a22f7c183858303d60e4403980af054a2fcc5aa925a8723065c37a8d631ca23d241c882a520ed17a62f48bd88e772f6407081ad160a36b4380873b1c4207441a7837f0ff12e0618f81dd046e0a8410d8b7f8e1a1c2c6d686d70012382a5bec31f17b206b44b18bdd03ba08dc1508ef10435258e076831f17b20ec41c181f7035a2df47bf8bf10e1e2f841dd829717c209044b1881303ee017471a899f03fe0a1c714901708f6170c5f94b7d95f62f841dd824112ed2dee18f8bd496f31a9c5f9478ba1b22f6a308cfb517d1088e1f3895681c72fcc310847101c616d4148870717aa01640dc813d17ba0abc5ef900f0f16184209ec1b900b20c8c00586d70286) (ReplayFast.packedGroup 6 0x1ba42db81c6828704245ee814917aa02a407882b905662f8c5ef81b906463a5a085c10917ba002c5f780af17ae05245ea80a901e215145f480770216050c5f982b917c606e473f4143815e2f5c0058bef0a8a2fa4299810917ba04fc5f385b71d19042e065800b17de05245ea80f1014e03845858beb17c21bbc70586e30ec602bc5eb813f17ce14cc2a287c717d1042608482a917c22c2c0a48bd5056a2f8c0dc82af17be01d40854109815e2f5c084802f00360084013802d160e08ac11692490b7e2fc2083c021004e000c06780e1019a120c5f5400b805a002c5ee81b5056a041c18d822a821702a40788e14820f002c5ee81b5056a05245ea81bb027e2f9c0578bd70212041c05480f1005a2c1c71786eb0eb6042c0a1807500ee00345ef8be907fa16d411985f1065619a2085c02d021506d60058bdd005a2f8c29a81b516162f84154810b821616d411641b597c603c40a48bd50a6a06ec054814306ae2de2005c6c7036a2f8409f8be7065a2fcc2db84cf02922f540dd80a901e2042c0058142899f05245ea80f1054e0aac5ef8be306461b9c717432d836a2f840a48bd5037602a407882ad065a133a0dac14917aa06ec05480f1161606d45f984cf9c2a0d5e03a807717be17bc5f441b5961605245ea81bb027e2f9c05481b38b6e08d4009410583761b22009c75900260ff2057c1b50de22fcc0578bdd02922f540d980a9004e000c156832d020a2cfc3648b9a820b1bc45f9813f17ce122c2488485020906d60a48bd5015e2f741908be1036a02bc5ee813f17ce05245ea835717c6133c5798b9b0f6e2f62267cbe116161f321abc1b5161602bc5ee87cd027e2f9c0a48bd50042009c001846908da03345f580ed1736426c5ec41b596161bc45f980af17ba05240b28cbf17aa06cc09f8be7015203c400182b905662f8c5ef832306ae06d43e6816b08f211b42998bef17d6395c2678e548de302bc5ee814917aa06cc039813f17ce02a42db847b0f7e2bdc5f08b0b0de621045cd83230de22f8a57bc7bf027e2f9c0578bdd0b6e05245ea82a716d62f7a3dfc13f17ce02bc5ee85b702922f543df832102151efe0a48bd5015e2f741908840821704fc5f3814917aa03c401080270006033c07080cd17d6120c23f8bef0f7e2fa2057c02d15ee02bc58590b517c102be0b28af7021605245ea8b03056a02bc5f14b0380e605245ea81b30152059457b810b01e200b473d8232821704fc5f38149005a11ec5f982b7021608ca57bc165029200b457b82b50456042e17e810a95ef05240b28cbf005a2bdc5858be11cca0bf41994af797c62fc42e18bf30a6a210609f8be708f61f360a48bd500e606cc07880a9028502be0d9807300b202a407880af1b5a14d4705478b89022faa363c14906422f5209fc13f02922f54363821e8de30aac1588be117be2c2c11e87d88d8f2c0c36346ef82922f54010802700061bba363c02f0d8e1012377cee301de2f8c741832317b91b1e09f831b02922f5401680cb0466087e1908bdc827f04fc2468bef02922f5423481bb09022fac07080f10152121c74c8be8827f006c3788beb027e360c5cd413f8d8e2f84585802f080a16d4054813f1b5a4c3c10f46c78de22fac01784050042009c00186ef01de1ef43638e8b16cd1bc637883b117dd1d2e5f7874989ea1c32378c0e1005e10142da84cf02922f5405480f1160e06ec237814300e6002c5eb8bdd020e06da09fc14917aa03c409f46ef82922f54078802f0dde0aa415582a717ba2f8c5ef84050b6a40fc373c6e720811bbe0a48bd5015203c40178021004e000c58380cd019e2f640d6814300e62f5c08381090b8a2fc229ac14916f50936246848717de14d45f441b58de21d2438c86ef0e160784191824d04360af40da46f3961616dc8438af717b504160828bea8adb2fcc248848b02090cb601080270006033c07080cd090a2faa0dbc5cb0b9e19a2054c1b717e602a45aa80a9052200b411641b781520a440168609054a0a7c14c8be317be2f840db822b045a3cbc2fe8601264a0e4c12f41b781520a44016822b053e2f7c2f88b0724ad042e267810a820b2fbc5f4840f0f9902a65ee829b17be0a845f180a906c600bc01380210036470c1518bf3005a2c1c2f6810517de133c8688505021504165ee829b17be0a8c5f985ef17d20a845f180a906c62f5c1aa802117b21e2c5f580ad015603c42c18535036e1bcc3a5856c81532f7414a8be10006009c14880a905422f8c01080cd05362f7c0168dc105a63d9a054c02117ba1e2c5f5829b17be0a845f182a317e602a414880f100062c1c2488bef10820eac1d3831b05fa2f641d685ed0b0604141968e9317a921061518bf309162fa42478be7079612445f7829b17be0a845f180ad01e20d541b18bd70a6a06dc379876908491f3658f8b9a8f170a8c5f98003090a2cc23c4cb0703da07bc2808bed0062007420280b9083236445cd470f80b6038411f831d1c0e1c2c14e81af17b11c3620c8bec8deb0a9c420406d891e000c1568b3f003201b236ccbdd03ba2f9c82887110e1638243ad847b054616dc02d8bd90dc20ff45f2800d00921b645f782c717d6038420686db16462fb236ccbd903623c0436b45e981de0b1c5f7800300be2dc43638bf31e3e2f9475e8bdb0bd22f740ee86d917ce1ef415587048db3)) (q (ReplayFast.packedGroup 6 0x245cd800301c21b0470e81df20a62f7c5f9848f1d1503860048b9b01c239ca0edcbe100062fc40788481046a076c5ee42358552171c81c41db97e218ec0788481160e08740008bf3000601947458bdf053e042c42184370022078416f82ab14d22f8c226845517d22f9423b83c908461d943b3870b0e3241041c7825081e32fc45f380f103b618ec25c810b00122e6c53484550405087625c810b1b31080e2058be483d7112425c41dd8e1641020edc10717d50416153882e81e32f9c5f880091736032c07881051cea2d8a082c10505aa01b45f580091736102c5f28453096a15641f8410581962fc40048b9b05be18ec5b140f181962fc40048b9b01e2041416f86371ef609141068bda820b00245cd8a6905022c12078cbe700122e6c5b1801108d2032c06280bf17e2000c000863b1d3e11fc5f982df17de2fa4130863b01e22f740828bdb0dea1eac5ef40f187960ff43a987570e2e36b40ed831b029203c45ad41db9cca4bb40ed410584c2414c0ee87090e2e17941278eb104f62f7a008c009173600445ee810517ce07462db8bf300022d8a082cbf10b6a04145f5863b090212ec29285da820b00245cd801117ba03840e8848d091e2fbc5f982a308322fb427d810517a907460048b9b0b6a1cea0e3c065019a00ac20240118b6a2fc40088e9b17d500462da8003055240e4008810797ce01b60048b5c80230aa40a1878a801736447f0820280132fc40838beb01c22f640058bd5035a01640368be1164200245f9801117ce17048618fb5069e2fa45f790090b062c6a008cbd900162f540838beb01c201b45f08b2108da06b423081c7214a1ad4203801106362f941fe8f1d0b6a02dc118821e838f041c5f58bd900122fcc1648be900ea1cf2004c06d17c2041c5f5800917ce08745f3810717d607ac5ee8235038e0742004c10717d611c40368be1164203845ec800b17aa06b402c83b707622fbc2c183230e061bec35b86d31ae601d4004823b17be3a4c5ee831b25d901b65ec8b71020e2fac070800b17aa06b402c80eb00da2fcc2388d951b222f6c00f815d04722f9c5a58bdd06420a8c5bf90d88473041c5f5800b17aa0fec0f583910db101b60838beb17b2000c036829d17ce0b245f44107820e17a45f04107847200045f9800b01da364400f8b4b020d08e65908b0b00022fcc0058bd517b20b1c5f7847d035a2f9c6c1801d009211845f286e1078e2f741fe85b516860c6c117400b961e002c5f5800117e603b41638bef04723af45ed8bd900be000c2c0832b090217a45f0824106461c0c35b88d317be1a9c7f98be28657002c5f58aff17cd0c8e5858b1684732f640d882c717dd002e5ec800b00062c1c11c81b1035e06ac5f78be317ae140c2828be705922fa424488050a8a10d41d28361208908e611c8be11e3e2f9419184fb16a50c8e11c8be11e3e2df45f2429d89160ab459f42398472038424a829d17ce05541d88bef0b2a11bc5ec8b07076e075c37d8b210576053c28384ff06461b4c02d88ab17ba4ce41dd432380ea01cc4568bdf17ae397c1dd429d881a2c3a11ccbd90b0a2c3a0f5cbd905922fa41fd81eb17c22be402f800b00923c7493e80b903c612640e8cbe717e22f641648be900fe188414c805f08da0174070800303a21adc0aa8bd5035a0edc36d882522da204a0e3cbe7038e2f720e8cbd9076e35ca0e3caf50ad906d60d88bd8829306ec0de823882872fc43c48b8c82772f540dc8a948213104420b8962820f04ec5ee4001820e2f845f8810917b203b45cd84850c5e050c5ee81b517aa052414a824700ae0edc5858f1717de14a424b81b1000216d42ed41b586421eda0a4cb2d0211050e05b81b482132f843178485000604245f68149239a033403e8bdf02862f740dac5c30c39050e11d8bed029218bc24281b502860edc5ec41b583a238fa0a1c23b052a2c2c0a1414996160a4415c82b3056e2f8c5ef8bdd063a0ebc11d8e0702871c2c39282c504c62f6c75e8b9b082e10445f28be7027f0f3486141098c5e121425d84b917c22c2c001858f17de2f6424b81b102862f7402d823b027e16d40a4810905720acc5f18bdf063a0cdc14e4109821203320a4c05f00c222f45cd414380060adc2e19038827f0edc585800300b60a5411d8b6d00022f7c5cd807d0566017c066410797e218bc2428b0701de041c2f485c117362f9c085840b25fe2f92085c4b90ab612ea084c87f0a56176a083cbf1090a18bc6c640f186521c12057c601051d02a60058029003200ac03f8be917e211cc5f385c1209d002e0018027004200bc0a48bd5027e2f9c0578bd7001611a423d847908e611b45f98bef17d22fac2a2843510722f6425382b7055a0ae45ee8be117c60b1c84d8b9a8017042c0058bef02122fcc1ab810702922f5405480f117b206b470a410980162fbc0858107015e2f5c09f8be702922f5405480f10042009c001810917c23aac5f58bd9035a103c5cd8b3f09122fa403b8e14821304fc5f3810917ba16dc0058bef0216041c0a48bd5015208d400981ad17b1042e0848bdd027e2f9c0a48bd50152042c0da814317e616dc09e8be305560ac45f08bdf046a2ddc71f8beb0e221d6c80586e117d235fc5f241b5819604245ee800b17de04fc5f3814917aa03c405380e116162fac5f086ef055a0a9c7058bf317be) (ReplayFast.packedGroup 6 0x96414642158942188a101c6031ad1050e5d9858317a504c6098814283c3184c96241df8c2e3b6a0edd263062d07469738efc83771334200850e8373168c20085d0836b0144023815e836700cc08e928c82d70bc490c41498c0e0a3a0a1c2091f2104f62ac8596827728044fe84a113e900360068c19181e098c60941098c423492083c6050c0e12e2078c5fd260a17ca071c0ef1b2d03862918f8081bb0e048a640a987023e0a036c379255901a630082590bf1015e42283ed007300cc2d4825d006f10bc77c402b81d20272009c67123dd0046332865d0661003e07d92c6801b0034683826719c50036135826519c1002630e848b0bf1001e21480058bfe3cba000c00117aa002410a4003816e08aa000c001000603bc5f58009173610645f684fb0ff1000e0028be709f62fb45f0800317ba0a540048b9b047a0004067841917d6001c08487010b6a4aca003c00517ce140c5f784fb17da2f845ec81b10b020c8a002c00917362f840018bdd000a1f545f74005852a00245cd823d08f206d400080cf00122e6c0e88012800700240018be709f6058a001c14f17c2000406780b700122e6c00186c126023cd45ed4003829e2f840018bef000a0a641498bf316b22f7a002c001016e00142da8230800b11e43a88001019e00245cd805707fa00340da86d28007002478b4001800600045f5800717ce00245cd800517aa06ec3a5400580022fac0038be700122e6c27d870c800700045f5800917362ccc0028bdf00fa00045f58037000e2f9c032801100562f7414a800917362c2c02b8003079a003c36b807717d2121c7f980cd17c60acc071800717ce01dc5f484871b0d003e0028bdf00fa00045f5800717ce01940088003001e10147f980cd17c60acc071400f8e1600245cd805700222c2c01b802b17ba0a540038be7090e2fa403b86d50dda08f42468bef20121c8c0008beb091e2fcc31082cb075a032c0028bdf000600e45f183a91ece0c6c1aa836304362f5c007824d02d500e6008802b17ba0a5458580091736015c0038be7090e2fa42468bef20121c8c0008beb091e2fcc3108e1e800b00045f58037000e2f9c008802b17ba0a540048b9b047a2c2c02b800300ea07843ec900f0b6a1c6420a8be5079a3bfc2028bf30196380c12883ad07163a445f140018002001c5f3800500d2140c83c400580da2fa403b8005002200ac5ee8295161601b45f4807700122e6c02b8037000e2f9c11e85b51b122f9401c8e00800b00dc008802b17ba0a540048b9b047a2c2c02b800480db001c5f38fb50b6a2fcc0368be3000e2f9c01b8011161600ac5ee8295027a1c1c5ea406d800e2f9c240803700ca00245cd801100562f7458580031fe62f7c7da85b501c22db45f2841717da13ec27a8bd503762fba01bc00717ce00dc5f580a901ba2fcc23b8610806f01b45f7801100562f7414a8b0b00122e6c11e803702762f8c0038be700ca11c42358bf317d201fc36f40dd8006001c5f3806501522fcc23b8be91c5a11a4008802b17ba0a545858009173608f401b813b17c63fcc5b340a980da2fbc008802b17ba0a545858009173608f401b813b17c6001c5f3806501521b7a036c01100562f7414a8b0b00122e6c11e803702762f8c0038be700ca000c237847d08ea2fac5f98be9057238b201bc00717ce140c5f7846f08fa03745f54007806e00245cd841117da03c40038bd509ee01a60da8bee800f001c015821e800f00ac5ee806d17d6041c0048b9b002208f414a82211c3a1b04388875b161601a400383fc820f16dc06e40f181e200de239847917d200dc5f740f180da2fac008802b17ba0a5458581b301bb00045f9403780da2fac24180091736102c59c8af1096d00ae0048b9b006e2fac3fc803717d600ac065800917362fc49618b32806f2fc401582af17be01d415a8be3056e2fcc148801100122e6c583803717ce171c7828fb507b22fa423b80dd21c60c6c8fd832717aa06e435840dd97be2c2c0048b9b17b6090c1d78714806f00ac15780f101ba0ad45f1801116160aec01b810725e60ecc5ec410783c6015494690e281e300241018b9a81bb00ac15b82af019600245cd85bf01ba2fa410180e1a46e07aa06ec4210bf500de0048247173500ae0318003006e2fac7168be9005603745f3402b806e2fac0318003090203340158bf10b8e3c1206ec03717d6018c001842101ba2fbc241883501c2120c0048b9b167212ea070c00117e218d42fb40dd806e2fac008800117e606d414c83cb08e601dc58580091736015c36b875507fa0a6458580091736015c79e86c10b6a40349808bda806f2fc40838011161600245cd80570b8e41343a48bdb17de00dc121846f01ba2fcc3c48299046605247da8be900ee380206ec5c70006123c0e3401197c22fc407881db17d600445ee82a90b8e050a008c009173608fc0ed8beb17c203c4032801100122e6c00180e117b6077c5ef8e3f0e121c5c06e823517d201fc06682ad05562fcc5f184710e1d08d60708bdb03be2f7c5f080111c7e1c2438b80dd03b62fac078806517e200245cd8003084211ac3878be30556033441185bd0b8217ea06ec1e1053601d40ed8beb17c203c40048b9b00ae032c234848d091e2fbc5f9824f01ba39b20efc1db17d62f840048b9b107a2cca070c1db17d62f8407880650022))) (q (q (ReplayFast.packedGroup 6 0x55c3df41419b2a02ac0238d91016e403402f81e300061b840768ebb0282078c335829304c21a34108874907b60a7c6a184131a6d0a7e14c84770826344a0a0c0ab008e078c0018d95251a0544056cc830532318a055c6e100be011c6c880b7201a02c40f180030b6a0a7c05680ab06360504375875b07fa0f1421c8210853f365414f82a50532223c45e931902aa343245ec04703c6000c6ca88ad98ce22ae0ab928c911f0a7c14c80471b2209840768d95111e1034632488f85320a9405580471b2203b46ca8ebb2632054460a8d0b196a31042c2803b031e39e214fc04703c6000c6ca888f053e31aa447c04703c6000c13080ab1d760a5c455829f111e011c6c880ed081a322a455c15502ae31645fd8c2d0076063c1db8ed6911f323498c8d2e90af011c0f18003053f054494642938526347414f8d0485270a4c14c8d088ff31fe499f484380e6396a3fcc07b1ace1fe4126447788ee34ca420c0bb16be0e9a3edccbd1832061c650447780b2345c60e8d3d19960a6423b81ad0fb520f63108cd28a1f1a3c28790810cce208a41ccd3f0c42346241ac2bd05862802417c66f0ce22b7a412cd6109dd208e8fd926686671a3419948058de213b2199c2f106650f6e03f83db08711fe633487d989a6134401947d586f60dd45328ea7130d1f363e68a8d13020d3453b47cd8f9a27241a08ac68f9b0d141a1899e8f8f1f1c3e68927068a25023e6c341069a24aa3e3c8ef11fe0d0c47940f5807603d23e2c04704210f6e1ed92948f7f3cdc62147b7a2b22ad23dac68d03c6174410885a308711eae4e7895d0582268a3cec6a707b11e46034848b1ea51e2e3c5837706fe24e23c5ca2906f6245a3c4c37506e2248a3b3c6010b52095c2fa476584b236ca005cb4b0b8e00c400580b7045914ee03e853a86c307041b08e608ec72b341f38ad28447088c4ad47598b4e16a437845819b7e47c47ba457f8b02334c2bf8cd48007000c6c84757864231da3aac05f008a490a2c0c58119a91d4e1b889048a1b132c286474b9f1e37841d1418d8b4e10cc2fd418b831a4c5208cc1c5077e39aa07ac0f5031604620cfc74b033d1d460cf81a70aae49fa3a5d0550301138e1788de10cd2138c76a474980aa078c108806300fa4bb41788de11656048c76a474181de12ea365cd530d9634c2186c97f130a14644bd417d861a432c0be84ea8e7f118c859845c8e371c6c2cd8e0c8e7b10bc002473b8d0215a43564727894218a2391c4c301c2148c36a86f1079a13a238cc5190dc91c5600c930c855f15a415745838f0e1e143a387e90b051c466fb92e28e1f092c91b46a78c363cba162c16909821cfc97c42af82d20aba0ebd1791221037e06f82c50e4e075a2c5c4c31f81160e94586228213162c08486a70b06330a084ccbb02122aca2c5c58b0d4e378a2c5cd0b04823392223d3150f1e19c41f1849d0a2e3ebc2c5818f088d1c364e48ac7068e2972385d15706924552285cf190ade142a384cacf022e250a383d05f20c9142e2658fbf1e4e142a382c3e3093a107c84a806720d91c0e490837106fe24d2380c51d14191bee49886fb12350a5614a854c8df724c41ba8a1e8deb0e3c6ee46f386e21aea378c11f025a00ca377c67710ad10ae2158b4e887b03bc21e46ed8c0e41aa374c279239106e634581b88dcf03ac57d46e1808e3a5236dc55f24491b663018f088dab148c99746d38d164b6a364c06310691b1e302927a8d83154c7b146b78bfa4c72358c07125e91a662619322830306fc0c0467f80be4aba32fc67320b119466f48d0e8c6b17f493246338ce61e72316c37f1eb5188e1b792828c23158c90744278aaa109a2f8c2fb23550f5e1e683d709dd110e2f985f9091e110a2e2c4871f6a13cc0db85c5247117a60288dda88ff156c2cb421380a2084a0f5c47f03d5170e32f90dc8b7b0ad4118458f87d214647b2456d825e03822a2c66d0fae379c3b68647206114de28e88d10f1e1e443cd87c5222e40c2133c4c10f76463c3c282670a6d14e624a842101ed14d615d84950c5114ae0b488608a0b19f46f341f5844e07d227bc6711ed1136e2cc85ac899f15747e983be893314b47af449782d2404223ac4c10dca14e40869214875f0ebc3da44738aba1642235c66f0b36454a234c6850d3111861c087d688a7146c8c6444d9eba113453d83491521113619d833f159510f6242863288771a2c287443983a24b720a2c99d086203342bc814488470e04041867e87b317e42f982b30c390f2e2af84e887930ba41b8830e878f166c45343b1871e27b21d2c4cb1ee90e4694b8efc86b7378477e812b1d290d5e28b83e709b50d3e2cc8647111e17d219bc0370cc61832198c3e71f5d0cb600885d286573ae47684323987a32c46078c5b19da33bc21d81388597018c32d9218859318b435242c7898a10bc99b84ee855f37a4153c7e30e821e04328835a85470a8c483836f12090a8e1bc837312590a76032925c852b05e40bf81c30a8d09ee13d829513510a6e21f843d1a3d0a561f189a48523014c76a427b87ce2692133c4391bc509960d1804b0341098e6a48d3b082a2f4207fc0ff2241094630292bc849f3e54756424d81f605ea121c04b013d08f633c92630cd108e68819124846b317c11f8237177508ae2ff9074844316a401b421f805a006c107421b8c02) (ReplayFast.packedGroup 6 0xa4c18f80c306860d3440440c38526375418f83db0a2a0f4406180c1004a005c44a83fd074222741c283330646102c14f806300c20f1463643fd9b563e3c6eb81f7021a231c46e83e7241613821edc06100be05821e8c06100c6375476f926105f23b72199c06500c6018419943c5864233ca199cc7918dd0c8e031806100be2efc1908ba6852737541498859226a0c7e031929924c10a4e1498811063e0c8c1998877068a14a445b43b784762f02199d0672572178a194c05f20ba08dc192c23b176d0c8e18f82930bca11a42ef431f8526030c059806300be20441708bc485b718147bd42a580c6018414dc31f063a318214cc75719f50a4e960869101860304032806100be0a4c45a829910ee44d442c829b11360e841c782a518ee2e9c6378c5d0c5e103c63842a5a5820a4c45a8691053244d442c88770536226c1c780c101860e84032806300be009400b8c7906422efc208840b19ee33cc14fc52307ed0a6e6d58f8f1bae07dc08688a51162146c1f3859b22be16c214cc29923a50a4e06180c100c601841498877065e45cc1d3429385264b0214cd2c10d1e21dc149c34510210a1e11586631ee909ae12e836c846719bc87b422380aa3c52105cd9502b1072e33286610cce17549028c0681d7148c07541418bca1752075c12f239a04bc18c8fc50cce13b417b80eb259a05020d7c6650cc2199c2f985f905664c2a0a0c055041e3b941e1413b827622cc6958bcc82772f3c69c840b1a8103ae17a8fc481b312a42588e68801715842784001800203640768ef30002036407684030b9a002c6c8801901d60554281814d1d0618fc35186030b223b1a075c00101b203b420185cd0016057429384b70c0603ac373863e81d7000420180d901da057429384b70c06364400c800b0b9a017c11480cd0c7e08a4201815d0a4e12dc301806b05b600fc352844b0d6d03662e6800b0c861b9c07582a91b22011406c85cb00b204ec0a083bf05b50506302863c82770c942804139a3624d92001c0031019042635181a681b31a7c31e40ad94860f8c51d40039716063c0c28bfe8003000c114800101d64bac16f8d910032100c02f92ab00d70e6c1df4059829e0572000c06b00060c9411385cb0b9e01740058059062e000202cc04502ae082c6c8869b0cee1a841e180ed0b2e2e545a88b75076e3572000c00300d60ca475d80ad001601740ae800101da120406c4001865205742e683250636172c084800100b22dd465e8c4518d234542e2829b027104265b085c506450166120810900b22cdc6448c9118fa171421f862108be26aa084c2411876336441e830b12e1016602c826b048201c41db81ad1e6e313c62984711c05000660c80011816303c5fc83b7035a0904711406b80ba002c05685cd0b9e172c0018229077a089c18d8ebb00be100c0a78b271f0e3e24950865b05f2082c0ae85150a46149c27a8d8500d6364400c80cd021202bc137410983960a1c0068141035e088c00682870bea3fd42ff816f13aa042476c813a821341cc6a781090e9901ae02f80b100d64922105c045168e1d52001c0030dce0f0a001c00b00ba2c9c1058003008a4912105c00b00ba02b459393690b9a1b9c75d92ed001a0a1c2e585cf003a00b40f68df109fa364428086ef09fe132c0768ff10b2a117c8a4924d1b564cf40bf87c7195e1f6c09d8d2d0d9618846ac8d5c828300040388141188e314c6158c3b08fa0a9406986b4835f306c6648f3718f905066478cd7184e3cdc628413799ae16146a6411f890e49e2056c3cd015a047c6ad84051f6a38ec065823303de17ea08fc0ad0dce0124005805d00be0f341fb85cf2696130c291869b21ca04bc08f8df1006601f403c8287001a20cc428833f106d02b60248d91079a01249a5805f016202e492f8405044e172c411405d808e078c3358d91000602dc806805d0d1a02c402f87c505e23c2c21c40ab9a7635142038d4880bb011c6c8805d016e40342e481e3000619ac10880b100be0bc4411405d80be011c0f1866b00063644058805d0a2a215c287405d8156011c6c880ed019e365475d805d00b202b409b81af02ae307c68c8ccd1a8e01c40d683b7107211c40a08e24835f011c0f1928d000504de056805d008e36440f18003063603b475d8c1d1a7e332c0ab8c4902823cda056c0471b2202dc806805f0162078c00187b51d76033c076831b0d1a16fc055813700ba02b494681571a963344611847b00e21ad209bc66b03c6138c10840ad880e11b402e81370156011c6c880b7201a017c05881e300061ed42df868d0636033c3358211251a0bc46f2833302ae1fe46638cab035a210a02ec04703c6000c6ca8857115a017c0238d91016e403405881e300061ed405580ad1156215c02e80471b2202dc80685bf03c6000c34680ed019e02c475d866b17ee32346438c5700e211ec310815d0eaa0edc0d7832507a2101c63d41af866631cc10581af04c23892056cd95015a318c0aa8d18815b02b40a0c2610dc102b605580471b2203b40678ebb015a32046418c5517ea31fc0ab8621185220fc1db87290da102b66ca8ebb263205440aa8cb91896307c6948ccd031e4a72055c04703c6000c18d8d951d7602ac370826102820a4c056931902aa34a414b8d1885270a4c14c8c211a8e333c79b815718990a4e68c8cb7182e)) (q (ReplayFast.packedGroup 6 0x2036351863e90131a6428f858b87ea162a3fcc4c50ff12016737827490070494269417f81f605fa3fdc2f90726441c8b2432d873208a41dd868d05560ab419647f98cee466c73e47f186f60dfc51847db83ee04341e447d985e237843e7c43906251f161bd93148f8303fc08e85c88f7f476419f91d68f6b13342e443fd886601a218fc2f302623de40b883fc804705cc179831f004607247dd42a786ea0e3c954856902d20a9a3d3c1fb08451dae28f858a855f0dd4157475b87024ab23acc56f0a191d5e1b992ac8eab10cc2f945938aba3cb485e8203264e010c93585928e930e3c6b18e511bba159c97c816521991ca697692388e47092c1a744cf8b423fba239d029099e11ca0d2c56303491c1e2ae81a103020572382c55b20751bc630c861b01991bae30c904b090e3cba373c04d0421064e33781928dc30b646e846df8252069c0d080430302056236cc3df021a3e12368c24b006d1b2e26185c88d6b04bc7bf469b825e3782335d2d7062a082410386670db613f2321c16d0a2114d629a87f08c7705ec126821f1f21028e07380a2802f005c412453b802e14ea287c0170a1d18be00b87d88c43005c40245e9802e1d622efc0170e45173e00b85e88b9b005c3784443802e110a0a2c0170289133e00b84ce8657005c19541db802e076a0d9c017036503fe00b80fe8b97005c86445c9802e48a22e2c01725c108f600b823c8b7f005c6e441df802e077a0a3c017028d16d600b8b2e8b0b005c924453d802e473a288c017255513f600b92dc89cb005c8e344e3802e49f21cac0170729137600b9262894f005c25344d3802e497a24bc01722d911fe00b91c288fb005c745447b802e3fca23bc0171f6511d600b8e8888e3005c6e24469802e3b8a225c0171b8d10e600b87ce819b005c0664033802e00ca207c0171ac1102e2ae8fb687fb01947a943f399360f021edc12703410ede0938fd887430fa42c786470c92228c2d64323895a11fa0d2c09b1e4a0694210853c859719e410142a58c8200fc101421d9b960f220ecc71d0f3e1e9c2d7824b0b3217d20eac60701360a3201cc3ed07de00e206cc0170c1a05d47ba842f0aaa17f436c8dbf096203640ef825b0bed062600b860d02ee3dd421785fd06c60cac2fb86df0962023484f417984b2468c0344057802e015c1f78844818b030c1b1860c818717fc21780370bee16846cf40c19eea1dbc3318555085e00dc789854a8167005c3ec92d1006500e600b83f50c1a05dc01c4065802e3ae2031c5231f3d008e098802280c3155421785ff1eea152c6be84d302f1017e2aa8eb6804b17f43204023802e1dac7b982550fb100863018d9a802f375423883230042206440e80230182005c28c80210cf61a543e187770f921d840308705031241f440b81d5021a1b94835881a8047417c40e80c10a320194031806100be05640868023097e144c2b387df07060cbc16540238182146426e401781820f6c0ea851503b223540108809054a005c189886307f9005e0ec86790312030c06280b300ca017c01280170046083c27282d5043a04ea0ecc51503b20b2e165833f00422022165c02110050a7e2ff855b1ef507660318061065e4dd414f41d580be01840ac41898786030a060c8290043030c1e18189004218ec1d040218182008440e846900ca018c0ea849d117e157c0ec823f19f90766010881d08d203040ea849d117e158c3fd86a30aaa1a8483880c303120b54786806300be07645d68b9d030e2ec20ecc021103a11a406081d5093a22fc2aa806100be08dc0ec8ba50642112c44a41d98186062416a80170046083a0eac0c303120b54031805f002e008c0ea8bc1046e083c5dc41d580c6005c0118245047e083c66e41898042207423480c50166018c25d88e50946062411f85e51a01062623488e50042207425180b3018a12ec02f85e5179d0306031805f01822f140ea84390bc90306031805f002e008c0608f7b20fa102c11a40c188d2018c02f886f03b20cf411a889520fa0b2a010c477081e11a423b88e508ea1fec06280c101660084072855907e6156c08588c7117e19c424f83e3076e3e9c6628189195111de23484750ff6030c059801708ee15442ac83f30ab6233446388bf013e11ec7ab884c88f70f8c338805f0702020c769918f08322e7a23bc0c308d2009400b88dd08720e840ea907d05aa4c447bd86a5118e0fdc40f919088eb030c2348025002e008c2ae83c3081e3d5c42688dd041e0e840fd907d26221a9446383f72321103e031805f002e008c2f28235081e0842234c46908e3149c1ed446d8bc204ea234c323103a0d1423488810696214c8eb80611bbe1f0c3e487770ec21c1443e846d0ace15a41fe888506261554207446d9bbe1f046b180c31cc637a2234c34b00ca018c0308cf502d6170c7c6838323b2218a191c52306461442225c0c5018215ec14f4439802e008c0ec82db041d103e061801700463dec1e1840b8502083a1fec06500c2425a1e8c375092d0b161ba82c4878b15a423a43298c0217d2165c2cb0d49076600b802304210756194823f20b9029e0ec80a703a90ede031805f048e0eda1d0c0c300c6017c00b8023178a418411a43858aa63e4a199c5330869052604d8148864704bc383431f85e6489a14fc06500c601842e18f8a852704cc93b931e8187) (ReplayFast.packedGroup 6 0x105c7c78387062a0a742f184b509f318ec1314335878618dc05180eb0a9e01441888417023a0cd433c8207209e3c2c27c850702c1105e1f884168a9f178c2b2854e8c6f028c31b83150bca072c0b1863b89f6056231bc0eb0786028c2f2854f0aca37f402883110c6d18e65af87ce8c6f028c25a86790f6a28822b2c313046a0bd473243358b2a0cd22a7c4b507e209ec53d8d388973054c28444938802072a236c5e503950cd64128404814737541e182d501461a3c77e833525c5028e1df80a301920f0c16a8a7905a23f5c1d58f8f00a211b42018487091e0ffc27e8db90bc218ec31e8f2888db0f0c53c80a301923f5c7c782d107560144236811d092601944f1449387860b6453c80a3019211b425c81df092511b61e18a79014603247eb8f8f05a20eac028933d01d612e4245811d1d9611b4154c68b0b96175a051c3c305aa29e416c82d1019a046405181c984160c62051c3bf152a0f0c16882d905aa29e406680eb0972028c1d68679072a07240e086390a9e15947bd82c907e218dc13184f909e604ac08e82a910de10144128235141918e693c83d50c7236c49814a9587860b4416c8a79019a03ac25c83bf0392070454a854f0aca3dec1f8863702752a5616a82d114f20b640669279116a198418980510cba0e547658ffd0bfa17d4318813a93c71244800429d93c60a7231cd2371f6912e61e1843d0c72480c16a82d1077e3f5c1d58f8f00a2047451444838b2e16440778eef090612e2154c2a92091165606580b905bd03962cb85950aea0392549c381010609d2544c1e90a0128863d48ec504c5212e42592a288f3168423c47b58d16168428085d488f343043da803288df480c6c0441988f211bc5e544178bc22882131c2630832105c2098bce88332f2420c8d3894f729ec24e84a3135529ee4e1849f134d0eae77e8dab0755203609381628f7b15842b183f08c7b1a8c406863d05a2480c3de47298c261ca491b4a7996be0e1a53bc0b1017a0b7a534c3f109c63be252fc4b5087a42fa52ccbd3047e340a514d0cf142d002600485f4944b0fc4510c4b502750ace159825e942f17d42fb807f00c9284e02983f6942309f41b64a0d84f633246568c1b167a2f22502c9f1027527de0698e1893d740ac4f549f1a4420fda19acde105e24ba40a9833493df37f46ff83bc890312043a049eb863201149778d9093d3091c122823f19b5278e02980550631212e425908a93a7127456b49a98cf2175c99f8dfd186526960658e4e924f19c435c879f07ce16b43268fa2909b0f0c1df8fd7055621323acc68f0a4e053c3ac400b8252002a2c2cfe70b961612481c903124d267e34e874724e119ae097866a933b16b44cbc64d09bd264603e8079051926062af856c8797148c26183ca92df149c1914963868a265a4aac7c71b561f524a9c81b0b2d24fe17f825509330db429f824c801715740d380951fb21264296903700150b6e2a882da8447137418941339e8a04cc11182928a6b14d40a4410382060c52481c37b06f2240a442c52d08e51b8630186e0863f2d7c18f43a18a320e82417c3731109008625680208857155421546db8cda20ba263c4c70db524e63398c96836706cc10845c58d1e17122dac0790b6905162658144858f155416340578ca6015a49ac6011409036e06d8e70918f231c96549319262354229ed1c50a7924c628d89f6924f249c1c089e49213242449c838113dd24261bc837b121124be4978a9306ea24e2497c37b06de24ba420c0bd108124161a28904925b0dcc1be8a249243472c1be837712a9244e4f889d906f228aa483c1290ac2068240ec0b51039241689d8a12920304bc40742e384fe0b8a456c8ad12020dcc48948f392d614644b348eba2120dfc1bb893e91cb294428c8a4291bb06fc0cd815891ab3d6450b48d382ea23342a58667250d23360ba854c8f9f0bcc3e78f8e8397196c0e548c7918e0cfc88e48c794f20d2450848bf917e0dfc1be88ea917f23b41c0894e917b0d840e08fbd062922de45b837306e2274245bc9e306fa280a45ac1191c9a0efa43bc87714420dcc4ef48b3868a0d0c4c348b18c9a16c2456c38106ea274a41cc839051122ae544833f14b1065e0b28196849f093c7cf48a58c0e3c42365c6770d95228e29183ec913b4aec3f1489b8a5a0c8a44ac52708e5223e1c0837b12a922161c0837d12252206302853f05120a2c32d90bd224d21f62a88f7a8b2719e40938593249921de1b8837d13d521be2e585d2845b405c11648598126118a42bc04d00a2069a10ec21d0fad214e1e183bf0b2211a42cb4851818e213605a82de908725bc1b88990845b08b41548288907f0d2c52f44b3896612ac77d483da02e496c2fa414b8736052a41cd127051520de024815e905312c425480cc88af156433b81290a5a002c2cb908908ae069a40bc5510d490a8e151881706ea0e044f448258062007c10748238cf61d0a40fca51069626fa40ec55702de40620f9c1f30bed206e0ae8161008a360a40cc15d02c204946c844f189e20df41b88952827b14b409e44ef82b23c74277424f898a154c12744f192c20dcc4a744eb816a02e42bd44e98cee1314334414b82960cba1f6c55f09e213ac27483ed0b9913c62af84c7081e17341f784f08dcf0a24373828a902f0dec151458b8d32162a408d32109d5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208a437c51525c50cbe7ed9165202e4414197484d93ae0dcc50c4273a6a62822138c27104e51f0648287c0906b0dfc1b889248f9f42ac8ee896a8e031c041a5833f0f9d1c0694783450e0120361a28a068f9f14744bf47c193060cfc4b843b387660dfc1be890a876727641c08918852f147451c40df852e0ecc06f47b5926a013c10d47ab8a361d423d4c51b215d0a8e05192d70ea20a8c7a04271848209c206ec3e9084203723aac34d12a11d4690d834d068a29c222cc4590f551d062918f848cbb012c7c84459906a2b2c41a84588c7b10a4066463b823a04ac01946379316263c4c683a113110b8e7e3812706320bdc1e183bf0ea20134171463586822a3a318caa515362aa41d08a9e8bdb23ec47c88f7074223d22f3c9af218e26e222cc2bf13e50b3e30280b7059e0ac441c828b08b219022f1c1fb0521175611790e32665172e1ba89288b772b741f48ad08a27144c4a083751531162e2538d9c8aeb096424c4565926227e449389fe8a9f44cc0d1451f8cde389a0d7c1af15ad144e1bd836f126d142e2fa85f70b4e10d2025c9350096086a283c1df0be913ce2798d6c865700cc219832a8a03285c03e80650eaa00ca27cc59b0b75124624883d889e7198c9524405a33e093a154c2a913e60aa420242878ace182414344d787d2443445344cd87d2265c453448387d243da236c3670a7e0ea210fc48308d907467da821f00620742259cecb1b3906de2d48065036e01f450b448386e60de454c448182e6155c26884330a9911e6065913688db27b41b789f288bf1ae47d78fa30f3e135a21cc0b7017218720dbc0650bda179c05e81b683a3169c0e841e387ce078a204cadb269d10161bd890e815702ac2028d39081a34d2202c4130812350219ac90d05110b36166833515bd0eae293850a870f0b346d342b38bfe3be415985f2866b0f8c1f38ad4859b0f941f38ace85530e041bc8940853b166c148c66f1c85087e2028eff1f6a032c0f941d18bfa18d42f941cb805e154c2198294839310ac2aa8c37006506de2d38a171b5218720d9c4311e5106be1f48ae282330fa406e40e39a4208ec68040a393d6028c44a80e31eae375407180a301d6049c40681591fb2179427d8a2481c7028c0718fc681cb38ec3d440e381c60c4417a820f009a0bdc17980e482170dcc4cf40e581461d441df40e3a49a028e07180a30a4e4b8a071c3c30216028c07182d514f20efc168852702c605841888051029a12cc072410b8146038c16a83bf05a20c4c1d581190aea149c96c40e38786028c29280e3035e179410487050cf209dc16682811ef63f0c2a883bf03663e3c0858527144106ce18880a3077e149c0b0814d220a43120d7c3c3014606bc2938162835f038c051831100a20efc15582df016a03bc072d0cf043e149c07290c482174bec7eb40e38786028c0858705063236ac292867905a6090c1df88bd01c60eb42f283f10aca28320a0c51f0ed60f342c5410b9b562132071c51f0ab2120a051cdd502823d5c0718efd0282081c05186070d1e0bc40e8867901d63b5408581af252d042e03c810b204506be1788679229606ca085c07f016202fc085845e8283038c09dc1d11dfa3a540b540e381c60f0a091c29124d9038e09180e301460b5453c813b1f6a050418c83151c820a740db845e828304ec09182d50146038c07591a9028201440d781b7904a3c120d7cfb513e2117a0a0c12305aa04ec0718fb50146180c33c8dab035e0c4a09dc12305aa29e40718403089604640e4812305aa29e407184030896046433c813b00a20c441078a8902c104ee34582d505a219e46d583130cce4c2c91b41238786038c07580a3090206dc0918315053a179427c4123814603ac0718481036e048c7da813b1c8201440a041b7803201e403f81419c1e117a09dcfb50626199417a829d025613f41ff874108be1ba477c412381c619e4200838700a20c44091820708f1048e18880510cf2087c2e585c90a0213fc0b040e3878629e407181231f1e0c543338661027626941df413b85aa22d4225412381d6038c051860320d629e409182d50276014410f8141087a28a20a0c5e1140904ee6d583190626199c3308417077e22d40e540e394f2048c2f1814101c60154104813a81c703ac53c81230282038c1e1831505ea083c26e85e304ee297c0db41e38cf635c20dbc31505ee0bd433281b681c705040758a790246178c05180e303c60fdc21c813b82760f0c2ca87408523146c9b741e387862094303865d059a09dc00440e381d605041888a7902460474051867901c610e41e185951b1a17fc51440e385221334822841707863904071845e828329e409180a306320c4c33386610256105c26e81410785072e4d2857a82833f5485f41238d16048c0a08315062601444f78335005a07a415485d50c620f0a0a0c68b039619941e183bf0c6226a2091c68b024611b418a8051066a07a40f18140897310b477c43358cf20c443e041b794d204ea091c46d0625028e6ea83351dfa4a5c05184b5066a3bf46f081d10972048c178867902d606dc27985c71441048e178868f0cf23c2c26181231b42173c82787150bca06dc8b884fb04c512e619a868f05e2074405184b50cf203ac783813b0146179219acdd50669105e25c8512870f0c4c09584dc866b028c0758637066a) (ReplayFast.packedGroup 6 0xd1444744418146037a20ec2f304b23de421a853f005e05ea138cf8f108e0bcc24c40df901a09c406d81f701be0dfc71e40df81b607dc20e80df0f9d107606d841d03b6083220ec92508a6259a138d099067e0d2c47740df8cf60f9428e8d7081b7036c06f827121a62ac214bc7f106ee2472138c27101be036c348829684e309c41a480df083a09c4336891d14a2127428e8eae883b107406f80db02823f7a20ec27101be0d2448e8a4306f62412138c41d04e2037c06d86910d6a1f3220ec0db01be24f43f882710cda3f7c7b7856702822b0c3e991ba84e3036c06f869104e20a5e77e87cc84e3036c06f893d0fe2241455c40df81b6037c14b82711dfa1e2a138c0df1dfa036c138829788820a5c06d870a852f037c77e829701b61a4420e874c852f0a5c220cefd01bd0a8e1f484de852f037c0a080db052d05060a086d4852f114c896424787161c8a06fc0db0d22037c4aa80db01be091c138c9d511aa0e1449d88fb2319091e3c589090cba24ba06fc0db0cda037c1a68ee7068a29bc3dd86b90efa1e7c18c92d7021a13343a841d18a66362a06fc0db1dce36ac3488e770f8e19b441187d10c12394406f834312ea0a8c30083190626047409582e5142e06361258cc081bf036c6d5866d12ee20544c382a311060d643b3899b04960c640c6863a81b7036c06f8efd03a246cc49941d181b6037c4a8824703a23bf41a58a3b0a8a296a0e8c95101be3bf406d82471eae46cc1a58a3b123a277c041866d0d3a1c84138824b246e3b640e888e4848f036c4a89175137d037e06d80a3132d036e06d80df1dfa091c14b834b122e0dd48d98a18852f25941bf88f4848f037c8d980df12a2036c38085cb1dfa0d2c31b85ed0e0612842208375052e091c511444181b6037c77e85cb0696254438086370bda1c0c2508297123e091e12387b10f661ee43a7875f0f2a1102123c7030942085439386090576090412386011e5e0a3c2278f2b17710a5e33d91b70c160a5a2f6cefd26b21bea2e5c0df1dfa036c4a885cb117e0e84387837f11e20e142f6470f9dfa22fc476896706ea0e144b0470181be3bf406d8f570c6f46cc3a945cb92d60dfc47c40df81b6254406f880d1b5618dc1a285cb14cd18de075863681bf028c06f46378bda0dd431b40df81b625443e783a101be0d2c1a2937112220dd41c08a03070a274214bc9790f65037e4a887cf0742036c4d288ed26e20dd41c08961070a253a06dc9510e023bf406d834b01be0a5c76c40df883a25443808efd01b60d2c06f8a550a8b1a4433685e5096a127c7d3824119dd107628e854481bf036c1a589510e023bf476c829722ea036c1a587011dfa254406f866d12363d5c09c870f13b9036e4a887011dfa036c8ba893881b745d44c1826112a225643808efd075a19b44b58ed90fae1db43bc89a9136219b435d87b10fae1d7c4e186910daa179425a83fb14f60f945fe841d1f4e33bc30780da930725443808efd22ea19b409c89a712d61f5c1488da71b96193c1ef83e9061e10fc4d849599eae1c044a880df1dfa45d4336813912b2269c47c870f8e1e02a249cca390696269a394c5a10e51037e4a889390e023bf47ab826122ea19b406f834b14aa294c33d860b0fae25e62cd876d0f2e443c7e840df92d623e44d389c101be270a406c80d06960cfc4bc470192a2028c380493992a2260c77e8ed90a3a19b46d28938930725444c187018e023b62158c5fd018e0ac4283493982723f444e0834b14a51fce5018375122110fe086874081bf19b435d87b10f761bdc3e88d630c1646dc11989391ffe43c43f9843f01be06620e8c5fd03a21b52486c5990c0224324d4c51907d2229c47c864d1af5267e2048ed88e2304f429687110ed525464a8898f80b20f0a3d3c2bf0f4d25464a880a3131e267c1a589a586fe0cfc477499f932e4dc4229880c932f469c8c5498f931e0d2c19f8979120a25ea4c7d371120a20364068964931707fc71e4989a2c641ba499c9331e4125460ed8950930736ac15143b39bbe0ecc3e1492586960d145038a0908a6283a1d9c3b31db10b8e8ff82e283eb16940fa44b98b4e12e2440c0b51101008e5af80228e3719bc38d40b3924a02ca0c4c189018b031406047b78e161eda2bfc5670afd16d607385b492ff1a8c14181a3034e03ec93f496d92fe28f2478c37f06e223c23dac9dd13ae0e844ec400d8bca0032321c60110da086c8478079012a190c1ca87910cca01940b88f78870b096449a87b50096006c00f8385086a199489f8f78886b01a43c8843492670dfc1b8893283b719dc4b64121805e04840ed464384b205e41b592b50916190a4bfca550742291a4b6c6011f8523463058bfc88831474468849d07ca15a42208e8d0835256e15f87268b1f163c1f481390b650ece81283b292a304f42ac867708ee0f0c7778a76925325b41be895a924b01ec03f854a8b8f1b542e39218920b146c1f1890492332aec52240df837a037a486cbfd240e216e30492be900f216c1a6880690b7216c1a588148c43130c29186209217156446d49058cda1aec3e191ed0d2923ee28d893a91ef1a4492948bda49e37cc85a48ad8ac246e236fc5610dbd01660a780590a4e364c0b0482f829e05623a9c8ad105e0dfc3a941f585f607d245ac4c30a461a3c0a7920880b3149c02c48238cda)) (q (ReplayFast.packedGroup 6 0x36a114c83f1395071e4e0884322e9051e0a792190b864b64996927307fe071a029c161028e201c0a782290a4e0e84896851b07ce2e5469d815d1426014c01884010a1d0e8634c85590647171411385de84531a443a681470a3a08a489690271f3908a6348874d100e19dc2618f6f0ace17c429b88a30f6d051e1d0814f0a4e201c0a38229064615744a943238646036a114c3a10a4e201c0a386910826368c0a482292259104e1d0890b0826133433e85b11bd61f0c3cd84168b6323ec11944cd91d6246428d8926882719bc1f3893b12322af476c860b08261fda20bd06911d6379a1d0c691082e368c3a683a1225a14646ef87c30eee0f9c88f9094882f1a443a684170c0e0c4c896851907ce377c3e1879b0eee133444584e10c9a16c40fb830b045a0e0c1439186845b3df492782fb0459105e40383a101b6148c0a343138abe236a152cf6f0daa123429190d7249e01749714185819a144496a4161830a053c29382a51dfa05ac02e8160854b06144c781850d22201c2e3912d0c421794152822988a61eda0c2c18505e20c4c1038de100a219e434792971efa05ac1148b8d014621043ec80ff082e45448ed41858c6218f434885c70d6a18847ab86910e9a44b447b83e71bbe1f0c3e5879b0eee1e043ca85a10c2608ac266888b212a193408685b106163f648c281848c431a442f04147829e08140da814709a637ec90c45c7829e148c36a85e10b8e100417d84d30c42173441b46b58c623d5c1d0463d90f6201a318c6910bc916fe03d807d00f240bc14643a18d221edc3a683a12259023e2b08129011d16e612c85ed1dd515ee432851910bd152e3128dbb1ffd046e2d086130ac6046a003c6f1000d0c362ff85631b3a119c1868f2c89cb17fc6ce85f31df2024429d4491892217ca26dc42d0065052604d85ff0ac607540a48fd90346094c12b90ef01f60b84448904308cd101e2ff8f0e84e717fc2b18f6107ed046e04b811b09b503de05180c380ae225402b8da3080e03dc02b8b1504e60f9c06140f780ae225402b80f71b46101e3e782730742203207bc0f707e7368c02b40f781ee225402b43bb9bbe1f2435e87a50f861e6c33d859b20d246dc30584070b710e266ef87c90d7a0a1c11583830c120fca07bc0f707be030e13980c322b9046e0b8811b0341096e2b190b10346046c93f40f780ae03dc1c484e481ef015c2b185ff254e025c27280f721620684048817102da019412d84db0a9648f207bc4e500ae025c2b185ff254e046c03284db0c1215ec06f83bb085a10f407b457b8706030c6fc454b8bfe10a424280f689cb1f3c139867b218e13c41a288b689b742fc7f7825d0065096e378825a812f049404b43f7885e465a12dc5ff1fde17cc12d863c876717fc2bd8e5726ed0eae1d58a1e82df158c217816f0a950eae50d83c514390e262ff8dc31ada0e241cb83ab0172125a1d5c3971ada17fc1ca81df26ed0e262b18fb70cb60ef41b482d902da17fc6e18d6d03be4ddc2df430d80a610b41fb4205806244a20c5d22d0729062633786f30c6103063da8757255a03043da884d0eae463450d40df8d6a139202bc6910cde015c0c4818b0f8e09c406f87d5068a0d0c45988831335037e0c48057031609c434887c701be08144c086910ea20e2428c871906190e266ef87c30f020e241a692551cee1f7a1c4ca7314ca14ac53a42058316062448082050f56377a102c7c30d221f1c06f875b0e0a1c3a0c5cee70313037c6178189040a06240518ddf0f861e043bb80570cf609cc3e78de707120d1419f88ed031625a21c4c7810eee0e241a58a0b1222062e372818b10c10e264d2895e840b028c061418981be0a7c8bf827281871a443df40c1943e146450d405781be030c02b8ee716be36ac7c78847025617b4110820e80af037c06180c1007313143298eed0cee17fc7ba860d102e00e40bb8d9701d2015a062c23b1f9d03060c480c301be03145af80c11b563e3c4238825044218ea062c1890186037c06287cf040a1464139c273067e4dc2102c0df0186062410280c58bfe205c1df86590189062606180df0aaa180c35292890aaa180c352865903120efa127c56f10b9081633683b28187037c21780c3058e093c36083df0a2a159c6ef8d650f8618243cd84db0455030e061867b01be1a443e387d51bce3e6c265820507123dd2061c0a301860cfc1a283ab0cf619bc84988ed06ea379c3e8874911e5030e05183ab0f9e030c8ba43ab81be10ac2aa83aa8e471d4c76c4719869a29d2387c75513c90a1e6fc82870fbd1c0633781ff1add14f612c886d043612e403c809908fe14f423c85b4830b28bc5158a2d030a2452152c4ad0bfe184c15246fb84b211b235ac25d0a7900e626280391b7d19b62aa8c370bd91626303855b10fe1a9432d86570b11017e3038555085e017c32c86570a8e3ce411581c30c2e077c41488588c6f1824962461ba656216c6f745ed885e01a40bc86630311162612c8f4f0f223f941ca40c3906a1fca060c2591e9a030c06041858a321c6443081850b111106304824b1fdd037e06f8441014615122e5c259258a186c236444f908e48da220c69101be036c0fb84410f8e38f422787d5041218041798f4f1ef209647c780fb08da0ae450b45458a8a0d0c4b14545a40229ba266c3e70f51113e34887c71206) (ReplayFast.packedGroup 6 0xc6c2118fdb049616c22dfd0a3235d16c691885070cde089c35c894d0e3a09b447f85ad822e26da283c585044d108e918866f064e089c28382910b3216144a686b90d7a1c7413682bf0846092c31286091fde1c222c2c9f9022e243a01ccdd5001a083401c8a6312e6278415f81fb0b0a163e16e84e88b0b00346ea803912e6298c18d83ad06a21cd40628e1d1b4615ee4f081fb057e19bc49190a3186a369c7d38d6f0e261054820824880733754006820d246200e429bc2dd08b213a62f28ce2807300346ea9231041a14dc7ed8393007222b437483c080730e4c27485dd065e00e406084b519dd13a617c868d0b4213a43fd4537801a3754193850e88470afc4ad8423128d143e9188047844e369c08680468a0f48c41a988271056257447f87372326089c1488041021e16742cf86b28a0b1adc2f044f186fa08a2277c66f0522369c32683df1f724d645278a2707a315a41e8422b947e08ac52744d387d20eaa13cc66f04f1133628b841e898f145420f40c58d02182c4bc87b30c4a0904062427986ee09e2255cfa30c9a064a20fc3e7204e128c3ae8c99083d117e337845e894f0d3c14844838cde3ea220bc4c30be2177a192c66f07ce117a122c24513d20c945da4245848208dc1228bbc88270dbc1b88a3687ff05a46da43ef8c020fbc1e481f7051e0a24040824b03323d5476643ef8e561cc472886f71d9a066412580811b650f5e337848287773b241fa84ec876719bc87b83ab14c10ebe1f383ab8cde369c3eb830b0eda1de44ce42a58b360a921d3c789144e0dfc49b4389a3660c9a196ca4906e22a82193c32713c20dcc513432786fa0dc44f6422d87ce08b2191c2f91e9d0c261f38180855f3c9421688031fb10a960ff829084b7128c12d402b809a00aa13cc6810c161ae41d7874284b7182c3fb422d8cde1f5c3bc86b90f3e16b4326888a839339148344181957e0ddc524413995960ddc53140db84aa3f6a060cd5513a62baa03ecf2b02b1011e1ef8740801b030405e80b100f2006403e8029008e1a4410781391dfa0a9481480db0fda0b7c0064139808e030400c8029041e01ec13c91651dfa08b409c8019004e00a410780db1076072476c825b0af504e6116804701820064014820f04f23bf4152807b22ca01e461c81a3021a155c0c081390af50a96400834b106509e606080bd0176201c5af83a71f1108b60608653017622d20a3c1ff2326487c11340c1828e028c060898f028d06262ad885282c31e7425340c181820584023820d01b6051c348818923661d4c11691d904b719bc3e88dcd255a1f8c349834b0272179c1858da7052213642cc864d136217fc30d422d808e46cc3a9814f0d1e1a4c28a820d01b619bc28685671aae39243048383253e08aa114c1ff044d06260608147008e46cc3914161808e0512060c147008e03041e18473077e0aac28a83830736062407780cd09560b7a06fd1b3257a037c36f40c1828e011c34880c10a2a05840a791b302ba04348ec8139869613c4113813903fe14644ab42278cde45f20b0c129269222b2060c147008e368c6ef87c30f361ddc3c080c11db205840c089db13b227743da8563078906060238ddf0f861e6c3bb867b1db205843c0837323660eac50d85630b1e21320b0c34b06fa05844ab40c19bbe1f0c6d18147008e4d6c76c84f10696030481289d881833b64278834b1bbe1f0c3cd867b06e61fbc0608a231436184c2d0858f0456213206fc561025206844568097098e3aec0ac81810726037a0c4c8632069058618383092059030676c8ddf0f8624b48b787570776030451185a10711051e023813b028e19ec3ac8527008e0514896814f02ba04340b0912b0982146c7bb4161808e0514896834d12423d020a3c047028a23dc76c90f9122505160a2831311460bec1139218828b368c34d868f0282036c3fc82a4823b182479740538bfa141a023c0470146011c029809390823e22008cc311ada40540084053808e378477e8207023a01441788679252e03fc2e4404780a6263c0298161028e024c02383c305a646cc2df832d03120efc0a2897e8313058402981470126011c1df83c30b7e08a2047c5bf0cee2c544568129011e158404a83c304f207d4207801709de4bc41fa858507ae0c9c5b94047828e05840c4804700a220ba0c4cc95031208420e3c677115a04a4483809504fe09f494692d31fb613242f84093828e014c0b081c7077e036c0498607132208a6346839b0dd61442049c60713221a34969828f0512024c04c82290b89082e0a786c325c5071e0b08147038e053c87390d504160f0c02942298dd61b220e3c1b501b6181c1e5855f13220fbc19141b58daa1004291814f21ce32540da80330313089c2e2414780a63d5c209814f082e051c2df83c305760b4c45e881907260e6c0c285150312026c81e825a831319ec34a87c30f921af40e3818912d9071e31484a3093e24e20a3c41700a63d5c06d8607132208b41c1839307320e6c1d982d30a2240f40a38515038e08a43818504838f071c1a583bb14a6247c51182af1499071e1dd81c6828f051c7f092e28767181c1168991029e0a3c14480930132405c23d92190b86222481e84d307660ffc7c64417829e1a3c02990e7040a32541e190151b2a48642e1882f0cb6173a209cda30daa3dbc1899273040a))) (q (q (ReplayFast.packedGroup 6 0x52018c2cd07e233aa00ec66f0fa100560548015003a00c46ea8039001a010400e8da31492289c20980a9002a037c8f091d90955007601c8015015200740068dd500721d340208a2721fe248c51b80a9002a043c5248111149e017c22387b682230e2c2b4852b02d2160a087c00d1baa00e40208a37144e0e2c49180151ede1b5429185c702fa12340878eed0809043e52790d702d2329a020c04101520054087803185f2078412c8f791e9e05cc94c92751bf600c42d481d50869043e02080391baa02a400a800d2262368c06f87b709a6494206fc14f0136158c06f92690a9e0ad444482b081bf053c3028f87249e4a7c17d82fd055e20f47ec86b7024a138a020c039002a02a4020801d85f2078412c8f4f228e0e7494c92751bf6007401685b9126901060068dd5007243fc05480df008200346ea80390152037c87f804681bf1d348a190ff0cde07f418589a3132a073c1c583ef0576324a054cdd50072005400680a912e627840fd8a37057a47ac33782911ade166c125923714c102a600a80391baa02a40068081246247ac08780df0bfa0be46ea800d255a464c14887e325323df41c1834f202e046c166410f8072375400a800d23d6037c2fe800d1baa0204918866f255a13c48c9869d05221f8c182874702220d1c1f38abe81bf368c054c00d1baa00e491891eb008e0102040c95d068e27ca01cc0151baa003401c8f5712e627840fd80a9078601ac04091b305a20b64225832701bd02a64f08a570cde248c85187bb05221e142cc864d0b36298435b92370c2610841258def015208aa01cc0151baa003401c83c300d63d5c8d982d105b2112c91883270102037e2fe81df03e610a41c3408187860b648d98f570ac204a445680df0342180c0409013234900e600a8dd5001a3d5c01c4095822e08a201cc5bf246200e40478fdb0726092c1de82bb0e02141a047c5bf2462089c1488da70b36023c16686b7246e184c214826f0dc2052c23d924e811f2b8408b894a807316fc28740159baa003400a8a6312e600e46d18a49021e295a01ccdd5001a005452b803921fe456c2418a628073375400680150072298c52b8973018a298404a808f1492043e8ec841e811f071c2f2808e812b46cc6ea800d002a298c4b9866f074e0254524810f04823fe2087cfa914ad025600680151baa298c4918a57074e25cc01c866f1f52090429184ee802b00e400a8095021e375400681131b46060417c912f02ce05cc7bc41679baa0ddc3a6800d248e3dc2089c2f9022607f495687e30c023d3c12c8383094d044e6d18dd5001a0ebc4db410f9baa025400a8039001a043c06dd1310cde1aec34e87bb0fc61d1c3c280db044e0a446d3810d060a19341ef860102220d1c55f83e90f6e026c0d28845158104464d18995048e330206dd12f03fa036a087cda3002902568d98039002a02540068dd5021e273c55781fd06e2369c113911f035d043e0068dd501b6043c1b8832d154e0314556868d0222159c2b48aa3029e131c28641119baa00347b88aa6821f00346ea80db03fa369c113810d1fb20b3206dc66f136e26541b886f30d3a0eac3d8873307be0fa44d685350fb63f6204ac8ad120e2c5404a810f081e036c040410f82523754006931f0bca3b0c06084b5251a313c1858cee8103359c2644015802a02046ea874d001a43fc33780410d721f5c0fe879f0ef20442040cdd5002a003489790ff007219bc040874d114a1aec3db87b1042a1c9c30482bb0ece180412c86e6810300346ea91431baa003487f866f0d3a1d1c04081fd008d02066ea800d1346265413c82e91982188c4e6824b02d2171c29189bd036a10140fa83ec802b46cc6ea800d01020e9c00a89cf129a035e0fe8226802b375400680810cde0e9c3eb87790d721e7c00a894706ae251200acdd5001a19bc1d386b90f3e1aec3f1831b01ae14cc0b381fd1062089c6d386470b3a167c08b8113021e2b7446288c9002a1acc2b587690dc610949b6814f0bca0b342178c8482cf3754006866f074e1f5c3bc86b90f3e2714088c357136d035e33787bb0f0a1ae43cf80d703fa20c4113864d022e2b7455083d115b1035e4e289b7137a14ac4ca4081807237540068081008e4d641d3408987260cbc34687fa810337541d6800d063607f4183830b139e0d4c47f87370e721c5c366808126b22652040c7250cde1a743a386f90d761ec40fe89c51056209c100826101023e9c31287270936129430786d7011207340b38194810307f415d81f704c218047f1828f1d9a020475a819880733754006820d0072298c4b989e1057e07ec088858f0306375400689e112e60c6c062838903f619bc95686b91b4e1c7406b41119baa003401c8a5712e627840fd8a63057e19bc49190a3255a1ec4312895b0c1228fc2ff8111146e076435c41119baa00344b9831b075a0d4439a80c51c3a15ea01ccdd5001a083491880390a6d010611381d324960d1c08b88fe807300e46ea800d08460e240068dd5075a48c418d8565255a060c33782270d720a446d387d70f760434020871d0b3216742cf859b0ef21e1408880d715d62b8c0d784d90ac642c41e2808115ce1b4442440d78f621c4c15f826d0c5209d406b84150d9e0774124411186a6209c41589b70e6e044435945659baa00342b24423807200346ea85bf075a) (ReplayFast.packedGroup 6 0xf7c05290690496397c54785a1000a1a2c035825904ba0d940bb91bd13ce1bbc33c805d15062ca450a92df10a901ae3068165113229b4215806b1ea2006c11e8a14815319bc44c879f0eda1ae4230837513ce17b453640a59df22a342d08a8f039243c204dc60d1eea070c2b3842f0bfe22642138dbf108a125407480cd0d4e36f45474061870201842208d6e812f3de43328068812719bc956851f0d3a1f8c3278747031a0d3a047c5570bfe10bc1fb876f11a61964331858d09c9022632d836c810f4adc31340618702006202ec1fb130901660b78060808f1824305873d151d00e62af80391389010619e8a86807315b452b833d00022a1a014c0c7016a0b82003c46d05563d2a001c4850c39000600180010126028c000c003000221ac410834b1baa2382001c00305e219e4003914b02d61f641ad40078722000e00080030d12001c008c0590e19001e4c780038002011c00180290002025c6ea8da31eae179401c84a30022001c1f884b51a7201741664011800200e425185e51b46023c20480110ace01041f884b51a720f8c16691f30ec501062b18fd9021a01048198ae514960d2c4dd4011a28a128c25e801115d900e601c8aee8007000402380031eae00a2001c0010006011e02c8dd50e1901062b48dd90dc9000e0008097010e01040018dd5011e46cc204800112663b6435d8aef12921ec412d844721e62bb40238ad4810f000404b80870111025e40f8dd515d1022604480011baa102400080031266025a047c08f15bd025e76c8ae51556252456f84c107a1001e1e183bf05a60e6c0038184812b1fc414b893c8123104c8988a26805300040488059131e00a2048c029131e0004344870c808f182439e4031913a1aaa005ce39001500a601480470061023e4d9834b148501ae2aa842f052900a6018851d000201648d9802880bb09ec1a580ac80b303441a6834b146100e64e3834b14b500c66ea800115d237540008a5d007200c41a380591baa00044ff8fb1158e46cc555804115be01744a4855700d606cc24b405d93fe0df433981170439016601c80011baa00c48398a5d13fe2b941a3837d0ad22b1c0438adf081247dc56a860323662aac02e80591291017608b805c810f148c7b784eb041501763c1852a807300e46ea800115dd010633b855300810166260918f1bc635e41ef85388073000401c80590696294402c851d094600e41a5800113be377c15f8ff680b337540008ae90072375400084a320e629748f389fe8083105c46d403980720104023cdd5000229444fd837d028a267a020c0391baa00045744039800200c428e89291db100c66ea8001139100a643b8ed8803340748fe40118b0e3f2c878400d890e110a001c6710ce6290a000c001000600a400c8efd041e30c400180291baa0034471800100323bf4107882d018a23a443d87f510820042010c3e70a3d000e0008679000600846f08efd0412081c07f87d9029e3e240b59297080245447338f8a802b169c00a40218276000200ac3fd0ae9000e05180019baa0034000807b0032009c03c882d10e632540fe801520521ffc0018711026900560068dd5000221cc416834711763254439882d03fa005405880191b2201ec8b288a106e202fc05e80bb00f20084456886f08e2232c16684aa804321ec439807b22ca22841b8882d03fa011c047401591b202fc05888e90bca12ec2518cee801702940b140019baa00340188015008200042ae800b14920f9c01c8a3700b200841f8805d09560ed45a4908880bb14542cb814f1035016651b8a4907ce19bc2f28a6322b601643db83f1093e33241da8fa680b3026c02c87b10f3616cc0fb814880b318a424a830c800301040068dd500620054337898f146e43fc000805914920f9c34e819307661d1c32781e1246e063451340598082033c000cdd5001a0054018898f21fe25cc33785e514c6456c0628a610d1a0e84524931507ce12ac3eb81930f6214543bc85990c9a189426f8609029e04342e885d3037200040af4041801a37540188973002a08344f081fb00b2010451b91eb057a163c22b8086808300542ae8183001a37544b989e103f608342be831b075a0f0c1df847306a201ac1cc852d0e72010437f80a7168a3eda02cc00d1baa00c449190a312e627840fd801500b20174043cff9149101666ea8031001a00544b989e103f6083453182bf00b213a202ec89b028100c600a80870aba375401c800d0062115c02e80210f6e0b341f8800d1baa494400a84d3060e422429392e326be2d5a010c60508ae026c25680970966008202ec00d1baa00e404380150062115c92891eb00ba134c3db405d802a25bc018c015010e375401c800d0bca02440059251012a0b341d580db060e00c429392e300ba4a6204ac00d1baa00e404380150122002c2ae809b1fb2068c08692510122036c0b9918909820ebc18383092416137a043c00d1baa00e487f80a9010e0254067c6052622005204ac087001a375401c90ff225e179404a80a9875e494204ac0151baa19bc04a87b707ca1eec35c81930ee61af4486409587420c4a043c00d1baa00e4040914321fe021c0068dd50072020487f80150ab214b40a34091a462083429b4087812a4942020c1830bca165416f8cb100622cfc0678091014e10dc5dd8c0f0dfa00d40434039931e)) (q (ReplayFast.packedGroup 6 0x56212dc147000203dc02c4027805a009c1f68ea88493168430c8403217507d60fa8ffe843b15a48fa4215871e47a20dcc2151baa06e207ec21501fa25c210ac21d021a04bc4da82151386145c05189a1049223f41bd8331138d087610e89cf042a270c05189a1049223f41bd8319062a07dc330852f136a145c19289c6849308744e78521042a270c05189a1136a145c8ff924d132607dc1b7824913560f8c22f89c6849308744e781270ac606848588ebb0a52496210ec21d014626820ebc00103ad00ae1a3802a835f00040d74121804e0482123c1db0b110906000854480a735b4029418180021f1a07ec00121d9030e07e81808153030c054423d800247520dac1b514c508e600091de845701c44fb42218002478a0dbc5a1036d085629289cf042a268410ec0011ab108566ea80a3037306e44e7420f978e08fc67d420b841642f484486fb04023d3a105c2590cb64a4c37d42018c2e0b3a0cec19d0ec907d62cd860b0fc61f943f3879b0f2e38ca0f9c1f31baa295a0f9c691039e29420eec0010f9d073e00080f70471073633991948397000419e8a9082fb2b2c0d983030056273a0a7ce311b5504ce0008133143e053c4c64133826629aa0a7c0a3152e0d045354133867a263208ac3c9000229b202ec05d13cd033e9768dff051102b619e8a4e811b02b44d64061821e2852015c3410031009613980610aaa180c7bd8025085e023486787dd2336180c015909d08b900ae301909d00561192030c061011b180c2aa842f09e60cdc1108ef90bee053c0ba86630c2e077c4148547011a033a02ec05d1519036634586870bc1018621786030aaa1a9401286030aaa196433c8677119a3ce48cb854702ee0d8c030909f08ca12a42588b290d9211f429d863f0cae195432d86750cf2178489e850309ea0ce408a80db01b2265a030c6591e720d8c2aa88cd00c212a4258847d0782024e33a86790149018632c9197004a155433a86030e7e039c2828644804b1bb465185ec803300045468001142a261400c89e7004a018453682f3002a3e3a030c0a30002009449583750cde226453e809315220b0c0998a7f0c0e19ac54180610f8a07347d38a870f620f7c24a855b0c4a3acc2338609013210b43b384fc8267000453e82c306ea19bc91f4093800229f4012892b06ea0d543378899012629fc3e88e5102662a0c09792d7062a082433382e509ba188c0e58169150904ce1f481cc8127000453e8025125619e444c866b150601841018a8680c3000408881d8804b049c3008fd90002049c7c78a6d249a07dc53f82e314fa49041b7817d01262a0c1ef8292803300044c28261004a2a4406281470b420184495812702663e3c5418a6d06e60062030c2bf00ba19bc0af806114fd0526093924d0aba215c78a4025800201743378985004a24ac1c081dd150603ac0978dd714fa29b492082bd1926369c0e783df02922a1a0eec381000201747fc4025800201741308127249a3e3c53683730522166c012814680330afc02e866f0032369c6b7860907d2092c7f78a7e83b3008454241d58de24b120e6c66f1b4e1eec0c981f70efa22a20e4c0011cca4c5c1de410781d2041a06ac0d301aa32f20e3c38b050d06e600087c0836b296c0b5c16b0d2206ce000844c835f1a440d74015802a18e2082c105000d06be02b87cc834b0e8c6ff8daa833300040cc8a81034a26c20ccc199156d0696051833d148106665408341136106561e183bf05560b7a020ca570082271209bc57f026e33520c6c63b0629041e22d81071f49027600d83011ef202720c2c5331afd060618890d482fb0dbc1f4809282df132c2e740c38002030c4cb416b8002030a0b3c0010ea105262ac9328824304c41798171250a28440904147939a051c0a48ac8829f05dc1954147828e00040a78a8e82c31a0c1c7914082bf19bc3d3414f867a27320a5cded255105260008634828f028c530414587ce4a6a0a0c6fb1e9e0ae418f4025804a48da09dc0010f99046e33986f281cb0394131400785e6001a089c0012235043e4958117150503fe14d829881bf2a440618a8a81b74bf406d8fb12462278206dc9c91f6227fa06cc05724624d9a068c5bf2146248a067d09f0b1613aa066c2bb0785032e30586831ac61e347ff831d09f102ee2988472815b28fc19e8a7e8153000477340a58002452204dc3b113cd023e4d1838b132901e603c807f08c501ae1318f051095016600088c6804b0834867806b00b2014405181e5020a3e3c12f8617004901ae86780590b2601440f28f8f04be032c2fe907f096d016605b88471ff5011e1ca836880432264217804715221adc5478059125601ac4f38381011e2a342cd805d0042147c54183df098a0362047c08f15062a34010c059125601ac4f38381008e2a4421786b7151e166c02e8020811f0164495806b13ce0e040238a91085e1adc54782c707be2a342cd805d0a3d01ae0238a911132017a02cc047152217fc44c907f142a017c4f3809b1f362a1c1398a6d06e20ba4217804715221adc5478a8d0b361a0402e87571756147c3c784bf07be13542c040478c3e01ac4958047011e10bc2ff8899246a016432b85730ae20584272409b9e1e2a0a023c047150e2a3404d90f51505026e30f806b080e24aa035ca91151a10bc0c184cb015218347ba809b0ace) (ReplayFast.packedGroup 6 0x35e05180a880430d2c01040ad8276018c00c40719baa00861818001047a035c19e8001047a00844f38303015a01c4541817305aa02242668a8c82e70f0c11e40d781ae010206fc6f103aa4b3c9a2402186060084005823c8043000419e837d0041035e181833d00022254495837f004202b2038c33d000201c46d1892a80e30cf4000837f00432a340fe80211c7a29fa005c0711f4202b419e83450016248c6d18fa108e647640f98a4914ba05cc1f38b951a761ef47db80d6801701c47d080ad068a0cf4439802b0306002c06f907b07da0f2c1ef817f03e605dc15380ea82ef297449f80d102ed05fe439847682ef036c6d340df801601c47d080ad068a0cf44398189005602b419e80711f420d1452484c103e62974445877b0f3e30144f08f5701af13340da400b815a0d140388fa1011a0cf406b8a4907c6060c4398a5d07e2037c1df83c307060e5c0058f5702f614440da81f50492051a005c0730016083406d8c0c81bf0d14801802b110e03aa06bc0711f4202b41a2833d10e611dc056834500e23e84046833d03e6127401581830d0615a41538a2701ae01cc00580d101be2c642378b1c81bf398c8a040d7868a0cf406b87e70d7a3d5c0da88d117fa18dc0a340d78ad21a0c95486a90706182495a40ad80e23e840bf80ad1f4200040548a8d003207f406b80df099a2a0c6d1892b06fe05dc36c8da681af3e840008a8d0032035c4958da315063d5c1f3919313cd035e7d0801900022a340fe818306fe035c0868875021d035e00c837f0032000406b8a8c82ff01c47d080a90002006444a892b06fe2a340fe817f101e01840bb417f81523e840008019112a24ac1bf810d02ef02a400c8001044e2a320b9c02b015217942f08a5d14920f9c35b84211b9d01c628a80a902e63d5c6ea817714ba27842918a4907ce3014885807082ef02a46ea81731eae000419e89e706fa2a3428a8523124e2a0a0b9cdd5015200040448173067a29742938041099a148c5244173815200040b98527008105ce0548001151a13342918a82815b00040ee8a86805705cc1a2802b014637540564173800205cc6ea8a8482e70004015834b0146282a015c00102e629cc1a68dd5005505ce0b983450682374c5604173868a0d043438ac082bb00041a5833f12f905361ea83dd0bad0486054898481ef16b44b940ad800202b454240eb800229b4513833d13290236000808c811306d40e581b880ef19c434e407581460042039ca3f1246020c4f04071949242bc5274013800201cc0388013069a202a039c013068601c603880a30002004c07b888d067e21a2038c013000221e41a2881280d3155c178867902e63e64098812104aa18bc14a9183232d004e0098dd5117200ac415401d836e01a2009c0130a4a00743fe80130112213c0388871053e20ac46080730bfa239c0af88de80e70224427801300e221c400e87fd00ea0e0403980771ef6205c2ac88cf11923cfc3388d7680e30c0c1348089109e01d400e87fd002601cc03b80710d4a205c2ac88cf11923cfc3bf862c80eb01c403a86790d3e19dc43888c911be03ac38f8848811300743fe801300e201d40ed8601119203ac3a2814d113e091c12c815d102e19e40448b1110e205dc59a81171649057646087fd00e601dc03888cf1e7e1e1c37c862d10e2107432e859903ee237c1f48444829b00743fe801300e601c403a835506ea150c1ae835f10e20e0c1778679112e205c77e8de102fe0ef47208277180103ae00e87fd002601cc03b80710dee1e143168f3f10e221f4467406f8f22011e300825903150076009855d00de149c4294013803a011c6ea815d113e053403b8073119e03ac4648f3f0f0a1fa48d9889725520e0c009887123fe0bcc7a590db1f1e4bb4882824d250e2c4a009c07700e600740238dd5119e03ac4648f3f0f0a1fa40a6815d113e46cc44b86830d5218249548383256a213c039837d0025057603b8073003a375446780eb11923cfc3c387470a8605720a6c01d008e37542b488ce81d700740238dd501d621c433988cf00e601dc7b58dcd1b461ff41bf87d0808f375446b401d9baa028c438814d0ffa235c037801d090205cc13988c104d2011c4738f470ee6073442782590c863de4358804d08fd011e0b9855700de01cc03b807100ea1a948a7865b16762d045848489008e17bc07380e90c81007646f80a310e2227c2a183711ca200720a6c14d02bb028c438414d8ce60dfc0ae884f0d3a1c840a6415d86fe19cc0e788c90fc205720e7c07300e23cca0aec8d700ee01c412888e71e86230403980750cda3d4444f414d80e201d442488de828321ec3ba409585e60502031c00101ee0254348867b00c6044c0e7851921510256031800101ee059c28d800100ae49340fb806301ee078c0b3406380020fca02cc8a50023004409780a4804f0f341fc4011901e368c00084c30a46018c3a080e1004e3b0c351816302ba01240a683bb09c60f4c1e680111cae17ca008c5092226198418a80950f6e01642358010812b43fc02b8094852b00cc23f9334852748cc41c417b85aa179202ac07f09b5006e00d805523364c7c0bd428f8b36178a143c37d054909e602a83ba84eb16842e08d8b0be5047e2d0811f0bde175a013c02725e109be2de90e9077909b658685e484c70154760425f9426)))) (q (q (q (ReplayFast.packedGroup 6 0x49b4270877b0f3e1d84837841b12ba128c01f81b88007000c0638401080608e433a800b0cf202a44e483e700120aac033934d0cee03bc0658efb04be2e0a063c009269a000c3508657018e032c23490bb10ba10f2065c67526b9031e11c8675001619e405489c907ce25cc0498067032244640bd895d01b60df44c44009877e024a001c0c70cea176c00486750006051c06382bb0016000433a867901120484065860b0f5d002600186750161000e33a86790006000412d88aa8007195c063869f2502002400185ef1732405c5b485b71f6a2e1a001c0c70cae1a7c94086550cb212441ec85f30006123c853850902aa4462063c03f0cea19e410685e116c2031605480da817b094c9408db28027182c34087d70e864ab43fb8d570f2e1ec40de84f90c4a0a840094047808e16843c840b385fe09aa058c00b1391023655581ff144d020e0d18867034d01c650a821912e5017e0058998807719dc6d08263042613b2009c0131c09008600986b2802b10e4001848503d61e72005c00b0146002c01d80010baa017c05e8225002a19942d1818c802b00841a2834100be3754000803b25da002c0d28f4b002a2b2c15b85d51fde4d140388ac7156a087c22c89410cde48440a48ac480e33fbc9a2808d158d017e005803b00023cd499d4053a686051a005c05300be0294005803b039216940f686ee80a7014c02fcebf001701c400a800b1baa06d2005c05f0016020c056c551049d020e03881f31baa00841a280710159017e0108071068a0d0451b805f00e2005401083410105017e34288af00bd02b652484cd14b9023655a815f13e5020e51a8a33018a28c202fc01500420d040388a35145628c426681f280b70114111820709f901161049006807700546ea85e5002a008401d823b046e0c74022805f00b6083c6ca8d1080b7005401d823700420c74022805f064208ec02d8bc518d2054404181031e75020e01d802100b6005411b831d008a017c5e28e3100b600ec5e280ed01c602c411d8021064231a45ba8015046e0c74022805f04320d140aa86971a46051c206868b0da6346c27f867e80b7005401d823700420c74022805f0642086411f834505560b74428859514ee0b7c59f80e701de2c045d48ba100b603e40a98fa1028e1a2c36980a302de002a02dc03b047e2f3c5d9802106422ea410b805b06823c5c0b18a59028613ec0d884190455017e678823519ce0aac6fa4045804200ec190831d046e00541a2807104c20114678823519ce316c0a88cb1063205547d0805f1d7630f4607828d031e0424491405f987a32c43748c0f01a6063c07a8923193a0d8c0cf404584c2008401d8321063a08ec0388001008a09dc13e8bc51a2231a460c815101aa311407a8ca107863f72022c04500be0114010803b064208ec0008083011a1d2c5e2815118d1020e022802100760c7411d801501fe083c6888151210a0c54156866506510116051802100760c8411f823b008a31a46ca8ba8808b0f0c34b83bf04fe0a0401080710076086411f8345028e36545808ba117660114831800a808b21cc4918187031e2ebc5d18361020201443658134807700ec1df804480771a5c02280a30076019c5e280451966317c0108345068201c4000887301060984169827f00a6304401a80df0352070476b8187193d020e01d8067041a317a022c03b00ce2f1400a8001005248bc01d806718be2f1400a82dd04ee00841a2834100e200041078697146e001c920403b8076011402fc6970149011601d8bc300420004022803b178600841a2800102a23e3c34b83a3248233ea022c0ff074648cc0a7403b81462f0c010834100e23aec60880451f4205540ab8c61196630fc0d680f301a6063c01d86dc808b2f0c9778bc31d763044010807100160d146c880451966415461f818f1245014e0108345028e005403881b5018a297200ac05301463754029801513020042015d2230e8100560298dd500420d141a086790002020c00a82db0056017c179820a80bf2afc2608605158e0f9c34183a324822a641778203217a2ad41f889410e36349c162814701b209b42b382750d6e4bb408f90fc802b020c0298dd500420d141a08ac7157e0f9c45d80011aba2b1400a83a32482052c01580ad06320c54104820705ee181402f850107e2184c2f08d26815b049c2898926802b0bcc7c791ff0029020e0298dd500420d141a08ac7157e0f9c4f98c050f321e8472886f70efa020c6ae84e1124e04347c7821e810700841a08dd5068a27cc0298149055225040568a9905e63e3c6d582cb021a04ac8678ab506da020c0cb40ad804249c40b28169210600aa046c3a324660412029c02100e20d141a080531baa28da029c053011a37542f0408d811a3d5c106408d80420d142ec807114ba21cc00580ad13c2184c35b873d084210c404683e5095e1e843b9916b1246207424b40ad80023db416a86050d8e033c75d824480a700043948001015a4bb4118822f016e031c0f78052815b00840388345068202b47ab820d1baa036c8bb8146815b1a5c51b4071869601c2010c0ad0a4a02cc000802101522852059c0ad060605cc00c817702fe049c9268fc70aba0bdc17a8f2d0342215c75d88dd1fd649ac059417f814606ba0bbc3030032028c8ff81ae82e71494056cdd50042006406b80210159) (ReplayFast.packedGroup 6 0x28c08441218146051c058803d018a3f443d1873300160314092810906fa0c3c1738120832b182c0dc410187ce02c2073c24b00a64d1a01ec0e7007a028c292800b01ef03dc0cf403d821a0404796855d0079039e086880e807b0f0c06c80e705060652016c24700da0acc124803d005a4bda129c6b7028d0946036824f846e024a126c233028d024e2a48092849315340494247885e024a0bac1750125091621980928487150404942418aee024a11fc579012508f626880928477155c04942398aa6024a11bc4cb0125011e61880468243000409040bd8ce6485a028c6010179006e028801a83ab30c40ea4041800201020ddc68b0375050630081408383002c0e042318c16152a117c681028d020e2b38569010508ae1818112845308a405842258e5a088e0d382e706fe087e187821983fe02c20ebc33b03ad085e0078f4c8427002c08342018016051208fc18b071e0572082c33b0359035617482e702bd033e0af833b03790276005810880c7069c0ff81a8804b3d5c0084023a24e0e1200bc03700fe02642288033002e03ec04e400f9eae02940078f5716be0bcc01280230002033a012c259001e3d5c3028001000e0a4a007c259004a002c007402581aa018c01240ed801604a2063c00b0311009601280931eae22940e590730fae1de43a680b1241a044a031c1050426181403180ed0402047c0638f5704b20a2c795821705f20ea210bc36d093244140ac4213820a031c12c8880820b3d5c0528213073e0b5c7ab81051b55084e302806301da08047ab80010751083e26185232225082e00580da8413066c0d682a702cd015e02b935080d3015c034408180ae0202058c0570161003e02b800e80a7015c02941d980ae0762038c05700e1023602b808c80e7015c03940eb80ae03aa030c05700c103de02b80f68113015c044405d80ae017208ac057022905f602b817c8033015c00c404180ae0102087c057021d026e02b809a828f015c0a3408f80ae023a048c057012100e602b8038840f015c193420380ae161209cc0570271034602b80d083fb015c1d341f580ae25320f8c0570b7507be02b851283db015c15440c180ae03020f5c0570599078e02b845883a7015c0e941dd80ae49020edc05723d5073e02b91008397015c87f41c980ae230a0e3c0571125070e02b88d88383015c1a941bd80ae2a620dbc057158906c602b8aca835f015c56741ad80ae29fa0d4c05713e9069e02b8a3e834b015c55a41a380ae2b420cfc05711fd066e02b8942832f015c4a3419180ae243a0c6c05714f9062e02b8a828313015c4e2418780ae20b20c1c057104d05fe02b89f882f7015c500417780ae27f20b9c05713e505be02b8aea82d7015c543416780ae2a720b1c05713d9057e02b8a6c82bb015c550415780ae279a0aac0571521054e02b8940828b015c4ca412980ae26b2092c05712b9042602b8972820f015c4d140ff80ae2612074c0571255036e02b89b681a7015c4a240ad815a024a05dc057066202c2032c06500dd029e2ad810881434bb411785bd23c90216012827081070e9404940578002015a00bc55f254e005a01ec547012500d644280d5006a002c13d4035910a03541f880bb0aba15f41308183075a03fc2f28cc9014e036437f86fd0d8a1b340418c1b01a6021401e803519d640ac5e440839d76036c1418bc919d62bf468a4069825601a40588527060611cc8d6804381063cb40b180f90085020e04187930125020e23981290226043433787d70ef20512034c0690192157429385970b22070c0d18265020e0362034c5270aba165c2c880d90aba15bc041870701d2116c09280a0804701a4011414f8c0603620a5c56922821f4432491f8829319cc89141438a463c0a09dc55b01b1000e001862a826b000c8df412b800648ea08fc003102d04260018eb68207000c86041018006102a07fc003217903e600192c881eb000c7db40f380060b22077c0030cfd03b6001908881c7000c0f840db80060a1206cc0030d49035e001866880db15540494063800648d202bc0d900da015c071806301ae002c1a182411202114c4bd405780c6015c1db814880db036c07180d901ae01b4086805702ce0d241a1851b01da43ec0498273038e280a036c05700da3f640b380ed88a61c2a036c34302ce146c1a48ddf13a201b43e140e381b2018c02b80e3194a036403180e301ae017c2298f9b0481038e06c80d70126036c02f851b208d036e1f980d981ae1a4409d40d580063022067c2590c020d9c23684790572142a049cdd50126033c005815d014625a2067c00b0002487404940cb80063b82029c6090c16014a063c0031ad502ce305934681530fa445882a28127002c4de40378b5200b412e82ff016600dc89f400f8146003c000860505e63d2c003846d24660a2c15c8093063e449a049c001000e268c4c286051e960e0c17982cb004a33e44e289bd11fe4aa41dc87ea801f1814179836d0a7e3e44144828d05ae066c00780250485019e1f4851e807f05ac9154009801606e2001c679000619d41e180a48007000c00586750cf202a411c89c907ce00245808f1f1705002604982390cea002c33c80a913920f9c4b9867702f6032c4ae80db17260df4936845e800708e433a800b0cf202a44e483e712e6000433b80c707f6000c0c88b930082)) (q (ReplayFast.packedGroup 6 0x2740518015802a007400a8025005619c4013402b8006082a013c1e303da051c35c86bd001606543124025813a0bcc34585a10206035c11b884705e6031a00ec00b01f9005604e844f013a000c0428147002a002c09040158162166c36d86b90f3e005406d828f02fd005645385af035207ec09440118f3e02c40628c748007004400e80a30a46000c2618205002a09e43a040158006028c1028c951d7e00447ab85e50a4617340f481e703ca1bbc815806b07f2181c2fa801501c900460018011130204bc01540119d7e000c0fb80b10986032c291803b0d160a740a340038006125409e8ebf0022000c06084950abe00943038079079600fc0704025a5ae004400184951d7e02c409e80c1004a03241e583df232500960f984a30369007675f805880234b5c776802480073afc0018011014636ac00e8da3025e07bc3a083df004d00764c08901096900460088da300060f2c22484551dda04ec1e5855f01c2408c451802d0abe408c4518ebf00720f2c1ef80e10002130c2f485f904ba0072008c003002212d4012cebf004a02c402483df07ca069c0d4843f09e1012606580b1018a369a013cebf016203843a08239030a08cc129401180221dac38a84768007000c2af83cb01c2009c3038991007f228c016c6071322095c2f4828d08a217e2013c0031dda000c2af856d1d7e0f2c1ef80b1019617fc03c88a3098619bc1198da7028e00fc34587f701c6014a00ec0b1019619bc01686bb1b4e1f8c02e92a900ba026c1c7808c8007007475f8da300061d04086812f0092034401340499d7e00942f24027816201241f280268093018c11381a6804f031467440039d7e01d46d180031d7e032c1c281fc8007004409e83df1d7e00740018049004e083a001cebf07be02c433785670006064c119864d028e35e421086b70bc9000e38a85231b463afc11c823f0482038408e919d00f6000c7938385092e02fa008cebf0021009e013813f01c21a8c11c81d11e5d012612680b08007148c75f84c30472204408e81bb0bb6000c078401d9d7e130c677801d0472148c07081430ada352401383df1a8210445e78151087602c40a3859b03260c1c04e401d803a07442918d411a9202ac20883cf07ea01245e7401d9d7e02c4000804f003a028c0978dab0ada0c5c2498070803b368c027801f005e33bc75f80b1000201cc0318025027a068c1048601003901ce2918d491b46013c6778ebf01620f9469c83cd1a8210445e78f2b00e63c7c05740739b46148c6a48d4108222f3c7958c251d7e02c426180d100e607fc0c8812b189e054421d824c809f148c08e8da3101233bc75f80b100021a8c0278f851a7204bc09683e500c607240d183350b9a0954104404f9b4635244048ebf09ce0fd46278049009e2f3c61284111a8204ac0cb815b0a0604da095c18f19a504860928381033d04460ab81f901fd03e6187800b05ce03fa07ac0cb016200fc0da916702a9032e103800d01a1031e29f930706d902861ac82150496014a048c091008e076a047c1d702a501be03f85610aba08ec063808f0142400c089806f0e99028603f85630f6d01fe11d855d0ac2023c063807f01420e2c06540a180be06dc33881611bca063203fc0c7011e08ec006856102ba19c4050807e81971b6c03fce4b045e1f446b18e4b0c9201fa063c55d047615a4063408f811e025e0068200811f0dbc109407f8d4635e403f86ae80e3051c038814703de080404b80cb07ae023a065c0970402002c0cf8129020e157c2ad80db02220622047c1ef0cde002c047819f01b605a42ac814b0311025e0f78239041601b407683d7028d01c62cd866f0476158c2ae856100e2025c099815d0d0215a426083c709ae1e640868d631bc2077435640978cde166c0388097036e07c41b78232812f025c050cde503b9025e340866f22821cec1b787e300be1e6c1e34071835e068c0b381a5098215a41c5868120420bbc6f281ac801b00348ff80a480cb002c07f404186060102021c0a3013900360238043000201c400680f9018202fa006c68b0b4217f406592370d6e184c03292ed029a0ccc006913c80e347fc00080970162051c09080cb01ea01c46d180a10f7a07ac2f08cfe8243011c00080a1028e47fc062820d0162025c2ee8cdf00e30a1c038411d898620443b84043912a47fc058804703b6149c02141058c16051a064c177094605ea05fc0a30bca12d4062820d19dd025e023809580160492044c56921d60874328807f8842047203dc23d048a0922037c22104cd019611d80d8808f04ac023823b0269011e058866f008e019412c80971ef20dac03f866505e60e0c0078f5300de04e40b786090439019607c861f008e180412c80971ef21dd41b5866505f21e447a9806f06660ae43d683d52172425a023c0c700ca0274000856902da05943008259008e05e495a84210c123dac909878502921fa435486810d06051c0c6922d03a9011e05f8065000205b40238135245e0672023c3830162190c02381f7028e3f340444065800205c403d82f3026202540328f4e817f05947ab80bf036e15a400781e102f24ad40a384210c121a0488a8f6a817f3d5c0078217256a0c8c04e8609236a484c0a440b9820a0692006c0c9017202fc0064013816204840058035033e06e40c182610cde051c1d6801306fe) (ReplayFast.packedGroup 6 0x1618180cb001a003c03480b1053a051c33986b90f3e16bc2d986470c9e0f9c0f5800102ba047c0138004801f01a405881ff02fe0c0c065822d02ed00260058015000e00247ab800f021204941be80db01620314080845e802b003c00380091eae048c01e8109024a0df400d400f8146001e00f817d0002006400a8007001e05cc012818c801f001c00c8001031a00540a981cf0ce61a743a38601001e06f407383588033005400381cf0ce60c0c00c801d0056003c34e833b0e6600a408a402b803a005400381cf0ce6000419d810f0fae372c0088114803b001c00e8001005500760038303002a023c0038673002a073c00787bb0efa1a743a386010032045c19d800103ba057c766824b00a6007200cc22b000f082c00a81810426005400f80070ce20dec34e87470002002c00c81dd028a4d1c723802f1abe18240a380ed049616849a285fb016203740924031845a02c200ec01d01610056000800d002a0c0c089801f002a0c0c0d9801f002a0c0c04880d500620774019803b0ce600fc0ab82c10fae1aec3e886b90cbe372c3f18dcd1ca21c7431181ab008210dc0ec85ff00ba02244028114808300c400f801506060244019803f02ae00dc0d6403f83ba0cec01dc673036206340b98037034a00be341802f020a1d0a01bd169016100ce03781348063033c00ac097002a084a017c6830fa21d0c7288609005e0d62002c5ff048e168400285f90c12092c018401580ca02741b783550746077400f80330016036c300801480670dbc03781e305ba2dbc35f816507b500be12584ce80570cec02e401f803e029200dc0c5003500a608b808e804f062c0b08198804705942b3824e803f0c0c0058019020e036c341838d0ce2007c0928379004604a403b87470e8618240148181004e0de43388359049617f42fb8421023202c2014c12500fe003409381450342059408540238016007c09280db0ce20c0c00c8023001a0514093924d1e2a042c0b286108047002c083801f024a0de406d8671060600641c686830302392c2b38023004f00440a240238216221c0b28250803f002c06d83030032041c1c6800f0c0a05141b78015830e016c01780450ce21a0c03b87470e860d64304824b142d001e0038014803719cc34e8733000203e200bc00f002e0e5c1df4017802e1994007886d0f22144200bc00f1eae011c300800104b23d3c71b821b07060aec16980d903aa01b413781470bba3cac11a82310371003e003800f238a011c10b8259064605e495a8f4f06d6185433386610602005c00f801b037e05d401184b901de0562011c2050665006e95a8615238a077c23a801b0ec9007e30a82591c6e14f410d82d701e6007c1214017800e003c1918f4f008e005c29e804a802f000c06140078002009c0119233008e096430087750162001c436883903ee013401b84b908fe00cc7bc85cb01f6051c7c781cb0539001e013802308f2011c00b8259000e16d4720922f060214f40e28b3500f9009e0118047002e096410d8765245e0aac29f81c5210a030c0ac4023808e09640bc92b506ce0dac2f583010042008c05a9307048604d2011c76500a20b82010c25906ce0bfc18092b502f2122c1b586010eea006c0108175003e026402a401f813e007c199402184b20d9c18092b502f2122c1b5860103aa4c1c6c682471071006e12c836706020dac0138178802f096430087750042199418085f900460dac00d8017004f02d40459307048a11fa00dc66505fe0bcc333821b0eca014417080b500360842011c2590042199419487910c0217e49198ea103aa005c0148764802f180400b80228043096430086fb1e9e14fc05b922f057220e43b285f7002f10b400b401d8cde1d0c324911080230034010802712de02c4000801d060603440018011017200ac030818b00ba0fa401f864f0a3d00ae173833b060603440b981d300be07fc01f4011804e000400e8303000600f401581ad035206bc0cd822300221cba015c09501620c0c068800303fe00ac32782e700ce062a015c0b103fe00f418180d1000600fc18780d30e5e1c740668a92804f000400e830301a2000c013802b016200ec020898b02fd010618180d107d2300c0ff82031f5a05da01fc3e9061e458c398877d015100ee18180d10ce600b40d48225033500ae00e800300020084013830301a2053c036802b00824d8c260851709ed00ae181833d01ed009e18180d100c2055c05e8dcb004d0086010801d0002000c0fa830301a219cc3eb8dcb01e90086000801d00420204001801d06060084068802500c208a2013c11101f10096339830301a21f5c6e5800305ce0cec0e9821e8043009c00e830301a219cc0018025039a1f5c3be8dcb00420864187864b05ce062c94d803b005605ac05381ea8077398c3a14021804a009c1d6801d060603440e6877d0006086433987d71b960c3c17382eb05da071c0c581d9038206b48b0873707d60f840104025804e007418180d1000605fc0ab82e70d0600ec0568024807705fc26086730f761f5c6ba877d1b964a6c18780398b5602c2013c01d060603440018203000600f402b830300c219cc34186b90d7a00ac013402d835e045c0cd402b839a1e1400186090c16051c05881ff23260a440f5864d000a10846f78246804f1d0c1c184a3010d009649880ba803b))) (q (q (ReplayFast.packedGroup 3 0x1c004861f0026002c1e183bf030e0b4c1cb80de80330c0c07540158002003400a801102c50056181800501a219cc3eb8dcb000e00f4006801101aa0234187400d800a002c0cf80071cc600341b886730fa239441ff80ac801b0dc40028673001a00043e88e510d761f8c0048199032e05ac1c780b3042a0d6401781470c12092c0d19345006e05da007c005000e00f402b400d8ce60dc43e88e510d761f8c2be8355001e000408f8027031636d411b86f502ca159c00686a30125003e1b88030800b00140238007006a19cc0058189028a0dc408d87d100021f8c72880ff02c21bd472e823b0045003600480a10315) (ReplayFast.packedGroup 2 0x70c0b582e7061e07dc00b84c1253600e43194009800a19cc35d87b100220004004861f04b21804005810f00a61a0c6ab874301060e0c01680210942407c3b2400b800e00440a080050ce61a7439986bb0fc6002430f800b05ce0c3c0fb8017043600841c192a88017002c00080fe8027000400a800d0032)) (q (ReplayFast.packedGroup 1 0xc0038043001a0004009813302ba001418181fd00610006004837f000a0004074833d033d00260088001002619cc34e87d70e661de4004800f0332) (ReplayFast.packedGroup 0 0x1baa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27494 : (runProg 6 (evenMask 217) (s27494,get4 s27494 0) p27494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h80 h84 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4124 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,Z5310,Z884,Z884⟩,⟨(R u107 Z1805 107),Z6920,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨Z1115,Z5466,Z1115,Z1115⟩,⟨(R u71 Z2010 71),Z7274,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z424 65),Z4921,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z6022 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2232 107),(R Z7625 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3472⟩,⟨⟨Z651,(R (R Z5096 u84 84) u114 114),Z651,Z651⟩,⟨(R u62 Z1520 62),Z6618,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2461,Z3735⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4168 u84 84) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5334 u114 114),Z942,Z942⟩,⟨Z1871,Z7021,Z1871,Z1871⟩,Z2888⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5549,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R Z7351 u52 52),Z2044,Z2044⟩,(R u126 Z3205 126)⟩,⟨⟨Z472,Z4949,Z472,Z472⟩,⟨(R u28 Z1349 28),Z6098,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 Z2271 107),(R Z7725 u52 52),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3534⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5124 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1600,(R Z6729 u52 52),Z1600,Z1600⟩,(R u121 (R u117 Z2544 117) 121),Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4215,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z981 28),Z5375,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7119,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z327 71),Z4547,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,Z5630,Z1197,Z1197⟩,⟨(R u57 Z2089 57),(R Z7458 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4989,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u28 Z1399 28),Z6270,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2330,(R Z7825 u52 52),Z2330,Z2330⟩,Z3591⟩,⟨⟨(R u71 Z745 71),(R Z5173 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6813,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2645,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4284,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5410,Z1076,Z1076⟩,⟨Z1973,(R Z7225 u52 52),Z1973,Z1973⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z343 7),(R Z4688 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),Z5781,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2162 u46 46),(R Z7510 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3422⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5074 u84 84),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1485,(R Z6394 u52 52),Z1485,Z1485⟩,(R u126 Z2393 126),Z3656⟩,⟨⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,Z6890,Z1717,Z1717⟩,(R (R (R Z2716 u84 84) u100 100) u114 114),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,Z5317,Z907,Z907⟩,⟨(R u36 Z1820 36),(R Z6937 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2825⟩,⟨⟨Z270,Z4342,Z270,Z270⟩,⟨(R Z1124 u94 94),(R Z5494 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),(R Z7285 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z431 65),Z4926,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1300 28),Z6038,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u107 Z2236 107),Z7672,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3500⟩,⟨⟨Z655,(R Z5104 u84 84),Z655,Z655⟩,⟨Z1556,Z6654,Z1556,Z1556⟩,(R (R Z2477 u46 46) u64 64),Z3750⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z5341,Z961,Z961⟩,⟨(R u117 Z1900 117),Z7046,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z305 7),Z4440,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5574 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z7372,Z2059,Z2059⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z479 76),Z4955,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1384,(R Z6162 u52 52),Z1384,Z1384⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7778,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3550⟩,⟨⟨Z705,(R (R Z5142 u84 84) u114 114),Z705,Z705⟩,⟨(R Z1604 u127 127),(R Z6762 u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 (R u117 Z2551 117) 121),Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4231 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z993 u52 52),Z5380,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1951,Z7153,Z1951,Z1951⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z331 71),Z4583,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,Z5645,Z1206,Z1206⟩,⟨(R u121 Z2119 121),(R (R Z7466 u52 52) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3357⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5045 u114 114),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u28 Z1407 28),(R Z6318 u80 80),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2344 u125 125),(R Z7844 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R (R Z5181 u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z6861 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2652,Z3862⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4291 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1087,Z5421,Z1087,Z1087⟩,⟨Z1977,(R Z7246 u52 52),Z1977,Z1977⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5841 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z7541,Z2183,Z2183⟩,Z3428⟩,⟨⟨Z609,(R Z5080 u84 84),Z609,Z609⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6442 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u63 Z2404 63),Z3670⟩,⟨⟨(R u65 Z847 65),Z5222,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6895,Z1729,Z1729⟩,(R u117 Z2755 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u114 114),Z5322,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u36 Z1827 36),(R Z6969 u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2848 u53 53)⟩,⟨⟨Z288,Z4352,Z288,Z288⟩,⟨Z1129,Z5506,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z7292 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨Z450,Z4937,Z450,Z450⟩,⟨Z1322,Z6054,Z1322,Z1322⟩,⟨(R u107 Z2240 107),(R Z7703 u52 52),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3506⟩,⟨⟨Z664,(R Z5110 u84 84),Z664,Z664⟩,⟨Z1574,Z6686,Z1574,Z1574⟩,(R (R Z2503 u80 80) u128 128),Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4191,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R Z5346 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1911 117),Z7054,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2911⟩,⟨⟨(R u71 Z318 71),(R Z4446 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5602 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,(R (R Z7409 u52 52) u80 80),Z2072,Z2072⟩,Z3318⟩,⟨⟨Z483,Z4972,Z483,Z483⟩,⟨(R Z1389 u92 92),Z6186,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2287 76),(R Z7796 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3569⟩,⟨⟨(R u7 Z714 7),(R Z5150 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1612 28),(R Z6780 u80 80),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2585 u54 54),Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R Z5397 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R Z7170 u52 52),Z1957,Z1957⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5736,Z1217,Z1217⟩,⟨(R u121 Z2126 121),(R Z7479 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u76 Z574 76),(R Z5058 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R (R Z6342 u52 52) u80 80),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u126 Z2377 126),(R Z7849 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3642⟩,⟨⟨(R Z779 u12 12),Z5193,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6879 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4307,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1100 u54 54),Z5433,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1987 7),Z7260,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z387,(R Z4907 u84 84),Z387,Z387⟩,⟨(R u121 Z1265 121),Z5962,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,(R Z7586 u52 52),Z2188,Z2188⟩,Z3447⟩,⟨⟨Z631,(R Z5085 u84 84),Z631,Z631⟩,⟨(R u62 Z1507 62),Z6514,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2429,Z3675⟩,⟨⟨(R u65 Z854 65),Z5237,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6899 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u117 Z2764 117),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z5329,Z926,Z926⟩,⟨(R u36 Z1836 36),(R Z6990 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u117 Z2863 117)⟩,⟨⟨Z292,Z4364,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2035 36),(R Z7303 u80 80),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R Z461 u12 12),Z4942,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6081,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2254,Z7714,Z2254,Z2254⟩,Z3524⟩,⟨⟨(R Z678 u46 46),(R Z5117 u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1584,(R Z6710 u52 52),Z1584,Z1584⟩,Z2507,Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4199,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z5366,Z973,Z973⟩,⟨Z1925,(R Z7073 u80 80),Z1925,Z1925⟩,Z2920⟩,⟨⟨(R u71 Z322 71),Z4463,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5611 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u100 100),(R Z7440 u80 80),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3327⟩,⟨⟨(R Z514 u12 12),Z4980,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,(R Z6234 u80 80),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7810 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3583⟩,⟨⟨(R u7 Z722 7),(R Z5165 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1630 u64 64),Z6801,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2634 u52 52),Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4262,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5403 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,(R Z7201 u80 80),Z1965,Z1965⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z339 7),Z4668,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5766,Z1228,Z1228⟩,⟨Z2151,(R (R Z7488 u52 52) u80 80),Z2151,Z2151⟩,Z3386⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5066 u84 84),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1469 u61 61),Z6374,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u126 Z2386 126),Z3649⟩,⟨⟨(R Z784 u12 12),Z5198,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1701 65),(R Z6886 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2697,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4319,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5438,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z7264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z415 65),(R Z4914 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5998,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2223 107),Z7602,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3458⟩,⟨⟨Z646,(R Z5091 u84 84),Z646,Z646⟩,⟨(R u62 Z1515 62),Z6602,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u107 Z2440 107),Z3710⟩,⟨⟨Z875,Z5275,Z875,Z875⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6915 u52 52),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R u117 Z2770 117) u125 125),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4126 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5313,Z885,Z885⟩,⟨(R u107 Z1808 107),Z6923,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z2812 126)⟩,⟨⟨Z267,Z4332,Z267,Z267⟩,⟨Z1118,Z5471,Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z7277,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z427 65),Z4922,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z6026,Z1288,Z1288⟩,⟨(R u107 Z2233 107),(R Z7630 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3473⟩,⟨⟨Z652,(R Z5099 u84 84),Z652,Z652⟩,⟨Z1553,(R Z6622 u52 52),Z1553,Z1553⟩,Z2463,Z3737⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4172 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5335,Z943,Z943⟩,⟨(R Z1894 u53 53),Z7027,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z297,Z4428,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5564,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2047 36),Z7364,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z476,Z4950,Z476,Z476⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7728 u52 52),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3545⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5125 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1601 u127 127),(R Z6746 u52 52),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z2547 121),Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4223,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z5376 u114 114),Z982,Z982⟩,⟨(R (R Z1948 u46 46) u54 54),Z7121,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z328 71),Z4548,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1200,(R Z5632 u114 114),Z1200,Z1200⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7459 u52 52) u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3352⟩,⟨⟨(R Z519 u43 43),Z5010,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u28 Z1401 28),(R Z6286 u52 52),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2334,Z7826,Z2334,Z2334⟩,Z3593⟩,⟨⟨(R u71 Z746 71),(R Z5175 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6816 u52 52),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2646,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4286,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5415,Z1077,Z1077⟩,⟨Z1974,Z7241,Z1974,Z1974⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u84 84),Z5786,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,(R Z7520 u52 52),Z2171,Z2171⟩,Z3424⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5075 u84 84),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1487,Z6398,Z1487,Z1487⟩,(R u126 Z2394 126),Z3663⟩,⟨⟨(R u65 Z840 65),Z5208,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1723 36),Z6892,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2717 u84 84) u100 100),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4131 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z911 u84 84),Z5319,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u36 Z1822 36),(R (R Z6944 u52 52) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z2830 63)⟩,⟨⟨Z285,Z4344,Z285,Z285⟩,⟨(R Z1126 u94 94),(R Z5496 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z7286,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z436,Z4927,Z436,Z436⟩,⟨(R u28 Z1302 28),(R Z6042 u80 80),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u107 Z2237 107),Z7700,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3501⟩,⟨⟨Z657,(R Z5105 u84 84),Z657,Z657⟩,⟨(R u63 Z1557 63),Z6674,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2480 u46 46) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4183 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5342,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z7051 u52 52),Z1902,Z1902⟩,Z2905⟩,⟨⟨(R u7 Z314 7),Z4441,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5575 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2064,Z7373,Z2064,Z2064⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z480 76),Z4964,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1385,Z6170,Z1385,Z1385⟩,⟨Z2280,(R Z7789 u52 52),Z2280,Z2280⟩,Z3563⟩,⟨⟨(R u7 Z707 7),(R Z5145 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u127 127),(R Z6764 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2570,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4243,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5391 u114 114),Z1023,Z1023⟩,⟨Z1952,Z7154,Z1952,Z1952⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z332 71),Z4584,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,Z5650,Z1207,Z1207⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7469 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3372⟩,⟨⟨(R u76 Z525 76),Z5049,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1409 28),(R Z6330 u80 80),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2345 u125 125),Z7845,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3613⟩,⟨⟨(R Z754 u80 80),(R Z5184 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1672 1),Z6864,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655,Z3863⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4292 u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1088,Z5424,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z7247,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2965⟩,⟨⟨(R u71 Z366 71),(R Z4904 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5850,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2185,(R Z7544 u52 52),Z2185,Z2185⟩,Z3430⟩,⟨⟨Z625,(R Z5081 u84 84),Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6486 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u63 Z2409 63),Z3671⟩,⟨⟨(R u65 Z849 65),(R Z5229 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1730,Z6896,Z1730,Z1730⟩,(R u117 Z2757 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4139 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u114 114),Z5324,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1829 36),(R Z6980 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u117 Z2852 117)⟩,⟨⟨Z289,Z4361,Z289,Z289⟩,⟨(R u7 Z1132 7),Z5510,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,(R Z7293 u80 80),Z2024,Z2024⟩,(R u28 Z3081 28)⟩,⟨⟨Z457,Z4938,Z457,Z457⟩,⟨(R (R Z1336 u92 92) u94 94),Z6065,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u107 Z2241 107),Z7705,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3509⟩,⟨⟨(R Z675 u46 46),(R Z5112 u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1580,Z6690,Z1580,Z1580⟩,(R (R Z2504 u80 80) u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4192,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5347,Z969,Z969⟩,⟨(R u117 Z1914 117),Z7059,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2914⟩,⟨⟨(R u71 Z319 71),(R Z4447 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z5605,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,(R (R Z7421 u52 52) u80 80),Z2076,Z2076⟩,Z3319⟩,⟨⟨Z485,(R Z4973 u114 114),Z485,Z485⟩,⟨(R Z1390 u92 92),Z6202,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,Z7798,Z2295,Z2295⟩,Z3570⟩,⟨⟨(R u7 Z716 7),(R (R Z5151 u84 84) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z6791 u52 52) u80 80),Z1614,Z1614⟩,(R (R Z2586 u52 52) u54 54),Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4254,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z5398,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R Z7172 u52 52),Z1961,Z1961⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z336 7),(R Z4651 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5738 u114 114),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R (R Z7481 u52 52) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u76 Z576 76),(R Z5059 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6350,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u126 Z2380 126),(R Z7851 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨(R Z780 u12 12),Z5194,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1695 65),(R Z6881 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2661,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4308,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u54 54),Z5435,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1990 7),Z7261,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z4908 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5966,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2217 107),Z7597,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3449⟩,⟨⟨Z635,(R Z5086 u84 84),Z635,Z635⟩,⟨(R u62 Z1509 62),Z6518,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2431,Z3677⟩,⟨⟨(R u65 Z856 65),Z5245,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z6900,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u117 Z2766 117) u125 125),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4158 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5330,Z938,Z938⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z7014 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u117 Z2864 117)⟩,⟨⟨Z293,Z4370,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5539,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,(R Z7304 u80 80),Z2038,Z2038⟩,(R Z3121 u92 92)⟩,⟨⟨(R u76 Z467 76),Z4945,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,Z6082,Z1341,Z1341⟩,⟨(R u36 Z2256 36),(R Z7716 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3530⟩,⟨⟨Z683,(R Z5119 u84 84),Z683,Z683⟩,⟨Z1585,Z6713,Z1585,Z1585⟩,(R u57 Z2509 57),Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),(R Z5367 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,(R (R Z7080 u52 52) u80 80),Z1928,Z1928⟩,Z2923⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5612,Z1182,Z1182⟩,⟨(R Z2081 u100 100),(R Z7441 u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3331⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4981,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u28 Z1395 28),Z6246,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7813 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3585⟩,⟨⟨(R u7 Z723 7),(R (R Z5166 u84 84) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z6804 u52 52),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R Z2635 u52 52),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4264,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5405 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z7213 u52 52),Z1966,Z1966⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z340 7),(R Z4683 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z5768 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2157 u46 46),Z7490,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3388⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5067 u84 84) u114 114),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1470 u61 61),Z6382,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u126 Z2388 126),Z3651⟩,⟨⟨Z811,Z5200,Z811,Z811⟩,⟨(R u65 Z1703 65),Z6887,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2713 u100 100) u114 114),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4320,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5440,Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z7268,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z418 65),(R (R Z4915 u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2224 107),(R Z7603 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3469⟩,⟨⟨Z647,(R Z5092 u84 84),Z647,Z647⟩,⟨(R u62 Z1516 62),Z6606,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2451 u127 127),Z3712⟩,⟨⟨Z877,(R Z5292 u114 114),Z877,Z877⟩,⟨Z1765,Z6916,Z1765,Z1765⟩,(R (R u117 Z2771 117) u125 125),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4127 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,Z5314,Z887,Z887⟩,⟨(R Z1814 u100 100),Z6928,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2813 126)⟩,⟨⟨Z268,Z4338,Z268,Z268⟩,⟨Z1121,Z5486,Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z7281 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z428 65),Z4923,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1291 28),Z6029,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u107 Z2234 107),Z7636,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3489⟩,⟨⟨Z653,(R Z5100 u84 84),Z653,Z653⟩,⟨Z1554,Z6634,Z1554,Z1554⟩,Z2472,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4179 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z5337,Z956,Z956⟩,⟨(R Z1897 u53 53),(R Z7029 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z298,Z4430,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5569,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2050,Z7366,Z2050,Z2050⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z477 76),Z4952,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1378,Z6122,Z1378,Z1378⟩,⟨(R u107 Z2274 107),(R Z7730 u52 52),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3547⟩,⟨⟨(R Z703 u94 94),(R Z5138 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1602 u127 127),Z6750,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2548 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z984 28),Z5377,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7126 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z329 71),Z4581,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5636,Z1203,Z1203⟩,⟨(R u121 Z2115 121),(R Z7463 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u76 Z520 76),Z5019,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1403 28),(R Z6294 u80 80),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2336,(R Z7828 u52 52),Z2336,Z2336⟩,Z3595⟩,⟨⟨(R u71 Z748 71),(R Z5176 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R Z6837 u52 52),Z1659,Z1659⟩,Z2647,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5418,Z1079,Z1079⟩,⟨Z1975,Z7243,Z1975,Z1975⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z361 71),Z4722,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5826 u114 114),Z1235,Z1235⟩,⟨Z2177,Z7534,Z2177,Z2177⟩,Z3425⟩,⟨⟨Z599,(R Z5077 u84 84),Z599,Z599⟩,⟨Z1490,Z6418,Z1490,Z1490⟩,Z2396,Z3665⟩,⟨⟨(R u65 Z843 65),Z5209,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1724 36),Z6893,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R (R Z2718 u84 84) u100 100) u114 114),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4132 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u114 114),Z5320,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u36 Z1823 36),Z6951,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u63 Z2833 63)⟩,⟨⟨Z286,(R Z4347 u114 114),Z286,Z286⟩,⟨(R Z1127 u94 94),(R Z5497 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),Z7289,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z440,(R Z4931 u114 114),Z440,Z440⟩,⟨Z1305,Z6046,Z1305,Z1305⟩,⟨(R u107 Z2238 107),Z7701,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3503⟩,⟨⟨Z658,(R Z5108 u84 84),Z658,Z658⟩,⟨(R u63 Z1560 63),Z6678,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2482,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z5344,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),Z7052,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2908⟩,⟨⟨(R u7 Z316 7),Z4443,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5579,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2070,(R Z7375 u52 52),Z2070,Z2070⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4966,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1386,(R Z6174 u80 80),Z1386,Z1386⟩,⟨(R u76 Z2281 76),(R Z7792 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3566⟩,⟨⟨(R u7 Z710 7),(R Z5146 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z6766,Z1606,Z1606⟩,(R (R Z2581 u52 52) u54 54),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5392,Z1044,Z1044⟩,⟨Z1953,Z7157,Z1953,Z1953⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z333 71),Z4642,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z5712,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7470 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3373⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5054,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u28 Z1412 28),(R Z6334 u80 80),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2346 u125 125),(R Z7846 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3619⟩,⟨⟨Z762,(R Z5185 u84 84),Z762,Z762⟩,⟨(R u65 Z1689 65),(R Z6867 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2658,Z3866⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4303,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1098 u54 54),Z5429,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1984 7),Z7257,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z367 71),(R Z4905 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R Z5855 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2186,(R Z7555 u52 52),Z2186,Z2186⟩,Z3443⟩,⟨⟨Z628,(R (R Z5082 u84 84) u114 114),Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),Z6490,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2423 u43 43),Z3672⟩,⟨⟨(R u65 Z851 65),Z5233,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6897,Z1743,Z1743⟩,(R u117 Z2758 117),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u114 114),Z5325,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u36 Z1831 36),Z6983,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u117 Z2854 117)⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨(R u7 Z1135 7),Z5511,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z7298 u80 80),Z2030,Z2030⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z458,Z4939,Z458,Z458⟩,⟨(R (R Z1337 u92 92) u94 94),Z6070,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2242,(R Z7710 u52 52),Z2242,Z2242⟩,Z3517⟩,⟨⟨(R Z676 u46 46),(R Z5113 u84 84),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1581,(R Z6694 u52 52),Z1581,Z1581⟩,(R (R Z2505 u80 80) u128 128),Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5349,Z971,Z971⟩,⟨Z1919,Z7064,Z1919,Z1919⟩,Z2916⟩,⟨⟨(R u71 Z320 71),Z4450,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5606,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u100 100),(R Z7435 u80 80),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3322⟩,⟨⟨Z491,Z4976,Z491,Z491⟩,⟨(R Z1391 u92 92),Z6214,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,(R Z7801 u52 52),Z2310,Z2310⟩,Z3581⟩,⟨⟨(R u7 Z719 7),(R Z5154 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1618 28),Z6793,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2613,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4256,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5400,Z1054,Z1054⟩,⟨Z1962,(R Z7195 u80 80),Z1962,Z1962⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5741 u114 114),Z1223,Z1223⟩,⟨Z2138,(R (R Z7484 u52 52) u80 80),Z2138,Z2138⟩,Z3384⟩,⟨⟨(R u76 Z581 76),(R Z5060 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,(R u126 Z2382 126),Z3645⟩,⟨⟨(R Z781 u12 12),Z5195,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1698 65),Z6884,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2663,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4316,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u54 54),Z5436,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1992 7),Z7262,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4910 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5970 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2220 107),Z7598,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3451⟩,⟨⟨Z641,(R Z5088 u84 84),Z641,Z641⟩,⟨(R u62 Z1510 62),(R Z6526 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u107 Z2434 107),Z3707⟩,⟨⟨Z859,Z5266,Z859,Z859⟩,⟨(R (R Z1761 u100 100) u114 114),Z6910,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R u117 Z2767 117) u125 125),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4162 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5332,Z940,Z940⟩,⟨(R (R u36 Z1841 36) u52 52),Z7017,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,(R Z2876 u127 127)⟩,⟨⟨Z294,Z4414,Z294,Z294⟩,⟨(R u7 Z1143 7),Z5540,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2041 36),(R Z7318 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z469 76),(R Z4946 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1346 28),Z6089,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2259 36),Z7717,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3531⟩,⟨⟨Z687,(R Z5120 u84 84),Z687,Z687⟩,⟨Z1590,Z6718,Z1590,Z1590⟩,(R u57 Z2515 57),Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,Z5370,Z976,Z976⟩,⟨Z1931,(R Z7093 u52 52),Z1931,Z1931⟩,(R Z2925 u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z4531 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,Z5614,Z1193,Z1193⟩,⟨(R Z2082 u100 100),(R (R Z7442 u52 52) u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3335⟩,⟨⟨(R (R Z516 u12 12) u43 43),(R Z4985 u114 114),(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R u28 Z1396 28),Z6257,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7818,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3586⟩,⟨⟨(R u7 Z725 7),(R Z5170 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6807,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2642,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4271,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5406 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,Z7218,Z1971,Z1971⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z341 7),(R Z4686 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),Z5772,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2159 u46 46),Z7496,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3413⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5071 u84 84),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1471 u61 61),Z6386,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u126 Z2390 126),Z3653⟩,⟨⟨(R u1 Z814 1),Z5201,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6888,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2714 u84 84) u114 114),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4326,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5441,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z7270 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z421 65),(R Z4918 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6010,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2226 107),Z7605,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3470⟩,⟨⟨Z649,(R Z5094 u84 84),Z649,Z649⟩,⟨(R u62 Z1518 62),Z6610,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2454,Z3713⟩,⟨⟨Z879,Z5296,Z879,Z879⟩,⟨(R Z1791 u43 43),(R Z6917 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u117 Z2800 117) 126),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4128 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z5316,Z895,Z895⟩,⟨(R u36 Z1819 36),(R Z6932 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u126 Z2818 126)⟩,⟨⟨Z269,Z4340,Z269,Z269⟩,⟨(R Z1123 u94 94),Z5492,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),Z7283,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z430 65),Z4924,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1299 28),Z6030,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 Z2235 107),(R Z7641 u52 52),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3498⟩,⟨⟨Z654,(R Z5102 u84 84),Z654,Z654⟩,⟨Z1555,(R Z6646 u52 52),Z1555,Z1555⟩,(R (R Z2475 u46 46) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4181 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5338,Z958,Z958⟩,⟨Z1899,(R Z7034 u52 52),Z1899,Z1899⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4432,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5570,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z7368 u52 52),Z2058,Z2058⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z478 76),Z4953,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1381,Z6133,Z1381,Z1381⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7774 u52 52),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3548⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5141 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1603 u127 127),Z6755,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 (R u117 Z2550 117) 121),Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4230 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z987 28),Z5379,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7143 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z330 71),Z4582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R Z5641 u114 114),Z1205,Z1205⟩,⟨(R u121 Z2117 121),(R Z7464 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355⟩,⟨⟨(R u76 Z522 76),Z5040,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1405 28),(R Z6302 u80 80),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2342 u125 125),Z7829,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3596⟩,⟨⟨(R u71 Z749 71),(R (R Z5180 u84 84) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z6854 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2649,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4290 u114 114),Z141,Z141⟩,⟨Z1082,Z5420,Z1082,Z1082⟩,⟨Z1976,Z7244,Z1976,Z1976⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),Z4723,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5835,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z7537 u52 52),Z2180,Z2180⟩,Z3427⟩,⟨⟨Z602,(R Z5078 u84 84),Z602,Z602⟩,⟨(R (R Z1495 u94 94) u125 125),Z6430,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2401,Z3668⟩,⟨⟨(R u65 Z845 65),Z5220,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1726 36),Z6894,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u117 Z2746 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4136 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5321 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u36 Z1825 36),(R Z6957 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u63 Z2834 63)⟩,⟨⟨Z287,(R Z4348 u114 114),Z287,Z287⟩,⟨(R Z1128 u94 94),Z5501,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),(R Z7290 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z446,Z4935,Z446,Z446⟩,⟨Z1313,Z6050,Z1313,Z1313⟩,⟨(R u107 Z2239 107),Z7702,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3505⟩,⟨⟨Z663,(R (R Z5109 u84 84) u114 114),Z663,Z663⟩,⟨(R u63 Z1566 63),(R Z6682 u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2485,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5345,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1905 117),(R Z7053 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2910⟩,⟨⟨(R u7 Z317 7),Z4444,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5584,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z7390 u52 52),Z2071,Z2071⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z482 76),Z4968,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1388 u92 92),Z6178,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2284 76),Z7793,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3568⟩,⟨⟨(R u7 Z713 7),(R Z5149 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1611 28),(R Z6777 u52 52),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2582 u52 52) u54 54),Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),Z5395,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,(R Z7165 u52 52),Z1954,Z1954⟩,(R u57 Z2946 57)⟩,⟨⟨Z334,Z4643,Z334,Z334⟩,⟨Z1212,Z5715,Z1212,Z1212⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7473 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3375⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5057 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z6338 u80 80),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2347 u125 125),(R Z7848 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨Z774,(R Z5190 u84 84),Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z6876 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2659,Z3868⟩⟩,⟨⟨⟨Z194,Z4306,Z194,Z194⟩,⟨(R Z1099 u54 54),Z5432,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1986 7),Z7258,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z370 71),(R Z4906 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5860 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,(R Z7559 u52 52),Z2187,Z2187⟩,Z3445⟩,⟨⟨Z629,(R Z5083 u84 84),Z629,Z629⟩,⟨(R u62 Z1504 62),Z6497,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u107 Z2428 107),Z3674⟩,⟨⟨(R u65 Z853 65),Z5236,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z6898,Z1756,Z1756⟩,(R u117 Z2761 117),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5327,Z922,Z922⟩,⟨(R u36 Z1833 36),Z6985,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u117 Z2855 117)⟩,⟨⟨Z291,Z4363,Z291,Z291⟩,⟨(R u7 Z1137 7),Z5514,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2031 36),(R Z7301 u80 80),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R Z1339 u94 94),Z6074,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2253 36),Z7713,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3519⟩,⟨⟨(R Z677 u46 46),(R Z5116 u84 84),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1582,(R Z6702 u52 52),Z1582,Z1582⟩,(R (R Z2506 u80 80) u128 128),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4196,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z972 28),Z5350,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,(R Z7068 u80 80),Z1924,Z1924⟩,Z2917⟩,⟨⟨(R u71 Z321 71),Z4462,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5610,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u100 100),(R Z7437 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3326⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨(R Z1392 u92 92),(R Z6226 u52 52),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7802,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3582⟩,⟨⟨(R u7 Z720 7),(R Z5155 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1623 28),Z6795,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2632,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4260,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),Z5401,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z7198 u80 80),Z1963,Z1963⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z338 7),Z4667,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5750,Z1224,Z1224⟩,⟨Z2145,(R (R Z7486 u52 52) u80 80),Z2145,Z2145⟩,Z3385⟩,⟨⟨(R u76 Z587 76),(R Z5063 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z6370,Z1461,Z1461⟩,(R u126 Z2384 126),Z3647⟩,⟨⟨(R Z783 u12 12),Z5197,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z6885,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2665,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4318,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5437 u114 114),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z7263 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z398 1),(R Z4911 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5982,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2222 107),Z7601,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3456⟩,⟨⟨Z644,(R Z5089 u84 84),Z644,Z644⟩,⟨(R u62 Z1513 62),Z6598,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u107 Z2438 107),Z3708⟩,⟨⟨Z864,Z5270,Z864,Z864⟩,⟨(R (R Z1762 u100 100) u114 114),Z6913,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R u117 Z2769 117) u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4166 u84 84) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5333,Z941,Z941⟩,⟨(R (R u36 Z1844 36) u52 52),Z7018,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2878⟩,⟨⟨Z295,Z4415,Z295,Z295⟩,⟨(R u7 Z1145 7),Z5548,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2042 36),(R Z7330 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z470 76),Z4947,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1347 28),(R Z6094 u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 Z2269 107),Z7718,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3533⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5121 u84 84) u114 114),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1591,Z6723,Z1591,Z1591⟩,(R u57 Z2516 57),Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z978 28),Z5371,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1937,(R Z7105 u52 52),Z1937,Z1937⟩,(R Z2926 u128 128)⟩,⟨⟨(R u71 Z326 71),Z4546,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,Z5615,Z1195,Z1195⟩,⟨Z2083,(R Z7457 u80 80),Z2083,Z2083⟩,Z3341⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4986,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u28 Z1398 28),Z6262,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2325,Z7823,Z2325,Z2325⟩,Z3589⟩,⟨⟨(R u71 Z742 71),(R (R Z5172 u84 84) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6809,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2643,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4276,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5409,Z1070,Z1070⟩,⟨Z1972,Z7224,Z1972,Z1972⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z342 7),(R Z4687 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R Z5777 u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2161 u46 46),(R Z7499 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3415⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5073 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1472 u61 61),Z6390,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u126 Z2391 126),Z3654⟩,⟨⟨(R u1 Z817 1),(R Z5202 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z6889,Z1712,Z1712⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4328,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5462,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z7273,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),(R Z4919 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z6018,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2230 107),(R Z7610 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3471⟩,⟨⟨Z650,(R Z5095 u84 84),Z650,Z650⟩,⟨(R u62 Z1519 62),Z6614,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2459,Z3733⟩,⟨⟨Z882,(R Z5301 u114 114),Z882,Z882⟩,⟨(R u107 Z1802 107),Z6918,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u126 (R u117 Z2806 117) 126),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27494 ok27494)
