import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s23413 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 981890279936835648) (lf 548871) (lf 548871)) (node (lf 846773498580123788) (lf 7453376403172240179226) (lf 846773498580123788) (lf 846773498580123788)) (lf 16577667271) (lf 3178801)) (node (node (lf 918828891447050372) (lf 5903588682303826657288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 882806693175001126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967070879) (lf 3244399)) (node (node (lf 119309428072601) (lf 7305676339897124077576) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115557171377) (lf 8781623061066245931070) (lf 106115557171377) (lf 106115557171377)) (lf 13503584176538449985582) (lf 12886007872)) (node (node (lf 15235063971) (lf 7453223273088327909388) (lf 15235063971) (lf 15235063971)) (lf 129206375243971) (lf 1153061708849987774) (lf 139646433034280))) (node (node (node (lf 1597587) (lf 1053962166686400584) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 7969786161343779700768) (lf 12819243183) (lf 12819243183)) (lf 189122443157576) (lf 3375425)) (node (node (lf 1302663) (lf 7010438362724686807048) (lf 1302663) (lf 1302663)) (node (lf 12819259547) (lf 8781623047872106397734) (lf 12819259547) (lf 12819259547)) (lf 123709890961569) (lf 3219847)) (node (node (lf 1279072873855795212) (lf 972878683709308936) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 5033746499) (lf 974931) (lf 1106022)) (node (node (lf 56628540153895) (lf 7305793435686459179020) (lf 56628540153895) (lf 56628540153895)) (lf 100344237589254090412032012) (lf 3326211) (lf 100067101294636))) (node (node (node (lf 1368199) (lf 1053954471044661324) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681310224) (lf 972865486348484640) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 120410684874907) (lf 3195211)) (node (node (lf 5436088337) (lf 8781343808202534502408) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672815) (lf 7969876242132420296752) (lf 69823216672815) (lf 69823216672815)) (lf 1859749) (lf 105562176487435)) (node (node (lf 12819095707) (lf 7969885227341442498568) (lf 12819095707) (lf 12819095707)) (lf 178125984538690) (lf 8523800631) (lf 1245224)) (node (node (lf 10994466657705893576714) (lf 792716003158392854) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6375989323) (lf 3211535) (lf 105565330604086))) (node (node (node (lf 614411) (lf 17046683768) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 1071957877390688292) (lf 1499191) (lf 1499191)) (lf 123160135155916) (lf 3244383)) (node (node (lf 152834129715206) (lf 738665111048454152) (lf 152834129715206) (lf 152834129715206)) (node (lf 140200551833775) (lf 909835988728627270) (lf 140200551833775) (lf 140200551833775)) (lf 131407411962059) (lf 128649974317067)) (node (node (lf 123708011454617) (lf 828747003226963980) (lf 123708011454617) (lf 123708011454617)) (lf 48933703852103) (lf 2105533) (lf 1245304)) (node (node (lf 59926672416805) (lf 8781623039076013375510) (lf 59926672416805) (lf 59926672416805)) (lf 101553310987325458780586000) (lf 3244321) (lf 1008906380142968886)))) (node (node (node (node (lf 1106053) (lf 981896874993221704) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 7305649331493499338784) (lf 3288719403) (lf 3288719403)) (lf 14967005335) (lf 3391797)) (node (node (lf 385035) (lf 828739306377019400) (lf 385035) (lf 385035)) (node (lf 106115288719513) (lf 972878685722574886) (lf 106115288719513) (lf 106115288719513)) (lf 1843297) (lf 3482023)) (node (node (lf 972878685320454294) (lf 828759097586614280) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 141300197695665) (lf 972885277557784644) (lf 141300197695665) (lf 141300197695665)) (lf 16040943791) (lf 1105992)) (node (node (lf 12013887651) (lf 7453232280287582666764) (lf 12013887651) (lf 12013887651)) (lf 8043708269824413548682) (lf 17249067233) (lf 14630469672))) (node (node (node (lf 11074084997) (lf 128650914381896) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 909828290536620064) (lf 16040452267) (lf 16040452267)) (lf 51133398212635) (lf 3522881)) (node (node (lf 1695903) (lf 675614716265152520) (lf 1695903) (lf 1695903)) (node (lf 104466222563482) (lf 7453367404769078444074) (lf 104466222563482) (lf 104466222563482)) (lf 9445746397716005191840) (lf 3441021)) (node (node (lf 6375612447) (lf 7305766411889671651336) (lf 6375612447) (lf 6375612447)) (lf 14161584323) (lf 13651140118577370775602) (lf 1138808)) (node (node (lf 88859811120685952352403462) (lf 7305604289999667413014) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 121509793849485) (lf 3178761) (lf 11543314476))) (node (node (node (lf 1188989885118226438) (lf 128657491050586) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12953460909) (lf 7453232293481722200100) (lf 12953460909) (lf 12953460909)) (lf 990912328639266970) (lf 3490125)) (node (node (lf 11879456909) (lf 828750301493461000) (lf 11879456909) (lf 11879456909)) (node (lf 12953575607) (lf 8191246178216592326704) (lf 12953575607) (lf 12953575607)) (lf 61029808136231) (lf 10201653288)) (node (node (lf 14966841503) (lf 8191264170624869285896) (lf 14966841503) (lf 14966841503)) (lf 112163408068740) (lf 2023607) (lf 12886147136)) (node (node (lf 11745468587) (lf 7305766419586253045782) (lf 11745468587) (lf 11745468587)) (lf 7449862223) (lf 3326223) (lf 100063611781174))) (node (node (node (lf 1663115) (lf 1144034160576233562) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 891802891542118436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701855) (lf 3375457)) (node (node (lf 10671562903) (lf 6494001586253917896712) (lf 10671562903) (lf 10671562903)) (node (lf 35738356162593) (lf 1071965575314260038) (lf 35738356162593) (lf 35738356162593)) (lf 130857655943338) (lf 918828891312324652)) (node (node (lf 1008911880453079192) (lf 693631313797922828) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 44535120437257) (lf 69826438225983) (lf 139648178307174)) (node (node (lf 11068532859376786243596) (lf 7305631313796454940698) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1728595) (lf 3162407) (lf 918839882200711232)))) (node (node (node (node (lf 1597573) (lf 112158239719496) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 7305658338692754096160) (lf 3154468903) (lf 3154468903)) (lf 1108007568621060294) (lf 3359031)) (node (node (lf 1187979) (lf 7969624018563054534664) (lf 1187979) (lf 1187979)) (node (lf 105565532897432) (lf 7305793449980110340134) (lf 105565532897432) (lf 105565532897432)) (lf 53332287299617) (lf 3375481)) (node (node (lf 14698143899) (lf 7969786148149640167432) (lf 14698143899) (lf 14698143899)) (node (lf 9445602264933595545776) (lf 8781560015069509140550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140203773485231) (lf 13690830859)) (node (node (lf 2751766563) (lf 7305703363693911605260) (lf 2751766563) (lf 2751766563)) (lf 8634058124478159274122) (lf 17248821441) (lf 983080))) (node (node (node (lf 13221798021) (lf 13691043916) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7305766425083811184672) (lf 1450033) (lf 1450033)) (lf 104576584825608357357961242) (lf 3227973)) (node (node (lf 1140957193) (lf 5903651732698609958920) (lf 1140957193) (lf 1140957193)) (node (lf 1581245) (lf 855785096081817648) (lf 1581245) (lf 1581245)) (lf 1859683) (lf 3359103)) (node (node (lf 4228112407) (lf 7305793433487435923464) (lf 4228112407) (lf 4228112407)) (lf 15235342531) (lf 1859795) (lf 123154362843232)) (node (node (lf 819750800901554310) (lf 8191075027137100775446) (lf 819750800901554310) (lf 819750800901554310)) (lf 120960038027404) (lf 3293449) (lf 112161729380396))) (node (node (node (lf 684626317392527492) (lf 128657893703776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 828759099465662500) (lf 1466419) (lf 1466419)) (lf 6241869901) (lf 3293521)) (node (node (lf 792721505079361672) (lf 7453205256490795139080) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 140200686117047) (lf 891817192172601406) (lf 140200686117047) (lf 140200686117047)) (lf 13208400242012120989734) (lf 10201653368)) (node (node (lf 6509830161) (lf 1071931485487497224) (lf 6509830161) (lf 6509830161)) (lf 98531217785703672605851654) (lf 25233924184) (lf 10201530440)) (node (node (lf 15772016811) (lf 7969876227838769135638) (lf 15772016811) (lf 15772016811)) (lf 14966972615) (lf 3277079) (lf 918834387595395126))) (node (node (node (lf 95117487743109) (lf 1144042956669141094) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107957911) (lf 828755801064947750) (lf 101717107957911) (lf 101717107957911)) (lf 140202833862875) (lf 3408231)) (node (node (lf 6715326495144419672198) (lf 7305658325498614562824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047604256) (lf 130854232637520) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7315497005) (lf 12214255623)) (node (node (lf 1335331) (lf 828750301761896460) (lf 1335331) (lf 1335331)) (lf 1663051) (lf 14093884496544365527102) (lf 12214255656)) (node (node (lf 103915460059301) (lf 828753601236353050) (lf 103915460059301) (lf 103915460059301)) (lf 1728659) (lf 3424553) (lf 112163071557696)))) (node (node (node (node (lf 1204363) (lf 835656) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 7305676353091263610912) (lf 7449468967) (lf 7449468967)) (lf 1108007568620961942) (lf 3277119)) (node (node (lf 1695889) (lf 6051207670890045292552) (lf 1695889) (lf 1695889)) (node (lf 12819341467) (lf 891803991053746214) (lf 12819341467) (lf 12819341467)) (lf 123710025212121) (lf 3473785)) (node (node (lf 2214813709) (lf 882806691161735176) (lf 2214813709) (lf 2214813709)) (node (lf 9445602263833815416992) (lf 999910174259544138) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2105521) (lf 112159515148364)) (node (node (lf 11611185285) (lf 909828289194442764) (lf 11611185285) (lf 11611185285)) (lf 42336231399437) (lf 3227907) (lf 128650914381864))) (node (node (node (lf 319495) (lf 8634058123372137234508) (lf 319495) (lf 319495)) (node (lf 35737416572945) (lf 891800692518862880) (lf 35737416572945) (lf 35737416572945)) (lf 121510733373595) (lf 3260743)) (node (node (lf 2214731785) (lf 7305604282303086018568) (lf 2214731785) (lf 2214731785)) (node (lf 35738356211759) (lf 972878686393663536) (lf 35738356211759) (lf 35738356211759)) (lf 1859747) (lf 3539327)) (node (node (lf 10805829783) (lf 8191237149027105013768) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 8523817079) (lf 128652189565034)) (node (node (lf 26940786647049) (lf 7305658333195195957270) (lf 26940786647049) (lf 26940786647049)) (lf 5436465223) (lf 3244301) (lf 128654404042796))) (node (node (node (lf 1138699) (lf 983142) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 855785095276511268) (lf 12282388627) (lf 12282388627)) (lf 761933) (lf 3391835)) (node (node (lf 14161240211) (lf 8781370829800298774536) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 909834889216999492) (lf 12819292319) (lf 12819292319)) (lf 109412288176133265261609034) (lf 1105960)) (node (node (lf 123705863954585) (lf 7305586270103599759372) (lf 123705863954585) (lf 123705863954585)) (lf 113263053914246) (lf 1007725) (lf 14630977626)) (node (node (lf 26941055131685) (lf 8191246163922941165590) (lf 26941055131685) (lf 26941055131685)) (lf 44535523156041) (lf 3391773) (lf 128655075131446))) (node (node (node (lf 774698310208405636) (lf 972865488697360416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015642841239) (lf 7453277330577507614758) (lf 105015642841239) (lf 105015642841239)) (lf 140202833862863) (lf 3441003)) (node (node (lf 101715094462601) (lf 8191102041038283653128) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389089) (lf 7453376422963449479230) (lf 106115691389089) (lf 106115691389089)) (lf 61030076833839) (lf 100064618659894)) (node (node (lf 2886000675) (lf 7969714092754625363980) (lf 2886000675) (lf 2886000675)) (lf 113813212455107) (lf 140204310257855) (lf 105561169854504)) (node (node (lf 97318390243469) (lf 891813891624452122) (lf 97318390243469) (lf 97318390243469)) (lf 14564352151) (lf 3244331) (lf 12885737536))))) (node (node (node (node (node (lf 548875) (lf 1053947873974894656) (lf 548875) (lf 548875)) (node (lf 846771849111306380) (lf 891797393983979546) (lf 846771849111306380) (lf 846771849111306380)) (lf 14564253847) (lf 3244337)) (node (node (lf 139275) (lf 6051162634893771505672) (lf 139275) (lf 139275)) (node (lf 9076626847213796245654) (lf 891813892429758502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587343) (lf 3285391)) (node (node (lf 119309428007049) (lf 7453250292487068925960) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115557171361) (lf 891820483728162884) (lf 106115557171361) (lf 106115557171361)) (lf 13503584176538181550126) (lf 12885426187)) (node (node (lf 11476983971) (lf 738667310071709708) (lf 11476983971) (lf 11476983971)) (lf 129207314784459) (lf 1153061708313116862) (lf 13690830888))) (node (node (node (lf 1597603) (lf 119854821228616) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 855785095008075808) (lf 16040468655) (lf 16040468655)) (lf 15101272217) (lf 3408193)) (node (node (lf 1433735) (lf 7231799291609604079624) (lf 1433735) (lf 1433735)) (node (lf 12819194011) (lf 7305703380186586021930) (lf 12819194011) (lf 12819194011)) (lf 141302345441441) (lf 3375485)) (node (node (lf 2214846491) (lf 999900281473581064) (lf 2214846491) (lf 2214846491)) (lf 5570617411) (lf 974899) (lf 835595)) (node (node (lf 56628003266595) (lf 882782498147827724) (lf 56628003266595) (lf 56628003266595)) (lf 100344827939107644646129676) (lf 3449251) (lf 819749698234925100))) (node (node (node (lf 1630343) (lf 1144026463994839116) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 8781623044573571514400) (lf 11879702701) (lf 11879702701)) (lf 999920078253867210) (lf 3244363)) (node (node (lf 5436219409) (lf 6051252706886319079432) (lf 5436219409) (lf 5436219409)) (node (lf 11732417495893667069982) (lf 7453376415266868084784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1613989) (lf 112159246352395)) (node (node (lf 14966579355) (lf 8191246156226359771144) (lf 14966579355) (lf 14966579355)) (lf 178125984563269) (lf 7986798647) (lf 123155503644712)) (node (node (lf 90068884478223274941366282) (lf 891813891356016662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449731147) (lf 3244303) (lf 864791192066850870))) (node (node (node (lf 1155211) (lf 119854821326938) (lf 1155211) (lf 1155211)) (node (lf 34638307680279) (lf 7305766427282834440228) (lf 34638307680279) (lf 34638307680279)) (lf 1826911) (lf 3277151)) (node (node (lf 1252030385236402182) (lf 7969732104954111623176) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 140200551833759) (lf 108863999836230) (lf 140200551833759) (lf 140200551833759)) (lf 131407411765419) (lf 9060679720)) (node (node (lf 123708011454609) (lf 7231817308207136849932) (lf 123708011454609) (lf 123708011454609)) (lf 44535120453641) (lf 1810621) (lf 17046896766)) (node (node (lf 59926403915789) (lf 6125039693076896153626) (lf 59926403915789) (lf 59926403915789)) (lf 12396576851988690042896) (lf 3277089) (lf 1144014369366786102)))) (node (node (node (node (lf 1138821) (lf 1008918473160097864) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 738678305187987488) (lf 3288719399) (lf 3288719399)) (lf 16577716423) (lf 3424565)) (node (node (lf 385055) (lf 7231754255613330292744) (lf 385055) (lf 385055)) (node (lf 12886417590) (lf 999900283486847014) (lf 12886417590) (lf 12886417590)) (lf 53332690051161) (lf 3359091)) (node (node (lf 972878684850667656) (lf 7231916385199915925512) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197695649) (lf 999906875724660804) (lf 141300197695649) (lf 141300197695649)) (lf 17114718415) (lf 1138760)) (node (node (lf 15235113123) (lf 747674509326467084) (lf 15235113123) (lf 15235113123)) (lf 8634004080183119200394) (lf 17249067201) (lf 15033172008))) (node (node (node (lf 13221568645) (lf 139646433427528) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 101165807829024) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3547567)) (node (node (lf 1695919) (lf 7969669054559328321544) (lf 1695919) (lf 1695919)) (node (lf 104466222497946) (lf 7453376411968333201450) (lf 104466222497946) (lf 104466222497946)) (lf 1153045214564941984) (lf 3473789)) (node (node (lf 2080595991) (lf 855758701360300040) (lf 2080595991) (lf 2080595991)) (lf 15235326147) (lf 2023651) (lf 17046683655)) (node (node (lf 95668720124038) (lf 828750302432985110) (lf 95668720124038) (lf 95668720124038)) (lf 121509793800333) (lf 3211529) (lf 1053936877918814252))) (node (node (node (lf 9740205152083120300038) (lf 14630715482) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879686289) (lf 747687703466000420) (lf 11879686289) (lf 11879686289)) (lf 999919527894007962) (lf 3178833)) (node (node (lf 10805715081) (lf 7010483398720960593928) (lf 10805715081) (lf 10805715081)) (node (lf 12953575599) (lf 972874282441506864) (lf 12953575599) (lf 12953575599)) (lf 13208400242012121219142) (lf 112160387686476)) (node (node (lf 1318945) (lf 8781559980984648679432) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 206716307161176) (lf 1053947876122378304)) (node (node (lf 129204361732267) (lf 855766397941694486) (lf 129204361732267) (lf 129204361732267)) (lf 13893198023) (lf 3162391) (lf 1144014369366540342))) (node (node (node (lf 1155085) (lf 123153356210272) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 7969885242734605287460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12913153249393756454942) (lf 3440993)) (node (node (lf 12282175639) (lf 828753600028393480) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028272) (lf 111063023091786) (lf 175926223028272) (lf 175926223028272)) (lf 129207784521898) (lf 11543085063)) (node (node (lf 1008911880453079184) (lf 7969687071156861091852) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 48933166948361) (lf 14093884496544902529118) (lf 11543085096)) (node (node (lf 97318390292645) (lf 720660608143589402) (lf 97318390292645) (lf 97318390292645)) (lf 6107586627) (lf 3211559) (lf 12885491776)))) (node (node (node (node (lf 1204359) (lf 1144026463994478664) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 747685504442744864) (lf 4228243499) (lf 4228243499)) (lf 999917878626533526) (lf 3424567)) (node (node (lf 1187975) (lf 8781280757807751200776) (lf 1187975) (lf 1187975)) (node (lf 12886417560) (lf 882796791798988838) (lf 12886417560) (lf 12886417560)) (lf 12986944728738600517712) (lf 3408249)) (node (node (lf 14698111123) (lf 8191147077034557440008) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 972886377069412422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1144045712696787118) (lf 13691347020)) (node (node (lf 3020234789) (lf 855785093665898508) (lf 3020234789) (lf 3020234789)) (lf 1679437) (lf 3162371) (lf 17046683688))) (node (node (node (lf 1105927) (lf 128656551526476) (lf 1105927) (lf 1105927)) (node (lf 26941189365801) (lf 7305793446681575456800) (lf 26941189365801) (lf 26941189365801)) (lf 104576584825608357357895706) (lf 3162439)) (node (node (lf 2214731789) (lf 6125012661583527231496) (lf 2214731789) (lf 2214731789)) (node (lf 1548461) (lf 891813893100847152) (lf 1548461) (lf 1548461)) (lf 7181492323) (lf 3383707)) (node (node (lf 6375596055) (lf 7453367386077380771848) (lf 6375596055) (lf 6375596055)) (lf 14161633475) (lf 1859763) (lf 123154362990688)) (node (node (lf 26940786663461) (lf 7305649325995941199894) (lf 26940786663461) (lf 26940786663461)) (lf 120960037978252) (lf 3326217) (lf 119858310889516))) (node (node (node (lf 79174032212100) (lf 15033368672) (lf 79174032212100) (lf 79174032212100)) (node (lf 450611) (lf 7305703376888051138596) (lf 450611) (lf 450611)) (lf 761947) (lf 3342673)) (node (node (lf 10403111059) (lf 720650712538939400) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117039) (lf 909831590682116158) (lf 140200686117039) (lf 140200686117039)) (lf 1925227) (lf 100064618266664)) (node (node (lf 6510092321) (lf 8191327221019652587528) (lf 6510092321) (lf 6510092321)) (lf 12027736546106405347334) (lf 1040507) (lf 139648178307144)) (node (node (lf 15771984035) (lf 7453376400973216923670) (lf 15771984035) (lf 15771984035)) (lf 16040714439) (lf 3293463) (lf 119858981978166))) (node (node (node (lf 112709673787525) (lf 1144042956669255786) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015777091751) (lf 7305676356389798494246) (lf 105015777091751) (lf 105015777091751)) (lf 15101321423) (lf 3457383)) (node (node (lf 88520954929289) (lf 7453232278088559411208) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926222913568) (lf 1071975470918910040) (lf 175926222913568) (lf 175926222913568)) (lf 1639370194860736556) (lf 12214255627)) (node (node (lf 2617548835) (lf 7231844329804901122060) (lf 2617548835) (lf 2617548835)) (lf 58829979623499) (lf 141304358756543) (lf 100063611633704)) (node (node (lf 95119232770189) (lf 7305658335394219212826) (lf 95119232770189) (lf 95119232770189)) (lf 14698569923) (lf 3457321) (lf 918839885153534016)))) (node (node (node (node (lf 1335435) (lf 15704342600) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 828759099197227040) (lf 7449600047) (lf 7449600047)) (lf 1108007568218308758) (lf 3309887)) (node (node (lf 1302667) (lf 6124994647185017716744) (lf 1302667) (lf 1302667)) (node (lf 12685041835) (lf 7969885243834116915238) (lf 12685041835) (lf 12685041835)) (lf 123710025212065) (lf 3506553)) (node (node (lf 221197) (lf 891813890416492552) (lf 221197) (lf 221197)) (node (lf 1597507) (lf 999917870841004112) (lf 1597507) (lf 1597507)) (lf 17181819056) (lf 14630469639)) (node (node (lf 94569074278532) (lf 101164465651724) (lf 94569074278532) (lf 94569074278532)) (lf 44535388872717) (lf 3252619) (lf 139646433427496))) (node (node (node (lf 581639) (lf 9371927886321861476428) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 7969885240535582031904) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 122610245066955) (lf 3342663)) (node (node (lf 3288473609) (lf 693629114774667272) (lf 3288473609) (lf 3288473609)) (node (lf 35738356211743) (lf 7305766433879904206896) (lf 35738356211743) (lf 35738356211743)) (lf 15772442819) (lf 10201653259)) (node (node (lf 12819112095) (lf 8781532959386884407304) (lf 12819112095) (lf 12819112095)) (lf 42336097181763) (lf 8121147495) (lf 139647305891960)) (node (node (lf 1333091880732508196) (lf 747680006884605974) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 6376005711) (lf 3293453) (lf 11543707692))) (node (node (node (lf 106507) (lf 17046683750) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 891813892295540772) (lf 1466531) (lf 1466531)) (lf 15101305051) (lf 3440987)) (node (node (lf 945853788618670227) (lf 6125057697579801018376) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 17114325175) (lf 107764488208452) (lf 17114325175) (lf 17114325175)) (lf 109412288176133265261609002) (lf 327691)) (node (node (lf 123708011454623) (lf 675616915288408076) (lf 123708011454623) (lf 123708011454623)) (lf 44535120453701) (lf 893021) (lf 15033630816)) (node (node (lf 26941055131661) (lf 909809593470238742) (lf 26941055131661) (lf 26941055131661)) (lf 53331750412361) (lf 3490077) (lf 12214796342))) (node (node (node (lf 918813498284261508) (lf 101166210834470) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322647) (lf 792724799251415078) (lf 135802505322647) (lf 135802505322647)) (lf 140202833862815) (lf 3457387)) (node (node (lf 119307280507017) (lf 8781397851398063046664) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197744825) (lf 891817185193279550) (lf 141300197744825) (lf 141300197744825)) (lf 69826438291535) (lf 100064887095350)) (node (node (lf 11208532131) (lf 8781370831999322030092) (lf 11208532131) (lf 11208532131)) (lf 120410416455883) (lf 140203773386943) (lf 112155286896680)) (node (node (lf 103915728511117) (lf 999900282681540634) (lf 103915728511117) (lf 103915728511117)) (lf 14967054535) (lf 3309867) (lf 128655746220096))))) (node (node (node (node (node (lf 548899) (lf 1144019866925072448) (lf 548899) (lf 548899)) (node (lf 846773498580074636) (lf 6125057710773940551712) (lf 846773498580074636) (lf 846773498580074636)) (lf 16577667223) (lf 3309873)) (node (node (lf 139271) (lf 6124949611188743929864) (lf 139271) (lf 139271)) (node (lf 9076653869361651826838) (lf 909828290939273254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114587295) (lf 3309935)) (node (node (lf 828750302635278472) (lf 765686708812726280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557105825) (lf 7969885260326791331908) (lf 106115557105825) (lf 106115557105825)) (lf 17114718443) (lf 1008911878707740736)) (node (node (lf 12013854883) (lf 828753600296828940) (lf 12013854883) (lf 12013854883)) (lf 129207314800843) (lf 1148553160883421374) (lf 112158239719464))) (node (node (node (lf 7158066364012550996100) (lf 8053899336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 882806692772347936) (lf 11745452199) (lf 11745452199)) (lf 15034163352) (lf 3440961)) (node (node (lf 1695879) (lf 7305586267904576503816) (lf 1695879) (lf 1695879)) (node (lf 12013887643) (lf 891813892698193962) (lf 12013887643) (lf 12013887643)) (lf 1153045214564942040) (lf 3391869)) (node (node (lf 2214846487) (lf 1071957875511640072) (lf 2214846487) (lf 2214846487)) (lf 13356277955) (lf 1007667) (lf 1106040)) (node (node (lf 88858040197222780681601030) (lf 891789697402585100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 121509793849541) (lf 3547567) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 123159932829786) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 828753601907441700) (lf 12953460911) (lf 12953460911)) (lf 999920078253867162) (lf 3342667)) (node (node (lf 9731940489) (lf 6125039683181291503624) (lf 9731940489) (lf 9731940489)) (node (lf 11732696719620923834398) (lf 891809488611885104) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 15168209060) (lf 1105931)) (node (node (lf 12819095703) (lf 909801896888844296) (lf 12819095703) (lf 12819095703)) (lf 13758931139) (lf 2089207) (lf 11543969836)) (node (node (lf 10994736874783114616842) (lf 101165136740374) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 6375989319) (lf 3260687) (lf 918834384642572342))) (node (node (node (lf 1269899) (lf 1053962167626055770) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 7305793448880598712356) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701915) (lf 3318163)) (node (node (lf 100615582834835) (lf 8191093033839028895752) (lf 100615582834835) (lf 100615582834835)) (node (lf 9371810785588483047582) (lf 972886383511928902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 130857656139978) (lf 9329115176)) (node (node (lf 864779649745617040) (lf 7305604284502109274124) (lf 864779649745617040) (lf 864779649745617040)) (lf 48933166964745) (lf 17181671612) (lf 1053965468308422752)) (node (node (lf 11068262641749675245580) (lf 828750302701420570) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 12396644407632502292496) (lf 3195173) (lf 1053942376416755766)))) (node (node (node (node (lf 1204357) (lf 112157031759944) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 6494001599448057430048) (lf 4228259887) (lf 4228259887)) (lf 14966907031) (lf 3473717)) (node (node (lf 647199) (lf 7305541231908302716936) (lf 647199) (lf 647199)) (node (lf 105565532897432) (lf 1071957877524906022) (lf 105565532897432) (lf 105565532897432)) (lf 53332690018385) (lf 3391859)) (node (node (lf 972878685320454280) (lf 7305703361494888349704) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 141300197630113) (lf 909835981749305414) (lf 141300197630113) (lf 141300197630113)) (lf 17114718383) (lf 123151745351687)) (node (node (lf 8338730055520019054755) (lf 7453250294686092181516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8634058124478226456714) (lf 2105569) (lf 835624))) (node (node (node (lf 11074117765) (lf 119860458373196) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 972878685319921696) (lf 16040452263) (lf 16040452263)) (lf 50033349713947) (lf 3178821)) (node (node (lf 7600842271574581133446) (lf 8191029983444245594120) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103366039781530) (lf 891806190077001770) (lf 103366039781530) (lf 103366039781530)) (lf 1153045214564909216) (lf 3506557)) (node (node (lf 4228112411) (lf 7969849198544423469064) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 2023635) (lf 17046757502)) (node (node (lf 100066766635142) (lf 7305631311597431685142) (lf 100066766635142) (lf 100066766635142)) (lf 120960038027460) (lf 3227913) (lf 94566053642284))) (node (node (node (lf 84122371432581) (lf 139652607492186) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953460881) (lf 7969741127546529169444) (lf 12953460881) (lf 12953460881)) (lf 1810525) (lf 3211601)) (node (node (lf 11879456905) (lf 7231844327605877866504) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 8781623053369664536624) (lf 12953575583) (lf 12953575583)) (lf 13208400242012121219110) (lf 1245319)) (node (node (lf 4362346527) (lf 972852292208951304) (lf 4362346527) (lf 4362346527)) (lf 56629748359235) (lf 25233924214) (lf 1144019868669952064)) (node (node (lf 11611234467) (lf 7305793441184017317910) (lf 11611234467) (lf 11611234467)) (lf 14966972619) (lf 3211543) (lf 112162400469046))) (node (node (node (lf 5167751181) (lf 1053965466160939104) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091763) (lf 8191246171619522560036) (lf 105015777091763) (lf 105015777091763)) (lf 12913288357932668928030) (lf 3490145)) (node (node (lf 12282159251) (lf 7010510420318724866056) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 118759604551760) (lf 175926223028256) (lf 175926223028256)) (lf 7315742797) (lf 11543085067)) (node (node (lf 8265006124671624741008) (lf 8781343810401557757964) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 48933703852041) (lf 14093884496544902529086) (lf 94566053412904)) (node (node (lf 103915728511147) (lf 7969714100451206758426) (lf 103915728511147) (lf 103915728511147)) (lf 1794259) (lf 3260711) (lf 981890277923422272)))) (node (node (node (node (lf 1335431) (lf 14630469704) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 7969741125347505913888) (lf 7449468971) (lf 7449468971)) (lf 1108007568621060246) (lf 3522871)) (node (node (lf 1302673) (lf 5682272789415183171592) (lf 1302673) (lf 1302673)) (node (lf 12819341491) (lf 7969876236634862157862) (lf 12819341491) (lf 12819341491)) (lf 12986944728738600517664) (lf 3424633)) (node (node (lf 981871590588432522) (lf 8781442887394336833544) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595480224) (lf 999907975236288582) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2105583) (lf 981896878281670732)) (node (node (lf 1315075283132653602) (lf 882806691430170636) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 44535388921925) (lf 3187075) (lf 119854821228584))) (node (node (node (lf 73735) (lf 13691191372) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 882793493264105504) (lf 35737416605737) (lf 35737416605737)) (lf 104576584816600607743361050) (lf 3211591)) (node (node (lf 3288473613) (lf 828747002958528520) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 909828291610361904) (lf 12953559213) (lf 12953559213)) (lf 1925347) (lf 3408255)) (node (node (lf 6375858207) (lf 882780299124572168) (lf 6375858207) (lf 6375858207)) (lf 15235375299) (lf 1728691) (lf 1144037459715145824)) (node (node (lf 22542605918217) (lf 738672807629848598) (lf 22542605918217) (lf 22542605918217)) (lf 1695823) (lf 3178765) (lf 123156845821996))) (node (node (node (lf 83572078723204) (lf 139653010145376) (lf 83572078723204) (lf 83572078723204)) (node (lf 1499315) (lf 792723699739787300) (lf 1499315) (lf 1499315)) (lf 6510321741) (lf 3178841)) (node (node (lf 12013723795) (lf 7969714090555602108424) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117023) (lf 104465953325118) (lf 140200686117023) (lf 140200686117023)) (lf 61030211084363) (lf 9328721960)) (node (node (lf 10625756967207516225552) (lf 8781623031379431981064) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12027736546106338197510) (lf 1007723) (lf 13691453516)) (node (node (lf 8633859947400709554314) (lf 891795194960723990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16040845519) (lf 3326231) (lf 123157516910646))) (node (node (node (lf 112711552868493) (lf 738667312957390860) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505339063) (lf 828759099599880230) (lf 135802505339063) (lf 135802505339063)) (lf 17114603743) (lf 3359083)) (node (node (lf 101715631349911) (lf 747672310303211528) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691421881) (lf 7305793463174249873470) (lf 106115691421881) (lf 106115691421881)) (lf 1957999) (lf 12214951990)) (node (node (lf 2885984291) (lf 7305631306099873546252) (lf 2885984291) (lf 2885984291)) (lf 99739700883462732043010058) (lf 140204310388959) (lf 1144014369366392872)) (node (node (lf 103915460059277) (lf 7305676349792728727578) (lf 103915460059277) (lf 103915460059277)) (lf 14698569875) (lf 3162411) (lf 119859653066816)))) (node (node (node (node (lf 1597579) (lf 983112) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 7305703374689027883040) (lf 11879702699) (lf 11879702699)) (lf 1777753) (lf 3326271)) (node (node (lf 1433739) (lf 6493929528659879837704) (lf 1433739) (lf 1433739)) (node (lf 12684976283) (lf 8191246172719034187814) (lf 12684976283) (lf 12684976283)) (lf 123710025179297) (lf 3539321)) (node (node (lf 270349) (lf 909828288926007304) (lf 270349) (lf 270349)) (node (lf 4765294659) (lf 1071975465952673872) (lf 4765294659) (lf 4765294659)) (lf 1007735) (lf 15033491552)) (node (node (lf 1368103) (lf 972878683977744396) (lf 1368103) (lf 1368103)) (lf 51132727140365) (lf 3260675) (lf 819749695013699628))) (node (node (node (lf 1122439) (lf 9371954907919625748556) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 8191246169420499304480) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610245066907) (lf 3457353)) (node (node (lf 5435957257) (lf 7969687068957837836296) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 7305793455477668479024) (lf 69823350956087) (lf 69823350956087)) (lf 15772442787) (lf 9060024331)) (node (node (lf 14966595743) (lf 7453376393276635529224) (lf 14966595743) (lf 14966595743)) (lf 1459208065542299714) (lf 8121147447) (lf 94568200896552)) (node (node (lf 1333091880732491784) (lf 765694405394120726) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 7449747535) (lf 3326221) (lf 139649520484396))) (node (node (node (lf 221195) (lf 15704457322) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 101166076264484) (lf 1466515) (lf 1466515)) (lf 14832853197) (lf 3490139)) (node (node (lf 1237015) (lf 828752500516749320) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 999906881764573252) (lf 17114325167) (lf 17114325167)) (lf 109412288167125515646877738) (lf 123154362794024)) (node (node (lf 106113677861009) (lf 6125012663782550487052) (lf 106113677861009) (lf 106113677861009)) (lf 48933166964805) (lf 208915397443676) (lf 1245286)) (node (node (lf 59926403964941) (lf 972859988790345750) (lf 59926403964941) (lf 59926403964941)) (lf 53331750395977) (lf 3522845) (lf 139650191573046))) (node (node (node (lf 7527046280383705464964) (lf 5534653800828964536328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010591510958326464662) (lf 7969786164642314584102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967070927) (lf 3178861)) (node (node (lf 119309428007063) (lf 828755799051681800) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115691323553) (lf 7969885257028256448574) (lf 106115691323553) (lf 106115691323553)) (lf 69826438291503) (lf 105557948628999)) (node (node (lf 11476967587) (lf 6125057699778824273932) (lf 11476967587) (lf 11476967587)) (lf 129206509478091) (lf 1153061708850118878) (lf 589864)) (node (node (lf 103915460010125) (lf 7305793443383040573466) (lf 103915460010125) (lf 103915460010125)) (lf 16577716441) (lf 3391789) (lf 12885884992))))) (node (node (node (node (node (lf 1161964990027087878) (lf 13690830920) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 1433647) (lf 6493992592248802672672) (lf 1433647) (lf 1433647)) (lf 14967005383) (lf 3375413)) (node (node (lf 253969) (lf 6493884492663606050824) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 101166210482214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9371954918371161129118) (lf 3342703)) (node (node (lf 972865490711134344) (lf 8191120055436793167880) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115288670369) (lf 8191246189211708604484) (lf 106115288670369) (lf 106115288670369)) (lf 16040943823) (lf 105562176798784)) (node (node (lf 15235080355) (lf 7305658327697637818380) (lf 15235080355) (lf 15235080355)) (lf 129207314768067) (lf 2105599) (lf 1144026463994478632))) (node (node (node (lf 9463472261) (lf 139646433280072) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 891813892027105312) (lf 12819226795) (lf 12819226795)) (lf 1794139) (lf 3506497)) (node (node (lf 1433759) (lf 7453160220494521352200) (lf 1433759) (lf 1433759)) (node (lf 104466222563498) (lf 101166478917674) (lf 104466222563498) (lf 104466222563498)) (lf 1013431976714764448) (lf 3416479)) (node (node (lf 4228128799) (lf 7231979435594699227144) (lf 4228128799) (lf 4228128799)) (lf 13624713411) (lf 679987) (lf 983051)) (node (node (lf 88859811084653856798556166) (lf 7969885229540465754124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713566560397) (lf 3383707) (lf 918828887084433452))) (node (node (node (lf 1188972292932182022) (lf 14630568026) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 106114751766673) (lf 7305658340891777351716) (lf 106114751766673) (lf 106114751766673)) (lf 999920078253801626) (lf 3391821)) (node (node (lf 10805715085) (lf 6493974564656153624584) (lf 10805715085) (lf 10805715085)) (node (lf 11732696719070564040734) (lf 7969885249331675054128) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 65428391780423) (lf 123154362793995)) (node (node (lf 14966579351) (lf 7969903241739952013320) (lf 14966579351) (lf 14966579351)) (lf 13758931077) (lf 17114783927) (lf 12215058486)) (node (node (lf 10994736874783047434250) (lf 1071957876451164182) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7449731143) (lf 3293455) (lf 12214403126))) (node (node (node (lf 1400971) (lf 9371999951612480929882) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 7453376408669798318116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701903) (lf 3342687)) (node (node (lf 10268893331) (lf 6272640657369000624136) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 999907981276201030) (lf 1581121) (lf 1581121)) (lf 130857656139946) (lf 94567328710700)) (node (node (lf 1008894837821472912) (lf 7453178237092054122508) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 48933703852101) (lf 2089087) (lf 1144037460855996512)) (node (node (lf 11068532857727317475340) (lf 7231844337501482516506) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12396644407632502259728) (lf 3227941) (lf 1144014369366933558)))) (node (node (node (node (lf 1335429) (lf 1053954470104891464) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 828753601639006240) (lf 7449485359) (lf 7449485359)) (lf 16577716375) (lf 3522869)) (node (node (lf 81605370723245044590002182) (lf 630578719991365640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416630936) (lf 7305766428382346068006) (lf 12416630936) (lf 12416630936)) (lf 53332689952801) (lf 3252619)) (node (node (lf 1269787) (lf 792708306576998408) (lf 1269787) (lf 1269787)) (node (lf 7121298999747529801888) (lf 8191264204709729747014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203773485263) (lf 139647305891912)) (node (node (lf 1351717) (lf 828759097855049740) (lf 1351717) (lf 1351717)) (lf 8634058123378647646346) (lf 2105537) (lf 15704342568))) (node (node (node (lf 13221601413) (lf 123158993305676) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 999900283084193824) (lf 16040583343) (lf 16040583343)) (lf 104576584825608357357961290) (lf 3195205)) (node (node (lf 1187857) (lf 8781325793804024987656) (lf 1187857) (lf 1187857)) (node (lf 104465551409306) (lf 909820588586516522) (lf 104465551409306) (lf 104465551409306)) (lf 1153045214430691488) (lf 3539325)) (node (node (lf 6375596059) (lf 8191210127429340741640) (lf 6375596059) (lf 6375596059)) (lf 14161600707) (lf 2023603) (lf 119856096542810)) (node (node (lf 100067236438150) (lf 720658409120333846) (lf 100067236438150) (lf 100067236438150)) (lf 112713499443340) (lf 3260681) (lf 1144008871808401452))) (node (node (node (lf 684626317392527492) (lf 15033221216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 864788446912544912) (lf 828755800930730020) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510321755) (lf 3244369)) (node (node (lf 11879587985) (lf 7305631303900850290696) (lf 11879587985) (lf 11879587985)) (node (lf 17114341567) (lf 882809992917844030) (lf 17114341567) (lf 17114341567)) (lf 13208400238163494748198) (lf 123155503964256)) (node (node (lf 6509830175) (lf 999873890375827464) (lf 6509830175) (lf 6509830175)) (lf 12027628456416746422278) (lf 206716307161176) (lf 1245256)) (node (node (lf 15772000427) (lf 882787995705966614) (lf 15772000427) (lf 15772000427)) (lf 16040714443) (lf 3227927) (lf 8265060179407863906358))) (node (node (node (lf 9887797121270329483274) (lf 1144037459111116896) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101717107957927) (lf 972867685371740196) (lf 101717107957927) (lf 101717107957927)) (lf 15101321435) (lf 3514795)) (node (node (lf 12282224791) (lf 7231871349203642138632) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047604256) (lf 122058139484240) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7315742765) (lf 94567329103916)) (node (node (lf 1008911880453030032) (lf 6125039685380314759180) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 12101460469257547055112) (lf 14093884496544902398014) (lf 1144008871808172072)) (node (node (lf 97318390292621) (lf 8191075029336124031002) (lf 97318390292621) (lf 97318390292621)) (lf 1728707) (lf 3309863) (lf 105561169920064)))) (node (node (node (node (lf 1597575) (lf 15033172040) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 828755800662294560) (lf 4228243495) (lf 4228243495)) (lf 1108004269683425430) (lf 3244351)) (node (node (lf 1433745) (lf 5903633718300100444168) (lf 1433745) (lf 1433745)) (node (lf 12819341483) (lf 7453376409769309945894) (lf 12819341483) (lf 12819341483)) (lf 12986944727638820388896) (lf 3449251)) (node (node (lf 270363) (lf 855785093397463048) (lf 270363) (lf 270363)) (node (lf 9445602264933327044768) (lf 8191327255104513048646) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1958065) (lf 112158239719431)) (node (node (lf 11611185315) (lf 891813890684928012) (lf 11611185315) (lf 11611185315)) (lf 44535388921869) (lf 3195139) (lf 123153356161064))) (node (node (node (lf 188423) (lf 139651667968076) (lf 188423) (lf 188423)) (node (lf 26941055115281) (lf 8781532972581023940640) (lf 26941055115281) (lf 26941055115281)) (lf 122610379350219) (lf 3227975)) (node (node (lf 5435957261) (lf 7231817306008113594376) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 101166881570864) (lf 1564735) (lf 1564735)) (lf 1859779) (lf 3441023)) (node (node (lf 10805829787) (lf 7969876220142187741192) (lf 10805829787) (lf 10805829787)) (lf 8338874188302428700867) (lf 135255098540210) (lf 9329115238)) (node (node (lf 26940786663433) (lf 828753600967917590) (lf 26940786663433) (lf 26940786663433)) (lf 5436465227) (lf 3195149) (lf 11543560236))) (node (node (node (lf 83572548509830) (lf 15704342630) (lf 83572548509830) (lf 83572548509830)) (node (lf 12282388643) (lf 7969786163542802956324) (lf 12282388643) (lf 12282388643)) (lf 794717) (lf 3359067)) (node (node (lf 12013756563) (lf 8191075019440519381000) (lf 12013756563) (lf 12013756563)) (node (lf 12819292335) (lf 891820490707484740) (lf 12819292335) (lf 12819292335)) (lf 61030076604459) (lf 327687)) (node (node (lf 106113677910169) (lf 8781650052977196253192) (lf 106113677910169) (lf 106113677910169)) (lf 13893165251) (lf 1007707) (lf 112160387563596)) (node (node (lf 1417261) (lf 7969885235038023893014) (lf 1417261) (lf 1417261)) (lf 1071978770998051014) (lf 3375389) (lf 12214648886))) (node (node (node (lf 112711552835717) (lf 101164466003980) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669463) (lf 7305703377987562766374) (lf 135802102669463) (lf 135802102669463)) (lf 15101321375) (lf 3391851)) (node (node (lf 119307817394327) (lf 7969741112153366380552) (lf 119307817394327) (lf 119307817394327)) (node (lf 106115691389105) (lf 7969876249829001691198) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324327) (lf 1008906381149601846)) (node (node (lf 3422855203) (lf 720652911562194956) (lf 3422855203) (lf 3422855203)) (lf 99740291179273090748661770) (lf 140204310388927) (lf 12885426216)) (node (node (lf 103915728511141) (lf 7305703371390492999706) (lf 103915728511141) (lf 103915728511141)) (lf 14967054547) (lf 3195179) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 17046683720) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 792721500716531744) (lf 11879702695) (lf 11879702695)) (lf 66526963769417) (lf 3350935)) (node (node (lf 1695883) (lf 828744803935240200) (lf 1695883) (lf 1695883)) (node (lf 12819259563) (lf 972868784883367974) (lf 12819259563) (lf 12819259563)) (lf 141302345490593) (lf 3187075)) (node (node (lf 761889) (lf 101164197216264) (lf 761889) (lf 761889)) (lf 5033730115) (lf 974947) (lf 15033524320)) (node (node (lf 30239321546787) (lf 999900281742016524) (lf 30239321546787) (lf 30239321546787)) (lf 59928820162573) (lf 3318163) (lf 7527091331768779194412))) (node (node (node (lf 1237127) (lf 1144026463994691660) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 909815091028377632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610245001371) (lf 3162443)) (node (node (lf 3288604689) (lf 8191047997842755108872) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956079) (lf 882802289357127728) (lf 69823350956079) (lf 69823350956079)) (lf 1859781) (lf 100064618266635)) (node (node (lf 10671579287) (lf 891787498379329544) (lf 10671579287) (lf 10671579287)) (lf 1459208065542299714) (lf 8523800679) (lf 105563317338152)) (node (node (lf 1400875) (lf 7305703369191469744150) (lf 1400875) (lf 1400875)) (lf 5302214727) (lf 3162383) (lf 9371927868729675431980))) (node (node (node (lf 352267) (lf 139653681234026) (lf 352267) (lf 352267)) (node (lf 20669939748) (lf 972878685588357156) (lf 20669939748) (lf 20669939748)) (lf 15101305037) (lf 3162463)) (node (node (lf 1252030385236402182) (lf 7305649318299359805448) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 17114325151) (lf 1071964475802632260) (lf 17114325151) (lf 17114325151)) (lf 109412288176132714901618730) (lf 9060532264)) (node (node (lf 123705863905425) (lf 6272586616372495335436) (lf 123705863905425) (lf 123705863905425)) (lf 40136939708425) (lf 2105565) (lf 15704719466)) (node (node (lf 26941055082509) (lf 999881586957221910) (lf 26941055082509) (lf 26941055082509)) (lf 53331750363153) (lf 3178785) (lf 981884782378696758))) (node (node (node (lf 918828891648401546) (lf 5682227753418909384712) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 855785095410728998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587355) (lf 3162479)) (node (node (lf 119307817394313) (lf 7231889363602151653384) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744801) (lf 972881979022901310) (lf 141300197744801) (lf 141300197744801)) (lf 13503516619794991923246) (lf 105562444988480)) (node (node (lf 12013838499) (lf 7305649320498383061004) (lf 12013838499) (lf 12013838499)) (lf 120410282221763) (lf 1153061708850118846) (lf 8053653544)) (node (node (lf 846773498580123812) (lf 882790194729222170) (lf 846773498580123812) (lf 846773498580123812)) (lf 14967054487) (lf 3457325) (lf 139650862661696))))))
set_option maxRecDepth 524288 in
private def p23413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0e2ab8b2c8adb154c2b645718aa615c20e2c05f0389184e34b86128be31a5c2f8467f8d4e1a2a323c6a70c8d17f635385fc8bb31a9c2ec45998d1e16622f3c68f0bcd19be34f8be68b271a7c2c9463f8d3e19fa315c69f0c7d18a631586288c1f18ac30745dd8c561772336c66f0cd91976337865c8c9319bc32445db8cde176a33dc6890cf519ce34486728c7b1a2431e45298d6614a233ac6b30ce9187e30f86868ccf187c33346538c3e194a332c6650d09178e34185e28b2f1a842cb462f8d4218ba2f2c6a10bc91576357855c8d4b1ab42ae468b8d4a157233ec6ab0ab91686354855c8a531a2c29444f38cfa13ca003c5a1000d16762ce80068b33166400345978b2e001a2c9c593000d309609682130585308e062802717592dee0338b7a96f3019c5bc438980d20e22040c063010101f6031807c871701a41c5438f80d20e3a0d6c041035906be02081ae83ab019c0ea435980860d62078c03f01e1015e01e805680f7018c03d407980c601e203fc06300fd036603280d8822b019408a4b3b80522cea610c02b00a106c602081b0983f16242b2404f807e009c02745ad89760092120c5ad0d1e180c12045ff8c1a1a242ff4bb781762eda60ec2b503fd306e0968c198072099406f4c178c960f9260ac13d093a059a609c48718230fb42244c0f8a0a30362c385828c37199430d43178abe158c188430f862e158418746458c3e1912605c17b181308b40d5c0410355198e09c80ac8b8b039406d408f811e1714341866308d5301e11485128b4f00f40148052885310b421485a6980b171404745b58b6a01ba601c36307c52fb65d585a88b7f023c5f685be8d1b1a3433845c1811e19042e04c018c6a1906350864097ff019c10e80ac871b01a41c64bfd849602b21c8c069072118ce319869f17f7192c1f34bf986d20f825ddcbbb02a92fde096805d17ed2e961328ba497ef09945d94bf587260f8a5f9c0f502c92fc610e851a97df2ee42fc45c38b86023a5f6c69f0c960f8a2f7c5ef011d170e2e18bb9009517262e4808e97d715a416340e1806a038259bc48f166d2fa65dc864e97cf16fc047468d8d4e1a342944be5806a06d40234be39772180a5f0c0b9036e2e925efc48f07cd2e9601a8ba48c331a0c30c45df811e177c0aa4bdd83ae093a2fdc6650bf518c634786308c77187c31d45b58b6a023a5edc17d03352f662e0808e966f023c1f38b370b7d2f5e5e482f297ab03241274bd3977216e20e0c05f038117ce30a85f30d311826353860897a308d41794bcf8c521544315869c8be71a242f981ba979b173c2f04bcb8492066a2dec6530c3e16f22f6c063019207e42f64bc98d2a18925e3c6930c292f162a68bc38aba1a4c35386a497831a242f946598d4e196234ac6970d291ac635986b11721013e06580f3009d2efe1ea84868bd303142f445f58d3e17d25dec02900a92eee2f08bb98d1e16b25dbc039036e011a5dac03701c12ece01b80e2973f097c5c7cb8f0a991826304825e8b6f1a842db4b33973e08f22d3c5290aba2ccc345456f8b4e15ba2fbc6a10bed16d62df869f0b6917a60318bb28b2b17a42ca85a9009518de2e1808e8c0b1a3c31b459b8b36023a2e7c68f0b9d166e2e7868f0b85038e04785c30b36173c07145c7811e171c11f859f8b3e18122e5c69f0b952ece0138078974f00dc5d34bb1806e02e40238b9d811e2e742d44ba3974617a25d7c69f0bd12eb601e804e97571a7c31945ef8bde171a2efcb9d0bbd2ea604a824e974f023c2e1859b0b9e03822f6c02d00f117462e886830bd92e9606f80470b962e8e34f85a8969f01a45a745ef834a167c2f74ba18d6a19de3538676973f023c3008b9d8d3e16fa5cdc5390a9e15b25ccc0110046066a5cbc53f172b15b42d3c6b10b4e1a8e351855c965714e459546158a7215322d2c5a50c2906160c281870a6d153e2a786b0972714ec2a54b918a722d425c7c693171b1a9c30445a38d2a168c31282ea8a9f169c348854e971714e42a74b898a8215ba308c6b30c212e1e0a982ec96a3154c2b746578a7a1532305c55d16a2182a2ebc6570d66175a5c2c6b30cad2e0e067824e97030aa4155825b03a92dfe34b860a96fb093412280ac96f7062c11481d496f308940ea4b77867a001c316869f0b252dd622e838307592dce2498b718d2a1a5c3354b6f8a820af41334b6d801a00841a4417f82fe05f41564b6b85520ab4033817d044e07525b4c2cf0551015601e805488330cb420c4b6780d20f2c196839096cb0acc1564b638b162d8615a856496bf0264054816696bb2d5420b4b5b8c722d6634185d096af019c1564b55827a15142434b53813e02940124b518d2e1aa20c0c17f030214da5a7c3cd07212d3608084249697032c09c80f302c92d261ea80ac968f117c1d84b458a5614c420a4b43876e0f925a0c0cb027203cc0b34051819600f407f80508cbf1a7c32f4b3f88be0eca0b7c093014205aa0b4c16f012a05a259ec0a702d52cee01e80cd00a52ce601e8052966f1a7c325441980d20f2c1c44413883214b42094b358aba0bac35286a70c45102620483f702112cce35986a2966315742ff86890d552cbe22f8564965b113c2184b2b8a9a15b4594c691164f1acc35840d981b20452592c41f0aa12c8e29e854e9643153c58fc52304bd06c60c182250361) (q (ReplayFast.packedGroup 6 0x359e05280a1008600fc6b384868dbf010c01f803d114a2264457889d099206cc36f4d6787da105a6b2c0a10126059a65cc03f007a22b4132892e8cd332e43344d638cda115c2494d61857a1a1c35cc2eb0c521ae26afc2cf1abb0ac418a4d5b84aa0a1a528c1b7036a29426acc1b70d91355e021803d123606dc5594cd58bee33526aac5af06c601226a9c03d1672015c0058159015916562ca81a69aa309546a7c2b30551309e1f08c270c9d0156015805496a72d4c1ac4d4d87a60d62629c58718a5352e2bd85129a930e9c6a3c3270711351606782fd02d6059424e810a9a87151c2bf4d41841e02d431b4beb826a086c5f54d3f818e01e269ec3ef066a14da69dc43f083106a610881a89a7304c43424d37818a2ce269acc8b0aa134ce29b83cf09c20cd41c54cbb856232ea698c03f007a058408345d78bae0482697c2b10ac934b62a4853696c316445b04d2b81d615246954d098a8e0b446844d2b87da110c659841a9a5304ec6694d27896a072c2734d258a921042691c44f08ca10ba690c2bd05d9347e017808095bf2b7c492835f15d134764758a8106be2a0a26bca71150a135c5464d1b883e115c63b4d19883e2e4a68bc45f1a15345633f86930aa12f365e681549a2714f45e24d118c1e1a742a5471588b2114c38a4d0f80c6019c1004d0d856a018c033824904012606036837313011bee29e853b0df5342e0348063076134262c58580990f118c21845a5990e136a134c2690b4a1532683c3ed08fe112a682c32119a116962d2869c895311d42544d0380922f4c0374d018d6609a24b4c11d022e25a267fc2b504920c6267ec563063133ee282851a92f3046c4bc4225844a060c0d54b97843e33da0c5c55309de13dc5cb41898312062c29b4cf98a6e062c1564cf782f606aa2c9c03902e6164a67ac0cf060e093a679c3c3064213241aa4cf188ba3242677c0b5017e220203ec0c903de01f2676c4d303a933ae29f856c99d304ec0564ce7819e339609e80ac99c70c1c17c8aba8d631ac43484ce1807e010c2094cdf87a615f266ec42b06e927461b6836913a1336e110824e99b319b43524cd7817a0edc5d34cd589ae071a669c067044e02b2668c5970b55333e02e8ccd82562e9a5f7cbef0381332e0ed8cc982f20702663c5890af9091e12382b5198b01d41004cc3841205d40ec81c299670f2c6594cc1824a038a65fc0c900f932f65bf862499770b2412a82a699732c9c2b54cb7834229fa65ac22705c932ce1968358996300bc1d38327069132be232844f092932b627a856a995703ac654c5490835329e2a48280994b16442524ca38cfa19ec26e4ca18a9203ac1404c9f839e2d9264ec4b509c9326e15b82a8993311741c18442992f11942194c958b1e1592649c4b9096e0092648c3ed08892ff61218bfc991f0acc2b24c8d8a1a02b2645cbc905d932262a28580990f19ec33e4c85839e139a641c55d0a3a152a640c47f0b0131fe0e782a698fb14142bf4c7b82fa075263cc6950cf131de5e1854a98eb115c02e805b18e7054c0904c7180c6031c0564c6f801a066a636c563075931ae22e84488d1b1a342664c69805e01ea633c38d07220c9c59f435186a22fb40254c6586be0d445f6804898c7009c03d4c618026045262fc47d095b0fb4221443d887a0362253c4ad0abe129a62ec0cd18b700ac59c4c19826230625f9c3ed08b611bc221410d81e20ffc0864b19816e0e6c0374b0f819e2fca2d6c4bd0b592c3658783bb078a2c32587cb1907722c3a62cc0cf02c9315e053816498ab07ec2b24c1b88ea129213bc27104ee0cbe198832f0a6d174622f83ac834b099460d85d103490ca61948348861b0c34182856498a7142c2be4c518442033c17e824e974705cc5f28ba30349313e1dd866e989b0c042b24c4b8a8a162423a858098930db402485b30ca60f9a5f9c13917e5311e0a380f0988b14642b24bf3860e2fca621c1fb00f1310628284e8987f113c2d04c3d8446093a331c03f0cc530ee10a863698730b9412a82ac859b0b340564b4982922d2261bc31d069d30d628380ac986700c41a4427b84f609e429b4b49845e2d22618c4b509d530be5ac859c985b07f42b24b9b973616a25e6cbcd176919963328500985700540cd4c2983ae01f2613cbb90095300e1e98bf9864a0d62596c0bb06da2cb25fbc1d700f12f9e2a2857c97c304ac5da4bdf805a031c0fe8078976315ec11782e485f70bec1454b9b8b9603825c4c5cf17691806300823c96ef157431482ec8657117c0b5432986560ca429b4b57825e19ba596c3bd07c52cae2c4854508ea15f2359c6110c0d1abe228867e850b1524143427d84fa14bc14245b580b616d22b7c5530add1ab61f58b768d57030c601459580761652354c12517611a9e05e8bf88d430eec5ef469f842e2fda34bc55316551a3e0328b5681bf049406f40538086014a070c12501c11a2e0928be08d13154c5cd46878aa62e22025c0350095011e01a8046809300d402444df8aaa137a26ec55509b9136e2aa84da89b3155426c44338aae10ca217c557085d069601c81a480df016c03741c380be070a1a8c03b06a10dde0308376869f00ec1a7435580760d521a9c03b06a506a601c81a8834f00e40d34685806e037a1bac06106e9071e02f81c68ad7154c2b544358aae10d2218c5570861) (ReplayFast.packedGroup 6 0x6a60d48043011200f448d8ad715ce00fc4e1804115060f741ef80a10df216a42d585b10b9616dc2cf8c1915a2224c4cb88a10d9a351408248a180860104541809300122acc6ab820b112b2fdc11e4893807a010c050803f00de047408d8a2713f20a8c6a28aa503b62aca37cc03d0086246c0208a8317ca130c52d46df8dbe27a408d89748dbf047408b8964835306a404483db07ba0f7c36686f9002e002436f83488df30da41b68043008200fc0048015160a27345488101146603842e68b590b6e16bc5f28bb714ca2af40cd81d703f201bc4d046df86da028c0498043008200fc26186df02021be44dc8a1101c217345ac85b70b5e011c6b788930512093c0eb851900de261c1d58c549127010c0208117051627cc1848d2f08ba17ba37cc101098612fc021803f0df226b44ec89b307fa0fdc0da8be50a6e16a444989c90542045c4d448938066049c10b87218d7a19ba37cc101008600cc37c872103ae224c5f28a6d14120ff41fb8bb70a6e038452985cd0b6e01bc44a897f14c632c42e0806114cd225613682f70515224e38385a88e43028c04980430e0e16a45f28a09176e294c127828905ee35e453147078b962ed237cc101008604c40958125146227a451e83fd07ee0a8429b46df8086010401f803d13ae2a6c0838a6b17ca16a42e58c1915fa0be40b746d38a7215aa362c38309c91a7e22b84948bd707ec12745c184ca085c660459b97362f920d4c1a90af3107c39241a9811200f402189430af20f6c1ef894103520404467803d008600fc4528125008223c45d38211042e240449482a3022e22e22bcc03d0086018402e893d117210fc2f741a9807a022402184251281068e080816681130f7c1ee83db06c20d8c044858f0a2a14642c381a9034615e421380a10126010401f803d006623dc47588f9113623ec474843f041e23cc030832106ea19142e48125118a05b6080816c8af30fb4213803f007a170421f85eb0b3622bc2bc88a68bd725542bc89468b83028c0508043007e00f44ab841b099215241728cb90df1166e21384250b3604942e084c902a61c1a2e0c03d006624544a5820b00c20c842e083748b3700f439084c9124a040446c4579864233cc600837483470f7c1ed836306b602242af858f0b0e145428c81a907ba0294050803d1922304c2bc81a3123115e6020803f007a32c426187210af2226c45988fb11d20174095820f174d15e601e86df0992245444988c10416016c66642f58aa213bc5e141a9814a0284020803f007a00cc00b848711f222b44ab8219099206a445f805d0256172431d861f09fe134c1c88cf3129106a605280a1090e00f402088f912ae1324021803f035232e417a841b0a921be217ac041007e14b429a82870df106a6050803d008223e44ab84c9043202940518043007e005c15182e5120e09842a481790352106c2f5853119aa139c1c8894881130d6c1b183db07ba0f7c01e8089123224e40d1c03d06b600fc1b188a306c224dc5a688cd024a2ed42e686410346109c08b88b7087e24cc14ac32106e9068e01e803f1146049402088ef014a028400984870346045445b41a380ba1a7c5d38927043215ec49d408986c60f6c1ee83df008200fc01e82f5052a02244758923113e1b0c6bb847f0bde333445a408985ea0f7c1ee83db06c60a542a284c3097e2d342bc83f708fe14dc2f78089008200fc01e88c5112e22c4362812b0d3e2e9c46582190af62362044c4c306c60f6c1ef8041007e00f4044889b11321b140b9859b0346086410588af0a2e22722f7c0a118c1166e01f803d0246049c44a82a11141068e0198bd90b2e0d343904089808200f40198125176a173c390834d0346236c044863700b601844428cb111e502260928bb516b2010401e8033011216740ba88e7022e0a9445941a3976a2d643628ba700660d340d1859c8af3010401f803d006615f447c88ad11ae145c092891311ca2ed410586bd0b350a5600b80090692010c020803f007a0a5449188f9115a2d3446b85ef0aca15e44978d790a920a1c29a841a8bdf028401e801308ba0eac08a887e8af300f414c8117117d0a5600b8009097e0d2405280a107ee0ff4243853708ba159414a8579008200fc01e803311d6227c36189171aee04c413280e28af30954158828a85eb005c00484c306920d8c1b083db07be02940508041007e00f44a988ab11ee248447185791ace121c2a4845d0aca0bd449682650df21b4c6b481b30a2e244217ac0a301420bd22bcc03d008223dc2bc85ef0af635a439045ef808200f447b8173007e22ac019892d0afe04c413282170a2e24440d986bd0bdd15e6020803d11ee00fc45585470aea15e46b48b1712590bd617a82e49af300cc13282170d7e3302304c6090d252396020803d11f223940d9891290ff21fc440811b116121fe08e811710fd1b0e01e805b00c21b0c44483a7123935de10c820b124a145c4844d7595ae246a1a8c00506a135ce024833f0c5e16aa56bc36306d22b5a6b8c5a917560d3a58bc2650df1254e021803d12a60d8c58b4c65863a31926b7c043008200f44788d6d948e06e453b4a7b8086010401e836106da23c2525c041007a23d452581b914f535ae0d981b5122135a6021803d12aa13244a04be397c608f258ec0a1008600fc4ee8b1304ca132457f8bb11639))) (q (ReplayFast.packedGroup 6 0x167c44a433b808624540db8bb70b5617942618913067626941b689a6867705cc0ef819482db08f40bc819f00860cac26189c9020200fc19d80bd008e16a42e583d91ab226fc60c8ce3157605b42dd849d04c22b24099868487b3010c261819f008229dc01f8043008226e405e81010d7600cc4e480470b52172c2fd8a8f041a04c433783d9076e1b2c4eb83a7152d17ee01f8043008226e408082f90b7605b4130849d0d0a04cc54e45bb85f20a3219dc23d02f2010c080819f00822a646ac8ac486070c0c2b2432b82f208f4021832b02021b320cfc19f060e0cec08082928677010c00b800906920cae195836d06d62c0a195cb0506d22c4a0cfc3070086028c0508093033e311467a81f702ca040448a8913036a1b620cfc0a101260caa0bcc23d0086067c5138901143a05e44a5804314f60eac5198369147105e60218975016200fc4d680411422028c04986df067628c4098821704ca30645d285d3036a186c50482c305ce093c0eb81eb02f2286219dc0a30126010c17b82a314322f740bcc041008628440bc82110162016c01981c10bf217ec5dc85990b762f940378a090676130c5194901808600fc0cf89ad0082284411e8bb7041616a42fa85cb183228c448089750dbe0a8c6658a18920308f40cf8043008228445db85b10b3e082c0db80bb112b024c00488948d53010c0208d57150508ee2448900833f08f405c80930086010401f8009023a045c0cf8a9913aa2694501812500f2075c11d85ed03de29a45568be502e608445f7423b807e010c4ea804115322b144f98bb7036e2e942d48afb0bea0a8c6648aac833f04744bf823d0172010c0498041007e00cc00483691352067c4dc8959139a01ec03c83ab074e075c62289d3137e27cc03083b7176e06dc2d485b10cde167c0a6823a833f004c050823d06d226a408a811d12fe010c0498041001204940cf8987152227d403d8c45074e29dc54b8061076e26445d982a313922a3c10686a89323010c0208a9700c227d46228a7714e6082466b419f8142004c11e83691352045408e897f0086067c4d089f5188a26444fbcb9b176d27d600b800908ba0d22345c45d0761067e0508013022a25fc11e803d012600fc004807b033e1a2c08286cc8d17117453d419f93ea27cc049800900f60284009811508ba04941b480b900860e9c21f8abd160e15940db868b091e0eec5d28261033e2bd451e86c693eb27cc049800900f60284009811508ba049405c80430aca27d40cf83bd076e145458849f580be01845558ac3054606dc5d28af893e7010c105821704222aec1518aa2833f024c004807903ae049405c8043006619bc5ec80e30b5217dc0238bb71392067c5d981c1154526a608b80b90086024c020803f0066002436f89f313f226a44fe807b024a0eac1d38a0114f601841db89f7176e082c5ce497f847a010c0498041007e00242b0856312fe12ac08e8117182a0da452986df13e627f403d8079074e07d40fe8a0113f229ec4fa8061076e26a44e482110d513056021830b1349294e23785ee92ff294c11e804300820c2c08e89a5130e24044bf8907132125fe0208043130e158c051809306121b7412781b503ee25fa529c043007e00f4571810512021b3a06fc5cf01be067c2cc45eb8146024c2f549c99392010c6b788cf836a294a446c00918550c2e0498009056601e211ec03d0086246c18588cf023a08f44464901891e06a211ec03d008600fc4528125176a174c2cf8093001201e40eb8c15047a240260ac03d008600fc4528125176a17342fb804111e20844664423d8126002403c81d70082010c01e88f1176607bc46f890d0366082c05f823c9767024c00481f300f124be02f81790b2d0c2e021803d061624bc4a045678ace0b92497c1010082010c01e88f1007e22940508093182a05944a1830705f204cc4868929127e082c061826507762ecc49786be9173127c670430b807a010c05080130e3a0c2c08a88b8861700f4021871d1982223420e8093001201ec03c8ccd19aa010c01f841305661594185849f02dd3356021803d075624fc1b38930999b00f40218117119d330601e80430bde046c45c471d883a010c01f841308de15e62bc871c9973010c01e88cd919a234c1ad88ce98c30d6c47a4c55911e0d6c4454c4d92160d6c4874c01854622d25fbc03f007a228c58bc35b11512bb6132868a954b077c037466788d6199c2ea4a9b808200f447a80c1118929ee05180930612093c28c8c5486130c246264a6d8d3a1542533c5c90ca60f92181c30302c92996021803f0a62298e295841a948f14bc20d4a3d814602842c8858905c9255e021895713d327a41b28a3586c62bb24f4cae513b30db457149d7939202ec0218041148e261c0ef806f17a6011a4e4c231036e35ba358c6b10c2926ce00b800908be0d224abc043007a246c4908361123d254e00480170691252e049800900f5239e020803d04160824473494984aa0aa249eca3306c628d2499c1b514b923ee47d8a6e925f15246ad49158086010454d8a7b1531244e535836d14d1241e0db86dc91f706d436e48f98846041a472c63916b22ed246dc5310a56105a460c5190aca0c0414948bf856a3252457ca6f036a2a7a456c58f1a5d05b6050809302d9229e0808d64914315446b1869a91272b8c37cc35f15b5) (q (ReplayFast.packedGroup 6 0xc5206fc03d05d224ac01e8935063a04940d2803302a224bc06f890482a317345da40e382da011c0d2803d00fa313410581790112040465c80bf024a024c019800906b60ee411d80e305d2249c08b88b7054623fc02f811d14ce31541c9807a81c702fc0928bcc81bf00f408b82a3117501f60238179011204040b68cb900fa00f418085eb023a315203ec16d007a011c04481790a2e06f41e381a50992040465c81250012037c49a80c104763114071805f00b61b1c47f888b08be01f2071c2190146028401e803301c6172413082650c3e249c28182f70acd037e0b6803d008e02240bc8517037a0f1c0d284c9020232e4118835b063a31140a880df033e2d6c1aa40df82da0d6c0238179007a253c24c80df0db1054601e800900be016c0308905111e25141d4807c81bf05b418e83c7043204940238033034e037c39981510c6d06f64a8835b1275069e10c84c9078e0c7406f86810a06185434c8bc1037a05cc2ce8b59033e306435841a5808200f463088ee808f05b41b1835f02f202240808041034a069c05c830707b22a4c5cd804714f6130c52543d981720d8c4fb83d917362f9453d8a5487b30d7c1b184c314f627dc55f430786be0d8c183811d0986268a183c11d01720d8c020898b0b36260a0d3c35f06c6010c020893d14260c1c4bb84c3034e282a183c3070986282a183c041142600cc0b9894b074e29ec51f8a1f00c20c846688bb6834f05cc0da805b01622f942d485cb175e164c5da834d0116069a0d2c16d011205e41b1835f0202010c0208033002e00240d2893d142608f4261834912ee282c1d2805b01622f940b98d05147d06960b68363034a08f407080b900822d642d7811d008e262c0da84c3130506960b6836306be028400981a508ba045408b89fe834b05b41af83630126002403d811d134505e6044816d008200fc01e817906ca0d7c1b181a5153e2c244d98307020e34c41ec8acb01762edc0db820b0b52172c5d784c314de2e8c0b98261034e067c58e8b1a87b3028c62282b319e90c1e0d2816d02f20d8c1b2835f161226cc0208089014616342578307159631143648cf503ee22ba183c0411ab22a7a17fc11d022e25aa0d2c16d034a05e41b28363011200fc01e86d1020e05bc0208a9f060e2b2c0db86e2834b05e40b6836306be0d94021803f1612104c23188a100822a7c26188fa82f305e42bc872502da05e41ae8361007a24d402088f50142010c01f80130e3a104c23a84630d9a130c39681071a622384358861502961c0408a8173057e1a7445d81a50c5206cc179417982da00f40bc83b9129905e601e803f02f2041c46a804111ee0bfc1308265125a00f401f810711aa05b44a6835b047624dc36789b3147a12ba19dc20b065702fc5d342ff8d76049401e80330656038c060894c82f302240b6803d129a0d6c1dc893706560cec4d982ff07b2167c09881791259167e01e803301c6016c0308891128e0e9c4a543d9807a02dc061889114f624420bcc03d02da25341ad8937067626cc09588bd053205e217fc0a104c2022401e894d02da0ee417f80a3008223dc132892d05ca0cec1ad8937136628f460d433b811205b401e894d07720bfc0b7432b808200f447b820b0432244428b895485ff010401e88f700660c1c17c8911125a082c06182650262038c35d82890d7d0bc62c38564842314b429a828682f322e42b2408985e2084401e8179007e227c48f816d07720d6c48c808902660bfc2e6804111d600cc26188dd02e6165c190891d074e222405b8d77174d0bc601e8179123e05b41ad8953123108460bc803d02da247c1ad891900b61b0c4448393129502261088179007a05b448f8957008223ac01f8923093a0224399832b0dee09f415b82f086571ccc01e8923007e227c02088eb04ca0bc448b42ff842205e401e816d123e255c01f889f008223ac60c8917033e248c24e80890e660bc635887350af624942648730842305e401e891f02da0ee401f889f020a232435d812501822e2401e803f113e049402088eb006618dc10b8211022e245c60088fc82f305e405d816d06c62adc0bc80b102da0d8c04980430012224c4cd823d0a32310c2b2423d802e00241d5834882f305b41b18043008205e44498a8717ca0bc20bcc5a90b9605b41b18041007e05e411e8957138a2a1c60c8ad506560bfc24e819f15dd0bfe00b800906920e940b782ff1a5d0cae0b6836300822a1c2d48aeb00c20c842c982f18986297211ec03f0b52172c0b68363145627140d4c1251769067e0998bb482f305b41af836315b505b60b6823d007e010c4e18179033e2b8c05e81a9093a2b9c09983bb05e2128c25080930012159414c82b313f201e408d8996835308f40b68043007e270c57180bd00822a0c01981a915ce04cc1dd832b15661aa41058bb70e4216a2195c16d047a00fc02189c302f22b8c05e81a915ce04cc1dd82f10142024c17e816a85e300fc02189c300822a0c019827d15a2085c13286bf01c506a60b6804302f200fc4e1819f15c610740208a8308c606a4399832b05e20adc132827d0ded0bc60218ab302962b4417e8705179e0bc2195c23d008605b45718463035201044838a82833f08f402189e902db05e411e8043033e05b41958ac706da2b12195c16d065608f405d833b122a06dc1058bb70b62) (ReplayFast.packedGroup 6 0x226e44d82e4913b09746a780d30835226e1f880ed1951220e07683f101b51bde1d386f691031b2c1c88335064e223444086cb07220c9c19a8333098a07cc1d9855f0a36220c44d852f0aee353a44dc537053e160244cc5810a5e353a44bc2b3112b16342b24893818616fa448c4650d61223e0a98465145d22063658391064e0cd4440888d83d61312445c153110f0bcc5e4854c910b145c60648818d960e441528327066a0ccc44085370a8a220e1d9855f0d9d22063658391064e0cd40f984c490fb163425547598566163c1248735072200843ac830310fa0b3c603487d8b1e09246a7852f0b021b3a3acc2a3022a04dc18a4735879e0c0a399cb71092d1b2e22e86cb19211cc625984f709bd1cb60be84c48e4b322c5914721868e0664262471d8d2a1852384c13701591c1612483028dc719fc5e346cb8d961b8a380c55519451bde26182048dc711741d9837f00d2044c0e683470dbb0094003c0070e111b3601f803d020e1b3236cc41d0a9d1b460d085f28d9f301c28d46cb86fe0e9c03b81f300d2044c0e6802514ca1312364c5530a7231da363c13f083506f60a981bc8d8702f4613410d828e0432185c0bd06151b0605e8d548d7f032c6a946bd80b63502355c3bd0d55165629985948953162425446bb889e325a350c0c10d410c061db8300834703fc0d14195828606520d3c143034d028606480a08d53163c67f4685817633ba340c2bd0d0d17ee0a48bb080a7033402945ef816201ba2f5c2b116d1179e0138d36887b050c21e435189920d422f2c4450a6a0ab22f0c09701320754011838a8b830f5411480ac8b7714bc15345b18d2a15322cfc25504fd167610f81ae8b37007c157818507da04522cac2a9055e0acc5bd459382f606b22bcc003069d15ce63c854a86a30d442ca456787aa05242bd84868a9f15141f6847f0821140e23f8c90894720b427887b285ff0bfc4bc89ec87b3114c3ac433b855a07ac5b5432b8a921034141430b86da12441f34307818a318a023c539008d0c0e2c7851a86030c7c1ca8374847b0b9415882ac8477060c5bc41a59ada06dc46741a38196015a0cac3cd087e121a0bcc14505c905b60e781fe81bf14ac2988185043e06aa050c1ef012700bc03c4089863a0ee458c85b9008318141a7403380562eb2009c16716c20592004c0cd00ad001e01f816d000e0024009836506c62772009c03f007a22ac1b088a8801300fc01e8007011205b405080930026002401981a3112d00ce1b1803f0142024c0d189ae801305e4009803f000e02240b6823b06c606940048033047a037a019c39301720d8c01f80a50142010401980df13760e9c53d856513b6270403083bf0642082c5db85a90c5619bc1ba81270252109c4e589df0ae6121a004c0b906c600fc04980410012037c4dd84c3136a06d40b98be50b56179408e81951852256a11dc007007e00f4181803d000e00fc0bc801302da037c454823d0476311444e803d007e010444d84c3113206cc36e41798112004c453803f007a001c0b681790602225a181c11d10f90c0601e8007007e0474185887c82f3229c01f836302f226ba0d2c11d12b505e601f811d0616256a00ac5b90bce0652009c007002600fc01e816d01be00542618898802b00fc003803d002602240b680df1366108c460889d0082226c0d986c8802705b400380df136600fc04480a30082005c004801506c626ec00989af01720d242618393136a06d40b98be50b5216ac31585e5023a06544ad81d714f632c44e089db03b20efc190837719da26f2009c9b30946040400940df807e2fdc1af8363139d01f61ad894e808f153c2b54007800e1b32009c0a101260c0a003c179011200f4080804700fa001c035801313ea037a009c01300fa001c035801700120ec41a4400782da02240bc804700fa004c0d283b90202010401e8007153623cc4428061047a0c0453d88e8860300f40208101118a04945d3820d11ce23b408b82a31165001e0bc842302da02240bc804700fa004c0d283b9020210740198007024a030411d8bb50d8e1ccc2e785c1174e1784105815503e3168c2a84007802e00241a4839307720294051803d006623444408061064208f42618a7b1186231c0b980c30416001c5d3863b0c8a04cc0988cf306ee235c46588d909a6352a0d2c101007a07c40d241bd99b2125a0d2c101007a234c447823d034a29ec48741a5807a25141df80610082069447a401380fa005c004834900fa0e940de801283e3047446941bd81120c240518093188a0acc127401380fa0e9c0238041007a004c02d8885110e130c44181b30d79004e03e83a7072605e40238089020205b4050803d002606f446988c711020ee406181f1026604ac46b81a7116107c601e8041118a082c01985b503be130c46141bd80fa0e9c023816d008200f408e888f110a221c1dc81a4834f10fc08a41a5824a0cea0a8c1250655038e0cd84c481bf17bc43f407d808e05b401e807d01be016c1858c5481bf01f40b68047034a00f40bc8089020232e4092803302a2038c49a80df063a24ba06fc03d006624d4482831d0b2e05cc47081f1111901f60b68047034a00f403e8c4d02f202240808cb9024a00cc0718935063a037c0d38151125e165c08e890502e631545d988e0834f00f402f805d0d82241445d858f0546)))) (q (q (ReplayFast.packedGroup 6 0x22fe2b0864890cb117c252467b822a22fc1554529837e32ea01fc86508ba00fc2c385650a8a140c14c858083b3094c2a18528807f219422e837b115a244c432845d115a00fc0ec87f70ffa1ffc3fd87a50fd614e42a984ef1a350766432845d007e0dc40ec85530cf6233c42e885309de115c0a9855d0c5224165e88790919f00fc432845d0cf62474428881b02a6107c46789050fb124761b884ef0a72154c2a686930cee19fc26c867d88ae213a33dc7bb0f6a1ea40a9841f119e24143d041d990be1ef442a8861103e1554277845702a6107c2ae867d0b42346c314860f0cf61a5428f82f309ba076459049158aa61b8e27786e292271634252887d12263244211811102c9244e04b80cf0a26146a483c62917a1241648283ed19663492482cd2b084924060678c57049d18263048b2291ff08ec2cf48fd87da23ee2a480eb082922ce114830290cb00fc45988650b0e038c47d486585622192459c03f11661134399858d01c634bc47dc899071522ce01f88b30f72217c41984f111622172459c03f06e2155447d88b309de19fc33e86930cf6136430a8858916715543d888b30f6d23ee2aa883710c2216c276853b178a2182474c02d0101239e2aa8bc4916713b444d48a984a6097a44dc67d0cf61362071c0230022038a44cc0ab0132192226cc4b309ee1362443c2b104aa0b2415448198452146a324c24f1101079e59881e6874701b435286490745038e19a832701c505be1a484c4807f00fc0b7473388ae1164417472589ea1c06118851a85df00b403d416f85de05ba32bc4591069179622c87f085f7116441942ef88ae116444d882e82df0acc00b85e505f605bc2c386cd0d96219415b88990e4a155432b88350ffa214c27682ef0ab9195e32b85550fe21fe4276853b0db231da32bc5550566195c276855d166a183c17782310faa07fc33cc2531165195e41787010f9911060a98b7682df0acc00b85e51032110417d873302de217c42e87fb0a7216ec2a5869d05de226c428416f8aaa005c15985e50e6605bc41a87fd09da1574177889b10a505be2aa82b31032110417d816f0fe213b433f86930ffe14e415985bb0a9505be44d85550566206422082fb110e05bc276855d0cfe1a4c17786570fa90bbe30786290566054c17782f304a208c433c825e82df20dc41787cd02a6233c20e816e910f155422082fb04aa22a412a8837105e14e4177869d110e152a454c4ed0aba19fc17786930c2a215244cc45b05e1221e20e8d248b771074692816f82de104417285ba9033025c055824307160804008807a8e67163c124888103fe0804016807b012e144c38244418a6a11045b245dd89ee2302177c5dd0c52054c1598b65054e043c15b8c7305de01ac11882008cf3063c0ff45e5837e005c17d82b306e2226c33c85870d962194647843911320adc2f2872590ba21443ec87fb0e03054c36c87248bcb20642f287330e0117963fc85e50fe11cce3998b86903320bc2f2884e8e67155431186250cfe1a5427688310d9f14ec2a646799136005c399867910ba214436788a90ff51b3e42f853902a61b3c11888868cf306fc33c4733802e226c0df858f0cf21fec42e883310a2215c0a9881b083e0f743998b928cf30dc433c8701906a179442c46798aaa0dc433c84ed0bca1c04427851f1a36206233cc371106e20bc41887310cf2201c34a8d189167063c12f48a984921b3e44086ce9137163422d8c8e91030f3c28d48658b1e0b3c1788581087217ae29785ea8d970b6c2a385808bcb13b444042fb865a0f2c1c5401785661b2c01f8b670bca1b2c159803f01460bec2af83a9040606644748197002e01a44738379004a130412e8b6501b2235c44d42fb8d9600fc5b382b30bca23ec64786cb007e028c2c3858d16ce0acc44d88bf022a025c055824305ae08bc156816b072207fc100853504a214bc193818f05f610442f3841d1166219442c88611152207244dcb6700420e44055889a91f71b2c159803f11d32d9c15382ab0a6a09740b78114917f045461c46cd8b7616022f2c0a907220ccc0b7c5e502dd1b1e3e982bd109917960a08145148e0ab20b7c2a7055614bc36340a38566163c12481ff04020ea4616404396ca0a9c0a08114807f1b2c22e806905660dfc1bd85e5022604440218c8f0b1a22fc0b780a30b0e00fc36682a7084a34ac172404397fa23a40cb81fe807f0acc22e85e5008600fc2208a4691db1854304c2530c11239e5fe88e7045e146a474cbfd004a01dc10048e797fa331405648d980ba016c391822509922572447c0a905c92196401886510e6223c43648d78a8a14da468c5871911233e15e8724814b03a42094017802e0292465cbd70a9523062a082bd0ad902960528390917b0b6c2a385848e3b1c7435b48bb8846104245cc0eb08250a0614088b7827e034c08a48b38c121542458c5530dc516c629c85b10cf122be69e8390915313dc56f488189661c0237bc0f108351b2e0e486cb16ce1d6444080a9079e1bdc2af845f074a146c0f588a9098a14c4299852b1142106c2088115084a353c07582e49153151462948a7804a097444ec3f10a6d1bde1e783790152029444e86f69143106c20880e70849227e20e8412913b0acc62246f785661d640e681c916ce01a428d85870dee0ecc0f98077004a1314298852b113a) (q (ReplayFast.packedGroup 6 0x2c36048809d049d2c2e13f899105252be612b8af587da34b2573cc13088d2b7e071838a958702ac561421d843a088c2734ac9814e2ea2563ca1d18792b1628b8c9c958702641274abb910e0a3a078c13f01a603c2556c01f18dd2aae193802495470c9c4408388953b0e3c25b83270989187e007802302dd1876280861f0c392a6e0718388952f09241024a8f87822c3253dc333071129de1e9841294e71f5420f87c694cb08ac0d54a5d845e144a52ac3d106b1294e1bf83ac922b24543af4a4b921e2afc1af8ac48f0f13c43c34a01884a2802484c5491365237648488dd14a2291251fc193037528f61fb83fd030122762a4889c94631f8c63b425784ae28c2519c40507f214da072c0e5020d287604b80990a25242650e8908946309640124a1f88aa0f7424b486d89ee21b250ec1b9036623aa50cc54907e2096429b496b90c60a2a435c96b10c1218e07588fb08260fbc1ac45718ae233ac431846510d52846075827c92af255c3fe490994ea294448446b781de32a2309c6130d6d282e1f78336941306845b74a038f2e0684435471d8e3a1b4a4e7c5770a6d0b3616582cc939b0fcc1c54379968e319c1bc8b4e9147273c45183631399280620b8c47082127fe04b809505c927f63f1854a93f3088417249f785b6312a4fac5530aaa217a4f9c2bd05d527b61678c4a93d3118c25349df85ba14342bf48a185ba228415349db8b1e0c524ebc58f16fa0c622dfc0c10b7d274e2c385809397161c2bf49c98b0e350a4e2cd0104bd196e12a865b0b3d270e11a878a8d07148434146698cd212524e0ccf90be515be29f856e937f068426649bd882a105c1e88486920f241c2ae49bb879a0e324dcc3ef0a6d26d611d827384e60a9a4d9c2ad196a0aa24d7c2351ac122e616788b8935b154c2aa887293530f341c549a782fa22f24d2c4630b01268e2a2889893432dcc2a54833906613c427687b8906720cc27787b0932303ac142498b997608ec1648866930f003c0118348902f201c22a8816907b155441e49838efe064c3d6497f8aae155442449798a7a25d629d87d692d7215420f881e92b7094c29e826692af255c3fb4959846a0baa4abc41f0fd5254e49d82a692a32e6426247e38a7214f429d87e2929f0aa41558067127525160328067055524ee12d825d0049244e0308cd691730aac15480670a5e22e22f5c5eb113123fe34e8c82917b08740ea48b98b160b3c5c082ab114308a42bf48998b160b3c2c0488d84b612e429b48678a92167a35cc6b90ad9211e0c9825e907f06040cd483d8aa6155c433475984aa0b6c154473584aa0b6c1534731832622a2396c62305e51b3665d82c911fd1ad65858b1506be253a351c7df10020af4434465b84760a9a2f9c2ad0552089c0ea45a387ba124a245c23509b110be29982a6866b14e429d883e8147115c22c883c807f054c69040178146217401f8335002e038c1c880ab01461ee442b842f0d9a22b439a885f074a08c433a878f1976064c2f981a10fb110be051803f10ae14ec00b884916ce0dc43fd88990ac216342c3885110be119421787d9057a1ac2217c255085e1a542a5841d11721d7a217c4650cb61adc35d8b91021e326a00bc017066b00fc1c780e3007e028c424883308a20e3c1938335071a0f3c1b88705098a217442b818f0a7615343498b8d0cb222a412f87d90a4e22f4217885f0916119442843e9846a2cd20c5c2bd03150cee4268451106d028e01f8b6706e20cec15886cd115a11342dd80a3074a117c0718391015602a439a82310cea32ec35185a3109621843dd885307d22162351c18f098a14c4299852b055a228408a45a38aaa1a8c27785a10b462dfc45446a38f7a1dac3d086d10f6d19d639681d487d313bc1f445bb871a0e3c1e7870501c516c6054811481471d6405145a38fba1f5c3e987d507d31194489433b807e0fa42c3833a8ae7114c22b884489b3168c2a643e9807e0dc424583e90fea1ffc3fb846509b2005c3d287f909de244a26cc3710fe213b448987f887d300fc1f4848b8b1a24ea1f4c03f111a0dc41f4884b10c2214c42c8465002e244c27787ba87d3251401f837107d2156c245844f109e16c426c448b8ab614e4422884712261364245857287d3155401f8b6706e2005c07188990722158405585bb09de19fc36486a50d461ad420e865d0cea1364427884708ca348c34083e91a4a1f5a2ddc5390f6a1edc3d98465123a1ad435b86590cee1a5469187310a960fa42dd49458aaa00fc4268855089e005c3de84ef10b614ec5e2488d86e20e3c19a832701c61314446818f128a212c4308853106a216423284ed122525162aa89510c2a1a4c5c6865904be149c4a984ed0d5e25124a9c82d1a4620ba4a8c555109a215441b885b103e113c276853b083e31da4a5cb731715251e12a82ae928b20b4422884d08aa22c249dc88d1131244e26c8ba112390cee44c82b3002e0e341c780a918a622040108335064e14bc08a833b09891b362c3803f059e1b342c18017122524be2b181150559244e1e7838c8d9b161c15882cf0b061b341e7850d12260e42493c0210cf51cb625c872c9247183c58f488d8b1a0acc647845f071a0e3c05580a9079e22040108335064e1c14446867a923b13dc29f856a8b7706fc2dd49138046075244cc0e311320e42467c01f03a9) (ReplayFast.packedGroup 6 0x2ed2582c2b1129d2c0e0638c68926f0e9c1834935887e2d3a498c22909c631ea2ffc5ff126e0d941b0835d126917fe2ff893106d60d9c49f493196060db449845ff8bfe2c126bacd7515c521962c68864845708ac0d7474b82a61d2a6c0c1cd055935fe2a3875904aa0b6c1404d7d989633a45954d3f9282117c2c68c8f002e17441d88b13805e34fa527c423082525062c6845f095517fe2ff8b1283c70ad42c7894083bb07740f18a4e899b12cc27b84cc966301b422c8b3103d135262788c629943074c0c64893877a224a44cc2c904aa3282189c2cf0626226247ec47f11f92e2e1f68c9887c70ee41f1494b883e2e2a2d1c5ad09d5115622a85a288cf107c1ed846712953376169861f16ed0c4e2c583130622088c2bf4c57812e315a506c3c119b9010e15981cf1906010a503cc0714ba0a9a502c74d02d228b24e5c505118f15144e5466988ca19a2462c4eb04060f3c6a448c39186231446381b5141923160dc81b31189230e50388c3036e28126bdc1cf0566080a6bcc973183d2cbe2c68b2e9aef221c65d82c901a608941434c358a1230d26b7c55f076535b61d983b1064e0e426b4c51d1a29339603483cd19c9359e27383909acb3024273494184920c422ffc93706d225021d1c4f10745079e278806d08b2079a0f2c1e50bfe097a305c60b0e61358e0e784ea897b12f40e98d61870613aa6adc45710a535662af83ac9aaf0eec09a866e99d308bc6744c4f8182313a236c48f08d9012e1b4804a9aab0d8c02546338c660d3a6a9c4b50989352e6a7823b055d34062468d00966f04a459b4d45877a086c31b4d4387c20e4c20c846b884e11aa6a0c0b9009134de159820491cb23941a74d31809a0a3a696c35b186d34ae05e85c29a4b194c2ea4d19819e198a682c3b7063e0dda62cc22f1a9a0f4c00e80ac966f0eec59b403d807a033405643c780be084c31b413b82763162025c0bd00950d4e06183e686a30f1c1a94333879a0cca10cc0c3043206dc1b1835096cf10fc5b34cbd82062ef2584c959197a211a4a6c58716ee146a49bc94d126e0d8c584494d86b60d7c4a64d038ec2285e3a7841f0eb515c62478a168adb15b429c857099c30acc6704d0187763122074c0e9021530b62a484148c3f161c6164187830e187a67fc5cf03511c1e099870699d733ac3274cf98162340a679c9a9002d33be1f1864d0c820dda676c51709cd33ae5dc8048989302f46244ce38b7a0f8a653c293194d33865b28141054d33660ac84a68e8714dc14f84ea8e7f1d0c0a9873e99af0d743a74a3d947a066a66ac3a5086e30a2668c45910613336034806700ca0aac15785630a6a1122573c09f013601a40328ae68d1f0ac434742d185a2312a220c457088116e62dc86051765332e12a868e9993019c032825516c925be08d896e837b115c0de4cc580ce0194660c2db128d32e6034806709d5328e0338065194532d6033806505660aaa651c2b10555326e1f6844a992f155427684590cfd323622b87f699170acc64481cd12a532260128113129d320e25a8021039e09746428c3116ca0f3c089838898ff019c0348c3082db073c159816d18f3080c064807a98df0a9429b4c6788fe2f9a06fc22501be139a631c4570cfd2ede52e851a8483089415340bb817606dc5db820b0481318629e8b8f115131561d38c68989b03ac0834bed97da2eca622c1cf1975310e03a8204970302f45c04c3d802e110a5bcc53d16f130e62418c52985f057c25749bf8a8626fa534c13d026e17aa199c33308760e42470c8e106ca29a2560c3691581227644e802484470f541114c2d8a8a12142c04b1582862c52615c3ed14f526c622e844291a704ac091812f136102fe05d80bf0186234a5c2c0350176082460249e78a9203ac20b49e588ca1b4a4b9c45b022925c62b1820092c325c44f2896092e304744b0495d823a045c4ae4351878e0d422e4c12701821722341c465164e2e14341856a92c7258c08d811712e5258e4b1811d13cd25864b8811712c1279608d89e4907f00a441f401583be00545524c29879a351a613c42702291d9e02f805d12bd1d363a681530ecd306e06f8b970989306619389a889270f241de849297ef09ac5fb8037185d30561c18c6a888b116c2388444845b08b40d74c0181762f8c0254bf784ce09ac5f7c13117692f962a2857d08fe2f761e6838897af14d42978414979f220428384e4979b0ad412489da806300c455545c3806a170a0c2c18503592ece1df8321069d2ec606981a6975f04e407a816697530c741ae833c974b12d42734ba38a0a139a4d2c2b713492e861b884e4973b138c1c54b9b91d6132448d4b938b0e146a5c8c50519392e261598c7e963332140e7842e8aeb15d46034a8f88c62a3a4efc58713bd05b6159816c954b02d4552459b88b62c6212dc25b0b352e061b4804881c31b045ac80e096ff162423a84aa96f7108c25348a18afe08a445082ab01ae04525bccc8b0a992dde2858c8c85ab11e462942238446339a169c2d505a602b234fc1530d3d2dce40d841f10a12dc6232868696df32ec16481eb06292dae076841714aa105244ec257113929ce53987da96d329fc0da8916966b12e430f49b98a9226e2590ca1d0a352c7e5a680f508252c7609d89b29637142410e851a963311bc6484aab80d22aaa58ac1490551))) (q (ReplayFast.packedGroup 6 0x32d46454945928a254a6f6c7a9083e1ed26f5c45710a137a606c89b29bcf114c3e94de5821e036a41cc45308b220e26f1c56103fd2ca627b8b28997f07e465f482d88a620b26e6c20b18012f9e2428be69b8f04446e349e38222278c22385351629278e088844892df0ad46e68c1c92bb005c223461f92ba25bc4f142df85be187a3e7c45708b21f3a6f0c4570fa90b3615882cc966711643e64b2388ae1e2a407c15317a11eae0738d9087b7031c10042bb85761e9c27687aa857713bc278880e8573107c591869d0c521a6c336853d170e054c22b82b90576232c24b83df07b62cca6efcdcd03fd37765c687309bb70b6c6d04787844a1e1a6ecc6dd192626e2527c0eb149d2dae1f88b6a85c30b8428689c89baf11fc2564dd588b21e0a47fc8ff18ed1e1e0d5821f03fd1dbe3c3876e9ba705242434dd18fe213c43d24dcf81a230d26b2c2251ac923fe49188fe96d715245b54dcd85de08026e5c10b1b2a04226c8c4b71b21372604c80a902d50b8e2a382e308f6160244dc4ed06e6226a4d2c69f134a2e1a6e3c0250895090612a82409b8b116c2b24241848226426e1c3ed09021ada6e0c2d705b202b26dfcb83095d268629c844f08ca2682598c75f192e1d52140c25505920a044434b1982be339a4f9c4f1166123061598b188e4b230439289f29b7b116440342cd859a254a6ddc61112b536e62c68db788be12ba6cdc38709c935f612a81470286352c1434c81916e0a1a59ec7c5101a06843bd49cd849a146a2ebc5450b0e273221ac5d708692bae2a28c8095b7162423884a49013114c22c880895b3025c59e4999813202a40b24399873226641cb83951329266656c839b13310e664cd8aeb07322b6a169cc3905a517ae23885ea987b032403f45c187da30f2003c0070b811c26003870893df001c4f74025800e0092189c00706252276003889c8633001c18c4b05800e2c12694c0071b3533a60038d7c8b47001c2d14ce5800e339261ac00718690b4e00382d298b3001c62c4031800e00c2673c00719d12536003894c9917001c6454c89800e3222649c0071925229e00388a692a7001c4a94b77800e2dda111c00704452aae0038aaa95f3001c57c42cd800e0b3212bc00704ad275e00389d69277001c49d494f800e253a669c0071a512ffe0038bfe98e3001c6734c0f800e334a5fec00717f92df60038c709693001c5a44b75800e2df2056c0070159273628281cf139919c633b86709043001c41049cd96ea15f2410c47518962cac21182df16ee057c253444588e211144e684468fdb141423887ed1042303c2968ba3054611126dac47f1a113106049807900222d3a60ac50516552dd66208db51745208e25a86c516ea14b428a882296eb001c1c184b509d6074c60a8db316ea0a741a38345191136ce0038c15022632641c182a30b4613a45a480730d1514462888553103d10be0e7842f1ac502060408d1f005a354a6cfc25d01ce367a411c00718fe12d4380882316e9337e22e83831ac20a8c22345118a22155440d45118a22331e2c38cde904735841a381d3053627ba410c45b08e214c4295844309c21fb22d6c0070b591fb62388cc68e0311742b245118b0e144441086250e021fb2410c5570a3a1a542a688228fdb155c2aa88211b661fb459282ea8a23155c2aa850510410b7616e85110afd36d625d8bdc9b6715142ab8d790aaa20841678c7c9af311fc4d145eb856217ac08981111af1105623f841482770bf409d4a7986be2a4a524c2cf179923ce5248a79037223ca51cc35f147136c622d88949b5f0ee41a74a6189da2f12043c0870091296e5308a5a996f0af465b4a61899229826d6c58d0a3533760dc88f6956f0acc597431385620b3c4a283128d6719cc4df44838d6609aa20bc5450906105a53dc2e30c3d0b4e66e82d3118d28de1cb85ee945f108c66c49778236045c4bb49fb856607fa384c0650e11263e4fd899b0186263a4fdc0b5016e2ada472cba7000623924b3c05b00c2259a21dc43b079a29ea4bdca37073625ea4cfca2f133e04644fd4dab85660a9a2dec3b7072e0f842de806e913b26e444e49ef8a6e00961fa83f30049234e06e812511a604cc4f74b1187720ef41db8b109b530ef41f34da7875631a2642cd63079e32126d2c0d90a6d368e15981cf0401368608a82ae973b0f3c5ce4d9f82260fd406d45c180ce17025abc05d16ad0c662b18317063205746744d9d85620a9a594cb23165223026c8cd911689366e49d89b29b33017c10486369b2f073c5d240938762024c1d645c584b217125a8c46516a135b62b18d6c89071514192848306b1365606585a69b1f02dc6c74b25856e272a335c66b0d2a2c926c9c3cf07112f8e10580c3170206dc5f14bc985da2f2430a4d9194aa236a6c7c397076e16d26c6c4571161362e22b88549b130cbc1ac4d878ff213dc3fd499388de219245aca23023a264a3b2c8c9116a04644444213842e084c538474b8e961d9266fc50518cd120e2418cde899b14fc2664d7784b235da5c2c05f170931ce22b8c72852b0efc14a4d05872a3412696c3b91a5931f62c38c7c9b0b02c40244c1d8492307261cc54518711d9e02d876691430b74450408986b6022212dc18304b52dbe15a8b6e925f116c4974a5388ba294a54bc2b5152d22e615888b89b07134c00b46678cce) (q (ReplayFast.packedGroup 6 0xda451c4141814e07540a049df854e0b940a0c2a702820ab24eec6c70fe921e66598c0309c91d363a68878922323244888a2493b30344056488f8156223a37ac85d10b213dc43043378a5a14ac19b45838a6a1bd2052c42317e6160c58a80a493ab154c4e9c557109927463ea82bd0fed26c615e8956934f2074344881e92eb31e40ff492d95fe24b41b18afc92230d7c513490f92ea24b22c1c1151365143e2878582921732e444e4381870213aa1c2c38518bd23be3c584650f111cae477872a905b20b4485836b06da2afa485c90f06ce242a416c82d122126961fe8536932711dc2398b748de31bc43cc497595fe0da457b494d8dbe21fc1af8962928732cc6a68c9c927f0f141dd893e92730da41b18abc923704f45df48ab93ba274445549198972131237dc6fb123522960d8822d1749228e48c88ea8df3228c37c8b17114923d66a98aab186123be47788f506d62a4a477c36d06ce23ba48dcae5146a248248cca8306c62a1a03ec93900fa250a274c4e709d201a42d648f7848a0bdc0ea8d9c91c723dc6b588e3036e295a47bca7d19ba2932463c8e314de0d8c535485782c62dda416cac115951cae47b8a9506d22a7a2efc4c30cd502ce05985de8e3f1c7c3954821812e029c0b3479f8d921e4a3cac1eb134d1cae47a88ef06b623c238fc71f06d20d8c548471f94f22a62388c90b06b624320aac0b902a91be61b4835f13a919ae6ba866b0df2247a37dc6fb123e0d8448d46fb86ca276237ac533066d1bc63c283730f29111622d84448cd72b5c1ad89188a731f643c781a110ad0a0e5328282882b325c41642c788b21ec215cc53b0a72216a148c54713a5047e20f866b143d00fe08f803f0fb1047e08f8291084600fc15c82c716650ae6148811f007e1054221879f0aaa0ae220ac291007e105408f42b985722f1437d8820882b0acc37a8821057213b459787cc858f264c6f342b991621f7208fc11f007e378208fc03f0faa00fc2aa811f057229cc68a42b9807e13bc3d0411f807e29cc01f82b90f82154434e86290d3619b434985d903ae0e4c37886f302a62e1c34f87c7092e0bcc106813508c60eec1ef8c050c3216d4639810f19e2047c3e942b9807e1f3c2aa803f0f9a13b401f89751789047e65782c6807f00fc630811f03261e3a08fc03f0f720ae455b853d007e047c2a6869d0c521a4c2ec8c61031e0ae44288b8711160adc11882b3040a01ac03b8c73021e353c4a78533068a1312191c3ed0a8a105215cc53d023e153434886110d262e3401f825305721e3c42b8b2914120adc50b42b9823e00fc630818f0a7a21444458b3504620a2c3c781ad11ba076615985e70409047e3fd803f83b20c8c14882b9088614f42a6869d0c521554388811f178a13bc3da803f0f79047e22b8855023e3482388c54d0d3a18a434d866d0aaa15142c38711178a13bc6f689a50f691c4622685731bae11fc6c142b983b20ae419146e9802e0fb44d844cf8566133c2eec06700c6080a15cc2b3165e14f42a68691164e0ae438f8c61031e213c26785dd10a9133e159854518720b7c4ef8bfd188602b215cc2b303ae14f42a6869d0c521a4c2ec84cf18ea054c1798d2104621cac630818f03fe081442d881f03620ae40d081b905161b4e2f388ea899f0acc29e854d0d3a18a416f815305da0bcc15b8231196a253403a82050953063c630432383b20a44191844312ae32342aa82f50f49110e211845f1b72264c432815f18820de2191c1d905662cbc29e832309521ffc2a68691164e1fd43fb844313c912a6254853d0ff21ddc2a684b3099d12a627a88c7056e14f43fc87770a9a06846dd869086470acc0ec845d05e214f42a68691164e1ffc22e83ed08860c8c36944439b0e1ffa191c4631b06110a0ecc7110522076429e83230a9a1a4c3488b27199a108c2aa8c4b056e2de40a584a9089a344c41084ef09da1ba2666cc97106e17744184b4f896613dc4df471186460a440ec853d0a9a1a443088693171a1c4464b8837199a1e0a388c53d0a9a1a7431482b318960adc17582311a1e2082359cbf308de005a267c6b30d310c8e2f285550a7a2f1427687f083b3155429e854d0d321a4433987331a2613b463082530c221554388878310622d3c0c884b303b2133c1918bf6999b0af45944c638f7a1cc43c94b4f906206843c14b318bce31741024adb8aaa3332148c2910ebd27a60a589e8942f312c42f42918e8e1554148841d0a7a285c3a4854d0d261a44593874509de2f1422684ef0aaa2cc41ec8c630eb62b6c3b1868108c62192473c53d11cd285e50b853d0a9a1a4c64b8ab70ea9285e50b829185221d7a529c34514a50a461488746965314f445484d90366256a3a0cb4f002d0a4614887490a7a152c34c86730e821d7425989bf165213d45958762852305a429e854b0d3219cc1488425145a1d7439f84b3034213344df8a890e9a13d42ce8b929bdf1674116851a9b9b06dc6e64da988ae34526bec587191d1e7e27784ed0f3d33362778c6299170b646be4a2f818636a2236c3bb08d9061e0bd8186885f0acc217458988ee28ba171c58905c5259e02e89668b4b15542d248c5918a139a300c0b70c010e8e22c83a28cd3113c3344893841e224a450c0a71141313e0948c4e88db04a42364c89999a322246ccded0f751d9e46c876692a7) (ReplayFast.packedGroup 6 0x1e22323c249035a238c46e828f02022f3415b82cf12b6068442d44e984921e0c3aa883111c623740d084e88bd709243c785390ebe238c46e84e992b6040434043a1823e25e400a83a108b20e842a58693171a13a42f587310f162b6c3c745eb992e1ee2274c54b10661a542f5411f92f2152c34980151aa6029408f83a108b22e34458834d18c50e863c184e90f61047e4bc854b0d262e3400a8d53014a191c19c84b51152094c34886110ab620ec27481910f621edc3d486ed0e8a0cec0d084f504d6139406e83710db21ed41ee811f023a0e8236ccd53166a2db425a84f509ca2aac015816111f1143e25a858f0a0a2884272824901c61fb4167850e8d070584340c2b7179917ae2d0897f0bd627d22b6c1a1032601b44be44e98a7a344439844d98a0a2e92268c54d0d262e3439888470f9e14945e2434d859e272a19dc1a10d22184434c867309a20d345fb41e1971e1cc20d9c1931301068e0ad885681bf058c61a4015807e12d46a9801501be05cc1598d5314f21c020b9c2b3039e23120b6c0a51aa5037e01f8d53002a02960b6802f1af5005601f8c7f014a208c01f8d53014a00542b981730fc6037c0f0886a81bf005401f8d53014a05cc452828b13fa1a4c348869d0cb22c9c314833b1272068c52f8a8901be06cc62e8ab8834722940d18d53068e0d1425a8c7f09b2237456485191586145c10e848705ca32745d28bd514860e944ee856512760a74519899f0ad211944e38a8d04ca1f5226cc5730bd2316c4ff8961021e13620d1cad91706068c46e44d989b213d464e8371116a15a421989dc89b32c9c2b689dd0d06274219dc7930eee1dc4477868082e712d45d18505193a0e9417882971395005601f80a5096a31fc2c6845f0676005420e88651b7213a4231851b09ea1124023c71d0ec5005601f80a5096a354c1a3834518fe24ec52b858d1636117c452828b002a011c52f8a8909d206cc55c4047808e2e0c26c8940808f23742118054802b029422f803f072622941458d53096a011c52f8a891b7213a40b98b130029011e01f8d53014a0cec3f1854b0d261e4c34a8a15127a17641a3834518fe2cbc25a893b14ae1b742c68b1b0516011c64e8ba50a360e9c14e8b8312c113661fe88a6808f354c25a8c7f09ea011c231894102962c4c5a384e3089213641f88a331bc911260ac815f18690cee60a803e814b00fc25a8d5310f222941458c7f0676107459a8b6d014a1b6439284491bda29cc0c98c60889336c422d84e9089200ac46e47259baa20ec458879289d3163410e8dbe814b0cec01f8d5309d21f8c052886b0e6607866f6895714e622c463082bd03c1029601f8d5309d2275443b8b6d1a3e12d443c88a5051631fc2c681b9154630c439e80a51baa22c43ba40a591ba015462d80cb014a1796152896089d314142c381b8867700fc6a98b3516da1efc3f1854b0d3a18a419d84e90b46179439986c9127117961458d5318fe36c422d8449005617922d1cdd50f3d13a619d803f1aa60a2c59a87bf0fc6152c34e86290d222c9c5b688a50b4620ec3b784e90056237428c87248edf00fc6a987bf0fc6152c41d85a30d3a18a43488b270a2a1c9649c8dd10e4a1e8427887cc8b470cec01f8d5305162cd45b68c7f1b62116c224802b0b4617966d888a511ba145c2f245a3807e354c19d845b0b1a1efc3f1854b0d2617643b785a308de108c25245a3807e36c42d185e5974a0a742cd45a39b62116c14584f5008e118c2cd887d021e0a740a584d98ab604840ee87448893168c5558025053a112219dc03f1aa60a2c3df8d1f114a0cec399846109b220ec43b88dd0056179243bc5190a2e06e22f2c03f1aa62db459a8d1f114a0a2c55588f5193a145c28a88dd0aca316c065829d12c10cee01f8d5305161efc5b68d1f096a21e44528c7f0b1a06e428385171a8e1cf443b88dd00aa029412885e50676136243bcdd509b11cf601f84b51aa616340dc85071a8e30c428b828b0f7e2db468f8879114a31fc39e80a5054a20ec46e8c5b0196258241dc78309e21daa39ec05511ba1e0c278873c814b163405285890846158c6178c348f7f14142c38c6703711cfe51680df0e7d136651886c90aae21dc41d806d0f7d07860f084d8802b267400a8ab894df118c21b8a6e94f3145428c8c9d19620812537c71d09ea3272535c69703e2361a52ccc811a9d295e4528ca084e708941394a4d98ba2c8462d49398ffe1ef4407885492432b0c28d476980fe287449c41b9993a146c5618d468147028c3b440df9242297c0da81b915122ae428b80de949716446e247758eea1dbc68945e58c2a22c43488cd11baa2ccc2f286111411290e5b48a588ccf04cc33349ef992627ba520c0550ac6308c1d94a3b81fa106a486c78500da1db2478c1a511e206cc4864a398a0a2e4a1bec37d015905062f9814101b120063f9880306e6200251ac02d197d28862828302942b114c3c44939987a146a388ca4b12721c424f0c3ed11ad25560078078882b105429d8cd0882b31dc2a582fb85f6105434948d594862a844aa89e1159a2bb45804219948228ec50a8a2104322352287c3891852143a3b4c6c918ee14ec3b44a1f88ea108c43145ad986a139a2d1c6dd070e168a274c4e900ce16b46cd86dc942f28746d648698aa6155c434493d93aa1682466c8cd127a))))) (q (q (q (ReplayFast.packedGroup 6 0xe8622984348633157c18c433581822cda194c24912dd0c8e04d8dc68627307454b82cf03922f345348b7d0a161c1217dc2cf19460ac42c5854518720b4c16f831316ea0a3c0ae831485ab358c642838885730a2416481e28373107c22a416d80ca01a42234169816e16f2051c4f5174101c611a888a802b01c420e80a3056600540b4816d05e2118447e8d0282db05a405180710282005415c854d0d3a18a468180eb07ee0adc20e82b312ae364417684c502962cc40834169802a27dc59a80a305661e1c038841d002a15240a081690526167c15b87490ec61ac44f48bc882d3028c1598db102da01c420e8141002a03ac1fb8d91056e1314598810702960bec19182ed1792189434a854d0a760cd4276887080e3028c1598015037201c42c382f109161182038c14100e206e40b48b3501460acc0b68787052600542a4859f056e10945028a2d0d121d7427b874a837301c40a080a305660a4c00a8db11afe028c1598db1166a01c40b6878702820a4c17d8323056636c42c680150a920954664889714b20adc0f88231040a285c28d83071b4e370427a83d311ba19ac34b878082db05b40514071814600541fb82db05aa1ccc0dc83a1028206e405182d5064600541fb82b700e20ca21fbc2b304810ca62ac85510d3a18a43998b8710aa213c417885111362112038c01505660954664824115ea0adc16c84b703e233cc1188d9f040a07fc64980710546303c23e8c9a86471fc427687fa85ab005416a81410aa21a743148015084603ac2c681b901460acc16884c516622db4083856502960564581849b12e608145eb82311a9e0bcc15b8a6b0ffd06e600a8d53014612d463f82b3028229e459a8d6510f22cc42b281b908c2331c1f68dc3195611f45378cd517fa13ac10281cb16fa1e4c3ff885502a6230a0dcc0eb149e108c24d810681470ca419181b9028200546818733084a20cc45880a30b0e0fda051c1690e9a028a194c1b90d66005441989f705f50c8e0dc845910661ccc59a8329002a0b840ea85870a8e29ec07583f7083a23f46c884c514320c8c29a8dda87ef0fdc245c47f0d951166194801505ab151c16a8a1e87ef25fc68a42fb907a0ae42a682fb17890ca60dc83290e660ae441983f686530ca40dc8141002a163407582d1084613145268459020e293c6288473176d0fde4fa8bc4874335a44fa8c7686530ca400a8b35098a14cc4c882251812306c28d8561054d0ca600a8549074200ac12a832887430e844c381b902820054245841d0aa21a74314883307ed122e075810715b237240d58bf9132214d44f343a18b1a06e40a0801508b2108c52789e7087a0e8222ccbf9180624821d0c42313ce14d46a58990837305040dc83a102d2354c02a82931a06109439f43a1802a0e8416d83a10372050400a82b7096a095457a845905721c944ab848b11b1116639985510d3a1a54314893d107637444ac8d3502a61ed220bc54718f90fde39986c91272168a0dcc3f70372005416d82b71aa6050420b8dad09ea1a5c3b141b9802a09546a98987028206e220bc51710ee2e9414b8db08373163425a8c7f01d62bd444e8423037200ac224810687ef050400a83a11aa6261c25a82931aca219a1d0c4b5002a09546a989871aca26420d2c1a511e2237a135ccbb110e089413543738512226219dc23b04d722dc13e4141828209240a0826b002a32ec59a88bc832312ac1fb84ae82830504135819100290c8e20b89bc832315241588191040a32ec0e68d770562332c16482550f0e167c52c828713de01c45d78bcc832315244438cbb05620b2412a865b04760a2414388b707da22340ea882113b505060a08015098a14cc0c842d181d6108c6c841918b220ac41648a4b06220ac41398190828309ac00a82d1142e31a454b84bf04d600541918549130e095429b82b102810c8e1588db0850b163c0ae828484d722b41358461002a12d4163c25515e90a1661a851a84d712d459a8d65002a0ac4525819184aa0b24443811f916e0a1200ac979023e2ccc3e680150fb215545304015823e1f343b88b3312f200546a980a51a3e1f1c3d084f1032601b445888750fba346c28787d4823f0054135811f089a2d84399411f858e064419d82c7002a09ac54b830704920ad40c8811f166a06b446e828f064622c41b98836864710745b18a4902c203d4191846086e7216c42f886b034236c442685bb06e623ca163c19112f2153434982c70f06325c3c742c792f2153434886110d3219cc00a826b152e0c1c1248191023e2cd40d688dd051e0b1c27688071062107c5a7882f13da20da163c53916e61a0c4ad426b92f209ac6ea81e1058d09ae0c8883304d60cee473878e84d700542c78b35035a047c0c88833116209ac4bc833b09a2236219dc9ed002909ae3b4826a83232cd40d680151aa6029468f8191067609ac30a88b10d2637546ee82c684d71e4c1358836867712d42c7850509ca038c5f2426b8f7a15b442d4191802a354c052811f04a625e441d854d0d261a445c68611108e22a43a287b711b21bb43d4819103420cec13580dd0db1047e4bc8b35035a00542a586910c220e8454b8307023e1164274411f802a0e8460e81bf152e0c1c15a811f12f2152c34886110d2619dc59a81ad0bd613a42aa84ed1b5222c4323878d0f1612cc6d884dd06e6) (q (ReplayFast.packedGroup 6 0x7a42d0869d0b631b3c6ad45a18c5204745e84591856232322b4c2b30b21120e4cc8c570e12198c06d43f7839208021edc4f10b410b8e2a1853f0fcd09de241874c83cb13142ff84b71a99068e0f282bb1785008e0d1886507ee005426188650b1a129c25283f7002a3654390818f08b617fc6a684190046057c1f78c610eaa1d1c1cc82771859008e25388650b1a12942b183f7002a365417185ff08b610646a6802300220f4c390818f19d20f6c1cc8c610eaa218c3e643db8a2e066c1ed8c070892037c14942e3801600741a48d4d0bfd068e38588650b1a129440383f7094e15a426984ed05c600fc0d185b085c71634252845b07ee219400a8807094e15a426984ed0b621434285829103460b8c5be838d16320a4c26183988b631134458881e8ad3206c224874e87ef1634252845b109616342528865094e1d8466c876102be1134394883508922ddc42e886107ee216218bc791062e064c3dd455d887e2f72294c05f1875120e1b6836515f50d8e578892506c62ba221ac15d0e110e8e10d83c917d615a430e437d8b1e095444382c9056212d41be84e50a2e0c5409b8af5143204521beccbb09c631142c782b10aca221c21c843503a6095434782c906fa050c2c782b10aca221c21c8c4501c632ec27181d304aa1a3c164837d01520e241d28d531286146c4438439116e0b245cb82110d6d0df625a825506fa1a0c055438f8aba248c5e24173896a073c6a981731ac20292133c54104ce184c343433984a606842418730863b20dc0f14317918e23841b6836111bd0a160658c5a82f705ec00a88110a220dc418b8339050a0e8c3d643179aa6131425b8cf2850b0c9c0528cf2832b06644a9417b8982063c2888783063a1dfc4088285032a16c40718cf302f602ac22d88ad03cf1b643f7419584aa14440ca87ad0db2079c29487ee850b0c743c188250efe20ac0c780690f92164c12981a1115201b43068607178219cc30881bb169e282411888290fde163c45682b1062a10e418b8abb02ae0a1218ec5110f060794349838f0b6236f418e867e8b631634261819705661a246e285b11aa201b21c7c78303ca1a4c3c18817171a063c288867f04be09440ca831d8f5213c440341959a9e2e240ca801683cb153430a853b104d02ae03680e317ba0e240548cb3015622dc06c8ca8815719244a4406d8f0632cc03487ed0dee063c26184c103ca16ec5cc88e9071e0e24055809901520ed41e785a70b5a06fc32482a904a20c74036866b0f3a23b43d7406d879e32cc335806d04620c0c440858d10ad01b6036877b0f8a20343688812863b0a2c1818cf5129a258c30f86b30dbe21fc05e831d18ca35cc264839b12da045c4bd45bb90ce0a2c41b85ba90cf079437b81e3007e219c177882290d3145c0f58ba490cf07940f1803f0f06025c04a8099071200843bac2b3039e19ea0f2c6f709861e0c65981e501320e241c680e3049620dc0f181d70eea0c1c41147758cd61f2441587ef057a1dd241bc28f051605745e641e58dee1304261818f0f061fb465980690b4e0bbc41b8b99071e0e2405580a9079e16b40df864905520944433828b060608c467a873f03c9219e43485ea83cb1eb4408806d80da07922f5c66b0bd61eb241bc6f70b4e130c3c18cb30b760a2c33587c910561dfc3f78cb7104916ee2dd83290492138c18146f7953a354c05286f690630a3c3bf890d0e791bde54e8d531a8e026463483cf01520c9c61487ed196620c40068649055214d429786f7106e2204181858d0516215e6e48960906f14642b288bb08c1192604c80ab0ac20ac43244831813202ac4a78b05117d1fb62d88a9d1aa6351c0548b6d022916c626085b10fda008408a809505de208c0d3801690470acc6cb81cf0a2e08023f6c2d5071d16c65cc8aad0b620e223e7c199032e1b723dfc5530ec51ec649d82ae89d3116c21f84e910f9060629b818101ae00c23c1c9cb0f051e7e3cf84c518ba146a3cfcb3b0a351e0e468847f13751dd648b8acf15aa2ac45f18a7e8edf2f3415a83da8e43031c17744d1904a20ac27b882888a3327c2998d62870311441fb422f856610bc25a8d97039e1c841c08945127608bc64f8ce109a203644e740a38d261a4432c8b27014502d605a8d988d4f0edc1ca86a687c70d6c1f140b980922e0405c8a128e9b24a41b0892a8e972c746a7473f90fe1acc1b186de86bf265c444835f13291cf64cb888906c6266a2afc55f19f91c9654183c515151bb627185128db31eb4362c23513e51ad603b83b28d6725dc4b489ea86bb258c17f835d0dbd1a2611281ab1836025c6ef4683844a2994153407d80fa1ad212bc345068e12fc12b889c80fb01f41b18369160d1a0625c819709890f6e1ed8dde8ce3179c1d7465b84aa22720c3c1870355191e12c88828bd7079c40844db8ce2136a2dec4b30b49168e6568c9c8b3f12d4362417b82f63592135c2c904d5164622b87b48adb09545c4450f8a8e143a29cc25505b62e221bec5ad186a07441be84e4814f029c05485128a1f0b6c2cf44e9819e1c2226ec8b7021513460e789de814727940518d22885f0e0c6b1842f0a6236ca06fc15b01bd12ee010811488b3343438281e30d52141c0b18ce6882f0b6c20b4455856e2302229cc7f1045111e0108b6a886b163c4e6438189760e021fbc5551135) (ReplayFast.packedGroup 6 0x26140638a0f150e12440648a75000a168405a80b90b5e16cc2f18653145e2a3420c808d02aa0b9c1748a7f0af60cac4ff408b81162a040b480910132001404b811d141e31c453a867d11d6010454485a1150e361467c85a90b66075c0ef81db0c56194c5228a71165a31ec54684d309c63414542408b82d2024404c8005012e04745078c7114ea19f447585a1011633e20b4c0910132001404b811d141e31c453a867d11d6016c01a84630b422a1c0578393072e0e741cf839b150a2a041938c190aba134c4f88169151a0ef41078d850b5218fc337850109fe04b42b74169872600145438397150a0e6c5408c1909a6024404c8097023a283c6388a750cfa0f9c538820903b607142fa812f0c0101060b489850c920102119c33507c101060b48985150e010454180050132025c0488233141e31c418081f5067e130c540433f950e02bc1f183358c9e181469641f594ea29140fa8bd315490c060488099000a025c0208a8302d208cc5078c71130a2a1c1cd8a81066a2ee41804335872600140b48985150e0e5c542839b15020c9c2ae89f1183210ec0488099012e01045418233141e31c453a83b900760ff41ff8537136e138409586bd151908ce47580e1150d05a6543800500822a0c06288eb018e283c070c3ff01c226da05ac0c511d62a0c2d080af009216a4543806f975634b2020c3fb000b2a1c04c8a8b0082123454480051506012e2008d88800b025404b8099150e2a2c2478a0f16fa261406588eb019e29d42d0804b150a01bc1cd800515022a3410780b5180204be26188dc816b2a1c1cd8a8114ea022e0ef84c3148901be0258a85012a025c04c8a87091e283c5be898500b6032c4758035019e29d41dd85a100de075c0ef81db148a29c44988c7b151a134c10788930d5611a4332865080df025404b8099150e123c5078b7d130a032c47583bb0b4202bc67185ee80972a1c2478a0f019e29d404a809701322df44c280cb11d60eec2d08321009616e451b404b950e0e5c2d080af012e075c0ef81db148a29c463d84d319dd01065438a8b077616840378a830096261419a8a0f0196033c4758a7500822a141cb86b702d208cc3614041819623ac0678a7501162a1c1dd85a1015e00141f086c30c9a23742db85ef03ae076c3084005819e29d406588eb150e0eec2d0809907260e6c1f38a8114e20c9c1c584d3000a0cfc2fc400583b6082401d81c3198605c40028a450062010405a812f026627c406989b6866b016c01d8a870b420cd41a888eb019a29d4106820914fe29c415185fc87cf0e4c1cd8b9d064e2a021a8c129150e0eec2d080af01320d3c327866107c20e4c1cb839b150a2a042358d46869f168419fcbb91b09022e546808b14ea033c507803b0b422a1c19f86a10c9e192c1a7865f09fa11b21a7c5a10c0a0d4219fca0f00b62a1c2d083348117016c01d8a870b42083c51783350c9e283c5dc80cb0c39012e0378a831516012c5428321018a23ac5438a8b0b420cfc0458a80867f1a9c1ca864f0c620cfa045ca8501920314543808b0603130c0fac8eb11ba3552045c321150e0eec2d08d708097031c5078129019229d401d8a8707761684057804b0b5216cc5dc8bab0ca6366404583e1145e29c418d8393173a2a32025ca8707761684057804b07cd022e2d08a8707760d3a025c0c7141e00ec54383bb0b42193c3258605009615e4627404b819229d404c820d041e082453f8a8d14e2138c025838b0bc234f40fa8577140d012e0648a75041229c41078a8d018a23ac0258a8680df2a1c54583bb00de0c04542832d0116261406280c911d629d4107820908322a34538864f173a2ee4025c075074e24c454088dd0095022e545806f01160d4e32488ea81170c04542808b150e0eec2d080af06a616a42d9865f0ca6350a1a9c5a11b090c0654383bb0b420d4c327864d177219041808a75019203344c2861d9b0a23aa180ca87041a083c1048a7f151a29c43688301085618721a9c5a1150e02bc1f08397130a03241a98a7480df2a1c54583bb00de2614062841911d616840578cea8833168454380af07cd01be5438a8b07761684057805b00de26dc01b8133083101be02d8a8715160eec0578099012e02443478a0f019634644758a75006a1bdc5ab8d5713e229fc4758a750b422a1c0578d850b5616cc2db86530db201ba37bc5a1150e02bc32583e10db328bc1cd8a8d0da3300c54046b791d600d453a805b150e0eec2d080af072e05a41f081db0c9629c45ab8d5713e20a8c53f468f951604a402d8a8707761684057868f083319bc047864b084e0f841c9839708311a3e0a585a10e1a100c253441988322a122d0c68f0132168454383690cfa23aa347c67d11451a1e30f89848d0704744c2467d818a2614324c0cb0c3f0474507461d854627c2309cc03150518464988a708bfb04644f8406f80de076c2ddc2a314e116c61ff89b68b432fe454045918a2e005401f8869193a2b0c54d457382a61d6a2b4c41d11fa1d721f9c2e101590bc60cb819913dd07a622681e907e60bc46c543f387e615cc3998d5b0c2a1a44593846308a637ac48e867c87e715cc22683f31bd6360c25643f38ae61ccc22681e90706326429883f309d6337c1d883ad03a600bc64441e98ad219f40f486930b6107a633e8b230b22064c11a855b0bfa))) (q (ReplayFast.packedGroup 6 0x21603f806f150e009c540835b0772010450780c1002601a40028143015a081c1ff89b7024a239203fc04f150e009c540835b0772010450780c107262a2c247823280df013c543802715020d6c1dc8041141e03041c983cd06f62a2c24783e1022e192c4f88707116e26da029cb5b0351013e543802715020c1c4758b81008a16a2020ca87004e2a0400980450b522e0447580ff008101160138a8100262eac2e58d2d01c22a0a020c0450082001404580128083016c009800511d602c408d89f100820f2c19683fb08061c2454589b7040e04cc5d383c91a9a2a32020c8eb004e2a040098a831a3a01242d48bab0b9630dc0468725176a16c2013c01301aa03144c2401380822614029802700262a2c04289f11512001403d83a7150e2a041b3848d084219542e5819f022e013a029c01302122a2a009c08513e201044c28a89000a01fc1c983a707522a1c54080b700a623ac5c085ab0c5e045c5d48a0f150604f4009840d0215014e03f8041130a0e9c5408a8707262a24029806f1505013e4db804f141d014e03f8041130a02dc03b83a7075202144f8832d15022a245438367072601740028117141e04f400980f3136e00dc09580531a9a29d44498a8c816f01044c2807f074e2a045438393000a01e45448367004e23ac5c085ab0c5e0d0a03fc041130a001403f80b7150202144f88041130a00140eb80b90022009c01689a911d629142698117141e339410381cb14e205d40e185f91772030e5c08a86817301044c2800500f502de02080d5130901be0378ba8810b01044c28069000a021454583cd028602b40d3800d0042035c03c893517122d246934085808226145438109151212341dd830707260e9c5408367010a0f843278631068502165438a89008226141b88109060e0e9c5408367072617a424683bb021e021404180c10186283c53a810d03de17b44db8a71148a05d433386ad0741010630f8041016e0424545843f11d62a2405c8a8306ca04f41e680b1150e03645d88b5d024e26da05cc0b702122a2c09e800519ca0f34034832d023627c421f8b6701b204545d8800d01ae074408582cd090502de08c812f079601ac0028a87023627c409b810d0e1226dc05b8a8b1a762d9c21f8d6f167e2d5416e8486816f02dc1dd80b8825f001462d411995122a0c5438361023104b6544800501e62eb40158cd7150104665418a89150e02dc08d89f1021a26dc093812d1516123408c412d887e0f3421e8b5c824f0ee4002848902322a2c672849f0936081c47281310aca0a6453f411987721c1c5fd410d826e2ec45a58b4101a625cc6524109951223ac6808a8681e32fb402440e187f62a2c05ac403016903560028c54818b32cc54380c501aa23aa062c11d141e01041938a83018a02dc02485b30ca616a407089b7027e0ffc54583f90076016c034800501ee03c408483cf015a339c1038d5714fd042654180b7009216a401d805b151a042453f821b1aad042625f827a81c31b045ac83b917c2067c4f88a8b17ea157206accb1130a02dc062832715060ee4002802b175a035407080f30c3d03865418069000a26dc20988db02120f34672820711ca333c09889f114fe24d46698ce709cd0356610861e818b2a0c1b088a3151224dc61086868173016c0028133174e081c384861e816b067c4db40b387260e5c1a4802f1309022e07f805681132e045f486a680df01bc3164033800a00cc5408403177a00245418c23148a29d44c281df0111011661189848083046c4f84005800a27c4020811b1309010600289f1018e045c5074005950e010454583bb000a0a8453f82a5026a29c40228985018a032406388eb14ea283c5c2848f05d2178c0aa4045800a0a8453f82a514e201045458135150e0eec057804514ea03344758035069e0f1a022c005054a29c402f82a114fe084c0208a8b026a08c40ed8353150e010454583bb000a14cc29785350b4202bc02280351a56363c2da88dd150a0e6c0c08a8080832a1c0208a810cfa23ac5c085a91756172c6968a83081a26dc05a8bef14fd01065438041077a0ee43098a8c80830014543804101162a241fd83ff150626dc33e88eb0d822d64059408b8cfa1074020800511d6022c05c89b704f2035408640b9950e10740458a0f016a1754329830a816b02cc002408b800a168404c8095012e2df44c28d850b522eac2e5808b136e02ce5f082a113e1022e00285330b422a1c04c827901aa10346238a8302ba36bc5d989ff0bf60c6c542829f0a9e359a020c0050a6614bc29a85a1150e026404b809114fe01044c2808b141e032c63888eb14ea0834059812d026227c44db840d150636142d48bab1b5e2ecc18d8a850aba06041c981f4816723ac02d85a1015e04bc2e1408b94fe1684057814b024e022c47580cd14ea0c3c10680b315120fec1ff8a8311ca26da059c08b11d6033453a82e9041a049c02089850b422a1c248805b0dfa02ca045c1270082261402d80050b4202bc01a8d410b5219bc1098119054a27c2020c5a1150e02bc06280c9018e23ac53a8a0f05d2049c04580411511022e1fd80e1150501062488bbb1a81001654380050116261405a8a8100820ef41dc83b7151a2a0c542840708160e9c6994041811626140208a890cfa23ac0638a0f150e124462440b580822a2433e88eb0116) (q (ReplayFast.packedGroup 6 0x2240458bfd03fe294c3e740b190b2028427b8798814320140a9886e811b1dfc3588780811711740188c5e811300c422e85870b1a2b9c34582b313c601d40e48c5f015901a61598c6b0a6a36040124031856611742b2837b011201a4018848117f900c6045837f011210fc034845d056602340bf86dd00621ad2046c2b3040a378c03b81cd0db9022e044837f087e01a4159800d04ba2c54380858f0b0e191c694408988ba05b421786e8810b114c3ef407f896a358c0cb819919060e1c36e406f85b609546d0405383420012028cac315922ffa024cb9b1249011642980490faa01143da8c61031e05cc028885300921f5429e854d0d3219cc42a8851109e2d3c3c5405180921f5442984a90092214c02287b502e60c4c01f404f979a078c147815d05a5012642980450f6a07a402788510aaa0acc02488550a8e0b6c3ac8735021e06fc0288bc51a2a1a9428f85210a7619742d284f50ad21614643884480a301143da82b30e6a073416d854704aa2144276882f1afa272422e8c0914b101260248255008a1ed4159804f10a2214c30a86990ce6213c27b84cd0d2e067415b854904820a4c13f404f90a601143da85390ada215415b869709ea365a024c0450f6a0ae43ad4045809e215402287f703d2214c02488b109de0df4428404f808a1fdc1a680450fee075c45c804f0faa34242a38c8b1aee11fc08a404f808a1fdc13082fa808b0114024c7d510a614f40f0878a808b01144288853082e215430a80490d322f0442982550d2e0adc3c58235147e06744c8875a80930124022885109e220bc429826103d213d464e859f06e2211420b88550c2a1a4c34e86590c52270c17582f30746045c219404990a6011442881e91162105c42a40458aaa13bc0f48853178a14ec427404188be0052013c53b05c5001602088eb000a2a040138369150d009e0138a8b000a2a0402088eb0066011405a8b590b5e030a022c0051502004c5428045072a2a1a022c00515021d3c020810b01ce03a40098a85004e2a2c1e0831f067a18b43158375141a109c08a89f0804f0014540804111d600cc20683fb02162a241b5874e800b010447580350066009c5078013150a01840028c03151a0f0c54380bd008a0fec2018a8b136e02d409985cd0b9e244c6a285290b6e081c1078a7f14e229d417e824f03ae07bc51b8984808b2a1c0098a850066300c54683c3008223ac544836d00922a2c2468044809301040248033004e283c002813d081a042c0b34049891201044758a87017a004c542803318062a341e1804907a22a2c6248a89009e2d0c69280b4809f2a1c0098a8500660c94059404997f200ca020c12f1502004c5428a87072a010454483670ce2201a020c027141e0014045403380822a0c0138a0f00262a145438033168223ac45180bd01e100ce5438027141e01045418489009203cc019812c80932a1c0098a8515060efc47588a3008b009c5078013150a02f40448049150216cc32983e107260e5c58189848083011402089b700262a1454180531766013c2e68641052a109c0378a8b085627c40138a0f026e0454006805100fd01be5418013150a0c841df89b70082014c1aa804f0b9a19041bb84b309a60a5421385d30c362ecc0138a0f000a04f4037800714e202140438a7f011a27c408a800d00420ac44a2408d85ce13d40098a8510f610b4612854304c61a32043c3d50af62972037ca8300262a1419083bf136e01040298355009e1734320837709660a542e9861b1766011401d8061000a21ec54684d709f2131c26a84f70b4e29142cb817700de10a44f84085804e283c09e8005010901be0138a0f027a00141518a7f026201bc042c16b093a01fe5438361151101be17382c4809f004c5428a83136e010419083bf008a00ec0308005033e2f845f78a8b13e229fc2d38a45009e0ddc321859902ea16ea027c00500ca2d24009804e80a7004c5428321077e001431a86390c822d641bb819f17c22fbc54589f114fe01945a4804f8546135a022c9b71506004c54288eb11462ecc31c863b16b216cc0438bb480832a1c1c98013150a009c5078397072a26145818a80804f001408e8985008a2a04013839318d1009e08e8985004e00d43694027804e2a1c0608013150a0f040948061009e18dc5ec85f7022e27c4029804100dd014e0228a81150e03040098a85004e0f040948061064a014c037cba7136d014e002811d130a0114540802f00f2075c03180d3116e1b744a982a302e20704538404f823a26140228a81009e26dc029804118062a34107821514ea02845384041823a26145438a8300de228c1b08041184501be0098a85064218146d78a8680a7009c543848f0182004c542864f1685013e0138a87091e03040098a8507820f9467f864e808b04744c28027150e123c0098a8501121b4a020c0fb1511009e0098a85004e0edc5434027804e2a245438491008231244754041823a0102013ca8b07f6009c08e88a30083179c4c2402795160fec5418013150a0ffc5d98053136d004e0208a0f0d06013c5438041141e004c545848f077603041c98045182d004e0138a8307f6004a013c041141e013c5438393004e2a0404289f100ba048c046807f00de01a40028207015a052453f821b042608345468a7509c607bc4aa81d4811b0d6c1dc803b0b7d) (ReplayFast.packedGroup 6 0x23401789010566011a046c02f060a011e2c6856500821d82017c58d0a36011c01788ac8097027404f8512808f163428d8013005a1d844fb803e805b004c50b80a702c9004e2c68c7f002600b4025851b19f613d4224808d10ca118c0238760811b1634009804b0a36117c046802d01262c4c1d884e30706130c25a887918fe037c2248b1b179e1afc67d841d05261d843a787630e8a1cf40ee83d90d91024e016801308be16342b284b5098a2f7c59f408d8b1a004c22f8c8e80970234016801308be0c3425a858d16362e0a016c02d096a1634009845f0aca012c0fd85ed019213141a38078811b004c22f858d0aca12d40f68cec8097004c59f8013068a0d1c25a845f18fe24ec025402d802625042c68db7096a2c6c22f856518fe2f3c016842308ee29044ec402d8026117c2c68565096a00b426283a709d60a6c025402d802616344a08db708be15942618b3f03fa00b451e407b893217fc40e40698efe14440f388108063130c015c2930cd5004e0098ac5096a004c10e802b08b6166c1c284e88057004c01584b50b1a00c46428def010202ac56187ed05fa0bdc4b04031896a0e246a380e310d21312009c4b50b1a2f3c009803100d20e2400880e300f6208a034c4b518fe36c42cd8111053a16b2018c0310b1a004c65984b5179e00ac60a8097012a36b46f784f509c6013403683891a8e1fb415b89ff047a038c262845904a2208c0c7828f060e108c08385ff01ba01a442c87c905c62712034c7e30d2e09a43e5404d88b611bc25540318b1a004c65984b5179e30ac0158c150062058c063815f019637bc4ff828b1b4601342ef817a8063163465984b5179e31fc28d850909c6339c3848ce50cc6291c1574013993a31fc0188c3508ee163425a8d63010200ac27581b1179e30542c48023051e015c20e806910fa004c00a84c511ba21e441840138abe06c42f2801280d30a3c04084b509d606c40df814b02b601340c784c317321efc1cc83590bd619ac3f187eb0f4e1dec11a88ca806312d46b180810b1a00ac27581b1193a2f3c63f80310ac60ac414d828b009611240268d9509862e641cc83590cd6201a026c081096a00542628879050a2374418404b8b1a21f40c889a5095d00c604a84b51ac6020464e802b112a00bc018828b009225cc4b04049801a0084556816e806331fc25a8c15005616345e78bf309d6074c64e8895005e358c04080d1006202bc04a84891aba275c151829f0e860a3c07c8103009a036c01186dd08160c6c36f86b305fe0ee41b0863280630254296853507de37a44538d3113ad00ae25a8c7f0b1a0df412a85490a6e26e457a82d5010200c461584eb193a074c112851712162c2c14b8dc1112a00bc068802b00521312018cac3179d00be250849b0045004e261858d0846012c28d828d126219ac00283991679003e01880490ac2114c0468013001e09542f9806908ba00bc1d640738a922c2a009c031005e11740468073012601242c6802f011a0044007858f0062158400b89350be614cc009407380e60eca009c0130989023601780491ab201242c685870b1e158401880bc805f02e422e84ad018600c4024858d08ba02e4049868b005e031c2f485610a2a146405b834b0b0e163c2318a53128a32241f681d3030605f40c483fd081e152401f808d018a238c46a80b10431031653989b110d5023601f808d11b229cc435895704ee26bc3bf408d91c624b404640c3806201242c6845d0172024c345802f0b0e2b9c2c789ff14a612fc57c40b98092163401885870b1e15841c18347017902de1a380b71716005c22e84ad016f02dc02485190062163422e858715ce163c2b080b913c6024c04c8c130226294c36e84bd08ba158405c89e301260264609811307da07a4573893b0dba2fe40618945047605f40c481a50a9200fc42c87790f361db43cc818b0ee5030e22e809313fe12e457a40b7809200c42c6845d0b0e2b9c2c785610bd20ec41c180b7002d02f600b80b988ba2b9c05bc3ed09020e0c1bf8935127624244e0404988ba01242b280b7098631b205bc0b708ba012401888ad08a613041638013807e164c05c828b10b202f40d08012816f00c40248453173202dc2cd8935002d02de26185d0816b37044a3404988a611744568031016a01242e0803f10b20a2c21f80b7017202f40d08def000902f601f87c30fca1e8c3f0823502a62b6c39640b9807e1e4205bc45d08e2022a024c45d115a02d401f895d0516216402480b90a6214ac25b80b7030a295400280bd0f2102e622e88ad007e257442c828b098a0d141a38a5501721e4405e8005036206bc115809d0f6102f60da8a5a817308b428b800514a21e42024c0b508ba22b401f895d10b20a2c01880b91a16294c52a8def017a13141a38285162624ec02485fb0f621a2c1bd83330aea14da05ec8ad016e12fc02485e7076502e605a845d115a0a2c05c8503076629343b240b988ba22b401f80310bd2140c6488c1119660e9c262866b016e134449240b78bf6165205ac0b504aa12fc57a40b594a611746858565006231b4262891907660dec00b89350a56322c05a80970112075466040b59b8202b42ca8bf1128d02ce02281530f49022e1d88093011303245904069887e005a018c45d0566159422e82b30062278c2c3858d15ce1a2c03b80690226)))) (q (q (ReplayFast.packedGroup 6 0x1fc0b9401d85260a0a009c00f0e8100462c58d5e80130024011858d00990026008801300560054260802f0012007401f8015006201060cb819900670954664889c803b00242c68013004600ac0088015005e00745b78030803b008c0098011005600bc00480310d52007414740319072217c41988b08013004c2c68023001200cc015402f802200ac00a84c1002600bc2aa80410aaa00540c788ff09da00c412a88330e26065c0cc889c8083156c20a402f8012008c01740338d9600fc6af82cf110900c630487cc80570024011802b094d00be20e84a6803b00245bd401b8cd61d3a00cc4c30b061f3a005c25514b100260058009132622b401180130b1a158c18a80870a350026017847708e611d400580190026163400d8ac700620024011801d095e00cc2618b9906b201ea019c5630026004459a88bd013e08844fc84470cf500761fd842305260d8c3a840098046163406680090f3e2ffc00e401b8b1a004c23a847308ee008c28d8a17180e006c2d38c5b00ae131400ec4230f5614cc49784ae8037002c00c80110036005400e898300d1007600880150b1a146c00e8c03062e00ae2118760803b07941fd84230055006e23a84730022004c00580190b1a1da441e84770046063c5568b99008204541ac873e803311d4239847700262ff450b847308ee2ff415980110b1a02b440c8dde801700bc00884630b1a006c0058019003a024423a8b3900660acc2b2849906921ca45a9871d0bfe1c3a019c013002226ec23a80330e2a002c41e801b00ca066c00a87370e761c64023873880670244033832900c6002c00d819b02821cbc38c87390dca06cc377402f805e13d42c6851b08ea002c00d8011002600cc00a8bcb007e332458640338e6e1cec27b8738805f13d40178031009611cc23b8bfd00f2216400880131376008c244808b00660fec2068a5517f236444a8403389ea00cc2648ae3144e2b84588808d1001022e008808a811b01840608c3d132e0e5c420871709f20534533407989ea012c1458293084601e2045c21f030d01e6011858d01d60b443cf81068097264c0174031806211dc2398bfc8063004400a8b3b146a012c2618b9914aa2cac009803f002226ec01180310526108c626404b802200545cc8a55009609341228b3b002626ec01184c300f2113424c85ff0576022c0a3810711621d4a045c473015901e6008801509862cec51a8013061200c2025c47908f62dd2017c4f51b590046011845f16fe0042016c7d70f1a1cc43db401188be16342b28013004625042c6845f0566022c0168089079a01e4008804d072100b6011858d1282004c02683788047163401784c30046117c59f8bdf0ac9008e0178d9500261634016856308b6128424d80230a361e54025808d0afa3034297854702760a2c26e82ac811b012c017858d005a128424d80230a36004c3ca845b0ac61304046828b05260564049826d04ea36941564093809600b401784c30942163424d80230a360234149828b161e306c10888fa811b012c01784c30b1a00b4250849b0046146c60d80130f2a08c4390845b011a05640498859013a027e2b182a7055609744b9409d856e02c400b83988127004c01784c31b2a00b422d84a10e42163424d80230a36306c025808d019e1e5401f809319b6095426e8b648127004c025803f005e130c016845b09421c842c6849b0046146c60d8a11011b033c4cc816502760e3409c839904fa00fc3ab404b8b1a00b4250849b0046146c00981610e0a0bf46068761089a1d8c48a8744805b22b40164031873219ac15d88091162204a016c58d191e00bc2c6804b0a36302c6ca84c3002600b42858c1f17322b7c5ef8d4d011a0a4c01883991022143c01f408d8a1a142c0a5815f02b201443848b770a221b5415d86ff0dce111438a8906805b1634025851b005e3654261818f002600b45cc8d4d00a2144402040518bfe04043354041808201a2025c02f0b1a15940fb804b094a108c480404b80961274017858d00261e542b281f718a2033c2b281f715862b245868517155a2e6408a8359016a1644049404b97e600bc2c680130aca07dc5618ade808336f40d1402f805e05840ac815f00261634244808d0096027428d8231013e1294432856308b6010454e885900a217745fe83b507ae0d2c05b80b901ea1bd44928af118922bca05ccbd7168a13146348b6d040604540df8d4f056e02c437a80b90a7e218205cc0b910e61ae440140b9896613b426d84ca8163210442187f309ee14fc35c40518a36014405880b78f3e03cc5a240b1958631444b5810b116e0aaa04fc423005d0276025802f0846008a025c08d005e05640af8013093a027c02583d5010e001c11180b1016e02e4237809d022a1654262881d17f20a1418b40b98096088c00389fa816f00bc0ac808d013e057c00380130096088c4fd8013088502c6009801513f6110a04fc02f0b1a146c04f80150026056423980b0813f163428d802f02b2004c23980b1013e29545fc8331098902c668b8bfd0885027e2c6851b005e05640af847317fe11bc24d849d02c215941598c510126045404ec7ab0091024e28d8b0d055e02d4299828b0f3e1bec40e408d88ea00bc009858d1a7e00542a285810afa314c3948b18808f13dc259853f09da0e045ca85a5056e1a8c0df8946805f) (q (ReplayFast.packedGroup 6 0x1c2c782470aca0c0c1d48c31014e006462c80b68033001c0278249056a0804181858f0aca0ea461880a70042045460e8d0d00322d92010c249056a08041818009009e001c2c78565075230c40538bbf09ea307426180310bce00840458087056e297412e83b516ca22dc44f80af0cd6269a057c2b705f2269c37c87110e3e233410580ce810f078c5e68b1f051d001e2c782b50aca1c040278249000e25c419480230111019e6868066800f1c141f6804f000e0a8c2c782b50e020924043844b1102138c52e40878046021a003c58f056a1c04058800704521c12003c58f056a1c040588bcd009e09241818007014e120409b84e31935001e12480090b1e0ad438081e3179a0c0c0588225169a013c17381d701be11f40038c0716fa02bc18e815d019612d454b84c304c2340c57a82710e9e1cac487882d1156085c11f86030b9e34e206fc2490012163c15a870103c62f341818b4d009e34340568023143902b65d78a770159013e68682cf009d017e278860a8087155c61f4025804a1a4c06b862304aa017c004804503d2010c05a8b87056e36ac0df883510b2217437a84ed0b7900960128199002a037a012c02501bf09540218835192e2172012c02509820052012c255008633240128015032e2272012c0250a8e20d442e89f509da195c33f4025856609546648537106a21742aa80df10960fd401282f1039a25d206fc4ed0d5d02d605a87c10eee1fe43fe828b007e229402940b580be1ddc3ff8009008a03843fa87fd016a037c25a87a50ff21b3c34980a3171a149c42340e18ffa02d43d287ff0aa60024022800f0fe235245e340df816a1e943fe87ff0aa600240f486e30ff502d63fe80090ffe01143fc80b508ca1fd43678693001e008c3f88c970ff502d63fe87ff0e3a1ac427a84551b0d00f601f80b4801b003400dcb9101c631fc28284d9096a161c00485451396004461c8be717ca15f4113834d14aa28e4145829f052e2e0c01e88d70aca0e94204801a80ab2ef402a84c481bb035c349867f1162274a06dc41f008903662a6853b0c2a216a06bc0090022154430a886a81ab0e3c28e8525173d034e06a8009008a1ff40a980d710ba2c941768623171a004406940d781aa1ff4004804502a62b6c311890481ab0d340eb800c81a71f6c3988790801b162c2a282b1134622e41678d791142121408a88cf0019000e0018d56811f000c04740d180061722067c00302a103360018ba68193000c60240c780062f62061c0030c6d02ae00185c6809f019c02740838fc21f9c33487de801b045400680b68103002468140618aa61b1202cc457029e11a424a40038e4e000c34980588087008c02140038bb2000c0048c750089017e00480108007000c02c872680b709bc4da40598d9e1c8a001c7030d26031c001805b05f6003c0118727002a163c02c808905dd01662c78d2f001e008c02e805912cd017621b801680b309241588201005e1c9c00780150b1e34bc02c82a308720a940888113032a0c7417880ad008e0d5c19b405b8d26000c2c78d2f00122e3423086f30cf2163c69786990ce61a4c33b806100be05cc54b872307561c1426284f50962137c06140038b1e34bc5c68003096a016c37988a9031e13141d583a516361394618808312cd016e25a858f1a5e017402d805f0102032407180ab00de10e44af40ab819202042c78d2f09c606c465980cd054610e405540cd80ba016c4b2876712d9032604084b509ca30c44b385090107141c151858f0562145c1888d5d086a0a3a001c2fb0e4e163c69780c90006020c00a8795116631ea041c58f1a5e0bec06480030476018402d808313121c8c37981a10db5020e1d58675048a22ca001c0830006018402d805f131a17a43b4890307260eac5578aa906d235ca064c0e30025031e1648887197609541be872700b2163c00480670476031400a800f023d03161648cbb05621e5463d8311051202e2033c009110e0df4164858f19760954158824903922f3415c813716be2df41818a971816130c0338a06818726fc37040c195a628a41748ab4817b15c4553400784920c0c003832881730b2c4108d5c816f251425d82aa816b0a2c42c83990f0a014c3e840b184921dba037c4e71b2613aa00fc77902a61e5a00ec0ed04b2007c2a4801d194d00ae5598ad105d2289a008c587091600442c3802b056601a623085648057004401584c300d229ec17084bf14322cd40ea806e80d330e46638d47172100ae20b802b00220b6c3c1809f052211fc66282e100d229ec2608a19022a1f3c33a8946813f12dc505406985c2027c6a984c50a66151c16d89c900d20a1c45b8594813f06ac67b891880cf19d42a38d370d02066412a82db0d96376414383ff088d00ae61c854706b209541974011998a0b8453d80671872161c01580c916fa146c2a3825505b60044585825b181100ae20b8c390b0e151c12a86cb001e22bc6b683af0eb21cd425f802a813b2ff469b40938aa6182a046c5430671022e6a6870480cb095447b806480ff2ddc056857f0442146a03dc933123d01e62b9874880d315246da8b0a80cf30e453d83f2804731fc0114013802633ca032c37d1315018e1be86cc80af28ec212404d84de09ca025ca030fc1011e2618da7152d00c62c981b1183900be159824307ed00ae21e8c6e8047) (ReplayFast.packedGroup 6 0xff401c8517002500e600f800d002a005c0028bdb00522e644a1866b193a00240068015002e0014015842507fa2e644a1828b163e0054006801717b600a400f88e9115a10e44a6402b97b600a45cc8943004f17fc00f4005802a12d400680171732250c004801f000a015421285fe800b30c4213801f001a005425a80171732250c4748049004e17fc6ca800501f2104c0d3835c800b005400680171732250c00f80270bfe00a4002840f1b95009e5d28517002a003400b8b99128623a4452801f080a0ff40098cbd0052001645280050072005400680171732250c5d2801f0a2e23a44c78d9518620f3c63f84d3033605c459c803d13fe009c10980b500560104577835b15b9010609a83c5018e023c2fb81c7017900f618c88ac80270144335871f0e221be403e828b0d0a082c00982e7017624fa018c44f08ca2dc44f289a1195e06e4160849301a2191408b86bb086213541f58376805f002401880b5008a212c01e81e90082006c4268553096a00bc00586c709461102017c03101ba00bc2514041803621342698393003e107c4a586c90d361a74336862902a62e1c34f84970e360afc1ef800309e62f443c4403d80162124018803f01ae1a4c56d87b28067002402240318062152412a82c9110e0ac414088b7009a0a1a018c84b000e1f4c63087b303261e22017c2b30ada073c16a82d905ae249a013cad1003e130c567835b15a9007e00481e9103a007c0058511004e035c349867f103613bc3d44027903a1f1c29e854d0d262e343d487310ef9007e40e8511003e035c34e86950c52009c004877d005e205c1ed880b06fa203c3f4402f80360024007881d01ae1a4c5c6877d108e149c25a8045103e028c40a401f803e009e00587a8803f20743e3853d03c21df2006c01b0019004612f8c610c1e29cc536400d803e0044006402581ae1a4c0f4867f0047156406a401f93ee3054006c00d007d007604287e48037002c00d400d800e003200cc1e90e8a0bd43af401382660332005c00b0982008400b85871afa004c02e8aeb13c20a846834013802e00246be801308c1005e00584c1032e066401980130016130c0cb82b30d1200840038009051600fc002801d002e179c2d38d95007a28ac4ff8a25196605ec1ad8a26802f002c0108007007e004c261819705661a2414580050012007402589ad0032066400f802f00460b940a480170645007e0eb81f90e42286c464801f1449008e145803d196619ac0bd401f9b9a06dc1b4836b009e06f43bc40198026002c261819705661a2401080070332006404b809501320e3400f82e5016e07cc01e401f8032024400584c1032e066432d40198026002c261819705661a2401084c10332001c1778019013602a41c6865b00790066009800b05de00bc2d384c3032e0acc3448021000e0664004816b003e0a2c01f82e5000a02dc036801d03d6232450d81b700310086009800b000e008c6cb88231906175c28482ef012a1dd2009c013003f002c26080408027001c0098c7f045d004e0058593000e0a2c01f80248017008426782b300621a043c38173000e0024005803f05162164009879100a629ca009c009000e00840058173007e0acc01886810f0e0a2c002801d10b2009c03384c50a6601a425b852b0a62003c0098d4f116e26ac51182650fca1f9c27b8082803b011c00f4013911e0d646e9841b116e05144d9400b8012001c01082b300ce00c4262853300d205cc25b80130a5614c434087870bba003c00583af00d6179c03b8c93003a0adc15980e50b8a107408782a303fe08c403a81f1016901d60f4885900ea028429f87fd0d72054c43640758242176c31382ed016900c601882b30bba00841a383451276001c033800900d201d41498081084a01e451640758012001c01082b300ce17741a38345127601a459884bf001e01d445b81050516095c0e6804d031901d6004800700420acc03385dd068e0d1449d806916622d9415481cd0392095c1458179020901a61598ad91b921c240b5874b05b20aa2033c24b188500c62c380210566151461c82df0062177403a807e80630acc2ee8c390b0e34dc04e851717cd00860108030809f1e1427687988063001c1458030808f216402581a102a61f0a018c04f0062011c62e81d8809f0894116859d1bc6146a023c009002a00140258047000a21640d087c90fa20f7403d4047802a1e42018c681035a001c1458015004b001442c879103421f6a010c007004900663bc86f10181001e03387050b1e0ad42b2800709862a5c027858f008e0eac0528088800f163c124804f0032008400382b5001200c42f383af00d100c6043828f0062163c124804f0032008411482250012001c04583d3039e144a045c24905ce075c38f85ff0e22014401c80fd017e082c5e686f90546159c469807d151e02aa043c0310b1e0924027801900420ad40f186a9054622b414f8451140e28741e980470cd636542f38a96806313d400c8225009e1df43e3803103c6001415b81a110b21a5c4134031851e163c124804f0032008411480071a1a00240188567010e301c50e83d3115a0734023809f08c20ebc03b81f30dba131407383f114c5021e0e7801880630a3c6868bcd063a246c0ab81010159008611488810dd9006600480070b1e0ad40348c1d009e0ad412482010332))) (q (q (ReplayFast.packedGroup 5 0x2c241f489590a4613bc27880090c4200140118045164e2d4400b802f08c6168a001c58f06e632ec1be802901720752000c02d096a009c001800b000222b4009800d0056008c008801b0032154c02f4001914a009400684d3004e0a2c00e8053001e0004010801500c2007a001c549000500c62138460805f0e0c017402d87da00ba014c37d00c9001e0038832804f002c0138018803b064c029800e8003000400e40278002034a012c00110b1008e0008834804300043e8401f80021f0a00dc0010fb5006600087ba802b00043f3401180022182007c0010f4500360008790800b000442e400384aa14da000c00100420032000c0090006004400280010326035c3498b8d04be148c02280710169000e0018005801a0df4008400380120014006801b01b21a74314869b0cda0e4c00684d3000207a446c87b70f4a1bac02287bd016614ec34f8b87111622c424b82bf0472000c2794005801200540c7800d096a2e6400d80d90d262e3412f8251003e30cc4a1800500de2f6c01480270cd62d3405988cc800b003425a8af500090036008800d001207a4000802d0326008c0038025003e036c00c8cbb110e0b240078289067500b60068009004a0034003800f04d60a243a240258b1e001c0628014801b002c01f80d70d3a18a434d866d001a00240008025001e007c01780db016a01140a98bd1195e1ef2012c00b106600fc004802d002a063c012402d801a00fc015800f01b900ae00481e8800300ac005802d1076007c30a869b0cda1a4459386990c7a0e4c0198457083e119c02c8011001e09840178465134222444f2869f07be086c16186170c3218c40648035000200ec1a0836e805b3634019402b801a1e4a00bcb8b005d004600f8009000a002c00680db0aa207a4022801113ea1e3c17a876a8027117401740118d262e3401680110fb22b6c3d040118d3219cc3498b8d001a06846318731099a1ee2002c00b003e002406d800d12f2152c34d866d0d222c9c3498659171a1a54002802f008a010c00980170326004445487dc8023007c00480db096a25e42a5869b0cda0014349802f008a1a5402186590d222c9c00980170326028c2938010802f00343d086eb00621ef2009c02f001a1e4c36b80310ee1001622980150986005425a800d0012007c00b8b9912860014037846117b622b4014802a800b005425a800d002e2e644a188e90092002400f83ed000a20fc50085370026106c208805701ee0d7c08e8910802731fc00f848100262e9464e829b086e3254015c28b0cd5004e28b80511b9d001600a800d002e2e644a188e9114a007c004800517b600a40158425080a) (ReplayFast.packedGroup 2 0x99c01b813117822c9c1608bef037615ac2e7823709f6030a002c0030036009c1298019016a004415e8b090019000e2a48255000a0ac41be88871976018c164805b050e03b40778c27005a00240c48002800b00240228255003202d400680270022001415b8073033a08d440786250be228fa002c5530056)) (q (ReplayFast.packedGroup 1 0x2001c0030036009c01580190022024c006400f800a0ac464a80130006006c129802700320044022854108ca003401281930e620684046860d0c0e) (ReplayFast.packedGroup 0 0x2c004800f000a000c00388ad0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23413 : (runProg 6 (evenMask 217) (s23413,get4 s23413 0) p23413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h84 h90 h93 h104 h106 h107 h114 h116 h118 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23413 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5630 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1126 u118 118),Z7377,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u107 Z2223 107),Z3545⟩,⟨⟨(R Z298 u78 78),Z6716,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1390,(R Z7589 u28 28),Z1390,Z1390⟩,(R u107 Z2440 107),Z3821⟩,⟨⟨Z591,Z6822,Z591,Z591⟩,⟨Z1643,Z7793,Z1643,Z1643⟩,(R Z2849 u56 56),(R (R Z4430 u42 42) u106 106)⟩,⟨⟨(R u65 Z847 65),Z6953,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1903,(R Z3260 u125 125),(R (R Z5137 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5683 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z7440,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2264 u12 12) u42 42) u43 43),Z3614⟩,⟨⟨(R u71 Z327 71),Z6755,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1485 93),Z7629,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2493,Z3868⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z6844 u28 28),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,(R u1 Z1672 1),(R u57 Z2940 57),(R (R (R Z4570 u42 42) u106 106) u115 115)⟩,⟨⟨Z926,Z7009,Z926,Z926⟩,Z1946,Z3327,(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5748 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1207 u56 56),(R Z7479 u104 104),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2339,Z3663⟩,⟨⟨(R u7 Z343 7),Z6778,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1571,Z7708,Z1571,Z1571⟩,(R u116 (R u114 Z2590 114) 116),Z3923⟩,⟨⟨(R u71 Z745 71),Z6865,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1737 u2 2) u42 42) u50 50),(R u57 Z3031 57),(R (R (R (R Z4758 u12 12) u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1044 u29 29),(R Z7243 u104 104),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u7 Z1992 7),Z3384,(R (R Z5433 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5788 u42 42) u106 106) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,(R Z7530 u28 28),Z1341,Z1341⟩,(R (R Z2396 u78 78) u106 106),Z3753⟩,⟨⟨(R (R (R Z515 u9 9) u12 12) u43 43),(R Z6801 u104 104),(R (R (R Z515 u9 9) u12 12) u43 43),(R (R (R Z515 u9 9) u12 12) u43 43)⟩,⟨Z1597,(R Z7748 u28 28),Z1597,Z1597⟩,Z2757,(R Z4175 u84 84)⟩,⟨⟨Z803,(R Z6922 u28 28),Z803,Z803⟩,Z1823,(R u126 Z3203 126),(R (R (R (R Z4866 u12 12) u42 42) u106 106) u124 124)⟩,⟨⟨Z1089,Z7289,Z1089,Z1089⟩,Z2052,Z3471,(R Z5492 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5655 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),Z7404,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2228 107),Z3564⟩,⟨⟨(R u7 Z309 7),(R Z6721 u28 28),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1426,(R Z7593 u28 28),Z1426,Z1426⟩,Z2454,Z3830⟩,⟨⟨(R Z595 u74 74),(R Z6829 u28 28),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1650,(R Z7808 u104 104),Z1650,Z1650⟩,(R u120 Z2855 120),(R (R (R Z4474 u42 42) u100 100) u106 106)⟩,⟨⟨(R u65 Z854 65),Z6965,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1919,(R u126 Z3293 126),(R (R (R Z5149 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5703 u100 100) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z7447 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2304,Z3619⟩,⟨⟨(R u71 Z331 71),(R Z6759 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z7661,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2503,Z3876⟩,⟨⟨(R u7 Z714 7),Z6849,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1694 65),(R (R u57 Z2948 57) u58 58),(R (R (R Z4584 u42 42) u106 106) u124 124)⟩,⟨⟨Z943,Z7181,Z943,Z943⟩,Z1959,Z3351,(R (R (R Z5248 u42 42) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R (R Z5764 u42 42) u106 106),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨(R u120 Z1223 120),Z7495,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2346 u125 125),Z3677⟩,⟨⟨(R u71 Z363 71),(R Z6783 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1580 93),Z7715,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2632,(R (R Z3978 u12 12) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6871,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1760 u100 100) u106 106),(R u121 (R u107 Z3060 107) 121),(R (R (R Z4828 u12 12) u42 42) u106 106)⟩,⟨⟨(R u93 Z1051 93),Z7258,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u7 Z1997 7),Z3390,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5837 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R Z7547 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2411,Z3758⟩,⟨⟨(R u107 Z526 107),Z6807,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1614,(R Z7753 u28 28),Z1614,Z1614⟩,(R (R Z2769 u118 118) u125 125),Z4212⟩,⟨⟨(R Z807 u78 78),(R Z6927 u104 104),(R Z807 u78 78),(R Z807 u78 78)⟩,Z1831,Z3231,(R (R Z4897 u12 12) u115 115)⟩,⟨⟨(R Z1102 u30 30),Z7300,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2083,Z3498,(R Z5587 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5661 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),Z7416,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2236 107),Z3572⟩,⟨⟨(R u71 Z318 71),Z6727,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1445 u84 84) u124 124),Z7605,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,Z2472,Z3858⟩,⟨⟨(R u93 Z641 93),Z6835,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1654,Z7822,Z1654,Z1654⟩,Z2866,(R (R Z4515 u42 42) u106 106)⟩,⟨⟨(R u26 Z866 26),Z6985,(R u26 Z866 26),(R u26 Z866 26)⟩,Z1923,(R u126 Z3306 126),(R (R (R (R Z5155 u42 42) u84 84) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5712 u42 42) u106 106) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z7454,Z1182,Z1182⟩,Z2318,Z3635⟩,⟨⟨(R u7 Z335 7),Z6764,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7688 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2507,Z3880⟩,⟨⟨(R u7 Z722 7),Z6856,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1701 65),(R u121 Z2961 121),(R Z4654 u115 115)⟩,⟨⟨(R Z969 u115 115),Z7199,(R Z969 u115 115),(R Z969 u115 115)⟩,(R (R Z1974 u104 104) u118 118),Z3357,(R (R Z5258 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5770 u42 42) u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1235,(R Z7512 u28 28),Z1235,Z1235⟩,(R u62 Z2356 62),Z3694⟩,⟨⟨(R Z386 u104 104),Z6787,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1586,(R Z7734 u28 28),Z1586,Z1586⟩,(R Z2638 u52 52),(R (R Z4042 u12 12) u124 124)⟩,⟨⟨(R u14 Z773 14),(R Z6877 u104 104),(R u14 Z773 14),(R u14 Z773 14)⟩,Z1788,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4847 u12 12) u100 100) u124 124)⟩,⟨⟨(R u93 Z1064 93),Z7268,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u71 Z2021 71),Z3427,(R Z5462 u124 124)⟩⟩,⟨⟨⟨Z285,(R Z5865 u115 115),Z285,Z285⟩,⟨Z1370,(R Z7568 u28 28),Z1370,Z1370⟩,Z2430,Z3786⟩,⟨⟨Z540,Z6811,Z540,Z540⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7762 u28 28) u104 104),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u62 Z2792 62),(R (R Z4329 u42 42) u106 106)⟩,⟨⟨Z811,(R Z6936 u28 28),Z811,Z811⟩,Z1871,(R Z3235 u64 64),(R (R (R Z5092 u42 42) u84 84) u106 106)⟩,⟨⟨Z1107,(R Z7322 u28 28),Z1107,Z1107⟩,(R u121 (R u107 Z2125 107) 121),Z3510,(R (R Z5598 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5667 u42 42) u100 100) u106 106) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),Z7427,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2240 107),Z3610⟩,⟨⟨(R u71 Z322 71),Z6750,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1476 93),(R Z7613 u104 104),(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2481,Z3862⟩,⟨⟨(R u14 Z654 14),(R Z6840 u28 28),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1658,(R Z7834 u104 104),Z1658,Z1658⟩,(R u120 (R u116 Z2922 116) 120),(R Z4548 u124 124)⟩,⟨⟨(R u114 Z909 114),(R Z6995 u28 28),(R u114 Z909 114),(R u114 Z909 114)⟩,Z1931,Z3321,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5728,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,(R Z7469 u104 104),Z1199,Z1199⟩,Z2330,Z3647⟩,⟨⟨(R u7 Z339 7),Z6772,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1558,(R Z7693 u28 28),Z1558,Z1558⟩,(R u121 (R u114 Z2542 114) 121),Z3886⟩,⟨⟨(R u71 Z736 71),Z6860,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,(R u57 Z3019 57),(R Z4716 u124 124)⟩,⟨⟨Z982,Z7220,Z982,Z982⟩,(R u7 Z1984 7),Z3375,(R (R Z5273 u42 42) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z5781 u42 42) u106 106) u115 115) u124 124),Z194,Z194⟩,⟨(R u121 Z1277 121),(R Z7522 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u14 Z2368 14) 62),Z3735⟩,⟨⟨(R u65 Z431 65),Z6792,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1591 93),(R Z7742 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2740,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩,⟨⟨Z791,Z6910,Z791,Z791⟩,(R (R Z1814 u100 100) u115 115),(R u62 Z3181 62),(R (R (R Z4860 u12 12) u42 42) u106 106)⟩,⟨⟨Z1077,Z7275,Z1077,Z1077⟩,Z2031,Z3452,(R (R Z5469 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z6335,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1379,Z7582,Z1379,Z1379⟩,Z2435,Z3805⟩,⟨⟨Z580,Z6815,Z580,Z580⟩,⟨Z1638,Z7776,Z1638,Z1638⟩,Z2838,(R Z4350 u115 115)⟩,⟨⟨(R u1 Z823 1),Z6942,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1898,Z3256,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z1114,(R Z7355 u28 28),Z1114,Z1114⟩,(R u107 Z2219 107),Z3521,(R (R (R Z5612 u42 42) u106 106) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5648 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1127 u118 118),(R Z7378 u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u107 Z2224 107),Z3547⟩,⟨⟨(R u7 Z302 7),Z6717,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1391,(R Z7590 u28 28),Z1391,Z1391⟩,(R u107 Z2444 107),Z3823⟩,⟨⟨Z592,Z6823,Z592,Z592⟩,⟨Z1644,(R Z7798 u104 104),Z1644,Z1644⟩,(R Z2850 u56 56),(R (R Z4431 u42 42) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z6954 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1905,(R Z3261 u125 125),(R (R (R Z5138 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5685 u100 100) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R Z7444 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2275 107),Z3615⟩,⟨⟨(R u71 Z328 71),Z6756,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1487 93),Z7636,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2499,Z3873⟩,⟨⟨(R u7 Z707 7),(R Z6845 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u1 Z1674 1),(R u57 Z2941 57),(R (R (R Z4571 u42 42) u106 106) u115 115)⟩,⟨⟨Z930,(R Z7011 u104 104),Z930,Z930⟩,Z1949,Z3333,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5752 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1212 120),Z7485,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2342 u125 125),Z3665⟩,⟨⟨(R u7 Z344 7),Z6779,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1574 u29 29),Z7712,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u116 (R u114 Z2602 114) 116),Z3931⟩,⟨⟨(R u71 Z746 71),Z6866,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1738 u2 2) u42 42) u50 50),(R u57 Z3033 57),(R (R Z4761 u12 12) u84 84)⟩,⟨⟨Z1046,(R Z7250 u28 28),Z1046,Z1046⟩,(R u7 Z1993 7),Z3385,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5830 u115 115) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1353,Z7532,Z1353,Z1353⟩,Z2401,Z3754⟩,⟨⟨(R (R Z519 u9 9) u43 43),Z6802,(R (R Z519 u9 9) u43 43),(R (R Z519 u9 9) u43 43)⟩,⟨Z1598,(R (R Z7749 u28 28) u104 104),Z1598,Z1598⟩,Z2761,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z804,Z6924,Z804,Z804⟩,Z1825,(R u126 Z3209 126),(R (R (R Z4867 u12 12) u42 42) u106 106)⟩,⟨⟨Z1095,Z7294,Z1095,Z1095⟩,(R Z2053 u56 56),Z3472,(R Z5502 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5656 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z7406 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2232 107),Z3566⟩,⟨⟨(R u7 Z314 7),Z6723,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7594 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2455,Z3833⟩,⟨⟨(R Z596 u74 74),Z6831,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1651,(R Z7809 u104 104),Z1651,Z1651⟩,(R u120 Z2859 120),(R (R (R Z4476 u42 42) u100 100) u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z6966 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1920,(R u126 Z3294 126),(R (R (R Z5150 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5707 u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R (R Z7448 u28 28) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2310,Z3620⟩,⟨⟨(R u71 Z332 71),Z6760,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z7667,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R Z2504 u104 104),Z3877⟩,⟨⟨(R u7 Z716 7),(R Z6851 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1695 65),(R u121 Z2955 121),(R (R Z4585 u42 42) u106 106)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z7192 u28 28),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z1968,Z3352,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R (R Z5766 u42 42) u106 106) u124 124),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u120 Z1224 120),(R Z7496 u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2347 u125 125),Z3689⟩,⟨⟨(R u71 Z365 71),Z6784,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1581 93),(R Z7723 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2634 u52 52),(R Z4006 u12 12)⟩,⟨⟨Z758,Z6873,Z758,Z758⟩,Z1765,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4834 u12 12)⟩,⟨⟨Z1053,(R Z7260 u104 104),Z1053,Z1053⟩,(R u71 Z2016 71),Z3422,(R Z5453 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5845 u115 115) u124 124),Z247,Z247⟩,⟨(R Z1365 u28 28),Z7548,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2423 u43 43),Z3760⟩,⟨⟨(R u107 Z529 107),(R Z6808 u28 28),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7754 u28 28) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4213 u42 42) u106 106)⟩,⟨⟨(R Z808 u78 78),Z6928,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1833,(R Z3232 u64 64),(R (R (R Z5063 u42 42) u84 84) u106 106)⟩,⟨⟨Z1103,(R Z7302 u104 104),Z1103,Z1103⟩,(R u57 Z2100 57),Z3500,(R (R (R Z5588 u42 42) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5662 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R Z7418 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u107 Z2237 107),Z3575⟩,⟨⟨(R u71 Z319 71),Z6730,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z7607 u104 104),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,(R Z2475 u64 64),Z3859⟩,⟨⟨(R u93 Z644 93),Z6836,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1655,(R Z7823 u104 104),Z1655,Z1655⟩,(R Z2877 u115 115),(R (R Z4516 u42 42) u106 106)⟩,⟨⟨(R u26 Z875 26),(R Z6992 u28 28),(R u26 Z875 26),(R u26 Z875 26)⟩,Z1924,Z3317,(R (R (R Z5156 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5713 u42 42) u106 106),Z88,Z88⟩,⟨Z1183,Z7461,Z1183,Z1183⟩,Z2319,Z3642⟩,⟨⟨(R u7 Z336 7),Z6766,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7690 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R u7 Z723 7),Z6857,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1703 65),(R u121 Z2962 121),(R Z4666 u124 124)⟩,⟨⟨Z971,Z7208,Z971,Z971⟩,(R (R Z1976 u104 104) u118 118),Z3359,(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5772 u42 42) u106 106) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z7515,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u62 (R u14 Z2358 14) 62),Z3696⟩,⟨⟨(R u65 Z424 65),(R Z6788 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1588,(R Z7735 u28 28),Z1588,Z1588⟩,Z2719,(R Z4130 u84 84)⟩,⟨⟨(R u14 Z774 14),Z6878,(R u14 Z774 14),(R u14 Z774 14)⟩,(R Z1790 u43 43),(R u62 (R u57 Z3125 57) 62),(R (R Z4848 u12 12) u100 100)⟩,⟨⟨(R u93 Z1067 93),Z7272,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u71 Z2022 71),Z3428,(R (R Z5465 u42 42) u106 106)⟩⟩,⟨⟨⟨Z286,(R Z5871 u124 124),Z286,Z286⟩,⟨Z1372,Z7571,Z1372,Z1372⟩,(R u107 Z2432 107),Z3789⟩,⟨⟨Z577,Z6812,Z577,Z577⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7765 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2795 u50 50) u56 56),(R (R Z4331 u42 42) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6938,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1879,Z3247,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨Z1108,Z7325,Z1108,Z1108⟩,(R u121 Z2126 121),Z3512,(R Z5606 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5668 u42 42) u100 100) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),(R Z7434 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2241 107),Z3611⟩,⟨⟨(R u71 Z324 71),Z6751,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1478 93),Z7614,(R u93 Z1478 93),(R u93 Z1478 93)⟩,Z2484,Z3863⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R Z6841 u28 28),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨Z1659,(R Z7843 u104 104),Z1659,Z1659⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z4557 u42 42) u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6996 u28 28) u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1937,Z3322,(R (R Z5192 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5731,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,Z7470,Z1203,Z1203⟩,Z2332,Z3651⟩,⟨⟨(R u7 Z340 7),(R Z6774 u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1559,Z7698,Z1559,Z1559⟩,(R u121 Z2550 121),(R Z3895 u12 12)⟩,⟨⟨(R u71 Z739 71),Z6862,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1713,(R u57 Z3020 57),(R Z4732 u124 124)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7222 u104 104),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u7 Z1986 7),Z3378,(R (R (R Z5275 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5782 u42 42) u106 106) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7524 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2377 126),Z3737⟩,⟨⟨(R Z436 u74 74),Z6793,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u93 Z1592 93),(R (R Z7743 u28 28) u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2741,(R (R (R Z4151 u42 42) u84 84) u106 106)⟩,⟨⟨Z794,(R Z6912 u104 104),Z794,Z794⟩,Z1819,(R u62 Z3191 62),(R (R (R Z4861 u12 12) u42 42) u106 106)⟩,⟨⟨Z1079,(R Z7278 u104 104),Z1079,Z1079⟩,Z2035,Z3456,(R (R (R Z5471 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z6411 u28 28),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1386,(R Z7583 u104 104),Z1386,Z1386⟩,Z2437,Z3806⟩,⟨⟨Z581,Z6817,Z581,Z581⟩,⟨Z1639,(R Z7777 u104 104),Z1639,Z1639⟩,Z2842,(R Z4352 u115 115)⟩,⟨⟨(R u65 Z840 65),Z6945,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1899,Z3257,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨Z1116,(R Z7359 u28 28),Z1116,Z1116⟩,(R u107 Z2220 107),Z3524,(R (R Z5613 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5652 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1128 u118 118),Z7398,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u107 Z2225 107),Z3550⟩,⟨⟨(R u7 Z303 7),Z6718,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1392,(R Z7591 u28 28),Z1392,Z1392⟩,(R u107 Z2446 107),Z3824⟩,⟨⟨(R Z593 u74 74),(R Z6824 u104 104),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1646,Z7799,Z1646,Z1646⟩,(R u120 Z2853 120),Z4442⟩,⟨⟨(R u65 Z851 65),(R Z6961 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1911,(R Z3263 u125 125),(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R Z7445 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2294 u100 100) u106 106) u124 124),Z3616⟩,⟨⟨(R u71 Z329 71),Z6757,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1490 93),(R Z7645 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2501 u104 104),Z3874⟩,⟨⟨(R u7 Z710 7),(R Z6847 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1689 65),(R u57 Z2944 57),(R (R (R Z4582 u42 42) u106 106) u124 124)⟩,⟨⟨Z938,(R Z7017 u104 104),Z938,Z938⟩,Z1955,Z3339,(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5761 u42 42) u106 106),Z141,Z141⟩,⟨(R u120 Z1217 120),(R Z7491 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2344 u125 125),Z3670⟩,⟨⟨(R u71 Z361 71),Z6780,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1577 u29 29),(R Z7713 u104 104),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z3935 u42 42) u106 106)⟩,⟨⟨(R u71 Z748 71),(R Z6869 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u114 Z1744 114),(R u121 (R u107 Z3056 107) 121),(R (R (R Z4774 u12 12) u42 42) u106 106)⟩,⟨⟨(R Z1047 u29 29),(R (R Z7252 u28 28) u104 104),(R Z1047 u29 29),(R Z1047 u29 29)⟩,(R u7 Z1995 7),Z3386,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5833 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,Z7539,Z1358,Z1358⟩,Z2404,Z3756⟩,⟨⟨Z522,Z6803,Z522,Z522⟩,⟨Z1604,(R Z7750 u28 28),Z1604,Z1604⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R Z805 u78 78),Z6925,(R Z805 u78 78),(R Z805 u78 78)⟩,Z1827,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4885 u12 12)⟩,⟨⟨(R Z1097 u30 30),(R Z7297 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2054 u56 56),Z3489,(R Z5504 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5658 u100 100) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z7412,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2233 107),Z3568⟩,⟨⟨(R u7 Z315 7),Z6724,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z7596 u28 28),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,Z2459,Z3835⟩,⟨⟨(R Z598 u74 74),Z6832,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1652,(R Z7818 u104 104),Z1652,Z1652⟩,(R u120 Z2860 120),(R Z4485 u100 100)⟩,⟨⟨Z859,Z6976,Z859,Z859⟩,Z1921,(R u126 (R u120 Z3304 120) 126),(R (R (R (R Z5152 u42 42) u84 84) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5709 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z7449 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2313,Z3632⟩,⟨⟨(R u71 Z333 71),Z6761,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7668 u104 104),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R Z2505 u104 104),Z3878⟩,⟨⟨(R u7 Z719 7),Z6852,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1698 65),(R u121 Z2956 121),(R (R Z4586 u42 42) u106 106)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z7195,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R (R Z1971 u104 104) u118 118),Z3353,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z5767 u42 42) u106 106),Z178,Z178⟩,⟨(R u120 Z1228 120),Z7497,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2348,Z3690⟩,⟨⟨(R u71 Z366 71),Z6785,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1582 93),Z7729,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2635 u52 52),(R (R (R Z4010 u12 12) u42 42) u106 106)⟩,⟨⟨(R u14 Z761 14),(R Z6874 u104 104),(R u14 Z761 14),(R u14 Z761 14)⟩,Z1768,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4837 u12 12)⟩,⟨⟨(R u93 Z1054 93),Z7265,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u71 Z2018 71),Z3424,(R (R Z5454 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5848 u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1368,Z7549,Z1368,Z1368⟩,(R Z2426 u43 43),Z3762⟩,⟨⟨(R u107 Z535 107),Z6809,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7759 u28 28) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 Z2780 62),(R (R Z4215 u42 42) u106 106)⟩,⟨⟨Z809,Z6931,Z809,Z809⟩,Z1836,(R Z3233 u64 64),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z1104,Z7303,Z1104,Z1104⟩,(R u121 (R u107 Z2121 107) 121),Z3503,(R Z5590 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5664 u42 42) u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),Z7419,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2238 107),Z3579⟩,⟨⟨(R u71 Z320 71),Z6748,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1474 93),Z7608,(R u93 Z1474 93),(R u93 Z1474 93)⟩,(R Z2477 u64 64),Z3860⟩,⟨⟨(R Z647 u78 78),Z6838,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1656,(R Z7824 u104 104),Z1656,Z1656⟩,(R u120 (R u116 Z2909 116) 120),Z4524⟩,⟨⟨(R (R Z887 u2 2) u50 50),(R Z6993 u28 28),(R (R Z887 u2 2) u50 50),(R (R Z887 u2 2) u50 50)⟩,Z1925,Z3318,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5715 u42 42) u106 106) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,(R Z7463 u104 104),Z1193,Z1193⟩,Z2320,Z3644⟩,⟨⟨(R u7 Z337 7),(R Z6769 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),(R Z7691 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 (R u114 Z2538 114) 121),Z3882⟩,⟨⟨(R u7 Z725 7),(R Z6858 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1704 65),(R u121 Z2963 121),Z4670⟩,⟨⟨Z973,(R Z7210 u104 104),Z973,Z973⟩,Z1977,Z3372,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5773 u42 42) u106 106),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7517 u104 104),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u62 Z2362 62),Z3725⟩,⟨⟨(R u65 Z427 65),Z6789,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1589,(R (R Z7736 u28 28) u104 104),Z1589,Z1589⟩,Z2722,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R Z783 u12 12),Z6880,(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1791 u43 43),(R u62 (R u57 Z3129 57) 62),(R (R (R Z4849 u12 12) u42 42) u106 106)⟩,⟨⟨Z1072,(R Z7273 u104 104),Z1072,Z1072⟩,(R u71 Z2023 71),Z3430,(R (R Z5466 u42 42) u106 106)⟩⟩,⟨⟨⟨Z289,Z6047,Z289,Z289⟩,⟨Z1374,(R Z7578 u28 28),Z1374,Z1374⟩,(R u107 Z2433 107),Z3801⟩,⟨⟨Z578,(R Z6813 u104 104),Z578,Z578⟩,⟨Z1633,Z7769,Z1633,Z1633⟩,Z2825,(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u1 Z817 1),Z6939,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1893,Z3254,(R Z5101 u84 84)⟩,⟨⟨Z1110,Z7336,Z1110,Z1110⟩,(R u121 Z2128 121),Z3517,(R (R Z5609 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5670 u42 42) u100 100) u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z7437,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2242,Z3612⟩,⟨⟨(R u71 Z325 71),Z6753,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1481 93),Z7615,(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2487,Z3864⟩,⟨⟨(R u14 (R u10 Z663 10) 14),(R Z6842 u28 28),(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨(R u1 Z1663 1),(R Z7845 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2938 57),(R (R Z4562 u42 42) u106 106)⟩,⟨⟨Z917,(R Z6997 u28 28),Z917,Z917⟩,Z1939,Z3323,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u56 56),Z7471,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2334,Z3656⟩,⟨⟨(R u7 Z341 7),Z6775,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,Z7705,Z1560,Z1560⟩,(R u121 Z2551 121),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z740 71),Z6863,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1734 u2 2) u42 42),(R u57 Z3022 57),(R (R Z4751 u12 12) u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z7233 u104 104),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u7 Z1987 7),Z3380,(R (R Z5276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5784 u42 42) u106 106) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7526 u28 28) u104 104),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 Z2382 126),Z3739⟩,⟨⟨Z493,(R Z6796 u28 28),Z493,Z493⟩,⟨(R u93 Z1594 93),(R Z7745 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2744,(R Z4162 u84 84)⟩,⟨⟨Z801,Z6919,Z801,Z801⟩,Z1820,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R (R Z4863 u12 12) u42 42) u106 106) u115 115)⟩,⟨⟨Z1086,(R Z7283 u104 104),Z1086,Z1086⟩,Z2041,Z3458,(R (R Z5472 u42 42) u106 106)⟩⟩,⟨⟨⟨Z296,Z6714,Z296,Z296⟩,⟨Z1388,Z7584,Z1388,Z1388⟩,(R u107 Z2438 107),Z3810⟩,⟨⟨Z582,(R Z6819 u28 28),Z582,Z582⟩,⟨Z1640,Z7778,Z1640,Z1640⟩,Z2843,(R Z4421 u100 100)⟩,⟨⟨(R u65 Z843 65),Z6946,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1900,(R Z3258 u125 125),(R (R (R (R Z5128 u42 42) u84 84) u100 100) u106 106)⟩,⟨⟨Z1119,Z7370,Z1119,Z1119⟩,(R u107 Z2221 107),Z3528,(R (R (R Z5615 u42 42) u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R Z5653 u42 42) u100 100) u106 106),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨Z1129,Z7400,Z1129,Z1129⟩,(R u107 Z2226 107),Z3563⟩,⟨⟨(R u7 Z304 7),Z6720,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R (R Z7592 u28 28) u104 104),Z1393,Z1393⟩,Z2451,Z3825⟩,⟨⟨(R Z594 u74 74),Z6826,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1649,Z7800,Z1649,Z1649⟩,(R u120 Z2854 120),(R Z4450 u115 115)⟩,⟨⟨(R u65 Z853 65),Z6964,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1914,(R u126 (R u120 Z3292 120) 126),(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5701 u100 100) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),(R Z7446 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2295,Z3618⟩,⟨⟨(R u71 Z330 71),Z6758,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z7647 u28 28) u104 104),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2502 u104 104),Z3875⟩,⟨⟨(R u7 Z713 7),Z6848,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1692 65),(R u57 Z2947 57),(R (R (R Z4583 u42 42) u106 106) u124 124)⟩,⟨⟨Z940,Z7018,Z940,Z940⟩,Z1957,Z3341,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R (R (R Z5763 u42 42) u106 106) u115 115),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨Z1222,Z7494,Z1222,Z1222⟩,(R Z2345 u125 125),Z3672⟩,⟨⟨(R u71 Z362 71),Z6782,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1579 u29 29),Z7714,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2630,Z3947⟩,⟨⟨(R u71 Z749 71),Z6870,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u114 Z1757 114),(R u121 Z3057 121),(R (R (R Z4803 u12 12) u42 42) u106 106)⟩,⟨⟨(R Z1049 u29 29),(R Z7256 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u7 Z1996 7),Z3388,(R (R (R Z5444 u42 42) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5834,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),Z7546,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2409,Z3757⟩,⟨⟨(R u107 Z523 107),Z6806,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1606,(R Z7751 u28 28),Z1606,Z1606⟩,(R (R Z2767 u118 118) u125 125),(R Z4208 u100 100)⟩,⟨⟨(R Z806 u78 78),Z6926,(R Z806 u78 78),(R Z806 u78 78)⟩,Z1829,Z3211,(R Z4888 u12 12)⟩,⟨⟨(R Z1101 u30 30),Z7299,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2055 u56 56),Z3491,(R Z5508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5659 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R Z7413 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2234 107),Z3570⟩,⟨⟨(R u7 Z317 7),(R Z6726 u104 104),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z7598,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,Z2463,Z3854⟩,⟨⟨Z599,(R Z6834 u104 104),Z599,Z599⟩,⟨Z1653,Z7820,Z1653,Z1653⟩,Z2865,(R Z4512 u100 100)⟩,⟨⟨Z864,(R Z6982 u28 28),Z864,Z864⟩,Z1922,(R u126 (R u120 Z3305 120) 126),(R (R (R Z5153 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5710 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z7450 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2316,Z3633⟩,⟨⟨Z334,Z6763,Z334,Z334⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7673 u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2506 u104 104),Z3879⟩,⟨⟨(R u7 Z720 7),Z6853,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1700 65),(R u121 Z2957 121),(R Z4644 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z7197 u104 104),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R (R Z1973 u104 104) u118 118),Z3355,(R Z5257 u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5769 u42 42) u106 106) u115 115),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1229 u84 84),(R Z7502 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2351 62),Z3691⟩,⟨⟨(R u71 Z368 71),Z6786,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1583 93),(R Z7733 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2637 u52 52),(R Z4022 u12 12)⟩,⟨⟨(R u14 Z762 14),(R Z6875 u104 104),(R u14 Z762 14),(R u14 Z762 14)⟩,(R Z1787 u43 43),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z4839 u12 12) u42 42) u100 100) u106 106)⟩,⟨⟨(R u93 Z1058 93),(R Z7267 u104 104),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u71 Z2019 71),Z3425,Z5457⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5852 u124 124),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1369,(R Z7557 u104 104),Z1369,Z1369⟩,(R u107 Z2428 107),Z3763⟩,⟨⟨(R u107 Z538 107),Z6810,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z7760 u28 28) u104 104),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u62 Z2781 62),(R Z4248 u124 124)⟩,⟨⟨(R Z810 u78 78),Z6933,(R Z810 u78 78),(R Z810 u78 78)⟩,(R Z1842 u52 52),(R Z3234 u64 64),(R Z5072 u84 84)⟩,⟨⟨Z1105,Z7304,Z1105,Z1105⟩,(R u121 (R u107 Z2123 107) 121),Z3505,(R (R Z5596 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5665 u42 42) u100 100) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R Z7424 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2239 107),Z3609⟩,⟨⟨(R u71 Z321 71),Z6749,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1475 93),Z7612,(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R Z2480 u64 64),Z3861⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R Z6839 u28 28),(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1657,Z7827,Z1657,Z1657⟩,(R u120 (R u116 Z2911 116) 120),(R Z4545 u124 124)⟩,⟨⟨(R u114 Z897 114),(R Z6994 u28 28),(R u114 Z897 114),(R u114 Z897 114)⟩,Z1928,Z3319,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5716 u42 42) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,Z7467,Z1194,Z1194⟩,Z2323,Z3645⟩,⟨⟨(R u7 Z338 7),Z6771,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R (R Z7692 u28 28) u104 104),Z1553,Z1553⟩,(R u121 (R u114 Z2541 114) 121),Z3883⟩,⟨⟨(R u71 Z733 71),Z6859,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1706,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z976,(R Z7217 u28 28),Z976,Z976⟩,(R u7 Z1981 7),Z3373,(R (R (R Z5272 u42 42) u106 106) u115 115)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z5779 u42 42) u106 106) u115 115),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u121 Z1276 121),Z7518,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u14 Z2364 14) 62),Z3733⟩,⟨⟨(R u65 Z430 65),Z6790,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1590 93),(R Z7741 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2735,(R (R (R Z4149 u42 42) u84 84) u106 106)⟩,⟨⟨Z790,Z6882,Z790,Z790⟩,(R u107 Z1802 107),(R u62 (R u57 Z3130 57) 62),(R (R Z4857 u12 12) u124 124)⟩,⟨⟨Z1076,Z7274,Z1076,Z1076⟩,(R Z2024 u104 104),Z3451,(R (R (R Z5468 u42 42) u106 106) u115 115)⟩⟩,⟨⟨⟨Z292,(R Z6063 u28 28),Z292,Z292⟩,⟨Z1377,Z7581,Z1377,Z1377⟩,(R u107 Z2434 107),Z3803⟩,⟨⟨Z579,Z6814,Z579,Z579⟩,⟨Z1637,Z7772,Z1637,Z1637⟩,Z2836,Z4342⟩,⟨⟨(R u1 Z819 1),(R Z6941 u104 104),(R u1 Z819 1),(R u1 Z819 1)⟩,Z1894,Z3255,(R (R (R Z5117 u42 42) u84 84) u106 106)⟩,⟨⟨Z1113,Z7346,Z1113,Z1113⟩,(R u107 Z2216 107),Z3519,(R (R Z5610 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5671 u42 42) u100 100) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z7439 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2259,Z3613⟩,⟨⟨(R u71 Z326 71),(R Z6754 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1484 93),(R Z7623 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2490,Z3866⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R (R Z6843 u28 28) u104 104),(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,(R u1 Z1666 1),(R u57 Z2939 57),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨Z919,(R Z6998 u28 28),Z919,Z919⟩,Z1940,Z3326,Z5211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5746 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1206 u56 56),(R Z7474 u104 104),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2336,Z3661⟩,⟨⟨(R u7 Z342 7),Z6776,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1562,(R Z7707 u104 104),Z1562,Z1562⟩,(R u116 (R u114 Z2589 114) 116),Z3915⟩,⟨⟨(R u71 Z742 71),(R Z6864 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1735 u2 2) u50 50),(R u57 Z3029 57),(R (R Z4755 u12 12) u84 84)⟩,⟨⟨Z1023,Z7241,Z1023,Z1023⟩,(R u7 Z1990 7),Z3382,Z5291⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5785 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7527 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2388 126),Z3750⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z6799,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,⟨(R u93 Z1595 93),(R Z7747 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2745,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z802,Z6920,Z802,Z802⟩,Z1822,(R u126 Z3202 126),(R (R (R Z4864 u12 12) u42 42) u106 106)⟩,⟨⟨Z1088,(R Z7284 u104 104),Z1088,Z1088⟩,Z2048,Z3469,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R Z297 u78 78),Z6715,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1389,(R Z7588 u28 28),Z1389,Z1389⟩,(R u107 Z2439 107),Z3818⟩,⟨⟨Z590,Z6821,Z590,Z590⟩,⟨Z1642,(R Z7787 u104 104),Z1642,Z1642⟩,(R Z2848 u56 56),(R Z4424 u100 100)⟩,⟨⟨(R u65 Z845 65),Z6952,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1902,(R Z3259 u125 125),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R Z1124 u118 118),(R Z7372 u104 104),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u107 Z2222 107),Z3531,(R (R Z5616 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23413 ok23413)
